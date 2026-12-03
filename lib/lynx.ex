defmodule Lynx do
  @lean_toolchain Path.expand("../lean-toolchain", __DIR__)
  @external_resource @lean_toolchain
  @lean_version @lean_toolchain |> File.read!() |> String.trim()

  @moduledoc """
  Write proofs about Erlang/Elixir programs using Lean.

  You write laws in Erlang/Elixir, which are automatically translated to
  Lean, and you write proofs in Lean. The laws and proofs are assembled
  together and verified by Lean's kernel.

  This project uses technique known as _mixed embedding_: your Erlang/Elixir
  functions become Lean functions (shallow embedding), which proofs reason
  about directly, while processes are modeled explicitly as a transition system
  over their states (deep embedding).

  If there are no bugs in the translation, in the model of the Erlang runtime,
  or in Lean's kernel, then the proofs are correct. Given the early nature of
  this project, you should expect bugs and limitations (for example, we do not
  yet implement all of Erlang's built-in functions). Please file bug reports
  whenever you run into them!

  ## Setup

  Lynx is built and run with [Elan](https://github.com/leanprover/elan),
  Lean's toolchain manager. Once Lynx is installed, configure which Lean
  toolchain Elan uses by adding a `lean-toolchain` file to your project's
  root with Lynx's Lean version:

  ```text
  #{@lean_version}
  ```

  If you are using `Mix.install/2`, Mix builds dependencies outside the
  current working directory, so you must explicitly set the Elan toolchain:

      Mix.install([{:lynx, "~> 0.2"}],
        system_env: [{"ELAN_TOOLCHAIN", String.trim(File.read!("lean-toolchain"))}]
      )

  ## Usage

  There are two ways of using this project:

    * via `Lynx.Case` - the recommended usage for most Elixir projects,
      as it leverages ExUnit's runner and conveniences. See `Lynx.Case`
      for more information

    * via `Lynx.verify/3` - the recommended API for Erlang users and those
      who want to control when the laws are verified. Laws are given as data,
      naming the predicate functions to prove and their Lean proofs

  ## Writing proofs

  When you write a law, Lynx will translate all functions and all of its dependencies
  to Lean. Modules are translated following a clear rule:

  * Erlang modules become `Erlang.module_name` in Lean
  * Elixir modules become `Elixir.ModuleName` in Lean
  * Function names are have the shape `«fun/arity»`

  Each argument is an Erlang term which is modelled as `Lynx.Term`. Each function
  returns a `Lynx.Result`, which returns `ok`, `error` (in case of exceptions),
  and other possible statuses code.

  For example, `:lists.sum/1` will become `Erlang.lists.«sum/1»` in Lean with the
  following signature:

  ```lean
  def «sum/1» (_0 : Lynx.Term) : Lynx.Result
  ```

  Each law becomes a Lean theorem whose parameters are the law's arguments, whose
  hypothesis states that `requires:` returns `true`, and whose goal states that
  `expects:` returns `true`. Your proof is elaborated against that theorem as is.

  The Lean source code is present in the "Lean" folder of the Lynx project. Besides
  the basic definition of Erlang terms, it also contains the implementation of Erlang
  NIFs within `Lynx/Modules/Erlang`. It may be necessary to navigate the source code
  in order to best understand the constructs when writing proofs.

  Furthermore, when running proofs with ExUnit, the error reports include the path to
  folder with all `.lean` files. Use this to debug and guide your proofs. You can also
  explicitly opt into it by using by `LYNX_DEBUG=lean` or `LYNX_DEBUG=olean`.

  Finally, because the Lynx translates your Erlang/Elixir program to Lean,
  it relies on whole program analysis. As seen below, it does support both
  sequential and concurrent features of the Erlang runtime, but it cannot
  prove anything that involves external systems, running either over the network
  (sockets) or I/O (ports).

  ### Embedding levels model

  To choose how each side of a law is stated, Lynx tracks the complexity of
  every translated function. A function has the embedding of the most complex
  code it reaches, through its own body and every function it calls:

    * `pure` — returns a value or raises an exception without consulting the
      runtime. Exceptions are modelled as part of the result, so code that
      raises is pure. Pure functions return `Except Lynx.Exception Lynx.Term`,
      and other code embeds their calls with `Lynx.Result.ofExcept`. Functions
      marked with `cutoff` or a diverging `partial_fixpoint` are also pure, as
      they raise a special exception tag called `Lynx.Exception.exhausted`.
      Laws always assert a value is returned.

    * `apply` — the code may invoke anonymous functions. Dynamic calls by name,
      such as `apply(mod, fun, args)` or `mod.fun(x)` are at this level too.
      It returns `Except`, similar to `pure`, but functions at this level also
      receive a `Lynx.Dispatcher` argument which calls anonymous functions through
      the program's function table.

    * `sequential` — runs in a single process, but uses the process dictionary,
      references, or `self()`. Code at the level and beyond returns `Lynx.Result`,
      a resumable computation that extends Except with requests to the runtime.

    * `concurrent` — may spawn processes, send messages, or receive them, or
      act on other processes through links, monitors, and exit signals, such
      as `Process.monitor/1`, `Process.exit/2`, or `Process.alive?/1`.

  Code at the `apply` level and above receives the dispatcher as its first
  parameter. Laws pass it through `Lynx.apply helper table depth`, where `table`
  is the program's function table, `Erlang.program.fun_table`, and the
  dispatcher resolves it up to the given call depth. A law holds however deep
  its calls go, and the proof chooses the bound, which may depend on the inputs.
  The embedding of the function table is given by the most complex function
  in the program.

  Each law uses the strongest construction its embedding allows:

    * Pure code is stated directly as an `Except` value:

      ```lean
      theorem «law/1» (x : Lynx.Term)
          (requires : «law:requires/1» x = .ok Lynx.Term.true) :
          «law:ensures/1» x = .ok Lynx.Term.true
      ```

    * Code at the `apply` level is also stated directly, as an `Except` value:

      ```lean
      ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
        Lynx.apply «law:ensures/1» table depth x = .ok Lynx.Term.true
      ```

    * Sequential code is stated through `Lynx.sequential`, which executes the
      code from a fresh runtime:

      ```lean
      ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
        Lynx.sequential (Lynx.apply «law:ensures/1» table depth x) = .ok Lynx.Term.true
      ```

    * Concurrent code is stated through `Lynx.concurrent`, which holds when every
      run of the code ends with the outcome: every interleaving of its
      processes, every point at which its timers fire and its persistent
      term updates become visible, and every time left that canceling a
      timer may report. Runs always end (`Lynx.Concurrent.Config.terminates`).
      Both the precondition and the expectation must hold in every run:

      ```lean
      (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
        Lynx.concurrent (Lynx.apply «law:requires/1» table depth x) (.ok Lynx.Term.true)) :
      ∃ depth : Nat,
        Lynx.concurrent (Lynx.apply «law:ensures/1» table depth x) (.ok Lynx.Term.true)
      ```

      The expectation holds at some depth rather than at every depth from a
      bound: a run that needs more depth than it has ends with
      `Lynx.Exception.exhausted`, which no handler catches and no law accepts,
      so a depth at which every run succeeds is one where no run ran out. The
      precondition is still assumed at every depth from a bound, so a concurrent
      law cannot discharge another law's concurrent precondition.

  Both `Lynx.sequential` and `Lynx.concurrent` start from a fresh runtime:
  a single process, with an empty process dictionary, and an empty mailbox.
  The precondition and the expectation each start from this runtime separately,
  so nothing stored or sent by one is visible to the other. Laws over sequential
  and concurrent code therefore describe a freshly started process. For example,
  `Process.get(:key) == nil` is provable, even though it does not hold in a
  process that has stored `:key`.

  Proofs must not introduce untrusted axioms or `sorry`.

  ### Proofs and versions

  Proofs are tied to the implementation they verify. Lynx translates the compiled
  code of your functions and all of their dependencies, including functions from
  Elixir and Erlang's standard library. The translated code is also shaped by the
  compiler, which may inline helpers, reorder clauses, or rewrite expressions.

  Therefore, updating Elixir, Erlang/OTP, or any of your dependencies may change
  the generated Lean code, even when the behavior is the same. Laws that held
  before may require further proofs afterwards.

  ### Limitations

  Lynx implements most Erlang/Elixir language constructs, although several
  built-in functions (BIFs) may be missing. The focus is on verifying sequential
  programs rather than concurrent or distributed ones.

  Proofs describe Lynx's model of the Erlang runtime. The following restrictions
  matter when interpreting their results:

    * Bitstring generators whose segment widths may all be zero, such as
      `for <<x::size(n) <- bits>>` with `n = 0`, raise `badarg` instead of
      repeating forever as Erlang does.

    * `native` endianness in bitstring construction and matching is resolved to
      `little` or `big` during translation, according to the platform running
      Lynx. The generated Lean code retains that choice when used elsewhere.

    * `node()` (`:erlang.node/0`) always returns `:nonode@nohost`. Distributed
      nodes are not modeled. Sending messages supports local PIDs and aliases;
      registered names and remote destinations are not modeled.

    * Receive timeouts and timers do not measure wall-clock time. A receive
      with a timeout handles the signals already queued for it first, then may
      expire at any later point of a run, and timers may fire at any point, so
      laws cover every order, including ones elapsed time would rule out. A
      timer's message may still be on its way when the timer reports it
      expired, so a receive may expire before it. Canceling a timer reports
      its duration less an unknown elapsed time, and laws cover every elapsed
      time. This makes `expects:` laws cover more runs than OTP can take,
      but a run found by `reaches:` may rely on an order of timers OTP would
      not take.

    * A process that starts trapping exits after a linked process exited with
      reason `normal`, while it was not trapping exits, ends with
      `Lynx.Exception.exhausted`, unless it has since received the `DOWN`
      message of a monitor on that process. Laws about it fail to verify, so
      nothing invalid is proven.

    * Exception stack traces are not recorded and are represented by `[]`.

    * The order between different maps, process identifiers, references, and
      functions depends on how the runtime represents them, so it is opaque.
      Proofs can rely on them being equal exactly when they are the same,
      and on their place among other types of terms, but not on how two of a
      kind compare. Comparing or sorting them, does not evaluate, so laws that
      depend on their order cannot be proven.

    * Erlang's `sets` are only modeled as version 2 sets, which are maps from
      their elements to `[]`. `sets:new/0,1` and `sets:from_list/1,2` always
      create version 2 sets, ignoring any version given in their options.
      The remaining functions do not return for version 1 sets or maps holding
      other values.

    * All functions must terminate. Pure functions Lean cannot show to
      terminate must declare how to do so via `Lynx.Case.termination_suffix/3`.
      Other functions, which use their process or call function values, are
      bounded by the law's depth instead: each call takes one level, as
      receives do, and Lynx reports which functions it bounds this way.

    * Function references and calls that name their module and function at
      compile time, such as `&Foo.bar/1`, `fun foo:bar/1`, and `Foo.bar(x)`,
      are translated directly. Dynamic references and calls, such as
      `&mod.bar/1`, `mod.bar(x)`, and `apply(mod, fun, args)`, only reach the
      functions the program captures by name and those declared with
      `Lynx.Case.dynamic/1`. Dynamic references are also used to answer
      `:erlang.module_loaded/1` and `:erlang.function_exported?/3`.

    * Laws cannot quantify over arbitrary functions, only over the functions
      the program defines. See "Anonymous functions" below.

  Missing constructs or BIFs produce translation errors. Feel free to
  [open an issue](https://github.com/josevalim/lynx/issues) for missing functionality.

  ### Anonymous functions

  Lynx collects every anonymous function and function reference in the
  translated program, including those in dependencies, into a single table,
  `Erlang.program.fun_table`, sorted by name. A function value is a
  `Lynx.Term.function` holding whether it is external, as `fun m:f/1` and
  `&M.f/1` are, the module, name, and arity the compiler gave its function, such
  as `"-make/1-fun-0-"` for an anonymous function, and its captured values.
  Invoking it calls the table entry of that name with the captured values
  followed by the arguments, so `fun f/1` and `fun m:f/1` call the same entry
  but are different values. Names outside the table raise
  `badfun`, and calls with the wrong number of arguments raise `badarity`, as per
  Erlang semantics.

  Anonymous functions are translated to definitions named after the compiler's
  name, such as `«-make/1-fun-0-/2»`. Each table entry has equations named
  after its function, such as `Erlang.program.«example:-make/1-fun-0-/1».pure`
  and `.call`, which state what calling it returns.

  This has several consequences for laws:

    * A function parameter ranges over every function term, not over every
      function. Calling one resolves only against the functions the program
      defines, paired with arbitrary captured values, including values the
      function's own code could never capture. A law proven for every function
      parameter therefore holds for the program's functions, and not necessarily
      for functions defined elsewhere. To reason about particular functions,
      restrict the parameter in `requires:`, for example
      `fun in [fn x -> x end, fn x -> {x} end]`.

    * The table depends on the whole program. Adding an anonymous function
      anywhere, including in a dependency or after updating Elixir or
      Erlang/OTP, changes it. Prefer proofs that hold for any table entry over
      proofs that enumerate the table, which are slower and break when it changes.

    * Invoking a function value has the purity of the most impure function in
      the table. A single function that uses the process dictionary makes every
      invocation sequential.

    * `requires:` is an Erlang expression, so it cannot assume a property of a
      function for every input. Check the property against the data the law
      uses instead, such as `Enum.all?(list, &is_boolean(fun.(&1)))`.

    * Applying closures, dynamic calls, and `receive` loops are bounded by
      the depth. Pure functions consume no depth, and neither do calls in sequence,
      such as `Enum.map/2` invoking `fun` once per element. A function that itself
      invokes function values consumes one level for the invocations it makes.
      Each receive also consumes one level, for its clauses and the code after
      it, so recursion through a receive terminates, and a receive loop consumes
      one level per iteration. Exceeding the depth raises `Lynx.Exception.exhausted`,
      so the bound a proof chooses must cover the deepest nesting of invocations
      and receives, which may grow with the input.

  ### Guidelines

  A few tools and proof patterns help when working with existing library code:

    * State the input domain with `requires:` and the intended general property
      with `expects:`. Focus on properties ranging over variables instead of
      passing specific values whenever possible. A terminating example does
      not establish totality over all inputs.

    * Use `cutoff &Module.function/arity` inside a `laws` group for dependencies
      that the property's inputs must never reach, such as unsupported error
      formatting. Lynx replaces the function before traversing its body or
      dependencies. It raises `Lynx.Exception.exhausted`, which no handler
      catches, so a proof of a successful result must establish that the
      cutoff is never reached. Use `cutoff Module` to cut off every function of
      a module.

    * Protocols dispatch on their argument, so calling one, such as `Enum`
      calling `Enumerable`, reaches every implementation it was consolidated
      with, including those for I/O streams or ranges that may not translate
      or terminate. Use `cutoff_impls Enumerable, except: [List, Map]` to cut
      off the implementations the property's inputs never reach, or cut off
      the protocol function itself when no input reaches the protocol.

    * Use `termination_suffix &Module.function/arity, ~LEAN"..."` inside a group
      when Lean cannot infer termination of a translated recursive function.
      Supply a well-founded `termination_by` argument when appropriate, or use
      `partial_fixpoint` when totality depends on the law's input domain. Lean
      proves its monotonicity for translated code. Inputs on which the function
      diverges raise `Lynx.Exception.exhausted`. Use the generated `.eq_def`
      equation and induction on a decreasing measure to establish that calls
      in the domain return. To prove a property of every value the function
      returns, use its `fixpoint_induct` principle with
      `Lynx.Except.admissible_returnsN` instead (see `Lynx.Case.termination_suffix/2`).
      The suffix alone does not prove totality, and does not change the
      function's purity. Functions that are not pure, as those that use their
      process or call function values, cannot be partial fixed points, and need
      no suffix: when Lean cannot show that they terminate, their recursion is
      bounded by the law's depth.

    * Inspect the generated Lean before writing the proof. BEAM compilation
      can inline helpers or replace arithmetic with bit operations. Prove
      equations for the translated operations first, then reason about those
      equations mathematically. Keep the implementation separate from its
      specification instead of proving a rewritten substitute.

    * Reduce type checks and impossible branches early. Preserve shared
      continuations and introduce names for intermediate arithmetic values
      before simplifying; expanding every bind and nested expression can make
      a small property expensive to prove. For complex nonrecursive functions,
      `unfold` followed by selective simplification can avoid expensive
      generation of simplification equations.

    * Simplify the hypotheses a step needs, as in `simp [...] at valid ⊢`,
      rather than with `simp_all`. It simplifies every hypothesis in context,
      including the facts a long proof establishes with `have`, which can make
      each use cost seconds.

    * Use `options: [maxHeartbeats: 1_000_000]` on a laws group when a proof
      needs a larger Lean elaboration budget. It does not weaken kernel checking.
      Also consider optimizing your proofs by removing repeated expansion or
      unnecessary case splits. Measure verification with `LYNX_DEBUG=lean LYNX_CACHE=0`
      so cached results do not hide slow proofs. See "Profiling proofs" to find
      where time goes.

  ### Proving concurrent laws

  A concurrent law must hold in every run. `Lynx.Concurrent` describes every
  interleaving of a program's processes: a `Lynx.Concurrent.Step` advances one
  process, has a process handle the oldest signal of its queue, takes a step of
  a process that ended, sends a parked monitor signal, or fires a timer, and a
  `Lynx.Concurrent.Run` records consecutive steps. As in OTP, a signal joins its
  receiver's queue when it is sent, and the receiver handles its queue in order,
  against its state at that time.

  A law is proven in one of three ways:

    * Programs whose processes take the same steps for every input are proven
      by evaluating every run, as described below. See
      `examples/concurrency/workers.exs`, where two workers race.

    * Programs without races, whose processes only send messages to the
      processes a relation allows, with a single sender for each receiver,
      receive without timeouts, and neither spawn, replace their environment,
      nor make other requests, are proven by evaluating a single run.
      `Lynx.Concurrent.RaceFree.of_talks` shows every run ends alike from a
      state without links, monitors, timers or persistent term update in
      progress, `Lynx.Concurrent.RaceFree.of_advance`
      covers the steps before it, such as spawning, when each is the only one, and
      `Lynx.concurrent_of_advance` evaluates one run with
      `Lynx.Concurrent.Config.advance`. See `examples/concurrency/server.exs`,
      which does so for any input list.

    * Other programs are proven with an invariant preserved by every step,
      through `Lynx.concurrent_of_invariant`.

  PIDs are paths from the process that runs the law, which is `[]`: a process's
  n-th child extends its PID with `n`, so `[1]` is its first child. References
  extend the allocating process's PID with its own count. Allocation therefore
  does not depend on the schedule, while both remain opaque to the program.

  `Lynx.Concurrent.check` explores the runs of a program, up to a depth
  bounding the steps along each run, and `Lynx.concurrent_of_check` turns its
  result into the law. It follows one run of those that differ only in the
  order of steps that commute, so its cost grows with the races of the
  program rather than with every interleaving.

  Concurrent programs have two sources of symbolic values:

    * the law's parameters, if it has any
    * the time left that `:erlang.cancel_timer/1` reports, which depends on
      the time elapsed

  When the evaluation does not need to inspect those values, you can prove
  the check with `lynx_kernel`. It evaluates the check in Lean's kernel,
  typically an order of magnitude faster than `cbv`:

  ```lean
  refine ⟨4, ?_⟩
  exact Lynx.concurrent_of_check
    (Lynx.apply «law:ensures/0» Erlang.program.fun_table 4)
    Lynx.Outcome.isTrue 300 (by lynx_counterexample; lynx_kernel)
    fun _ => Lynx.Outcome.eq_of_isTrue
  ```

  `Lynx.concurrent_of_check` takes the check as `Lynx.Concurrent.Checked`,
  which holds when the check succeeds for every elapsed time, as `lynx_kernel`
  proves it, or for one, rejecting runs that cancel a timer yet to fire, which
  covers every elapsed time (`Lynx.Concurrent.check_sound_uncanceled`).

  For speed while developing a law, you may replace `lynx_kernel` with
  `lynx_native`, which evaluates the check in compiled code instead, for one
  elapsed time, typically two orders of magnitude faster. It needs a check
  without symbolic values: the law has no parameters, or the proof makes them
  concrete first, and no run cancels a timer yet to fire. Laws must explicitly
  pass `trust: :native` to accept such proofs:

  ```lean
  refine ⟨4, ?_⟩
  exact Lynx.concurrent_of_check
    (Lynx.apply «law:ensures/0» Erlang.program.fun_table 4)
    Lynx.Outcome.isTrue 300 (by lynx_native) fun _ => Lynx.Outcome.eq_of_isTrue
  ```

  Such a proof trusts Lean's compiler, not only its kernel, including any
  `implemented_by` or `extern` replacement the evaluation reaches and the
  law cannot be exported. Switch back to `lynx_kernel` and drop `trust: :native`
  once the law holds.

  When symbolic values are inspected, evaluate with `cbv`. For example,
  for a law over an integer `x` that is only carried by messages and arithmetic:

  ```lean
  obtain ⟨n, rfl⟩ : ∃ n, x = .integer n := by
    cases x <;> simp [«law:requires/1», Erlang.erlang.«is_integer/1»] at requires ⊢
  refine ⟨1, ?_⟩
  exact Lynx.concurrent_of_check
    (Lynx.apply «law:ensures/1» Erlang.program.fun_table 1 (.integer n))
    Lynx.Outcome.isTrue 300 (.everyElapsed fun _ => by cbv)
    fun _ => Lynx.Outcome.eq_of_isTrue
  ```

  `Lynx.Outcome.isTrue` accepts the outcome the law expects, and `cbv`
  evaluates the check for an unknown time elapsed before timers are canceled.

  A few things to keep in mind:

    * Reduce the input to the shape the program needs, as `obtain` does above,
      so evaluation can select the program's branches. Evaluation covers every
      `n` at once only when no branch the processes take depends on its value.

    * The depth bounds the calls along each run: here, the level the spawned
      function consumes, and the level the receive of its reply consumes. A run
      that needs more ends `exhausted`, and the check rejects it. Choose the
      smallest depth that covers the program.

    * Evaluation stops at comparisons it cannot decide and does not explore
      the runs after them, so the proof does not close. Give `cbv` a lemma
      that decides them, as above, which is much faster than deciding them
      with `simp` and resuming `cbv`.

    * Receive timeouts with a positive duration may expire at any step once
      the signals already queued are handled, so a law about `Task.await/2`
      with a timeout must allow both outcomes.

  When a check of a closed program fails, `lynx_counterexample` explains why.
  Run it before evaluating the check, as in `(by lynx_counterexample; cbv)`:
  it runs the program in Lean's interpreter and fails with a run the check
  rejects, one step per line, or with one that takes more steps than the depth.
  Otherwise it leaves the goal for `lynx_kernel` or `cbv`. It proves nothing
  itself. Traces show the first process as `<0>` and its first child as `<0.1>`, and
  references as their allocating process followed by a count, as in `#Ref<0.1>`.

  See `examples/elixir/task.exs` for laws about `Task.async/1`,
  `Task.await/2`, and `Task.ignore/1`, which link and monitor, so they are
  proven this way.

  ### Existential quantification of concurrent programs

  Sometimes you want to validate a given outcome in a concurrent program is
  possible within one of its executions. To do so, one may write a law with
  `reaches:` instead of `expects:`. In such cases, `Lynx.reachable` is used
  instead of `Lynx.concurrent`:

  ```lean
  ∃ depth : Nat,
    Lynx.reachable (Lynx.apply «law:ensures/1» table depth x) (.ok Lynx.Term.true)
  ```

  `Lynx.reachable_of_schedule` proves it from a schedule of the run. For a law
  without parameters, `lynx_witness` finds the schedule by running the program
  in Lean's interpreter, so that the kernel only follows it:

  ```lean
  refine ⟨1, ?_⟩
  exact Lynx.reachable_of_schedule
    (Lynx.apply «law:ensures/0» Erlang.program.fun_table 1)
    Lynx.Outcome.isTrue (fun _ _ => 0) (by lynx_witness)
    fun _ => Lynx.Outcome.eq_of_isTrue
  ```

  Generally speaking, prefer `expects:` unless you want to specifically
  validate a particular outcome.

  Note the model includes every run Erlang/OTP can take, but it may include
  runs Erlang/OTP cannot take. In particular, timers and receive timeouts do not measure
  wall-clock time, so they may fire in orders elapsed time would rule out (see
  "Limitations"). This makes `expects:` laws cover every run OTP can take, but
  `reaches:` shows an outcome is possible in the model, not necessarily in OTP.
  See `examples/concurrency/self_kill.exs`.

  ## Taking it to the next level

  ### Profiling proofs

  `LYNX_DEBUG=lean` reports how long each translated module and law takes to
  verify. To see where the time goes inside a proof, use
  [leanprof](https://github.com/unbalancedparentheses/leanprof). First, run your
  laws with `LYNX_DEBUG=olean`, which writes each group's translated sources,
  together with their compiled modules, to `tmp/<test module>/<group>/`:

  ```shell
  LYNX_DEBUG=olean mix test test/json_test.exs --only laws
  ```

  Then profile the laws module from that directory. Its imports are loaded from
  the compiled modules, so only the given file is elaborated:

  ```shell
  cd tmp/JsonProofsTest/laws-json-round-trip
  LEAN_PATH=$PWD:$LYNX/Lean/.lake/build/lib/lean ELAN_TOOLCHAIN=$(cat $LYNX/lean-toolchain) \\
    leanprof elab --heartbeats Elixir/JsonProofsTest/_laws.lean
  ```

  where `$LYNX` is the absolute path to Lynx, such as your project's `deps/lynx`. Any
  other module in the directory, such as `Erlang/json.lean`, can be profiled
  the same way to measure the elaboration of translated code.

  `--heartbeats` counts work instead of time, so results are the same on every
  run and can be compared before and after changing a proof. The report lists
  the costliest declarations and tactics by source range, work repeated across
  goals, and the definitions and simp lemmas behind the work. Locations refer
  to the translated sources, where proofs appear verbatim as written in your laws.

  ### Independent kernel checks

  Lean's kernel checks every proof as Lynx verifies it. Lean also bundles
  independent checkers, which can check the same declarations again from an
  export of the elaborated proofs. Set `LYNX_EXPORT` to a directory when running
  laws defined with `Lynx.Case`:

  ```shell
  LYNX_EXPORT=tmp/export mix test --only laws
  ```

  Each laws group writes `tmp/export/<test module>/<group>.ndjson`.

  An export contains the translated modules and every declaration they depend
  on. Exporting bypasses the verification cache, and an export is written only
  when every module verifies. Laws with `trust: :native` cannot be exported, as
  only Lean's compiler checks their evaluation. Check an export with Lean's kernel and every
  bundled checker:

  ```shell
  lake --dir deps/lynx/Lean check --paranoid --from-export tmp/export/MyTest/my-group.ndjson
  ```

  The command also rejects axioms other than `propext`, `Quot.sound`, and
  `Classical.choice`. It runs the checkers in a `bwrap` sandbox, available on
  Linux. Pass `--inadvisably-no-sandbox` to run them without one elsewhere.

  Some checkers bound the reduction they perform. When `con-leche` or `con-ron`
  report `fuel exhausted`, the proof relies on more computation than they allow,
  which is not a rejection. Replacing `simp` or `decide` with explicit rewrites
  where heavy computation happens usually avoids it.

  If you are using `Lynx.verify/3` directly, pass the file to write with
  the `:export` option:

      Lynx.verify(:sum, laws, export: "tmp/export/sum.ndjson")

  """
  @lean_dir Path.expand("../Lean", __DIR__)

  @typedoc "A law to verify. See `verify/3`."
  @type law :: %{
          required(:name) => {atom(), [Lynx.Var.t()]},
          optional(:requires) => atom(),
          optional(:ensures) => atom(),
          optional(:reaches) => atom(),
          optional(:always) => atom(),
          optional(:config) => map(),
          optional(:bound) => keyword(),
          optional(:invariants) => [{atom(), atom()}],
          optional(:publishes) => boolean(),
          optional(:trust) => :kernel | :native,
          required(:proof) => String.t() | Lynx.Lean.t()
        }

  @typedoc "A verification diagnostic, with source location when available."
  @type diagnostic :: %{
          optional(:line) => pos_integer(),
          optional(:column) => pos_integer(),
          file: String.t(),
          module: String.t(),
          declaration: String.t() | nil,
          severity: :error | :warning | :information,
          message: String.t()
        }

  @typedoc "The verification result for a translated module."
  @type report :: %{
          status: :ok | :error | :skipped,
          file: String.t(),
          module: String.t(),
          time_ms: non_neg_integer(),
          cached: boolean(),
          theorems: [%{name: String.t(), time_ms: non_neg_integer()}],
          diagnostics: [diagnostic()]
        }

  @doc """
  Returns the symbolic variable `name` of a law.

  Pass variables as the arguments of a law given to `verify/3`:

      %{name: {:sum_append, [Lynx.var(:l), Lynx.var(:r)]}, ...}

  Each variable becomes a parameter of the Lean theorem, named `name`.
  """
  @spec var(atom()) :: Lynx.Var.t()
  def var(name) when is_atom(name), do: %Lynx.Var{name: name}

  @doc """
  Translates the given functions, and the functions they call, to Lean, and
  writes the Lean source of every translated module to `path`.

      Lynx.translate([{:lists, :sum, 1}], "lean")

  This is useful for inspecting the translated definitions and their imports
  before writing laws about them.

  `mfas` is a list of `{module, function, arity}` tuples. Modules must be
  available on the code path. For modules defined in scripts and tests, use
  `Lynx.Recorder` to record the module. All modules must be compiled with
  `:debug_info`.

  The translated modules are elaborated by Lean, without laws, and their sources
  are written to `path` by module path, such as `path/Erlang/json.lean`, whether
  they elaborate or not.

  A report's `:status` is `:ok` when verification succeeds, `:error` when it fails,
  or `:skipped` when a dependency failed. Lean verification failures are returned
  as reports with `:diagnostics`. They do not raise. Check that every report has
  `status: :ok` to establish successful translation.

  Raises on translation failures, including unsupported code, and on failures
  to run Lean or read its response.

  ## Options

    * `:termination_suffixes` - a map of `{module, function, arity}` to a
      `Lynx.Lean` termination suffix, attached to a translated function. The
      suffix does not change the function's embedding (see "Embedding levels
      model"). Targets must be translated; annotations do not add translation
      roots. A value of `{lean_source, opts}` takes the options of
      `Lynx.Case.termination_suffix/3`.

    * `:cutoffs` - a list of `{module, function, arity}` or modules to leave
      untranslated, selected functions or every function of selected modules.
      Calls to these functions raise `Lynx.Exception.exhausted`, which no handler
      catches. Successful-return proofs must show they are unreachable. The cut
      off functions of each module are defined in a module of their own, named
      after it with `._cutoffs`, which only the modules that call them import.

    * `:dynamic` - a list of `{module, function, arity}` that calls by name may
      reach, as with `Lynx.Case.dynamic/1`.

    * `:prelude` - a directory of Lean modules verified before the translated
      definitions, as with `Lynx.Case.prelude/1`.

    * `:postlude` - a directory of Lean modules verified after the translated
      definitions and before laws, as with `Lynx.Case.postlude/1`. Relative
      directories are expanded against the current working directory.

    * `:options` - a keyword list of Lean options, such as `maxHeartbeats` or
      `maxRecDepth`, set at the top of every translated module. Names are passed
      to Lean as given. Proofs remain kernel-checked.

    * `:cache` - set to `false` to verify every module without the persistent
      cache, or to a directory to cache there instead.

  """
  @spec translate([mfa()], Path.t(), keyword()) :: [report()]
  def translate(mfas, path, opts \\ [])
      when is_list(mfas) and is_binary(path) and is_list(opts) do
    if mfas == [] do
      raise ArgumentError, "no functions given to translate"
    end

    translation =
      Enum.reduce(mfas, Lynx.Translation.new(opts), fn
        {module, function, arity}, translation
        when is_atom(module) and is_atom(function) and is_integer(arity) and arity >= 0 ->
          Lynx.Translation.translate(translation, module, [{function, arity}])

        other, _translation ->
          raise ArgumentError, "expected {module, function, arity}, got: #{inspect(other)}"
      end)

    files = Lynx.Translation.assemble(translation)
    opts = Keyword.take(opts, [:options, :cache, :prelude, :postlude])
    Lynx.Commands.verify!(@lean_dir, files, opts ++ [debug_dir: path, debug: :lean])
  end

  @doc """
  Verifies the given `laws` about functions of `module`.

  This is useful for verifying laws about Erlang modules, or when you want to
  control when laws are verified. For ExUnit integration, see `Lynx.Case`.

  `module` is either a module available on the code path or the BEAM binary of a
  module compiled in memory. For modules defined in scripts and tests, use
  `Lynx.Recorder` to record the module. All modules must be compiled with
  `:debug_info`. The modules reached by laws are found the same way.

  The laws and proofs, together with every module they depend on, are verified
  within a single Lean execution.

  It returns one report per translated module, in dependency order, including
  dependencies. Raises on invalid laws and translation failures, including
  unsupported code, and on failures to run Lean or read its response.

  A report's `:status` is `:ok` when verification succeeds, `:error` when it fails,
  or `:skipped` when a dependency failed. Lean verification failures are returned
  as reports with `:diagnostics`. They do not raise. Check that every report has
  `status: :ok` to establish successful verification.

  Reports also include the source `:file`, translated `:module` name, `:time_ms`,
  and whether a cached result was used (`:cached`). See `t:report/0` and
  `t:diagnostic/0` for the complete structure.

  `:theorems` lists each law's name (including its arity) and elaboration time in
  milliseconds. Laws elaborate in parallel, so each time is measured from the start
  of the law until its proof is checked, while other laws elaborate alongside it.
  Cached and skipped modules have an empty list.

  ## Laws

  Each law is a map with the following keys:

    * `:name` (required) — `{law_name, arguments}`, where the arguments are
      variables built with `var/1`, which become the Lean theorem parameters.

    * `:ensures` — the name of the predicate function of `module` to prove.
      It must return exactly `true` whenever the precondition holds.

    * `:reaches` — instead of `:ensures`, the name of a predicate function over
      concurrent code that returns exactly `true` in some run, whenever the
      precondition holds in every run. See "Existential quantification of
      concurrent programs" below.

    * `:requires` (optional) — the name of the precondition function of
      `module`. Omit it for an unconditional law.

    * `:config` and `:bound` (optional) — set these fields for server laws,
      which check runs between clients and servers.
      `:config` is `%{servers: %{name => {module, arg}}, clients: %{role
      => {module, arg}}}`, where arguments may contain the law's variables.
      `:bound` is `[moves: k, instances: n]`, for `n` clients of each role
      taking at most `k` steps each. Their `:ensures` or `:reaches` receives
      the final states of the servers and clients, at the end of a run. They
      may also set `:invariants`, a list of server names and the names of
      properties of their states, `:always`, instead of `:ensures` and
      `:reaches`, the name of a property of the published states, and
      `:publishes`, whether the servers and clients keep their states for
      the law's properties, which `:always` implies.
      Without publishing, `:ensures` and `:reaches` receive `[]`. See
      `Lynx.Case.server_law/2` for more information.

    * `:proof` (required) — the Lean tactic proof, as a binary or as a
      `Lynx.Lean` value, usually built with `~LEAN`. Diagnostics point to the
      file and position of a `Lynx.Lean` value, and to the module's file
      for binaries.

    * `:trust` (optional) — `:kernel`, the default, or `:native` to also
      accept the axioms of compiled evaluation, as `lynx_native` adds. See
      `Lynx.Case.law/2`.

  The predicate functions receive the law's arguments in order. They remain
  ordinary functions of the module, so export them, or otherwise keep them from
  being removed as unused. Laws are verified together and in order, so a proof
  may use the laws before it. For example, given this Erlang module:

  ```erlang
  -module(sum).
  -export([sum/1, sum_empty_ensures/0]).

  sum([]) -> 0;
  sum([X | Xs]) -> X + sum(Xs).

  sum_empty_ensures() -> sum([]) == 0.
  ```

  its law is verified with:

      import Lynx.Lean

      Lynx.verify(:sum, [
        %{
          name: {:sum_empty, []},
          ensures: :sum_empty_ensures,
          proof: ~LEAN"simp [«sum_empty_ensures/0», «sum/1», Erlang.erlang.«==/2»]"
        }
      ])

  ## Options

    * `:debug_dir` - a directory where the Lean source of every translated module
      is written by module path, such as `dir/Erlang/json.lean`, when a module does
      not verify. The sources show the translated code, which is useful when
      writing proofs.

    * `:debug` - set to `:lean` to write the sources to `:debug_dir` even when
      every module verifies. Set to `:olean` to also write the compiled files of
      every verified module next to its source, such as `dir/Erlang/json.olean`.
      Adding the directory to `LEAN_PATH` then lets Lean tools, such as profilers,
      load the translated modules by name.

    * `:export` - a path where the elaborated declarations of the translated
      modules, with their dependencies, are written in Lean's export format. Check
      them with Lean's kernel and the independent checkers bundled with Lean using
      `lake check --from-export`, as described in "Independent kernel checks".
      Exporting bypasses the verification cache, and the export is written only
      when every module verifies.

  And all other options from `translate/3`.
  """
  @spec verify(module() | binary(), [law()], keyword()) :: [report()]
  def verify(module, laws, opts \\ []) when is_list(laws) and is_list(opts) do
    # Cached modules are not elaborated, so exports always verify from scratch.
    opts = if opts[:export], do: Keyword.put(opts, :cache, false), else: opts
    translation = Lynx.Translation.new(opts)

    {name, translation} =
      case module do
        module when is_atom(module) ->
          {module, translation}

        beam when is_binary(beam) ->
          {:ok, {name, _}} = :beam_lib.chunks(beam, [])
          {name, Lynx.Translation.add(translation, beam)}
      end

    if laws == [] do
      raise ArgumentError, "no laws given for #{inspect(name)}"
    end

    files =
      translation
      |> Lynx.Translation.verify(name, laws)
      |> Lynx.Translation.assemble()

    opts =
      Keyword.take(opts, [:options, :export, :debug_dir, :debug, :cache, :prelude, :postlude])

    Lynx.Commands.verify!(@lean_dir, files, opts)
  end
end
