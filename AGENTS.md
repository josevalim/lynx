Start with the README.md to understand the general project scope.
Do not change the README.md unless asked to do so.

See `lib/lynx.ex` for general information on writing proofs.

## Translation

The translation code is done by `lib/lynx/translation.ex` and `src/lynx_core_to_leanj.erl`.

When changing the translator or Lean syntax decoder, regenerate the existing
translation fixtures from the repository root as appropriate:

    MIX_ENV=test mix run test/fixtures/translations/regenerate.exs json
    MIX_ENV=test mix run test/fixtures/translations/regenerate.exs lean

If both change, regenerate JSON first, then Lean.

Unit test relevant Core-to-JSON translation details directly in
`test/lynx/core_to_leanj_test.exs`. The integration test should focus exclusively
on the translation fixtures which validate Erlang code against the generated JSON
and Lean sources (plus elaboration).

Test Lean runtime features and their properties in Lean's `LynxTest/` suite,
including kernel-checked proofs and axiom audits.

When matching JSON values in tests, prefer pattern matching on the shape as a
whole rather than multiple assertions on individual fields.

## Lean

All package paths below are relative to `Lean/`.

The Erlang Term definition and its general properties are defined
in `Lynx/Term.lean` and within the `Lynx/Term/` directory.

Public executable definitions in `Erlang.*` must correspond to existing Erlang
functions. Put translation and runtime helpers in `Lynx.*`, such as `Lynx.Term`,
instead of adding helper functions to `Erlang.maps` or other Erlang modules.
`LynxTest/PublicApi.lean` checks that every public definition in `Erlang.*`
names a function with its arity.

Use Lean's `module` system. Outside the runtime, declarations are private
unless deliberately marked `public`, and modules re-export only through
deliberate `public import`s. `LynxTest/PublicApi.lean` snapshots those public
declarations, so update it when they change. Whatever proofs neither call nor
see is in `Lynx.Concurrent.Kernel`: the concurrency model and its exploration,
public so that the kernel can unfold them as it evaluates checks of runs, and
the runner's state for them. The snapshot only counts its declarations.
Whatever proofs call or see stays in `Lynx.Concurrent`: events and what they
carry, `Allowed`, traces and outcomes (`Trace`, `Ends`), and the proof APIs
`Always` and `Invariably`. `Lynx.concurrent`, `Lynx.reachable` and
`Lynx.Servers.always` are stated over traces and outcomes. The server laws that
read how a run settles, and `Lynx.Servers.invariably`, still unfold to
`Kernel.Run`, as do the theorems that prove laws from checks.

The runtime (`Lynx/Term*`) is instead public and exposed by default: each module
opens with `@[expose] public section`, so every function translated code can call,
and every definition those reach, has a body the kernel unfolds as it evaluates programs.
Its helpers are therefore public too, so name them after the file they serve
(`Lynx.Binary`, `Lynx.Conversions`, etc), and define them by structural recursion
or fuel. Opt out explicitly, with `opaque` or `@[no_expose]`, and keep helpers
that only proofs use private. The floating point model is the exception.

Client code, translated programs and integration proofs use ordinary imports
of the public Lynx and Erlang entry points. Import only the `Std` modules you
need, such as `Std.Data.HashMap`. `import all` is reserved for intentional
dependencies within the implementation and for proof audits that inspect private
declarations in test modules, never to bypass the runtime's proof interface.

### Erlang functions

Model every Erlang function, and every change to one, from OTP's source (check
sibling directories named `otp`), not its documentation, and validate it by reference
testing against the BEAM before committing: write a throwaway script that runs the
same inputs through `erl`/`elixir` and through the Lean model (`lake env lean` on a
file that evaluates it), and compare every result, including errors. Generate the inputs:
edge cases (signs, zeros, small and big integer boundaries, unaligned bitstrings,
improper lists, empty and large maps, atom keys) as well as random ones.

When OTP's behavior is a bug, search OTP's issues and pull requests first, and
consider reporting it upstream. Model the intended behavior, cite the issue or
pull request in the docstring and tests, and tell the user about bugs that are
not yet reported.

When OTP accepts an input the model does not support (an option, a type), raise
Exception.exhaustedBy "… is not modeled". Never raise badarg for it. Raise badarg
only when it matches the OTP behaviour. Do not document what is not modelled:
the code says it.

The translator learns the built-ins from `Lean/modules.json`, which lists each
one's kind from its type: `except` when it returns `Except Exception Term`,
`dispatcher` when it runs in any monad and calls function values through the
dispatcher, and `result` when it returns `Result`. The translator takes `result`
built-ins as sequential, but for those in `@concurrent_builtins`. Regenerate it from `Lean/`
with `lake env lean --run ExportModules.lean > modules.json` whenever a built-in
is added or its signature changes.

### Equivariance

`lynx_internal_equivariant_remaining` checks that the kernel can unfold what
the functions translated code calls and the concurrency model's checks reach.
These bodies are exposed for evaluation, not as an interface for proofs: state
public lemmas for what proofs need of them. The equivariance automation, which
walks their bodies, is the exception.

Laws over any number of turns merge configurations that differ only by a
renaming of pids and references, so the code they reach may compare pids and
references for equality alone. Any built-in that exposes more of them, such as
ordering or hashing them, enumerating a map holding them, encoding them, etc.,
must have a marked variant `«f/n_marked»` beside it, in the same module and
namespace (see `Lynx.Term.Marked`). `modules.json` lists which built-ins have
one, and the translator calls the marked variants in code those laws reach.
`LynxTest/Observing.lean` fails when a built-in, or a runtime helper translated
code calls, reaches an opaque order, map enumeration or identity hash without a
marked variant. Add to `allowed` in that test only definitions whose results
provably do not depend on what they observe.

Those laws also relate each function their programs run to its run on renamed
arguments, so every built-in, and every helper the decoder emits needs an
equivariance lemma, on its marked variant when it has one: `f.equivariant`, or
`f.equivariantResult` and `f.equivariantExcept` for a built-in over any monad.
`lynx_internal_equivariant_remaining` also checks this property.

### Lemmas

State public lemmas beside the definitions translated code calls: Erlang
functions, `Lynx.Term` and `Lynx.Term.Bitstring`. Proofs use those lemmas and
never unfold the definitions.

- A lemma states an equation on structured inputs (`«length/1_list»`), what a
  result reveals about the inputs (`«length/1_eq_ok»`), or a law that relates
  operations (`«+/2_integer_float»`).
- Check that no existing lemma states a fact before adding it. State a fact
  that holds for any list on `List α`, not `List Term`, unless a core lemma
  already gives it.
- Prove facts about a recursive definition with `fun_induction`, so that its
  fallback arm is a single case. Do not list every `Term` constructor.
- Mark `@[simp]` only equations whose right side is simpler than their left,
  and check representative examples and their proof times after adding one.
- Test a lemma on the inputs it rules in or out, such as exact against numeric
  equality of keys, repeated keys or improper tails. Do not add a test that
  only applies the lemma, or one direction of it, nor one that repeats an
  existing test.

### Concurrency

Processes are modeled by the labelled transition system in `Lynx/Concurrent.lean`
(`Lynx.Concurrent.Kernel`: `Config`, `Step`, `State.request`). Laws over every
run are proven by evaluating `Kernel.check` (`Lynx/Concurrent/Reduction.lean`), which explores with
sleep sets and forced steps (`checkSleep`, `Lynx/Concurrent/Commute.lean`),
through variants that skip the configurations they checked already
(`checkMemo` and `checkGuided`, `Lynx/Concurrent/Memo.lean`).

`checkSleep_sound` (`Lynx/Concurrent/Forced.lean`)
proves it covers every run: steps apart by their frames commute
(`Config.commutes_of_apart`), and every other step commutes with or absorbs a
forced step (`Config.forced_square`). Laws over any number of turns are proven
by a closure search (`Lynx/Concurrent/Closure/Core.lean`, sound by `closed_sound`
in `Lynx/Concurrent/Closure.lean`) over configurations up to renaming their pids
and references (`Lynx/Concurrent/Rename.lean`, `Lynx/Concurrent/Canonical.lean`)
and the turns their loops have left (`Lynx/Concurrent/Turns.lean`). Laws over any
number of clients and turns are proven from what each process records and sends
(`Lynx/Concurrent/Publishes.lean`). Parity with OTP's behaviour is
fundamental. So a new process BIF, or a change to one, goes through every layer:

1. Model OTP from its source, not its documentation, including the
   corner cases (dead targets, self-targets, exit signals racing the request,
   `false` replies). Each reply must be one OTP can give, and every reply OTP can
   give must be reachable in some run.
2. Express the BIF in `Lynx/Modules/Erlang/erlang/Process.lean` as a `Result`
   built from existing requests where possible. A new kind of request extends
   `Request` (`Lynx/Term/DataTypes.lean`) and is answered by `State.request`.
   Keep signals between two processes in order: anything that reaches another
   process joins its queue (`State.send`), and changes its record only when it
   handles it (`State.handle`).
   Definitions that `check` evaluates use the list functions of
   `Lynx/Concurrent/Kernel.lean` rather than core's, as the kernel evaluates them
   much faster. Proofs rewrite them back with their `_eq` lemmas.
3. Give the request frames in `State.requestFrames`: for each process, once, the
   fields of its record the step reads and writes at the state, with `live` when
   it ends or starts the process, so that steps touching records apart commute
   without evaluating them. Frames are trusted only for steps `Config.confined`
   accepts: a step opts in once `Lynx/Concurrent/Frames.lean` proves it within
   its frames, and only where normalization (`State.normalize`) after it changes
   no other record. Other steps are compared by evaluating them. Frames that
   declare too little are unsound. Frames that declare too much, or unknown
   frames, only cost exploration. Avoid steps that read whether another process's
   queue is empty, which every signal changes.
   Termination (`Concurrent/Termination.lean`), traces (`Concurrent/Trace.lean`)
   and the runner (`Lynx/Term/Runner.lean`) must cover it too.
4. Look for signals that do nothing now and never will. For example, a queued
   `DOWN` after its monitor was removed by `demonitor`, a message to an alias that
   was removed by `unalias`, or a request from a process that is gone
   (`State.gone`). Normalization removes them (`State.inertEntry`). Other steps
   every run can take first are taken alone (`Config.taggedSteps`, `Task.forcedHead`),
   so their interleavings are never explored. A forced step must stay enabled
   and forced, and every other step, now or after any others, including later
   steps of the same process, must commute with it or absorb it.
   Not every such signal qualifies: a link or monitor signal to a process that has
   exited is not inert, because it is answered with an exit or a `DOWN`.
5. Cover it in the other layers that case on requests:
   - How the request and its reply rename with pids and references
     (`Renaming.request` and `request_state`, `Lynx/Concurrent/Rename.lean`), and
     the BIF's equivariance (`f.equivariant`, `Lynx/Equivariant/Builtins.lean`),
     on its marked variant when it observes more of them than equality (see
     "Erlang functions"), for laws over any number of turns.
   - What it records or sends (`Lynx/Concurrent/Publishes.lean`), for laws over
     any number of clients and turns.
   - How it keeps the time elapsed, which only canceling a timer yet to fire
     reads (`State.retime_request`, `Lynx/Concurrent/Elapsed.lean`).
   - Memoization (`Lynx/Concurrent/Memo.lean`) and the closure search
     (`Lynx/Concurrent/Closure/Core.lean`), when it waits, as `persistentAwait`
     does.
6. Register the BIF in `@concurrent_builtins` (`lib/lynx/translation.ex`), and
   regenerate `Lean/modules.json` if its signature changed.
7. Test it in `LynxTest/Modules/Signals.lean` with kernel-checked closed programs
   for each OTP behavior, including races where the order of steps changes the
   reply, and update `LynxTest/PublicApi.lean`.
8. Keep `checkSleep_sound` and `closed_sound` proven: a change to frames, forced
   steps or normalization extends the proofs in `Lynx/Concurrent/Frames.lean`,
   `Lynx/Concurrent/Diamond.lean`, `Lynx/Concurrent/Sleep.lean`,
   `Lynx/Concurrent/Forced.lean`,
   `Lynx/Concurrent/Memo.lean`, `Lynx/Concurrent/Closure/Core.lean` and
   `Lynx/Concurrent/Closure.lean`, and `LynxTest/Concurrent.lean` audits their axioms. Before trusting such a change, also audit it executably: over every
   configuration reachable from closed programs that use the BIF, check that
   steps reported as commuting reach the same configuration in either order,
   and that the steps `check` takes alone lose no terminal configuration.
   Audits only cover the races the programs exercise, so write programs for
   each race (for example, a timer whose destination dies).
9. Measure the concurrent examples (`examples/concurrency`, `examples/elixir/task.exs`):
   explored configurations and kernel time, before and after.

### Runner

The runner (`Lynx/Runner`) decodes the JSON the translator sends into Lean,
elaborates and audits the translated modules and their laws, and writes their
artifacts. Laws with `trust: :native`, which some `server_law`s require, are
checked in compiled code, so the runner links the runtime: `Lynx/Runner.lean`
imports `Lynx.Modules`, which must import every model under `Lynx/Modules`
(`LynxTest/PublicApi.lean` checks it).

`lake check` exports the default `Lynx` target, with everything it imports, for
the external checkers to replay and the runner is a separate target. Only the runner
and equivariant targets can import Lean's elaborator (`Lean` and its submodules
`Lean.Elab`, `Lean.Meta`, ...).

## Building

Run `lake build --wfail` and `lake test --wfail` from `Lean/` to check runtime
proofs and axiom audits, and `mix test --warnings-as-errors` for the Elixir suite,
so that warnings fail verification as they do in CI.

### Build times

Lean elaborates and kernel-checks a module's proofs in parallel, and Lake
builds independent modules in parallel. Avoid what serializes or slows that
work:

- A `structure`, `inductive`, `partial def`, or tactic declared with `syntax`
  or `macro` after proofs. Lean waits for every proof before it to finish, so
  the cores idle while the slowest one does.
- A module whose work runs one piece at a time: many proofs with large terms,
  such as those `cbv` builds, whose kernel checks run in declaration order,
  or slow examples under `#guard_msgs`, which elaborate on the main thread.
- A module that imports what only a few of its declarations need. All of it
  waits for that import, though most of it could build alongside.
- A module with much executable code. Lake compiles its code to C, and the C to
  native code, as one unit, only once the module has elaborated.
- A function with many large match arms. It compiles to one C function, which
  the C compiler optimizes in time that grows faster than its size.

To see them, run `lake env lean -Dtrace.profiler=true
-Dtrace.profiler.threshold=100` on a module from `Lean/`. A main-thread command
(`[Elab.command]`) that takes long without doing much is waiting. A module whose
CPU time, from `/usr/bin/time`, is close to its wall time runs one piece at a
time.

## Examples

Do not add new examples unless explicitly requested.

When investigating a bug, state the intended general property and let verification
fail on the buggy implementation. Document intentional failing properties
and the OTP version checked. Do not use `sorry` or axioms to make them pass.

Run examples with `LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/<name>.exs` to
measure verification without cached results, except those in `examples/deps/`,
which install their dependencies with `Mix.install/2` and must run with `elixir`
instead of `mix run`.

**DO NOT ADD CO-AUTHORED OR ASSISTED-BY TO ANY OF THE COMMITS**
