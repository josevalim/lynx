defmodule Lynx.Case do
  @moduledoc """
  Define callable laws alongside ExUnit tests.

  Add `use Lynx.Case` after `use ExUnit.Case`, then group laws to verify together:

      use ExUnit.Case, async: true
      use Lynx.Case

      laws "identity" do
        law identity(value), requires: value, ensures: value,
          proof: ~LEAN"exact requires"
      end

  Each group registers one ExUnit test of type `:laws`. Run groups with
  `mix test --only laws`.

  Set `LYNX_DEBUG=lean` to print each translated module's status, whether it
  was cached, and its verification time in milliseconds, followed by the time
  it spent importing other modules, as well as the elaboration time of each
  law. Laws elaborate in parallel, so their times overlap. See `Lynx.verify/3`
  for what each time includes. The translated .lean files are also written by
  module path to `tmp/<test module>/<group>/` for inspection.
  Set `LYNX_DEBUG=olean` to also write the compiled `.olean` files of every
  verified module next to its source, so Lean tools such as profilers can load
  the translated modules by adding the directory to `LEAN_PATH`.

  Set `LYNX_CACHE=0` to disable the verification cache.

  Lean's warnings and information messages are printed with their locations
  whenever a group verifies, including from cached results.

  Set `LYNX_EXPORT=dir` to write each group's elaborated declarations to
  `dir/<test module>/<group>.ndjson` for independent kernel checks, as
  described in `Lynx`. Exporting bypasses the verification cache.

  You can also set Lean's own environment variables and they are forwarded
  to Lean accordingly.

  ## Parallelism

  Set `LYNX_JOBS=n` to control how many modules are imported at once
  (similar to `lake -j`). Inside each runner, `lean`'s elaboration runs
  in parallel and you can control the concurrency by setting `LEAN_NUM_THREADS=m`.

  Note law groups may verify concurrently (according to the ExUnit async
  configuration), each using N `LYNX_JOBS`, running on M `LEAN_NUM_THREADS`.
  For those reasons, you likely don't want Lynx cases running concurrently.
  """

  @lean_dir Path.expand("../../Lean", __DIR__)

  defmacro __using__(_opts) do
    quote do
      Lynx.Case.__register__(__MODULE__)

      import Lynx.Case
      import Lynx.Lean, only: [sigil_LEAN: 2]
    end
  end

  @doc false
  def __register__(module) do
    unless Module.has_attribute?(module, :ex_unit_tests) do
      raise ArgumentError, "you must Lynx.Case after use ExUnit.Case"
    end

    ExUnit.plural_rule("laws", "laws")

    # ExUnit compiles .exs modules in memory, so there is no BEAM on the code path.
    # Record bytecode before ExUnit's callback makes async tests runnable.
    callbacks = Module.delete_attribute(module, :after_compile)
    Module.put_attribute(module, :after_compile, Lynx.Recorder)

    for callback <- Enum.reverse(callbacks) do
      Module.put_attribute(module, :after_compile, callback)
    end

    Module.put_attribute(module, :compile, :debug_info)
    Module.register_attribute(module, :lynx_law_functions, accumulate: true)
    Module.put_attribute(module, :before_compile, Lynx.Case)
  end

  # Each law defines a public function with its name and arity. Elixir merges
  # any other function with the same name and arity into it, wherever the module
  # defines that function, so calls to either run whichever clause comes first.
  @doc false
  defmacro __before_compile__(env) do
    for {name, arity, line} <- Module.get_attribute(env.module, :lynx_law_functions) do
      {_version, _kind, _meta, clauses} = Module.get_definition(env.module, {name, arity})

      others =
        for {meta, _args, _guards, _body} <- clauses, meta[:line] != line, do: meta[:line]

      if others != [] do
        raise CompileError,
          file: env.file,
          line: line,
          description:
            "law #{name}/#{arity} has the same name and arity as the function defined " <>
              "at line #{Enum.join(Enum.uniq(others), ", ")}. Rename one of them"
      end
    end

    nil
  end

  @doc """
  Defines a callable law and includes it in the current laws group.

  The law must be declared in a `laws/2` block. The first argument is a local
  function declaration, such as `checked(x)` or `sum_append(l, r)`. Arguments must be
  distinct named variables: patterns, literals, and `_` are not accepted. Those
  names become the Lean theorem parameters.

  ## Options

    * `:requires` (optional) — an Elixir expression describing the precondition.
      It must evaluate to exactly `true` for the `:ensures` or `:reaches`
      property to be evaluated. Defaults to `true`.

    * `:ensures` — the Elixir expression to prove. It must evaluate to
      exactly `true` whenever the precondition holds.

    * `:reaches` — instead of `:ensures`, an Elixir expression over concurrent
      code that evaluates to exactly `true` in some run, whenever the
      precondition holds in every run. It shows an outcome is possible in Lynx's
      model, such as each branch of a race, and is stated through `Lynx.reachable`.
      The model may take runs OTP cannot, such as timers firing in orders
      elapsed time would rule out, so check the run it relies on. Each law
      proves a single run, so use one law per outcome. See "Existential
      quantification of concurrent programs" in `Lynx`.

    * `:proof` (optional) — a `Lynx.Lean` value containing the Lean tactic proof,
      usually built with `~LEAN`. Both inline and heredoc sigils are accepted.
      Defaults to `rfl`, which only proves goals that hold by definitional equality.

    * `:trust` (optional) — what checks the proof: `:kernel`, Lean's kernel
      alone, the default, or `:native`, which also accepts the axioms compiled
      evaluation adds, as `lynx_check` does for such laws, so Lean's compiler
      checks those evaluations. It is evaluated when the module compiles, so it
      may be a module attribute. Laws trusting `:native` cannot be exported. See
      "Proving concurrent laws" in `Lynx`.

  The expressions become the private predicate functions `name:requires/n` and
  `name:ensures/n`, or `name:reaches/n` for `:reaches`, which proofs refer to as
  `«name:requires/n»` and `«name:ensures/n»` or `«name:reaches/n»`.

  ## Executable definition

  Besides defining a law, `law/2` also defines a public function that you can
  invoke passing Elixir values. Elixir will then validate said values against the
  given `:requires`, the given `:ensures` or `:reaches`, and return true when
  both predicates succeed, otherwise it will raise. This is useful to provide
  counter examples.

  No other function in the module may have the law's name and arity. Elixir
  would merge it with the law's function, so calls to either would run whichever
  clause comes first. Lynx raises a compile error when it finds one.
  """
  defmacro law(call, opts) do
    {law, data, definition} = law_definition(__CALLER__, call, opts)
    law_quote(law, data, definition, __CALLER__)
  end

  # The law, with its options that are data evaluated in the module body, as
  # module attributes and other expressions may be.
  defp law_quote(law, data, definition, env) do
    quote do
      @__law_opts__ unquote(data)

      Lynx.Case.__law__(
        __MODULE__,
        Map.merge(unquote(law), Map.new(@__law_opts__)),
        unquote(env.line)
      )

      unquote(definition)
    end
  end

  @doc false
  def __law__(module, %{name: {name, vars}} = law, line) do
    case Module.get_attribute(module, :lynx_laws) do
      nil ->
        raise ArgumentError, "law must be defined inside a laws group"

      group_laws ->
        Module.put_attribute(module, :lynx_laws, [law | group_laws])
        Module.put_attribute(module, :lynx_law_functions, {name, length(vars), line})
    end
  end

  defp law_definition(env, call, opts) do
    {name, args, params} = law_call(env, call)
    {expected, reaches?, proof} = law_options(env, opts, [])

    requires_name = :"#{name}:requires"
    # The helper of the property: `name:ensures`, or `name:reaches` for a law
    # that some run reaches.
    property_name = if reaches?, do: :"#{name}:reaches", else: :"#{name}:ensures"
    requires = Keyword.get(opts, :requires, true)

    law = %{name: {name, Enum.map(params, &Lynx.var/1)}}

    law =
      if reaches?,
        do: Map.put(law, :reaches, property_name),
        else: Map.put(law, :ensures, property_name)

    law =
      if Keyword.has_key?(opts, :requires),
        do: Map.put(law, :requires, requires_name),
        else: law

    law =
      quote do
        %{
          unquote_splicing(Macro.escape(Map.to_list(law))),
          proof: Lynx.Case.__proof__(unquote(proof))
        }
      end

    helper_args =
      Enum.map(args, &Macro.update_meta(&1, fn meta -> Keyword.put(meta, :generated, true) end))

    requires_message = "law #{name}/#{length(args)} requires returned "
    ensures_key = if reaches?, do: "reaches", else: "ensures"
    ensures_message = "law #{name}/#{length(args)} #{ensures_key} returned "

    body =
      quote generated: true do
        case unquote(requires_name)(unquote_splicing(args)) do
          true ->
            case unquote(property_name)(unquote_splicing(args)) do
              true -> true
              value -> raise RuntimeError, unquote(ensures_message) <> inspect(value)
            end

          value ->
            raise ArgumentError, unquote(requires_message) <> inspect(value)
        end
      end

    definition =
      quote do
        unquote(
          quote generated: true do
            defp unquote(requires_name)(unquote_splicing(helper_args)), do: unquote(requires)
            defp unquote(property_name)(unquote_splicing(helper_args)), do: unquote(expected)
          end
        )

        def unquote(name)(unquote_splicing(args)), do: unquote(body)
      end

    {law, Keyword.take(opts, [:trust]), definition}
  end

  # The name, arguments, and parameter names of a law's declaration.
  defp law_call(env, call) do
    {name, args} =
      case Macro.decompose_call(call) do
        {name, args} -> {name, args}
        _ -> compile_error!(env, "law must be a local function call")
      end

    params =
      Enum.map(args, fn
        {name, _, context} when is_atom(name) and name != :_ and is_atom(context) -> name
        _ -> compile_error!(env, "law arguments must be named variables")
      end)

    if Enum.uniq(params) != params do
      compile_error!(env, "law arguments must be unique")
    end

    {name, args, params}
  end

  # The `ensures` or `reaches` property, whether it is reached, and the proof
  # of a law.
  defp law_options(env, opts, extra, expected? \\ true) do
    if not Keyword.keyword?(opts) do
      compile_error!(env, "law options must be a keyword list")
    end

    for key <- Keyword.keys(opts),
        key not in [:requires, :ensures, :reaches, :proof, :trust | extra] do
      compile_error!(env, "unknown law option #{inspect(key)}")
    end

    {expected, reaches?} =
      case {Keyword.fetch(opts, :ensures), Keyword.fetch(opts, :reaches)} do
        {{:ok, expression}, :error} ->
          {expression, false}

        {:error, {:ok, expression}} ->
          {expression, true}

        {{:ok, _}, {:ok, _}} ->
          compile_error!(env, "law accepts only one of :ensures and :reaches")

        {:error, :error} when not expected? ->
          {nil, false}

        {:error, :error} ->
          compile_error!(env, "law requires the :ensures or :reaches option to be given")
      end

    proof =
      Keyword.get_lazy(opts, :proof, fn ->
        Macro.escape(%Lynx.Lean{source: "rfl", file: env.file, indentation: 0, span: env.line})
      end)

    {expected, reaches?, proof}
  end

  @doc """
  Defines a law over servers and includes it in the current laws group.

      server_law exclusive(n),
        requires: is_integer(n) and n >= 0,
        servers: [lock: {Lock, :ok}],
        clients: [lockers: {Locker, n}],
        bound: [turns: 3, instances: 2],
        ensures: length(clients.lockers) == 2,
        proof: ~LEAN"..."

  The law runs its servers and clients. `:servers` maps each server's name to
  its `GenServer` module and the argument of its `c:GenServer.init/1`, and
  `:clients` each client role's name to its `Lynx.Client` module and the
  argument of each instance's `c:Lynx.Client.init/2`. Each server is started,
  linked, and then `instances` clients of each role, not linked, all in the
  order given, each client taking the number of turns `:bound` gives, unless
  it stops earlier by returning `{:stop, reason, state}`. Clients receive the pids
  of the servers by name. Once nothing is left to do, the run also ends.

  A run fails when a server does not start or exits, for any reason and whether
  or not it is still linked to the root, when a client fails, raising or
  returning something other than `{:ok, state}` or `{:stop, reason, state}`,
  exiting in the middle of a step, as `exit(:normal)` does, or ended by an exit
  signal, when a client never ends, when a server is left outside its loop, as
  one stuck in a callback is, or when any other process is left, such as one a
  server spawned. A client that stops does not fail, whatever its reason, which
  the processes linked to it or monitoring it still see, so a law can check how
  servers react to clients ending in every way.

  ## Options

    * `:servers` and `:clients` (required) — keyword lists from names to
      `{module, argument}`, as above, with unique names. They are evaluated
      when the laws group verifies, with each law argument bound to a
      `Lynx.Var`, which they may only pass along, as server and client
      arguments.

    * `:bound` (required) — `[turns: k, instances: n]`, the number of turns
      each client takes unless it stops, and the number of clients of each role. It is
      evaluated when the module compiles, so it cannot use the law's arguments.
      It is validated, with the servers and clients, when the laws group
      verifies.

      The options may come in either order.

      With `bound: [turns: :infinity, instances: n]`, the law runs `n` clients
      of each role, each taking any number of turns, and states that nothing
      fails at any point of any run: the root does not end, every server it
      started is still running, and every client is running or ended without
      failing. Servers check their `:invariants`, if any, after each callback.
      It also states that a run that cannot go on has started every server and
      client, every client has ended, which clients do only by stopping, and
      the only processes left besides the root are the servers, each waiting
      in its loop for its next message. So a law fails
      when `c:GenServer.init/1` never returns, when every client waits for a
      reply that never comes, when a server is stuck in a callback, or when a
      process a server or client started is left waiting forever. It states no
      `:ensures` or `:reaches`, which hold at the end of runs that need not end.
      It is proven by exploring configurations up to renaming their pids and
      references and the turns their loops have left, until no new one is
      found (`Lynx.Servers.safely_of_closed`), so it holds for servers whose
      states, once renamed, are finitely many. Its whole group, its other laws
      included, is translated with the marked built-ins (see
      `Lynx.Translation.marked_builtins/0`), which do not return when they
      order, hash or enumerate pids or references, and every function the
      group runs is proven equivariant as it is translated. It states

          ∃ depth : Nat, Lynx.Servers.safely servers roles
            (Lynx.apply «name:server/0» Erlang.program.fun_table depth)

      where `servers` counts the servers and `roles` lists how many instances
      each role has, as `Lynx.Servers.safely 1 [3]` for one server and one
      role of three instances. A law with `:history` states it of
      `Lynx.applyRecording`, whose dispatcher has its servers record the
      replies they send with `GenServer.reply/2`.

      and is proven with

          lynx_check

      with `trust: :native`, as the exploration runs in compiled code. It
      gives up after exploring 100000 configurations, up to renaming and the
      turns their loops have left, or the number given as
      `lynx_check (budget := n)`.

      The search explores once the configurations that differ only by which
      instance of a role is where, as the instances of a role start alike.
      The proof also checks, by evaluation, that the root goes on alike
      whatever pid it spawns each instance with.

      Given the law's arguments, that they are canonical, and its `requires`
      hypothesis, if any, it states the same of `«name:server/n»
      Erlang.program.fun_table depth args`. It explores once for each of
      their values, so its `:requires`
      admits finitely many, which its proof takes case by case. For
      `server_law name(start), requires: start in [0, 1], ...`:

          have : start = .integer 0 ∨ start = .integer 1 := by
            simpa [«name:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
              using requires
          rcases this with rfl | rfl <;> lynx_check

      `Lynx.Servers.safely` holds for every number of turns the loops of its
      servers and clients take.
      The depth bounds the receives and calls of function values within one
      callback, and the turns of processes started within one, such as a
      server a client starts, which fail the law once they reach their last
      turn. `safely_of_closed` also relates the law's root to its
      renamings, from the equivariance proven of each function it runs,
      including those its function values and its calls by name reach. Its
      code may cancel timers with `Process.cancel_timer(timer, info: false)`,
      which reads no time. `Process.cancel_timer(timer)` exhausts, as its
      reply depends on the time elapsed, and canceling counts cancels, which
      renaming cannot shift.

      Compared with `bound: [turns: k, instances: n]`, which checks every run
      to its end, a law over any number of turns checks that every point of
      every run is safe, and that no run gets stuck with work left, but not
      that every client makes progress. A client stuck forever while another
      keeps taking turns goes unnoticed as long as the others never stop, as
      no such run ends or gets stuck. It is caught when the other clients may
      stop, so that a run where they all stopped gets stuck: give their
      `c:Lynx.Client.turn/1` a choice that returns `{:stop, :normal, state}`,
      or check the law with a number of turns too. Nor is it noticed that a
      server keeps handling messages, such as ones it sends itself, while a
      client waits on it forever.

      Some correct programs cannot be proven this way. The exploration closes
      only when the states of the servers and clients, their mailboxes,
      timers, monitors and links are finitely many once pids and references
      are renamed, so a client that casts to a server on every turn without
      waiting for it lets the server's mailbox grow without bound, and the
      exploration never closes. Code that orders, hashes or enumerates pids or
      references, such as listing the keys of a map keyed by monitor
      references, exhausts, failing the law. A process that receives in a
      loop of its own, rather than as a `GenServer`, spends call depth on
      every message, so it fails the law once it handled as many as the
      depth allows. And `trust: :native` is required: unlike the checks of
      laws over a number of turns, whose kernel checks skip the
      configurations compiled code found checked already, the closure search
      keeps the configurations it found in a hash map, which the kernel
      cannot evaluate.

      With `bound: :infinity`, the law is over any number of
      clients of each role, each taking any number of turns, and any call
      depth, and states only its `:invariants`, which must be given, and which
      may not read or change processes: in every run, every state each server
      holds satisfies its invariant, for all arguments of the law that its
      `:requires` admits. The servers record their states instead of checking
      them, and the proof is an induction over runs rather than an
      exploration of them. The kernel checks it without `trust: :native`, but
      it is written by hand, and in practice takes much more effort than
      `lynx_check` does for the other laws. Given the law's arguments, that
      they are canonical, and its `requires` hypothesis, if any, it states

          ∀ depth : Nat, ∀ turns instances : Lynx.Term,
            Lynx.Servers.invariably [invariant, ...]
              (Lynx.apply «name:server/n» table depth args turns instances)

      with each pure invariant a `fun state => «name:invariant:server/n»
      args state .nil = Except.ok Lynx.Term.true`, as its server keeps no
      history (such laws accept no `:history` yet), or
      `fun _ => True` for servers without one, in the order of `:servers`,
      and `table` the program's function table, if any. Applying a
      function value that dispatches further takes a level of call depth, so
      an invariant that applies function values holds at a depth of its own,
      `fun state => ∃ invariantDepth, Lynx.apply ... table invariantDepth
      args state .nil = ok Lynx.Term.true`, with `Lynx.Result.ok` when a
      function value of the program may need a process.

      `Lynx.Servers.invariably_root` proves it from callbacks that keep
      stronger invariants, which imply the law's (`Lynx.Servers.GenServer.Keeps`),
      and an `init/1` that establishes them, whatever the clients do. An
      invariant that holds only because of what the clients send, such as a
      lock's holder being a caller, is proven with
      `Lynx.Servers.invariably_of_receives`, or
      `Lynx.Servers.invariably_of_receives_single` for a law's only server,
      from stronger invariants and a predicate per server on the messages it
      receives (`Lynx.Servers.serversAllowed`): the servers' callbacks may
      assume the messages they handle are ones their predicate holds of, the
      runtime's `EXIT` and `DOWN` messages, or replies to the callers servers
      may be asked by, and the servers' callbacks and the clients'
      `c:Lynx.Client.init/2` and `c:Lynx.Client.turn/1` must send only
      allowed messages. `Lynx.Servers.serversAllowed_call` reads a call's
      predicate, `Lynx.Servers.serversAllowed_replies` proves the replies
      `Lynx.Servers.GenServer.Keeps` needs, and
      `Lynx.Servers.serversAllowed_receives` proves a message allowed.
      `Keeps` needs no proof for callbacks the server does not define. A
      reply tagged `:"$gen_cast"` is a cast, so a predicate that lets callers
      use any tag allows any cast, unless every server's predicate only
      allows the tags calls make (`Lynx.Servers.GenServer.CallTag`).
      examples/model_checker/lock.exs proves such a law.
      `Lynx.Servers.invariably_of_allowed` proves it from any
      `Lynx.Concurrent.Allowed`, what every process may record and receive.

      When the proof of a law without arguments fails,
      `first | (proof) | lynx_counterexample` explains why: it runs the law's
      root at small bounds and fails with a schedule in which a server records
      a state its invariant rejects, when it finds one. Otherwise it delivers
      the messages each server received to the states it waited in, and fails
      with one that breaks an invariant from a state that satisfies it. Both
      were seen in runs of the law, so neither theorem proves it with any
      invariant: the law fails at larger bounds, or holds only because of the
      order in which clients send, which these theorems cannot show. When it
      finds neither, it lists what may remain: the proof itself, a state no
      run reached that a stronger invariant must exclude, a message no run
      sent that the proof must handle or restrict, and larger bounds.

    * `:requires`, `:ensures`, `:reaches`, `:proof`, and `:trust` — as in
      `law/2`. `:ensures` and `:reaches` are evaluated at the end of a run,
      once it settled, and may read `servers` and `clients`, the final states
      of the servers and of the clients, each with its pid, by name, in spawn
      order:

          servers = %{lock: [%{pid: pid, state: state}]}
          clients = %{lockers: [%{pid: pid, state: state}, ...]}

      Each server name has a list of one instance. In laws with `:history`,
      each server's entry also has its history, as `history`. Every server
      records each state its callbacks return, where invariants are checked,
      and every client the state it exits with, once its turns are used or
      `c:Lynx.Client.turn/1` stops it, which no other process sees until the
      client ends. So at the end, `servers` holds every server's current
      state, the state its last finished callback returned, and `clients`
      every client's last one. Recording adds steps that every run takes
      alone, so servers only record in laws whose property reads `servers` or
      `clients`, or that keep histories, while clients always do, as the run
      checks that they ended without failing. In laws whose property reads
      them, the root then also checks that the servers and clients are its
      first children, failing with `{:lynx_pids, pids}` otherwise, as when a
      server spawns a process in `c:GenServer.init/1`.
      The translated arities of `ensures` and `reaches` are increased by two.
      Like invariants, they may only depend on `servers`, `clients` and the
      law's arguments. They may apply function values, as `Enum` functions do, and
      a run meets them only when they return `true` without raising,
      exhausting the depth, or applying a function value that needs a
      process.

    * `:history` — whether the servers keep their histories, which
      invariants read as `history`, and `:ensures` and `:reaches` as the
      `history` key of each server's entry. Without it, servers keep no
      history, and an invariant that reads `history` fails to compile. It
      must be `true` or `{collector, argument}`, which the module checks as
      it compiles. With `true`, the history is the list of the server's
      events, most recent first. With `{collector, argument}`, it is what
      `collector`, a `Lynx.Collector`, keeps of them, from `argument`. Like `:servers` and `:clients`, the
      tuple is evaluated when the laws group verifies, so `argument` may pass
      along the law's arguments. `Lynx.Collector` lists the events. A law
      whose clients take any number of turns keeps histories
      only with a collector, as a list of events grows with every turn, and
      the closure search then needs the collector's histories, like the
      servers' states, to be finitely many once renamed. A law over any
      number of clients and turns, with `bound: :infinity`, keeps none yet.

      Keeping histories splits the runs: two runs that reach the same server
      states by different conversations are no longer explored once, so a
      law explores more configurations, which hold larger terms. A collector
      that keeps only what the law needs splits fewer.

    * `:invariants` — a keyword list from server names to a property of
      that server's own state, which it reads as `state`, and, in laws with
      `:history`, of its history, which it reads as `history`:

          invariants: [lock: state.holder != nil or state.waiting == []]

      Each property may also read the law's arguments, and nothing else: it
      may not use the server's process, as `self/0`, `make_ref/0`, or the
      process dictionary do, nor send or receive messages. The server's loop
      checks it of the state `c:GenServer.init/1` returns, and of every state
      a callback returns, before the loop sends the callback's reply or stops
      (replies sent with `GenServer.reply/2` go out during the callback). When
      the property is not `true`, the server exits at once with
      `{:lynx_invariant, value}`, without calling `c:GenServer.terminate/2`,
      and a property that raises ends the server as a crash does. Either
      fails the run, as a failed assertion would, so invariants are checked
      alongside the law's `:ensures` or `:reaches`, if any. As each server
      checks its own state, invariants add no steps to the runs, but keeping
      a history does: a server records it at each callback's end, and each
      `GenServer.reply/2` adds to it, in steps every run takes alone.

  ## Proofs

  The law runs under a root process, `«name:server/n»`, which starts the
  servers and clients, and then waits forever. Its runs never end with an
  outcome, so the law is stated over the configurations they end in, those
  without steps: a run settles (`Lynx.Servers.settled`) when its root is still
  waiting, after spawning every server and client, every server, and only
  them, is left, each waiting in its loop for its next message, and the law's
  `ensures:` or `reaches:` property holds of the final states
  (`Lynx.Servers.meets`). With, say, 1 server and 2 clients in total, an
  `ensures:` law states that every run settles, as `Lynx.concurrent` does of
  outcomes, and a `reaches:` law that some run does, as `Lynx.reachable` does:

  ```lean
  ∃ depth : Nat, Lynx.Servers.concurrent 1 2 (Lynx.Servers.meets ...)
    (Lynx.apply «name:server/0» [] depth)

  ∃ depth : Nat, Lynx.Servers.reachable 1 2 (Lynx.Servers.meets ...)
    (Lynx.apply «name:server/0» [] depth)
  ```

  A law with `:history` states them of `Lynx.applyRecording`, whose
  dispatcher has its servers record the replies they send with
  `GenServer.reply/2`.

  They are proven as concurrent laws are, with `lynx_check`, at a call depth
  of 8 unless given as `lynx_check (depth := 16)`, which proves them with
  `Lynx.Servers.concurrent_of_check` and `Lynx.Servers.reachable_of_schedule`.
  These accept the configurations `Lynx.Servers.settled` does rather than an
  outcome. `lynx_counterexample` shows the processes left by a run that does
  not settle:

  ```lean
  first | lynx_check | lynx_counterexample
  ```

  With `trust: :native`, `lynx_check` checks the runs for one elapsed time in
  compiled code, for laws whose runs never read the time a timer yet to
  fire had left, as canceling it without `info: false` does.

  The checks the law states of a settled run come from its statement, so
  proofs do not repeat them. `reaches:` laws are proven with `lynx_check` too,
  from a schedule compiled code finds:

  ```lean
  lynx_check
  ```

  Like `law/2`, it also defines a public function `name/n`, although the
  function currently raises instead of emulating a run.
  """
  defmacro server_law(call, opts) do
    {law, data, definition} = server_law_definition(__CALLER__, call, opts)
    law_quote(law, data, definition, __CALLER__)
  end

  defp server_law_definition(env, call, opts) do
    {name, args, params} = law_call(env, call)

    if not Keyword.keyword?(opts) do
      compile_error!(env, "law options must be a keyword list")
    end

    # Whether a law states a property depends on its bound, which is evaluated
    # in the module body, so the translator checks it.
    {expected, reaches?, proof} =
      law_options(env, opts, [:servers, :clients, :bound, :invariants, :history], false)

    for param <- [:state, :history, :servers, :clients, :lynx_turns, :lynx_instances],
        param in params do
      compile_error!(env, "server law arguments cannot be named #{param}")
    end

    # Each invariant reads a server's state as `state`, validated against the
    # servers as the law is encoded.
    invariants = Keyword.get(opts, :invariants, [])

    if not (Keyword.keyword?(invariants) and invariants == Enum.uniq_by(invariants, &elem(&1, 0))) do
      compile_error!(
        env,
        "server law :invariants must be a keyword list from server names to properties"
      )
    end

    # The servers and clients are evaluated with the law's arguments, each
    # by a helper, when the laws group verifies.
    entries =
      for key <- [:servers, :clients] do
        expression =
          Keyword.get_lazy(opts, key, fn ->
            compile_error!(env, "server law requires the #{inspect(key)} option to be given")
          end)

        {key, :"#{name}:#{key}", expression}
      end

    # Servers keep their histories only in laws that ask for them, which
    # invariants read as `history`: `true`, or `{collector, argument}`, whose
    # contents are evaluated with the servers and clients, and validated as
    # the law is encoded.
    {law_history?, entries} =
      case Keyword.fetch(opts, :history) do
        :error ->
          {false, entries}

        {:ok, true} ->
          {true, entries}

        {:ok, {_collector, _argument} = collector} ->
          {true, entries ++ [{:history, :"#{name}:history", collector}]}

        {:ok, other} ->
          compile_error!(
            env,
            "server law :history must be true or {collector, argument}, got: " <>
              Macro.to_string(other)
          )
      end

    # The bound is validated with the servers and clients, as the law is encoded.
    if not Keyword.has_key?(opts, :bound) do
      compile_error!(env, "server law requires the :bound option to be given")
    end

    requires_name = :"#{name}:requires"
    # The helper of the property: `name:ensures`, or `name:reaches` for a law
    # that some run reaches.
    property_name = if reaches?, do: :"#{name}:reaches", else: :"#{name}:ensures"

    executable_message =
      "server law #{name}/#{length(args)} cannot be evaluated: server laws are only verified by Lynx"

    invariants =
      for {server, expression} <- invariants,
          do: {server, :"#{name}:invariant:#{server}", expression}

    law =
      Map.new(entries, fn {key, helper, _} -> {key, helper} end)
      |> Map.put(:name, {name, Enum.map(params, &Lynx.var/1)})

    law =
      if invariants != [],
        do:
          Map.put(law, :invariants, for({server, helper, _} <- invariants, do: {server, helper})),
        else: law

    law = if Keyword.get(opts, :history) == true, do: Map.put(law, :history, true), else: law

    # Servers record their states only for a property that reads them.
    law_publishes? = reads_states?(expected)
    law = Map.put(law, :publishes, law_publishes?)

    law =
      cond do
        expected == nil -> law
        reaches? -> Map.put(law, :reaches, property_name)
        true -> Map.put(law, :ensures, property_name)
      end

    law =
      if Keyword.has_key?(opts, :requires),
        do: Map.put(law, :requires, requires_name),
        else: law

    law =
      quote do
        %{
          unquote_splicing(Macro.escape(Map.to_list(law))),
          proof: Lynx.Case.__proof__(unquote(proof))
        }
      end

    helper_args =
      Enum.map(args, &Macro.update_meta(&1, fn meta -> Keyword.put(meta, :generated, true) end))

    # The helpers are only called from the law's root, which verification adds,
    # so they are public to be compiled.
    requires =
      if Keyword.has_key?(opts, :requires) do
        quote generated: true do
          @doc false
          def unquote(requires_name)(unquote_splicing(helper_args)),
            do: unquote(Keyword.fetch!(opts, :requires))
        end
      end

    invariants =
      for {_server, helper, expression} <- invariants do
        # An invariant of a law that keeps no histories is given `history` out
        # of reach, so reading it fails to compile.
        history =
          if law_history?,
            do: {:history, [generated: true], nil},
            else: Macro.unique_var(:history, __MODULE__)

        quote generated: true do
          @doc false
          def unquote(helper)(
                unquote_splicing(helper_args),
                unquote({:state, [generated: true], nil}),
                unquote(history)
              ),
              do: unquote(expression)
        end
      end

    # A property that reads neither `servers` nor `clients` is given `[]` for
    # both, so they are bound out of reach, and a macro reading them fails to
    # compile.
    {servers, clients} =
      if law_publishes?,
        do: {{:servers, [generated: true], nil}, {:clients, [generated: true], nil}},
        else: {Macro.unique_var(:servers, __MODULE__), Macro.unique_var(:clients, __MODULE__)}

    # The property of a law that gives `:ensures` or `:reaches`.
    ensures =
      if expected != nil do
        quote generated: true do
          @doc false
          def unquote(property_name)(
                unquote_splicing(helper_args),
                unquote(servers),
                unquote(clients)
              ),
              do: unquote(expected)
        end
      end

    definition =
      quote generated: true do
        unquote(requires)
        unquote_splicing(invariants)
        unquote(ensures)

        unquote_splicing(
          for {_, helper, expression} <- entries do
            quote generated: true do
              @doc false
              def unquote(helper)(unquote_splicing(helper_args)), do: unquote(expression)
            end
          end
        )

        def unquote(name)(unquote_splicing(helper_args)) do
          raise RuntimeError, unquote(executable_message)
        end
      end

    {law, Keyword.take(opts, [:trust, :bound]), definition}
  end

  # Whether an expression reads the `servers` or `clients` variable.
  defp reads_states?(expression) do
    {_, found?} =
      Macro.prewalk(expression, false, fn
        {var, _, context} = ast, _found? when var in [:servers, :clients] and is_atom(context) ->
          {ast, true}

        ast, found? ->
          {ast, found?}
      end)

    found?
  end

  @doc false
  def __proof__(%Lynx.Lean{} = proof), do: proof
  def __proof__(_proof), do: raise(ArgumentError, "proof must be a Lynx.Lean value")

  defp compile_error!(env, description) do
    raise CompileError, file: env.file, line: env.line, description: description
  end

  @doc """
  Attaches a Lean termination suffix to a translated function for this laws group.

      termination_suffix &:calendar.mod/2, ~LEAN"partial_fixpoint"

  The source is a `Lynx.Lean` value. It is parsed as part of the function's
  declaration, after its body. The suffix does not change the function's embedding
  (see the embedding levels in `Lynx`). With `partial_fixpoint`, inputs on which
  the function diverges raise `Lynx.Exception.exhausted`.

  Functions that are not pure, as those that use their process or call function
  values, and Lean cannot show that they terminate, automatically takes one level
  of the law's depth, on each call, just as receives do. Calls beyond it raise
  `Lynx.Exception.exhausted` with a reason. Lynx reports which functions it bounds
  this way. Those functions cannot be partial fixpoints but they can have custom
  termination suffixes.

  Raises if the target function is not translated by the group's laws.

  ## Partial fixpoints

  A function with `partial_fixpoint` gets a `fixpoint_induct` principle,
  which proves properties of every successful return without a termination
  measure, as returns on divergent inputs never happen. For a pure function of
  `n` arguments, `Lynx.Except.admissible_returnsN` discharges its admissibility
  goal:

  ```lean
  apply «mod/2».fixpoint_induct
    (motive := fun f => ∀ a b v, f a b = .ok v → post a b v)
  · exact Lynx.Except.admissible_returns2 _
  · intro f ih a b v returned
    ...
  ```

  `partial_fixpoint` proves monotonicity by splitting the function's matches,
  which takes too long for a match of many clauses, such as one per literal
  argument. With `chunk_clauses: n`, every match of the function with more
  than `n` clauses becomes a chain of matches of at most `n` clauses, each
  ending with one that matches the rest:

      termination_suffix &Decimal.pow10/1, ~LEAN"partial_fixpoint", chunk_clauses: 8

  When functions call each other in a cycle, such as `a/1` calling `b/1` and
  `b/1` calling `a/1`, Lean proves their termination together, so they must
  all use the same kind of suffix. With `recur: true`, the suffix also applies
  to every function in the target's cycle that has no suffix of its own,
  instead of declaring it for each one:

      termination_suffix &Module.Types.Descr.unfold/1, ~LEAN"partial_fixpoint", recur: true

  """
  defmacro termination_suffix(target, source, opts \\ []) do
    mfa =
      case target do
        {:&, _, [{:/, _, [{{:., _, [module, name]}, _, []}, arity]}]}
        when is_atom(name) and is_integer(arity) and arity >= 0 ->
          module = Macro.expand(module, __CALLER__)

          if not is_atom(module),
            do: raise(ArgumentError, "expected a module in termination_suffix")

          {module, name, arity}

        _ ->
          raise ArgumentError, "termination_suffix expects &Module.function/arity"
      end

    quote do
      Lynx.Case.__termination_suffix__(
        __MODULE__,
        unquote(Macro.escape(mfa)),
        unquote(source),
        unquote(opts)
      )
    end
  end

  @doc false
  def __termination_suffix__(module, {target, name, arity} = mfa, %Lynx.Lean{} = source, opts) do
    opts = Keyword.validate!(opts, recur: false, chunk_clauses: nil)

    case Module.get_attribute(module, :lynx_termination_suffixes) do
      nil ->
        raise ArgumentError, "termination_suffix must be defined inside a laws group"

      suffixes ->
        if Map.has_key?(suffixes, mfa),
          do:
            raise(
              ArgumentError,
              "duplicate termination_suffix for #{Exception.format_mfa(target, name, arity)}"
            )

        Module.put_attribute(
          module,
          :lynx_termination_suffixes,
          Map.put(suffixes, mfa, {source, opts})
        )
    end
  end

  @doc ~S'''
  Loads the Lean modules in a directory, or a list of directories, before the
  translated definitions of this laws group.

      prelude "prelude"

  The path is relative to the directory of the calling file. Each `.lean` file
  below it is a Lean module named by its path below the directory, so
  `prelude/Tactics.lean` is the module `Tactics` and `prelude/Bdd/Core.lean`
  is `Bdd.Core`. Directory and file names must be Lean identifiers, and hidden
  files are skipped. Each module begins with its own header:

      module
      public import Lynx
      public section

      open Lean Elab Tactic
      elab "finish" : tactic => do evalTactic (← `(tactic| rfl))

  Modules import what they use, such as runtime modules like
  `Lynx.Modules.Erlang.erlang` and each other, and verify after the modules
  they import. Every translated module imports every prelude module before its
  proofs and termination suffixes are parsed. Definitions, lemmas, macros, and
  elaborators may be declared; namespaces are chosen by the source. Meta helper
  definitions must use Lean's `meta` modifier as usual.

  Preludes verify before the translated modules, so they cannot import them.
  They do not leak into other groups, and their sources participate in
  verification cache keys. Proofs retain kernel checking and axiom audits.
  '''
  defmacro prelude(dir) do
    quote do
      Lynx.Case.__directory__(__MODULE__, :prelude, unquote(dir), __DIR__)
    end
  end

  @doc ~S'''
  Loads the Lean modules in a directory, or a list of directories, after the
  translated definitions of this laws group.

      postlude "postlude"

  As with `prelude/1`, each `.lean` file below the directory is a Lean module
  named by its path, which begins with its own header. Unlike preludes,
  postludes may import the modules translated for the group, such as
  `Elixir.MyTest`, and `Erlang.program` for its function table, so they can
  share lemmas about the translated code between the proofs of several laws:

      module
      public import Elixir.MyTest
      @[expose] public section

      namespace Elixir.MyTest

      theorem double_integer (n : Int) : «double/1» (.integer n) = .ok (.integer (n + n)) := by
        simp [«double/1»]

      end Elixir.MyTest

  The laws import every postlude module. Namespaces are chosen by the source:
  the test module's namespace, such as `Elixir.MyTest` above, makes
  declarations available to law proofs without qualification. Modules that
  import none of each other verify independently, and changing one verifies
  again only the modules that import it.

  Postludes do not translate anything themselves: the laws must reach every
  definition they mention. They do not leak into other groups, and their
  sources participate in verification cache keys. Proofs retain kernel
  checking and axiom audits.
  '''
  defmacro postlude(dir) do
    quote do
      Lynx.Case.__directory__(__MODULE__, :postlude, unquote(dir), __DIR__)
    end
  end

  @doc false
  def __directory__(module, kind, dirs, caller_dir) do
    attribute = :"lynx_#{kind}"

    case Module.get_attribute(module, attribute) do
      nil ->
        raise ArgumentError, "#{kind} must be defined inside a laws group"

      false ->
        paths =
          for dir <- List.wrap(dirs) do
            if not is_binary(dir) do
              raise ArgumentError, "#{kind} expects a directory path, got: #{inspect(dir)}"
            end

            path = Path.expand(dir, caller_dir)

            if not File.dir?(path) do
              raise ArgumentError, "#{kind} expects a directory, got: #{inspect(path)}"
            end

            path
          end

        Module.put_attribute(module, attribute, paths)

      _ ->
        raise ArgumentError, "a laws group may have one #{kind}"
    end
  end

  @doc """
  Leaves a function, or every function of a module, untranslated in this laws group.

      cutoff &Float.invalid_precision_message/1
      cutoff Enumerable.File.Stream

  The function's body raises `Lynx.Exception.exhausted`, which cannot be caught
  and causes a proof failure.

  A successful-return proof must establish that the cutoff is never reached.
  This supports proofs whose unreachable error paths depend on libraries outside
  the model but it makes no claim about executing those paths.

  Functions built into Lean cannot be cut off. Cutting off a module leaves
  its functions built into Lean in place.
  """
  defmacro cutoff(target) do
    case Macro.expand(target, __CALLER__) do
      module when is_atom(module) ->
        quote do
          Lynx.Case.__declare__(__MODULE__, :lynx_cutoffs, Code.ensure_compiled!(unquote(module)))
        end

      {:&, _, _} ->
        mfa = mfa!(target, "cutoff", __CALLER__)

        quote do
          Lynx.Case.__declare__(__MODULE__, :lynx_cutoffs, unquote(Macro.escape(mfa)))
        end

      _ ->
        raise ArgumentError, "cutoff expects a module or &Module.function/arity"
    end
  end

  @doc """
  Cuts off every implementation of a protocol in this laws group, except
  those for the given types.

      cutoff_impls Enumerable, except: [List, Map]

  Protocols dispatch on their argument, so a call to one reaches every
  implementation it was consolidated with. This cuts off all implementations,
  except a few chosen ones.

  The protocol must be consolidated, and the types must have implementations.
  """
  defmacro cutoff_impls(protocol, opts \\ []) do
    protocol = Macro.expand(protocol, __CALLER__)
    opts = Macro.expand(opts, __CALLER__)

    except =
      case opts do
        [] -> []
        [except: types] when is_list(types) -> Enum.map(types, &Macro.expand(&1, __CALLER__))
        _ -> raise ArgumentError, "cutoff_impls expects a protocol and except: [Type, ...]"
      end

    quote do
      Lynx.Case.__cutoff_impls__(__MODULE__, unquote(protocol), unquote(except))
    end
  end

  @doc false
  def __cutoff_impls__(module, protocol, except) do
    if Module.get_attribute(module, :lynx_cutoffs) == nil do
      raise ArgumentError, "cutoff_impls must be defined inside a laws group"
    end

    types =
      with true <- is_atom(protocol) and Code.ensure_loaded?(protocol),
           true <- function_exported?(protocol, :__protocol__, 1),
           {:consolidated, types} <- protocol.__protocol__(:impls) do
        types
      else
        :not_consolidated ->
          raise ArgumentError, "cutoff_impls expects #{inspect(protocol)} to be consolidated"

        _ ->
          raise ArgumentError, "cutoff_impls expects a protocol, got: #{inspect(protocol)}"
      end

    for type <- except, type not in types do
      raise ArgumentError, "#{inspect(protocol)} has no implementation for #{inspect(type)}"
    end

    for type <- types, type not in except do
      __declare__(module, :lynx_cutoffs, Module.concat(protocol, type))
    end

    :ok
  end

  @doc """
  Declares a function that calls by name may reach in this laws group.

      dynamic &:erlang.apply/2

  Calls whose module or function is computed, such as `apply(mod, fun, args)`
  or `mod.fun(x)`, and computed references, such as `&mod.fun/1`, are resolved
  when the program runs. Lean cannot load code at that point, so they reach
  only the declared functions and those the program captures by name, such as
  `&Module.function/arity`. Calls to other functions raise
  `Lynx.Exception.exhausted`, like a `cutoff`, so a successful-return proof must
  establish that they are not reached. Declared functions are translated with
  the program.

  The modules given to this function are also used to answer `:erlang.module_loaded/1`
  or `function_exported?/3`. If the arguments to the function are statically known,
  they are resolved during translation, against the modules available to the system
  translating the law, otherwise Lynx will look into the dynamic modules. A listed
  module that does not export the function answers `false`. If the module is not
  listed, it raises `Lynx.Exception.exhausted`.
  """
  defmacro dynamic(target) do
    mfa = mfa!(target, "dynamic", __CALLER__)

    quote do
      Lynx.Case.__declare__(__MODULE__, :lynx_dynamic, unquote(Macro.escape(mfa)))
    end
  end

  defp mfa!(target, macro, caller) do
    case target do
      {:&, _, [{:/, _, [{{:., _, [module, name]}, _, []}, arity]}]}
      when is_atom(name) and is_integer(arity) and arity >= 0 ->
        module = Macro.expand(module, caller)
        if not is_atom(module), do: raise(ArgumentError, "expected a module in #{macro}")
        {module, name, arity}

      _ ->
        raise ArgumentError, "#{macro} expects &Module.function/arity"
    end
  end

  @doc false
  def __declare__(module, attribute, mfa) do
    case Module.get_attribute(module, attribute) do
      nil ->
        macro = if attribute == :lynx_cutoffs, do: "cutoff", else: "dynamic"
        raise ArgumentError, "#{macro} must be defined inside a laws group"

      mfas ->
        Module.put_attribute(module, attribute, MapSet.put(mfas, mfa))
    end
  end

  @doc """
  Registers a group of laws as one ExUnit test.

  The test translates the laws and their callees, verifies their proofs,
  and fails if they do not pass.

  Each group has the `:laws` test type and tag. Run only law groups with
  `mix test --only laws`.

  ## Options

    * `:options` (optional) — a keyword list of Lean options, such as
      `[maxHeartbeats: 1_000_000, maxRecDepth: 10_000]`, set at the top of every
      translated module of the group, including its laws. Names are passed to
      Lean as given. Proofs remain kernel-checked.

  ## Example

      laws "checked" do
        law checked(value),
          requires: value,
          ensures: value,
          proof: ~LEAN"exact requires"
      end

  If verifying the laws fail, the error report includes the path to folder with
  all `.lean` files. Use this to debug and guide your proofs.
  """
  defmacro laws(description, opts \\ [], do: block) do
    definition =
      quote unquote: false do
        def unquote(name)(_context) do
          Lynx.Case.__verify__(
            __MODULE__,
            unquote(name),
            unquote(Macro.escape(group_laws)),
            unquote(Macro.escape(translation)),
            unquote(Macro.escape(options))
          )
        end
      end

    quote do
      {name, group_laws, translation, options} =
        Lynx.Case.__laws__(
          __MODULE__,
          unquote(__CALLER__.file),
          unquote(__CALLER__.line),
          unquote(description),
          unquote(opts),
          fn -> unquote(block) end
        )

      unquote(definition)
    end
  end

  @doc false
  def __laws__(module, file, line, description, opts, fun) do
    if Module.get_attribute(module, :lynx_laws) do
      raise ArgumentError, "laws groups cannot be nested"
    end

    if not Keyword.keyword?(opts) do
      raise ArgumentError, "laws options must be a keyword list, got: #{inspect(opts)}"
    end

    options = Keyword.get(opts, :options, [])

    for key <- Keyword.keys(opts), key != :options do
      raise ArgumentError, "unknown laws option #{inspect(key)}"
    end

    for option <- options do
      case option do
        {name, value}
        when is_atom(name) and (is_integer(value) or is_boolean(value) or is_binary(value)) ->
          :ok

        _ ->
          raise ArgumentError,
                "laws options must be Lean option names with integer, boolean, " <>
                  "or string values, got: #{inspect(option)}"
      end
    end

    Module.put_attribute(module, :lynx_laws, [])
    Module.put_attribute(module, :lynx_termination_suffixes, %{})
    Module.put_attribute(module, :lynx_cutoffs, MapSet.new())
    Module.put_attribute(module, :lynx_dynamic, MapSet.new())
    Module.put_attribute(module, :lynx_prelude, false)
    Module.put_attribute(module, :lynx_postlude, false)

    try do
      fun.()
      group_laws = module |> Module.get_attribute(:lynx_laws) |> Enum.reverse()

      if group_laws == [] do
        raise CompileError, file: file, line: line, description: "laws group must contain a law"
      end

      name = ExUnit.Case.register_test(module, file, line, :laws, description, [:laws])

      translation = [
        termination_suffixes: Module.get_attribute(module, :lynx_termination_suffixes),
        cutoffs: Module.get_attribute(module, :lynx_cutoffs),
        dynamic: Module.get_attribute(module, :lynx_dynamic),
        prelude: Module.get_attribute(module, :lynx_prelude),
        postlude: Module.get_attribute(module, :lynx_postlude)
      ]

      {name, group_laws, translation, options}
    after
      Module.delete_attribute(module, :lynx_laws)
      Module.delete_attribute(module, :lynx_termination_suffixes)
      Module.delete_attribute(module, :lynx_cutoffs)
      Module.delete_attribute(module, :lynx_dynamic)
      Module.delete_attribute(module, :lynx_prelude)
      Module.delete_attribute(module, :lynx_postlude)
    end
  end

  # Server laws evaluate their servers and clients with their variables.
  defp server_entries(module, %{servers: servers, clients: clients, name: {_, vars}} = law)
       when is_atom(servers) and is_atom(clients) do
    law = %{law | servers: apply(module, servers, vars), clients: apply(module, clients, vars)}

    case law do
      %{history: history} when is_atom(history) and not is_boolean(history) ->
        %{law | history: apply(module, history, vars)}

      %{} ->
        law
    end
  end

  defp server_entries(_module, law), do: law

  @doc false
  def __verify__(module, name, laws, translation, options) do
    export =
      case System.get_env("LYNX_EXPORT") do
        nil -> []
        "" -> []
        dir -> [export: Path.join(group_path(dir, module, name)) <> ".ndjson"]
      end

    # Cached modules are not elaborated, so exports always verify from scratch.
    cache = export == [] and System.get_env("LYNX_CACHE") != "0"

    debug =
      case System.get_env("LYNX_DEBUG", "") do
        "" -> []
        "lean" -> [debug: :lean]
        "olean" -> [debug: :olean]
        other -> raise ArgumentError, "LYNX_DEBUG must be lean or olean, got: #{inspect(other)}"
      end

    # The runner writes the translated sources here when a law fails, or always when debugging.
    dir = Path.join(group_path("tmp", module, name))
    File.rm_rf!(dir)

    {directories, translation} = Keyword.split(translation, [:prelude, :postlude])
    directories = for {kind, dirs} <- directories, dirs, do: {kind, dirs}

    # Laws whose clients take any number of turns are proven by exploring
    # configurations up to renaming pids and references, which needs every
    # function they reach proven equivariant, through marked built-ins.
    translation =
      if Enum.any?(
           laws,
           &(Keyword.keyword?(&1[:bound]) and Keyword.get(&1[:bound], :turns) == :infinity)
         ),
         do: Keyword.put(translation, :marked, true),
         else: translation

    files =
      Lynx.Translation.new(translation)
      |> Lynx.Translation.add(Lynx.Recorder.fetch!(module))
      |> Lynx.Translation.verify(module, Enum.map(laws, &server_entries(module, &1)))
      |> Lynx.Translation.assemble()

    signatures =
      for file <- files,
          %{"kind" => "theorem", "name" => name, "params" => params} <- file["contents"],
          into: %{} do
        {{file["module"], "#{name}/#{length(params)}"}, "#{name}(#{Enum.join(params, ", ")})"}
      end

    reports =
      Lynx.Commands.verify!(
        @lean_dir,
        files,
        [options: options, debug_dir: dir, cache: cache] ++ directories ++ debug ++ export
      )

    if debug != [] do
      for report <- reports do
        prefix =
          case report.status do
            :ok -> "Checked"
            :error -> "Failed to check"
            :skipped -> "Skipped"
          end

        # The module's own time comes first, as its imports wait on other modules.
        details =
          cond do
            report.cached -> "cached, "
            report.import_ms > 0 -> "plus #{report.import_ms}ms importing, "
            true -> ""
          end

        IO.puts(
          "#{prefix} #{report.module} in #{report.time_ms - report.import_ms}ms " <>
            "(#{details}#{report.status})"
        )

        last_index = length(report.theorems) - 1

        for {theorem, index} <- Enum.with_index(report.theorems) do
          branch = if index == last_index, do: "└─", else: "├─"
          IO.puts("#{branch} #{theorem.name} (#{theorem.time_ms}ms)")
        end
      end

      IO.puts("Translated .lean files written to #{dir}")
    end

    # Cached reports keep their warnings, so they are printed on every run.
    for report <- reports,
        diagnostic <- report.diagnostics,
        diagnostic.severity != :error do
      message = "#{diagnostic.message}\n└─ #{diagnostic_location(diagnostic)}"

      case diagnostic.severity do
        :warning -> IO.warn(message, [])
        :information -> IO.puts("info: " <> message)
      end
    end

    errors =
      for report <- reports,
          report.status != :ok,
          diagnostic <- report.diagnostics,
          diagnostic.severity == :error do
        location = diagnostic_location(diagnostic)

        message =
          case Map.fetch(signatures, {diagnostic.module, diagnostic.declaration}) do
            {:ok, signature} ->
              "#{location} proof for law #{signature} failed\n\n#{diagnostic.message}"

            _ ->
              "#{location} #{diagnostic.message}"
          end

        try do
          ExUnit.Assertions.flunk(message)
        rescue
          error in ExUnit.AssertionError -> {:error, error, __STACKTRACE__}
        end
      end

    if errors != [] do
      errors =
        List.update_at(errors, -1, fn {kind, error, stack} ->
          message = error.message <> "\n\nThe translated .lean files are available at #{dir}"
          {kind, %{error | message: message}, stack}
        end)

      raise ExUnit.MultiError, errors: errors
    end

    :ok
  end

  defp diagnostic_location(diagnostic) do
    Exception.format_file_line_column(
      Path.relative_to_cwd(diagnostic.file),
      diagnostic[:line],
      diagnostic[:column]
    )
  end

  # Match ExUnit's tmp_dir path sanitization.
  @escape Enum.map(~c" [~#%&*{}\\:<>?/+|\"]", &<<&1::utf8>>)

  defp group_path(dir, module, name) do
    [
      dir,
      String.replace(inspect(module), @escape, "-"),
      String.replace(to_string(name), @escape, "-")
    ]
  end
end
