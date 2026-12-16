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
  end

  @doc """
  Defines a callable law and includes it in the current laws group.

  The law must be declared in a `laws/2` block. The first argument is a local
  function declaration, such as `checked(x)` or `sum_append(l, r)`. Arguments must be
  distinct named variables: patterns, literals, and `_` are not accepted. Those
  names become the Lean theorem parameters.

  ## Options

  Each option may be given at most once.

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
  """
  defmacro law(call, opts) do
    {law, data, definition} = law_definition(__CALLER__, call, opts)
    law_quote(law, data, definition)
  end

  # The law, with its options that are data evaluated in the module body, as
  # module attributes and other expressions may be.
  defp law_quote(law, data, definition) do
    quote do
      @__law_opts__ unquote(data)
      Lynx.Case.__law__(__MODULE__, Map.merge(unquote(law), Map.new(@__law_opts__)))
      unquote(definition)
    end
  end

  @doc false
  def __law__(module, %{name: {name, vars}} = law) do
    case Module.get_attribute(module, :lynx_laws) do
      nil ->
        raise ArgumentError, "law must be defined inside a laws group"

      group_laws ->
        # A law's function takes variables only, so it matches every call.
        # Elixir warns when it comes before a function it would merge with,
        # but not after one, whose clauses then run in its place.
        if Module.defines?(module, {name, length(vars)}) do
          raise ArgumentError,
                "law #{name}/#{length(vars)} has the same name and arity as a function " <>
                  "defined before it. Rename one of them"
        end

        Module.put_attribute(module, :lynx_laws, [law | group_laws])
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

    keys = Keyword.keys(opts)

    for key <- keys -- Enum.uniq(keys) do
      compile_error!(env, "law option #{inspect(key)} is given more than once")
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

  @doc ~S'''
  Defines a law over servers (`GenServer`) and clients (`Lynx.Client`).

  ## Example

  Let's start with an example.

  Consider a `Shop` `GenServer` with limited stock where `Buyer` clients
  reserve an item and then either confirm the purchase or crash. The shop
  monitors each buyer between the two calls so an item reserved by a buyer who
  crashes goes back on the shelf:

      defmodule Shop do
        use GenServer

        def init(stock), do: {:ok, stock}

        def handle_call(:reserve, _from, 0), do: {:reply, :sold_out, 0}

        def handle_call(:reserve, {buyer, _tag}, stock) do
          ref = Process.monitor(buyer)
          {:reply, {:ok, ref}, stock - 1}
        end

        def handle_call({:confirm, ref}, _from, stock) do
          Process.demonitor(ref, [:flush])
          {:reply, :ok, stock}
        end

        def handle_info({:DOWN, _ref, :process, _buyer, _reason}, stock) do
          {:noreply, stock + 1}
        end
      end

  With Lynx, we can prove different properties about the server. The first step
  is to define a client:

      defmodule Buyer do
        use Lynx.Client

        def init(%{shop: shop}, _arg), do: %{shop: shop, bought: 0}

        def turn(state) do
          case GenServer.call(state.shop, :reserve, :infinity) do
            {:ok, ref} ->
              choices do
                :alive ->
                  :ok = GenServer.call(state.shop, {:confirm, ref}, :infinity)
                  {:ok, %{state | bought: state.bought + 1}}

                :dead ->
                  {:stop, :crashed, state}
              end

            :sold_out ->
              {:ok, state}
          end
        end
      end

  The client will receive the shop as argument and it will store how many
  items it bought. To make sure we explore different scenarios, we use
  `choices` to model different outcomes. All choices are always explored.

  With these modules in place, we can write `every_item_accounted` law that
  checks a bounded run of two buyers taking two turns each:

      defmodule ShopProofsTest do
        use ExUnit.Case
        use Lynx.Case

        laws "shop" do
          def sold([]), do: 0
          def sold([%{state: buyer} | buyers]), do: buyer.bought + sold(buyers)
          def accounted?([%{state: stock}], buyers), do: stock + sold(buyers) == 2

          server_law every_item_accounted,
            # Specifies how the server is started
            servers: [shop: {Shop, 2}],
            # Specifies how clients are started
            clients: [buyers: {Buyer, nil}],
            # How many clients taking how many turns
            turns: 2, instances: 2,
            # Invariant: the stock never goes negative
            invariants: [shop: state >= 0],
            # At the end of the run, every item is either on the shelf or with a buyer
            ensures: accounted?(servers.shop, clients.buyers),
            # Proofs are mostly automated
            proof: ~LEAN"""
            first | lynx_check (depth := 16) | lynx_counterexample (depth := 16)
            """
        end
      end

  Given the law has no parameter, the proof automatically explores all
  possible interleavings of clients and servers for the given amount of
  turns, modelled according to Erlang/OTP semantics. For example, what
  happens if we forget to monitor the buyer? Because the server is no
  longer notified of crashes, not all items will be accounted for, and
  the proof fails. Luckily `lynx_counterexample` will show the schedule
  where it broke: one buyer confirms its item, the other dies right after
  reserving, and its item never came back. The shop ends with one item
  sold and nothing on the shelf.

  Bounded laws can state a few different kinds of conditions:

    * `:ensures` — holds at the end of every run, as in the example above
    * `:reaches` — holds at the end of some run, which shows an outcome is
      possible, such as each side of a race
    * `:invariants` — holds of each server every time one of its callbacks
      returns, reading its state and, optionally, its history (more on that later)

  Let's learn each option in detail.

  ## Options

  Each option may be given at most once.

    * `:servers` (required) — a keyword list of `name: {module, argument}` with
      unique names, mapping each server to its `GenServer` module and
      `c:GenServer.init/1` argument. It may receive law arguments in its
      specification (such arguments are `Lynx.Var values`)

    * `:clients` (required) — a keyword list of `role: {module, argument}` with
      unique names, mapping each client role to its `Lynx.Client` module and
      `c:Lynx.Client.init/2` argument. It may receive law arguments in its
      specification (such arguments are `Lynx.Var values`)

    * `:instances` (required) — the number of clients of each role, a
      positive integer. For any number of clients, see `unbounded_server_law/2`

    * `:turns` (required) — how many turns each client takes at most, a
      positive integer, exploring every run to completion, or `:infinity`,
      for any number of turns, checking safety, deadlock freedom, and the
      progress of every client (see "Unbounded turns and history")

    * `:invariants` (optional) — a keyword list mapping server names to boolean
      expressions over that server's `state`, its `history` (when `:history` is
      enabled), and the law's arguments:

          invariants: [lock: state.holder != nil or state.waiting == []]

      A server may be given several times, and each of its invariants must
      hold. Invariants must not depend on process state (`self/0`,
      `make_ref/0`, the process dictionary, or sending/receiving messages).

    * `:history` (optional) — enables per-server event histories, exposed as
      `history` in server properties, such as `:invariants`, as well as under
      the `:history` key of each server entry in `:ensures` and `:reaches`.
      Must be one of:

        * `true` — records the full list of server events, most recent first
          (see `Lynx.Collector` for event shapes).
        * `{collector, argument}` — folds events with a `Lynx.Collector` module
          starting from `argument`. Like `:servers` and `:clients`, the tuple
          is evaluated at verification time so `argument` may pass receive law
          arguments.

    * `:requires`, `:proof`, and `:trust` — as in `law/2`.

  `:instances`, `:turns` and `:fairness` are evaluated in the module body, so
  they cannot reference law arguments.

  Options exclusive to bounded turns:

    * `:ensures` and `:reaches` (optional) — as in `law/2`. Additionally,
      they receive two variables, `servers` and `clients`, with the
      following types (and an additional `:history` key when `:history`
      is enabled):

          servers :: %{role: [%{pid: pid, state: state}, ...]}
          clients :: %{role: [%{pid: pid, state: state}, ...]}

      At the end, `servers` holds each server's latest callback state
      and `clients` holds each client's final state. By definition, they
      are only supported for bounded turns.

  Options exclusive to unbounded turns:

    * `:fairness` (optional, `turns: :infinity` only) — whether the law
      also states that its clients progress, `true` by default (see
      "Progress and fairness")

    * `:infinitely_often` and `:eventually_always` (optional) — supported for
      laws with bounded clients and unbounded turns. A keyword list mapping
      server names to boolean expressions over `state` and `history`, as
      `:invariants`. A server may be given several times: each of its
      `:eventually_always` expressions must eventually hold forever, and each
      of its `:infinitely_often` expressions must hold again and again, each
      on its own, not necessarily at the same time. See "Unbounded turns and
      history".

  ## Execution model

  Each server law runs under a root process that:

    1. Starts each server in `:servers`, linked to the root, in order.
    2. Starts `instances` client processes for each role in `:clients`,
       in order, passing them a map of server pids keyed by server name.
    3. Waits indefinitely while the servers and clients run.

  Each client executes up to `turns` turns unless it stops early by returning
  `{:stop, reason, state}`. A run finishes once no process has any remaining
  work.

  A run fails if any of the following occurs:

    * A server fails to start or exits for any reason.
    * A client raises, returns anything other than `{:ok, state}` or
      `{:stop, reason, state}`, exits mid-step (e.g. `exit(:normal)`), or is
      killed by an exit signal.
    * A client never finishes.
    * A server hangs outside its receive loop (for example, blocked in a
      callback).
    * Any other process (such as one spawned by a server or client) remains
      alive.

  A client that stops by returning `{:stop, reason, state}` does not fail the
  run, regardless of `reason`. Linked and monitoring processes still observe
  that exit reason, so laws can test how servers handle clients terminating
  with arbitrary reasons.

  Server laws run under the concurrent embedding explained in `Lynx` module
  documentation. Like concurrent laws, if the law has no symbolic value, the
  law can be proven by `lynx_check`, as seen in the example above:

  ```lean
  first | lynx_check (depth := 16) | lynx_counterexample (depth := 16)
  ```

  You are only required to specify the depth.

  ## Types of server laws

  Broadly speaking, there are two types of server laws:

    * Bounded turns and instances (`turns: k, instances: n`)
    * Unbounded turns (`turns: :infinity, instances: n`)

  Both check a given number of clients, and `lynx_check` proves them. A law
  for any number of clients is an `unbounded_server_law/2`, which you prove
  yourself.

  Our shop example used bounded turns and instances. That's a classical
  bounded model checker, where laws state `:invariants`, checked on every
  step, and `:ensures` and `:reaches` at the end, with every client done
  and every server in its main loop. That's the most accessible and general
  shape.

  Unbounded turns allows us to prove `:invariants` hold however long the
  clients run as well as `:infinitely_often` (a condition which must
  become true again and again) and `:eventually_always` (a condition
  which may be false for a while and then become true forever).
  On the flip side, it imposes restrictions on the state, let's learn more.

  ## Unbounded turns and history

  We can specify `turns: :infinity, instances: n` to provide laws
  of N clients over any number of turns. These laws are useful because they
  can state both *safety* (nothing bad happens at any point) and *liveness*
  (something good eventually happens) properties.

  Those properties are stated over the server state and the history of
  messages seen by the server. The server state is already available (it is the
  state returned by the GenServer callback), so we only need to collect the
  history by specifying the `:history` option.

  With `history:`, each server keeps a history of its conversation: the calls
  it answered, the casts and messages it handled, and who sent them. Server
  properties read it as `history`, so a law can compare a server's state against
  everything the server did, without changing the server.

  For our shop example above, we keep the purchases confirmed and the reservations
  still pending:

      defmodule Sales do
        use Lynx.Collector

        def init(_arg), do: %{confirmed: 0, reserved: []}

        def collect({:call, :reserve, {:ok, ref}, _from}, sales),
          do: %{sales | reserved: [ref | sales.reserved]}

        def collect({:call, {:confirm, ref}, :ok, _from}, sales),
          do: %{sales | confirmed: sales.confirmed + 1, reserved: sales.reserved -- [ref]}

        def collect({:info, {:DOWN, ref, :process, _buyer, _reason}, _sender}, sales),
          do: %{sales | reserved: sales.reserved -- [ref]}

        def collect(_event, sales), do: sales
      end

  And now we can prove the shop accounts for every item, however
  many items the buyers reserve, confirm, or abandon by dying:

      server_law every_item_tracked,
        servers: [shop: {Shop, 2}],
        clients: [buyers: {Buyer, nil}],
        turns: :infinity, instances: 2,
        history: {Sales, nil},
        invariants: [shop: state + history.confirmed + length(history.reserved) == 2],
        trust: :native,
        proof: ~LEAN"""
        first | lynx_check (depth := 16) | lynx_counterexample (depth := 16)
        """

  The `server_law` above states an invariant (a safety property):
  at every point of every run, each item is on the shelf, reserved, or
  confirmed. Once the shop sells out, no more reservations go through,
  and there are no new interleavings to explore.

  However, this law does not catch the monitor bug! If the shop forgets
  to monitor its buyers, a buyer that dies after reserving leaves its
  reservation in `reserved` forever, and the invariant still holds: as
  far as the shop knows, the item is still reserved, neither returned
  nor lost. Therefore, we must state a liveness property instead:
  eventually, no reservation stays open.

  One way to state such a property is with `:infinitely_often`. It must
  hold again and again over infinite turns: the shop keeps returning to a
  moment with nothing reserved, even if more reservations come later:

      infinitely_often: [shop: history.reserved == []],

  Without the monitor, a buyer that dies after reserving leaves its
  reservation pending forever, so the property never holds again and the
  law fails.

  However, because the stock is limited, we can state an even stronger
  property. In every fair run, eventually the stock is sold out or no
  buyers are left, so no new reservations are made, and every existing
  one is confirmed or returned. From then on, none are open. We state
  this with `:eventually_always`:

      eventually_always: [shop: history.reserved == []],

  The property above may be false for a while, but from some point on it
  must hold for the shop's state forever, in every fair run, and at the
  end of a run that ends. Without the monitor, the law fails for the same
  reason.

  Server laws with unbounded turns support the following properties,
  all stated over the server state and its history:

    * `:invariants` — holds of each server every time one of its callbacks
      returns. This must always be true.

    * `:infinitely_often` — in every fair run, the server's state returned
      by its latest callback, satisfies the given expression again and
      again: whatever happened so far, it eventually does once more. A run
      that ends must leave the server in a state that satisfies it.
      It may keep alternating between holding and failing forever.

    * `:eventually_always` — in every fair run, from some point on, the
      server's state returned by its latest callback, satisfies the given
      expression, and so does the server state of a run that ends.
      This may be false for a while and then must become true forever.

  Use `:eventually_always` for systems that settle and `:infinitely_often` for
  systems that never settle but keep coming back to a good state. A shop that
  sells out settles with nothing reserved. A shop that restocks forever never
  settles, but it can still state that it keeps returning to a moment with
  nothing reserved. For example, a lock should never be taken (or available)
  forever, but we can state that it becomes available again and again
  (infinitely often).

  > If you squint, the collector is a small model of the shop: as it
  > receives the same messages the server does. This is how specifications
  > are related to implementations in tools like TLA+. Given the simplicity
  > of the shop, the shop and collector end up similar, but often the
  > collector is considerably simpler than the implementation.

  > Also note the `trust: :native` option in our server law for unbounded
  > turns. For efficiency reasons, we must evaluate those laws natively,
  > which expand your trust base beyond Lean's kernel and also into compiled code.

  ### Convergence

  In order to prove such laws, Lynx has to prove the client states, the
  server states (and their history) eventually converge and there won't
  be any new interleavings that it has not seen before. The convergence
  must be a property guaranteed by your implementations.

  For example, imagine if instead of a shop, you had a ticket dispenser,
  which hands out the next number on every call. Because we have a counter
  that increments on every call, every turn reaches a new state we have
  never seen before, so we never revisit a state.

  So the two kinds of `server_law`s complement each other. Laws with
  bounded turns can state how runs end, comparing both server and client
  states, but only for runs of a given length.

  Laws with unbounded turns hold however long the clients run but only
  state properties over the server state and its history. And they apply
  to programs where servers and clients must have finitely many states
  (and histories). Given those trade-offs, you may end up mixing both
  in practice.

  ### Progress and fairness

  By default, a law with `turns: :infinity` also
  states that its clients make progress: no client waits forever while the
  others keep going. Every client either ends or keeps completing turns,
  as with Erlang/OTP's preemptive scheduler.

  For example, take a lock that, when released, hands itself to the most
  recent caller waiting for it:

      defmodule StackLock do
        use GenServer

        def init(:ok), do: {:ok, {nil, []}}

        def handle_call(:lock, from, {nil, []}),
          do: {:reply, :ok, {from, []}}

        def handle_call(:lock, from, {holder, waiting}),
          do: {:noreply, {holder, [from | waiting]}}

        def handle_call(:unlock, _from, {_, []}),
          do: {:reply, :ok, {nil, []}}

        def handle_call(:unlock, _from, {_, [next | rest]}) do
          GenServer.reply(next, :ok)
          {:reply, :ok, {next, rest}}
        end
      end

  and lockers that take and release it on each turn:

      defmodule Locker do
        use Lynx.Client

        def init(%{lock: lock}, _arg), do: lock

        def turn(lock) do
          :ok = GenServer.call(lock, :lock, :infinity)
          :ok = GenServer.call(lock, :unlock, :infinity)
          {:ok, lock}
        end
      end

  The lock is safe: it is only ever held by one locker. But with three
  lockers, it is not fair:

      server_law lockers_take_turns,
        servers: [lock: {StackLock, :ok}],
        clients: [lockers: {Locker, nil}],
        turns: :infinity, instances: 3,
        trust: :native,
        proof: ~LEAN"""
        first | lynx_check | lynx_counterexample
        """

  The law fails: while one locker waits, the other two can keep asking for
  the lock and handing it to each other, forever. `lynx_counterexample`
  reports the locker that waits, the steps that lead to the loop, and the
  loop itself, which the run repeats forever. Serving callers in the order
  they asked, with `waiting ++ [from]` instead of `[from | waiting]`, makes
  the law pass.

  Patterns the check reports:

    * **Overtaking** — a client could proceed but others always go first,
      such as a wait queue that serves the latest caller first, or a server
      that always prefers some messages over others

    * **Livelock** — a server stays busy forever, for example with messages
      it sends to itself, and never answers a client waiting on it

    * **Lost wakeups** — a client waits for something that never comes, such
      as a lock that forgets a waiting caller

    * **Floods** — a client in `receive ... after` that keeps receiving other
      messages (or signals) faster than it handles them. This is a real risk
      on the Erlang/OTP too: a receive starts its timer only once it has looked
      at every message without finding one it matches, so a receive that starts
      with messages queued and keeps receiving more may never time out

  To check safety alone, give `fairness: false`.
  Doing so gives up the guarantees above, so a law with `:eventually_always`
  or `:infinitely_often` cannot set it. Note a stuck client will still
  fail the law though.

  ### Limitations and caveats

    * **Starvation** — laws over any number of turns check that no client
      waits forever, whether it is stuck or waiting on a server kept busy
      by other messages (see "Progress and fairness"). Every client must
      be able to end cleanly before any of its turns. Consequently, any process
      a client starts must end in the same turn. With `fairness: false`,
      clients waiting forever are only reported if they are stuck

    * **Infinite state spaces** — unbounded turns only terminates if server and
      client states, mailboxes, timers, monitors, and links are finite. For
      example, a client that casts to a server on every turn without waiting
      allows the server's mailbox to grow without bound, so exploration never
      closes

    * **Inspecting pid/reference identity** — code that orders, hashes, or
      enumerates pids or references (such as listing the keys of a map keyed by
      monitor references) exhausts under marked built-ins and fails the law

    * **Timer elapsed time** — `Process.cancel_timer(timer, info: false)` is
      supported because it reads no elapsed time. `Process.cancel_timer(timer)`
      exhausts, as its reply depends on elapsed time

    * **Custom receive loops** — a process receiving in its own loop rather
      than as a `GenServer` spends call `depth` on every message and fails once
      it exceeds the depth limit

  ## Executable definition

  Like `law/2`, `server_law/2` also defines a public function `name/n`, though
  it currently raises instead of emulating a run.
  '''
  defmacro server_law(call, opts) do
    if not Keyword.keyword?(opts) do
      compile_error!(__CALLER__, "law options must be a keyword list")
    end

    for key <- [:turns, :instances], not Keyword.has_key?(opts, key) do
      compile_error!(__CALLER__, "server law requires the #{inspect(key)} option to be given")
    end

    {law, data, definition} = server_law_definition(__CALLER__, call, opts)
    law_quote(law, data, definition)
  end

  @unbounded_law_options [:servers, :clients, :invariants, :always, :requires, :proof]

  @doc ~S'''
  Defines a law over servers (`GenServer`) and an unbounded number of clients
  (`Lynx.Client`), each taking any number of turns.

  Where `server_law/2` checks a given number of clients, exploring their
  runs, an unbounded server law states what holds in every run however many
  clients run, each taking any number of turns, at any call depth. Unbounded
  laws are proven exclusively by induction. `lynx_check` is not available,
  albeit `lynx_traced` is.

  See `examples/model_checker/two_phase_commit.exs` for an extensive example
  which proves two-phase commit consistent for any number of resource managers:

      unbounded_server_law consistent_any,
        servers: [tm: {TransactionManager, instances}],
        clients: [rms: {ResourceManager, nil}],
        always: consistent?(clients.rms),
        proof: ~LEAN"""
        intro depth turns instances
        exact TwoPhaseCommit.always_consistent _ turns instances
        """

  ## Options

  Each option may be given at most once.

    * `:servers` and `:clients` (required) — as in `server_law/2`, where
      `instances` is the number of clients of each role, which the law
      quantifies over

    * `:invariants` (optional) — as in `server_law/2`, over each server's
      `state` and the law's arguments

    * `:always` (optional) — a boolean expression over `servers` and
      `clients` that holds at every point of every run, of the states each
      server and client last carried: what a server's callback last
      returned, and what a client's turn last started with, what it last
      recorded with `Lynx.Client.update/1`, or what its last turn ended
      with. Processes that have not yet carried any state are left out.
      See "Relating processes with `:always`"

    * `:requires` and `:proof` — as in `law/2`

  ## Proofs

  Rather than exploring states, servers record their states and the proof is
  written manually by induction over runs. This requires significantly more
  effort than `lynx_check`, but is fully checked by Lean's kernel without
  `trust: :native`.

  A law states `:invariants` with `Lynx.Servers.invariably`, which the
  servers' recorded states keep in every run, and `:always` with
  `Lynx.Servers.always`, which the states the servers and clients last carried
  meet at every point of every trace of the law's root (`Lynx.Concurrent.Trace`).

  Each has its own proof API, in its own namespace, which the proof opens:

    * `Lynx.Concurrent.Invariably`, for `:invariants`: what each server keeps
      of its state (`Lynx.Concurrent.Invariably.Server.Keeps`), and the
      theorems that prove the law from it (see "Proof strategies")

    * `Lynx.Concurrent.Always`, for `:always`: what each process guarantees of
      its own events, and the theorems that relate processes through the
      messages between them (see "Relating processes with `:always`")

  Both describe what processes may record and receive with
  `Lynx.Concurrent.Allowed`, and what processes do with
  `Lynx.Concurrent.Event`, and a law can be tested first at small bounds with
  `lynx_counterexample`, which finds a run where it does not hold.
  `:always` proofs step through callbacks with `lynx_traced`.

  For example, given canonical law arguments and `:requires` (if any),
  the theorem states:

  ```lean
  ∀ depth : Nat, ∀ turns : Lynx.Term, ∀ instances : Nat,
    Lynx.Servers.invariably [invariant, ...]
      (Lynx.apply «name:server/n» table depth args turns (Lynx.Term.integer instances))
  ```

  The invariant list follows the order of `:servers`, using `fun _ => True` for
  servers without an invariant, and `table` is the program's function table (if
  any). A pure invariant has the form:

  ```lean
  fun state => «name:invariants:server/n» args state .nil = Except.ok Lynx.Term.true
  ```

  An invariant that applies function values (which consumes call depth) takes
  its own depth:

  ```lean
  fun state => ∃ invariantDepth, Lynx.apply ... table invariantDepth args state .nil = ok Lynx.Term.true
  ```

  using `Lynx.Result.ok` when a function value in the program may require a
  process. A server given several times has the conjunction of its invariants,
  in order, each over its own helper, `«name:invariants#1:server/n»`,
  `«name:invariants#2:server/n»`, and so on:

  ```lean
  fun state => «name:invariants#1:server/n» args state .nil = Except.ok Lynx.Term.true ∧
    «name:invariants#2:server/n» args state .nil = Except.ok Lynx.Term.true
  ```

  These proofs are long. To iterate on them in seconds rather than test runs,
  check them as Lean files, as "Iterating on and profiling proofs" in the `Lynx`
  module documentation.

  ## Proving invariants

  What these proofs use is in `Lynx.Concurrent.Invariably`, which they open.

    * `Lynx.Concurrent.Invariably.root` — use when each server's `init/1`
      establishes a (possibly stronger) invariant that implies the law's
      invariant, and every callback preserves it (`Lynx.Concurrent.Invariably.Server.Keeps`),
      regardless of what clients send. `Keeps` requires no proof for callbacks
      the server does not define

    * `Lynx.Concurrent.Invariably.of_receives` (or
      `Lynx.Concurrent.Invariably.of_receives_single` for a single server) — use
      when an invariant depends on what messages clients actually send (for
      example, that a lock's holder is a caller). You provide stronger
      invariants and a per-server message predicate (`Lynx.Concurrent.Invariably.serversAllowed`).
      Server callbacks may then assume incoming messages satisfy that predicate,
      are runtime `EXIT`/`DOWN` messages, or are replies to callers. In return,
      server callbacks and client `c:Lynx.Client.init/2` / `c:Lynx.Client.turn/1`
      must only send allowed messages.

      Supporting lemmas are `Lynx.Concurrent.Invariably.serversAllowed_call`,
      `Lynx.Concurrent.Invariably.serversAllowed_replies`, and
      `Lynx.Concurrent.Invariably.serversAllowed_receives`. Note that a reply tagged
      `:"$gen_cast"` is a cast, so a predicate permitting arbitrary caller
      tags also permits arbitrary casts unless every server's predicate
      restricts tags to call tags (`Lynx.Servers.GenServer.CallTag`).
      See `examples/model_checker/lock.exs` for a worked example.

    * `Lynx.Concurrent.Invariably.of_allowed` — the most general form, proving
      the law from any `Lynx.Concurrent.Allowed` specification of what each
      process may record and receive.

  ## Relating processes with `:always`

  A property of several processes, such as no two clients deciding differently,
  follows from what each process does and the messages between them.

  Such a proof states a guarantee (`Lynx.Concurrent.Always.Guarantee`): what
  each event of each process satisfies, given what that process did before
  (`Lynx.Concurrent.Always.ownHistory`). `Lynx.Concurrent.Always.of_traced`
  reduces a law's `:always` to what each process of the law's run does, and
  to what holds at a point of a run:

    * the root only starts the servers and clients, and sends nothing of its
      own, so the guarantee must hold of its events that send nothing

    * each server's callbacks keep an invariant of its own history and state
      and their events satisfy the guarantee (`Lynx.Concurrent.Always.Server.Keeps`),
      from which `Lynx.Concurrent.Always.Server.traced` proves what
      `of_traced` requires of the server

    * each client's callbacks keep an invariant too, and their events and
      the states the client carries satisfy the guarantee
      (`Lynx.Concurrent.Always.Client.Keeps`), from which
      `Lynx.Concurrent.Always.Client.traced` proves what `of_traced` requires
      of the client. `of_traced` gives each client the role it runs, so
      clients of different roles may keep different invariants

    * the law's checks hold at every point of every run, given the trace that
      reaches it, where every process's own history satisfied the guarantee,
      every message received was delivered earlier (`Lynx.Concurrent.Always.Causal`),
      and no process received a message more times than events delivered it
      (`Lynx.Concurrent.Always.Counted`)

  There, each state a client carried is an event of its own history
  (`Lynx.Concurrent.Always.Client.clientCarried_occurs`), each message
  received was sent to it by an event of the sender's own history, which
  satisfied its guarantee (`Lynx.Concurrent.Always.received_from`), and of
  two events of one process, one came first
  (`Lynx.Concurrent.Always.Occurs.order`).

  How to state the guarantee depends on what processes rely on of the
  messages they receive:

    * when what a process may send depends only on its own history and the
      message, build the guarantee from a part for each process
      (`Lynx.Concurrent.Always.Guarantee.ofParts`, see below). In two-phase
      commit, the transaction manager announces an outcome only once its
      history justifies it, and a resource manager votes only for itself,
      whoever receives them

    * when it also depends on whom the message goes to, as a lock grants
      only the client that asked for it, a part cannot say so, as it sees the
      message but not its destination. State the guarantee's `holds` directly
      instead, by what each event delivers to whom
      (`Lynx.Concurrent.Event.delivering`), and what each process carries
      between its turns (`Guarantee.iterates`). The `ofParts` lemmas below
      do not apply to it, and `received_from` finds the send of a message
      received. See `examples/model_checker/mutex.exs`, whose server grants
      the lock only to one worker at a time

  Besides the guarantee, `of_traced`, `Server.Keeps` and `Client.Keeps` take
  an `ok` (a `Lynx.Concurrent.Allowed`): what each process may record and
  receive. Each callback may assume the messages it receives are allowed by
  `ok`, and each send must show its message is.
  `Lynx.Concurrent.Allowed.withoutSystem` allows every message except system
  messages, and a proof that relies on what servers receive, such as only
  casts naming a client, states a stricter one.

  That a message was sent before it was received does not say how many times
  it was received. When a kind of message repeats, such as an unlock a client
  sends once per turn, a proof counts them with `Counted`. A process's
  receipts are in its own history (`Lynx.Concurrent.Always.receivedCount_ownHistory`),
  and when the guarantees say only one process sends a kind of message, so
  are the deliveries (`Lynx.Concurrent.Always.deliveredCount_le_ownHistory`),
  or, summed, when only some processes do
  (`Lynx.Concurrent.Always.deliveredCount_le_ownHistories`).

  Counting at the last point of a run is not always enough. When a message
  names neither its sender nor what it answers, such as a release any
  client may send, a proof argues over the points of the run, by induction
  on the length of each point's history. Every earlier point is the end of
  a trace too (`Lynx.Concurrent.Trace.prefix`), and is counted
  (`Lynx.Concurrent.Trace.counted`), given the trace `of_traced` passes to
  the law's checks. At a point where a message other than an `EXIT` or
  `DOWN` was received, `Lynx.Concurrent.Always.received_delivered` finds,
  given causality, the earlier event that delivered it, and
  `Lynx.Concurrent.Always.delivered_by` the event of the sender's own
  history that sent it to that process, what its guarantee said there, and
  the sender's own history before it.

  A client whose state changes in the middle of a turn, before it sends
  what depends on the change, records it with `Lynx.Client.update/1`, so
  that `:always` and its guarantee see the state it now carries.

  The `lynx_traced` tactic steps through a callback: it evaluates its pure
  steps, follows each effect, and splits on what it matches, leaving what
  the guarantee says of each event, what the invariant says of each state
  returned, and calls of recursive functions, which lemmas about them handle,
  given after `using`.

  By default, `lynx_traced` knows the lemmas of `GenServer.call/3` with
  timeout `:infinity` and its reply (`Lynx.Concurrent.Always.call_returns`),
  of `GenServer.reply/2` (`Lynx.Concurrent.Always.reply_returns`), and
  reduces `GenServer.cast/2`, `choices`, `Lynx.Client.update/1`, and
  Erlang's process built-ins, down to the requests they make. It also
  reduces patterns, with the keys they read from maps, and Erlang's guard
  built-ins. Anything else the code calls,
  such as Elixir's `Process` functions or the program's own helpers, is
  given in its list, as with `simp`.
  Code followed by more code whose exceptions differ is judged with
  `Lynx.Concurrent.Always.Returns.bindWeaken`.

  ### What each process may assume

  The law's root is `[]`. Its servers are `[1]`, `[2]`, and so on, in the
  order of `:servers`, and its clients come after them, role by role: the
  `copy`-th instance of the `index`-th role, both counting from zero, is
  `[servers + index * instances + copy + 1]` (`Lynx.Servers.clientPids`). The
  root sends nothing.

  `Lynx.Concurrent.Always.Guarantee.ofParts` builds a guarantee from a
  function giving each pid its part, `none` for the root:
  `Lynx.Concurrent.Always.Part.server`, from the server's invariant and what
  it sends, and which records only states its invariant holds of, and
  `Lynx.Concurrent.Always.Part.client`, from the client's invariant, what it
  sends, and what the states it carries say.

  A part also says what the process's loop carries between its turns
  (`Lynx.Concurrent.Always.Guarantee.iterates`), from its invariant, so given
  the part a pid has:

    * `Guarantee.ofParts_server_iterates`, `Guarantee.ofParts_client_iterates`,
      `Guarantee.ofParts_server_neutral` and `Guarantee.ofParts_server_recorded`
      prove the fields of `Server.Keeps` and `Client.Keeps` about them

    * `Guarantee.ofParts_root` proves what `of_traced` requires of the root

    * `Guarantee.ofParts_send`, `Guarantee.ofParts_iterate` and
      `Guarantee.ofParts_record` give what the guarantee says of a send,
      a client's turn, and the state it ends with

  A server's invariant (`Lynx.Concurrent.Always.Server.Keeps`) holds of its
  own history and state:

    * `init/1` runs from an empty history, given the server's argument

    * `handle_call/3` and `handle_cast/2` run at the history whose last event
      receives the call or cast, with the invariant holding just before it

    * `handle_info/2` runs at a history the invariant holds at, with a message
      `ok` allows the server to receive, which is not necessarily received last,
      as a timeout or an action may give it

    * `handle_call/3` returns what `Lynx.Concurrent.Always.Server.CallReturn`
      holds of. For `{:reply, reply, state}`, the invariant holds of `state`
      at the history the callback returned at, and the reply is one the
      server may send (`Lynx.Concurrent.Always.ReplyOk`): from that history,
      extended only by events that deliver nothing
      (`Lynx.Concurrent.Always.Quietly`), such as the record of its state,
      the reply's event satisfies the guarantee and keeps the invariant. So
      the invariant must hold of the state the callback returns before the
      reply goes out. An invariant that counts the grants a server sent,
      for example, allows one more for the caller it is about to grant, as
      the mutex's `ServerInvariant` does for the holder

    * every event of the server that sends nothing of its own must keep the
      invariant (`Lynx.Concurrent.Always.RuntimeOnly`), and satisfy the
      guarantee unless it records the server's state. Those events include
      receiving any message, before a callback handles it, so an invariant
      about the messages a server received must also hold while some are
      not yet handled. They also include a monitor taken with a send
      (`Event.monitorSend`), which delivers a message but sends none of the
      server's own, so an invariant that counts what a server delivered
      counts only events that send, as `sendsMessage event &&
      event.delivering p target`, the way the mutex's `grants` does

    * a server that publishes records its state after `init/1` and each
      callback, and a record of a state the invariant holds of must satisfy
      the guarantee (`Server.Keeps.recorded`), so the guarantee may say
      what the states a server records are, as the law's `:always` reads them

    * a server that receives the system message `GenServer.stop` sends
      replies `{tag, :ok}` to any caller, which the guarantee must allow
      (`Server.Keeps.system`). Unless a client stops a server, give
      `of_traced` `Lynx.Concurrent.Allowed.withoutSystem` as its `ok`
      argument, and not `Lynx.Concurrent.Allowed.ofRecords`

  A client's invariant (`Lynx.Concurrent.Always.Client.Keeps`) holds at the
  start of each of its turns: `init/2` runs from an empty history and each turn
  of `c:Lynx.Client.turn/1` runs from a history and state the invariant holds of.
  The state the client ends with must also satisfy the guarantee.

  After a client's call, `GenServer.call/3` with timeout `:infinity`, the
  code goes on with the reply, and `lynx_traced` names what the call left in
  the client's history `lynx_returned`
  (`Lynx.Concurrent.Always.CallReplied`): the reply was received as
  `{tag, reply}` right after the client monitored the server and sent it
  the call tagged `tag`, and at most the demonitor followed. The mutex's
  workers count the grants they received from it
  (`examples/model_checker/mutex/postlude/MutexProof/Worker.lean`):

  ```lean
  theorem granted_call {server : Term} {history after : List Event}
      (replied : CallReplied pid server (.atom "$gen_call") (.atom "lock") history after (.tuple #[.atom "ok", .atom "ok"])) :
      released after pid = released history pid ∧ granted history pid < granted after pid := by
    obtain ⟨_, _, _, _, extra, -, rfl, quiet⟩ := replied _ rfl
    have none : extra.countP (Event.delivering (unlocking pid) [1]) = 0 :=
      List.countP_eq_zero.mpr fun event mem delivering => by
        obtain ⟨_, _, _, _, rfl⟩ := quiet event mem
        simp [Event.delivering] at delivering
    simp [released, granted, deliveredCount, receivedCount, List.countP_append, none,
      Event.delivering, Event.receiving, unlocking, granting]
    omega
  ```

  From what `Lynx.Concurrent.Always.of_traced` gives at a point of a run:

    * `Lynx.Concurrent.Always.holdsAlways_iff`,
      `Lynx.Concurrent.Always.carriedStates_clients`,
      `Lynx.Concurrent.Always.carriedEntries_eq`, and
      `Lynx.Concurrent.Always.clientPids_single` turn the law's check into
      one on the list of the states the clients last carried, whose pid and
      state `Lynx.Concurrent.Always.clientEntry_pid` and `clientEntry_state` read

    * `Lynx.Concurrent.Always.Client.clientCarried_occurs` and
      `Lynx.Concurrent.Always.Server.serverCarried_occurs` find the event of a
      process's own history that carried or recorded the state it last did,
      and, for guarantees built from parts,
      `Lynx.Concurrent.Always.Guarantee.ofParts_clientCarried` and
      `Lynx.Concurrent.Always.Guarantee.ofParts_serverCarried` give what its
      part says of that state there.
      `Lynx.Concurrent.Always.Client.clientCarried_last` also gives that no
      later event of the client's own history carried a state

    * `Lynx.Concurrent.Always.Guarantee.ofSends_received` finds, for a message
      received, the send in its sender's own history and what its guarantee
      said there. A proof usually starts from a process's history up to one
      of its events (`occurs`, an `Occurs`), which received a message
      (`ReceivedIn`). It finds the receive in that process's own history, and
      `ofSends_received`, given the validity and causality `of_traced`
      gives and that the runtime did not make the message (`plain`, a
      `¬RuntimeMade`), finds its send:

      ```lean
      obtain ⟨sender, mem⟩ := received               -- ReceivedIn self message before
      obtain ⟨_, earlier, _⟩ := occurs.earlier mem   -- the receive occurs earlier
      obtain ⟨source, event, before', sentAt, sent, said⟩ :=
        Guarantee.ofSends_received valid causal earlier plain
      ```

      where `said` is what the sender's part allows it to send, which is
      `∃ part, parts source = some part ∧ part.sends before' message` for a
      guarantee `Guarantee.ofParts parts`

    * `Lynx.Concurrent.Always.Sends.unique` gives an event's single message,
      so that an event cannot send two messages a guarantee tells apart

    * `List.Nodup.mem_of_subset` gives that distinct members, as many as
      there are, are all of them, as when a server counted every client

  ### Assembling the proof

  The law's run is a definition of the test module, `«name:server/2»`, which
  takes the dispatcher, the law's variables, if any, and the turns and the
  instances.

  Often a postlude that imports the test module, such as `Elixir.MyTest`,
  states the law about the run and proves it in four parts: the guarantee,
  what each server keeps, what each client keeps, and what holds at a
  point of a run.

  The excerpts below come from the postlude of
  `examples/model_checker/two_phase_commit.exs`. Its guarantee gives the
  transaction manager, `[1]`, a server part, and each resource manager a
  client part, whose invariant also says what the states it carries mean:

  ```lean
  def parts (n : Nat) (p : PID) : Option Part :=
    if p = tm then some (.server (allowed n) tm (TMInvariant n) (sends n tm))
    else if p ∈ voters n then some (.client (RMInvariant p) (sends n p) (RMInvariant p))
    else none

  abbrev guarantee (n : Nat) : Guarantee := .ofParts (parts n)
  ```

  Each server keeps its invariant, with the fields its part determines
  proven by the `ofParts` lemmas, and each callback stepped through with
  `lynx_traced` (in `handleCast` and `handleInfo`, not shown):

  ```lean
  theorem server_keeps (d : Dispatcher) (n : Nat) :
      Server.Keeps (allowed n) (guarantee n) tm («consistent_any:server:tm/0» d) (.integer n)
        (TMInvariant n) where
    init := by
      -- The timer sends the atom :abort. It announces no outcome.
      change Returns _ _ _ _ _ _ («init/1» d (.integer n))
      unfold «init/1»
      lynx_traced [Elixir.Process.«send_after/3», Elixir.Process.«send_after/4»]
      · rintro _ _ ⟨_, rfl⟩
        trivial
      · refine (Guarantee.ofSends_uncarried rfl).mpr fun message sent _ => (Guarantee.ofParts_sends parts_tm).mpr ?_
        obtain ⟨_, _, _, rfl⟩ := sends_request.mp sent
        trivial
      · exact TMInvariant.collecting [] (by simp) (by simp) (by simp)
          (by simp [Request.messages, outcome])
    allowed _ _ _ := trivial
    replies := by
      rintro _ _ _ _ (⟨_, call⟩ | ⟨_, system⟩)
      · exact False.elim call
      · exact False.elim system
    neutral := Guarantee.ofParts_server_neutral parts_tm
    recorded := Guarantee.ofParts_server_recorded parts_tm
    stable _ _ _ inv runtime :=
      inv.cons fun _ sent => absurd (runtime.runtimeMade sent) (by simp [RuntimeMade, outcome, Table.transfer])
    carries := Guarantee.ofParts_server_iterates parts_tm
    system _ _ _ _ _ received := False.elim received
    cast := by
      intro callback found request state history sender inv received
      cases found
      obtain ⟨p, mem, rfl⟩ := received
      exact handleCast d p mem sender inv
    info := by
      intro callback found message state history inv _
      cases found
      exact handleInfo d message inv
  ```

  and the law follows from them by `of_traced`, given the arguments of the
  law's run, which publishes the states its processes carry (`true`), where
  `client_keeps` is
  each resource manager's `Client.Keeps`, and `voter` shows that the pid of
  the `copy`-th client is a voter's:

  ```lean
  theorem always_consistent (d : Dispatcher) (turns : Term) (n : Nat) :
      Servers.always [.atom "tm"] [.atom "rms"] n [fun servers clients => «consistent_any:always/2» servers clients]
        («consistent_any:server/2» d turns (.integer n)) := by
    unfold «consistent_any:server/2»
    refine of_traced (ok := allowed n) (g := guarantee n) (Guarantee.ofParts_root parts_root) d _ _ _ n true
      (fun index server found tag parent ancestors => ?_) (fun position role found copy below started => ?_)
      fun _ _ valid causal _ => holds valid causal
    · cases index with
      | zero => cases found; exact Server.traced (server_keeps d n) d _ [] tag parent ancestors
      | succ => simp at found
    · cases position with
      | zero =>
        cases found
        exact Client.traced (client_keeps d (voter (by simp; omega) (by simp; omega)) started) _
      | succ => simp at found
  ```

  whose law's proof is `exact TwoPhaseCommit.always_consistent _ turns instances`.

  `lynx_traced` turns comparisons of integers, such as a guard on a list's
  length, into comparisons of Lean integers, and equalities of other terms
  into comparisons returning `.eq` (`Lynx.Term.equal_eq_decide`). A choice,
  with `Lynx.Client.choose/1` or `choices`, goes on with each value of its
  domain, which the code after it may rely on, and may resume with or without
  its request in the history, so that code is judged once from each history.

  ## Debugging failed proofs

  For laws without arguments, `first | (proof) | lynx_counterexample` helps
  diagnose why a proof fails:

    1. It runs the law at small bounds and reports a schedule if a server
       records a state that violates its invariant.

    2. Otherwise, it replays messages each server received against states it
       waited in and reports any message that breaks an invariant from a valid
       state. Because both the state and message occurred in real runs, neither
       `Invariably.root` nor `Invariably.of_receives` can prove the law with
       any invariant: either the law fails at larger bounds, or it holds only
       because of message ordering across clients, which those theorems cannot
       capture.

    3. If neither check finds a counterexample, it lists the remaining
       possibilities: an error in the proof itself, an unreachable state that a
       stronger invariant must exclude, an unsent message that the proof must
       handle or forbid, or a failure that only appears at larger bounds.

  For a law that states `:always`, it runs the law at the same small bounds
  and reports a schedule that reaches a point where `:always` does not hold
  of the states the servers and clients last carried.

  ## Executable definition

  Like `law/2`, `unbounded_server_law/2` also defines a public function
  `name/n`, though it currently raises instead of emulating a run.
  '''
  defmacro unbounded_server_law(call, opts) do
    if not Keyword.keyword?(opts) do
      compile_error!(__CALLER__, "law options must be a keyword list")
    end

    for key <- Keyword.keys(opts), key not in @unbounded_law_options do
      compile_error!(__CALLER__, "unknown unbounded server law option #{inspect(key)}")
    end

    {law, data, definition} = server_law_definition(__CALLER__, call, opts)

    law_quote(law, data, definition)
  end

  @law_options [
    :servers,
    :clients,
    :turns,
    :instances,
    :fairness,
    :invariants,
    :always,
    :eventually_always,
    :infinitely_often,
    :history
  ]

  defp server_law_definition(env, call, opts) do
    {name, args, params} = law_call(env, call)

    # Whether a law states a property depends on its turns, which are evaluated
    # in the module body, so the translator checks it.
    {expected, reaches?, proof} = law_options(env, opts, @law_options, false)

    for param <- [:state, :history, :servers, :clients, :instances, :lynx_turns, :lynx_instances],
        param in params do
      compile_error!(env, "server law arguments cannot be named #{param}")
    end

    # Each invariant, and what the law states each server settles into or
    # returns to, reads a server's state as `state`, validated against the
    # servers as the law is encoded. A server may be given several of each.
    predicates =
      for key <- [:invariants, :eventually_always, :infinitely_often] do
        predicates = Keyword.get(opts, key, [])

        if not Keyword.keyword?(predicates) do
          compile_error!(
            env,
            "server law #{inspect(key)} must be a keyword list from server names to properties"
          )
        end

        {key, predicates}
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

    requires_name = :"#{name}:requires"
    # The helper of the property: `name:ensures`, or `name:reaches` for a law
    # that some run reaches.
    property_name = if reaches?, do: :"#{name}:reaches", else: :"#{name}:ensures"

    executable_message =
      "server law #{name}/#{length(args)} cannot be evaluated: server laws are only verified by Lynx"

    law =
      Map.new(entries, fn {key, helper, _} -> {key, helper} end)
      |> Map.put(:name, {name, Enum.map(params, &Lynx.var/1)})

    # Each predicate is a helper, `name:invariants:server`,
    # `name:eventually_always:server` or `name:infinitely_often:server`, which
    # the law names by server. A server given several times in an option has
    # one for each, `name:infinitely_often#1:server` and so on, in order, which
    # no server's name gives, as a `:` follows the kind of the others.
    {predicates, law} =
      Enum.flat_map_reduce(predicates, law, fn {key, predicates}, law ->
        kind = Atom.to_string(key)
        counts = Enum.frequencies_by(predicates, &elem(&1, 0))

        {helpers, _} =
          Enum.map_reduce(predicates, %{}, fn {server, expression}, seen ->
            seen = Map.update(seen, server, 1, &(&1 + 1))

            helper =
              if counts[server] == 1,
                do: :"#{name}:#{kind}:#{server}",
                else: :"#{name}:#{kind}##{seen[server]}:#{server}"

            {{server, helper, expression}, seen}
          end)

        law =
          if helpers == [],
            do: law,
            else: Map.put(law, key, for({server, helper, _} <- helpers, do: {server, helper}))

        {helpers, law}
      end)

    law = if Keyword.get(opts, :history) == true, do: Map.put(law, :history, true), else: law

    # What the law states holds at every point of every run, over the states
    # the servers and clients last carried, as `:ensures` reads them.
    always_name = :"#{name}:always"
    law = if Keyword.has_key?(opts, :always), do: Map.put(law, :always, always_name), else: law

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

    predicate_helpers =
      for {_server, helper, expression} <- predicates do
        # A predicate of a law that keeps no histories is given `history` out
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

    {servers, clients} = {{:servers, [generated: true], nil}, {:clients, [generated: true], nil}}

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

    always =
      if Keyword.has_key?(opts, :always) do
        quote generated: true do
          @doc false
          def unquote(always_name)(
                unquote_splicing(helper_args),
                unquote({:servers, [generated: true], nil}),
                unquote({:clients, [generated: true], nil})
              ),
              do: unquote(Keyword.fetch!(opts, :always))
        end
      end

    # The servers, clients and collector also read the instances of each
    # role, as `instances`.
    instances = {:instances, [generated: true], nil}

    definition =
      quote generated: true do
        unquote(requires)
        unquote_splicing(predicate_helpers)
        unquote(ensures)
        unquote(always)

        unquote_splicing(
          for {_, helper, expression} <- entries do
            quote generated: true do
              @doc false
              def unquote(helper)(unquote_splicing(helper_args), unquote(instances)),
                do: unquote(expression)
            end
          end
        )

        def unquote(name)(unquote_splicing(helper_args)) do
          raise RuntimeError, unquote(executable_message)
        end
      end

    {law, Keyword.take(opts, [:trust, :turns, :instances, :fairness]), definition}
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
  `Elixir.MyTest`, which also defines the runs of its server laws and the
  callbacks they give their servers and clients (see "Assembling the proof"),
  and `Erlang.program` for its function table, so they can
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
    # They read the instances of each role as a variable of their own.
    vars = vars ++ [Lynx.var(:lynx_instances)]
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
