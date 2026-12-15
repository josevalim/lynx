defmodule Lynx.ServersTest.Counter do
  # Replies to each bump with its count, and increments it.
  use Lynx.Recorder
  use GenServer

  def init(count), do: {:ok, count}

  def handle_call(:bump, _from, count), do: {:reply, count, count + 1}
end

defmodule Lynx.ServersTest.Flipper do
  # Replies to each bump with its state, and flips it.
  use Lynx.Recorder
  use GenServer

  def init(state), do: {:ok, state}

  def handle_call(:bump, _from, state), do: {:reply, state, not state}
end

defmodule Lynx.ServersTest.Parity do
  # Collects the parity of a flipper's bumps, from the state it started with.
  use Lynx.Recorder
  use Lynx.Collector

  def init(start), do: start
  def collect({:call, :bump, _reply, _from}, parity), do: not parity
  def collect(_event, parity), do: parity
end

defmodule Lynx.ServersTest.TimingFlipper do
  # A flipper that also starts a timer on each bump and cancels it without
  # asking what was left, so it may still tick. It traps exits, so it stops
  # once the process that started it ends, even normally.
  use Lynx.Recorder
  use GenServer

  def init(state) do
    Process.flag(:trap_exit, true)
    {:ok, state}
  end

  def handle_call(:bump, _from, state) do
    timer = Process.send_after(self(), :tick, 1000)
    :ok = Process.cancel_timer(timer, info: false)
    {:reply, state, not state}
  end

  def handle_info(:tick, state), do: {:noreply, state}
end

defmodule Lynx.ServersTest.Bumper do
  # Bumps the counter on each turn.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: counter

  def turn(counter) do
    _ = GenServer.call(counter, :bump, :infinity)
    {:ok, counter}
  end
end

defmodule Lynx.ServersTest.CallingBumper do
  # Bumps the counter through a function value on each turn.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: counter

  def turn(counter) do
    :lists.foreach(fn message -> GenServer.call(counter, message, :infinity) end, [:bump])
    {:ok, counter}
  end
end

defmodule Lynx.ServersTest.CheckingBumper do
  # Bumps the counter through a function value on each turn, after checking
  # by name, from its process and from pure code, that atoms are atoms. On its
  # first turn it starts a flipper of its own, which cancels timers, bumps it
  # on its next two turns, and stops it on the one after.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, module), do: {counter, module, nil, 0}

  def turn({counter, module, nil, bumps}) do
    {:ok, own} = GenServer.start_link(Lynx.ServersTest.TimingFlipper, true)
    {:ok, {counter, module, own, bumps}}
  end

  def turn({counter, module, own, bumps} = state) do
    true = apply(module, :is_atom, [:w]) and function_exported?(module, :is_atom, 1)
    true = atoms?(module)
    :lists.foreach(fn message -> GenServer.call(counter, message, :infinity) end, [:bump])

    cond do
      bumps < 2 ->
        true = is_boolean(GenServer.call(own, :bump, :infinity))
        {:ok, {counter, module, own, bumps + 1}}

      bumps == 2 ->
        :ok = GenServer.stop(own)
        {:ok, {counter, module, own, bumps + 1}}

      true ->
        {:ok, state}
    end
  end

  defp atoms?(module) do
    check = :erlang.make_fun(module, :is_atom, 1)

    check.(:x) and apply(module, :is_atom, [:y]) and :erlang.module_loaded(module) and
      :erlang.apply(check, [:z])
  end
end

defmodule Lynx.ServersTest.NamingBumper do
  # Bumps the counter twice on each turn, calling `GenServer.call/3` by name.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, module), do: {counter, module}

  def turn({counter, module} = state) do
    true = function_exported?(module, :call, 3) and :erlang.module_loaded(module)
    call = :erlang.make_fun(module, :call, 3)
    _ = :erlang.apply(call, [counter, :bump, :infinity])
    _ = apply(module, :call, [counter, :bump, :infinity])
    {:ok, state}
  end
end

defmodule Lynx.ServersTest.ChoosingBumper do
  # On each turn, skips the counter, bumps it through a function value, or
  # stops with `:done`, counting its bumps. It bumps at most once: its third
  # clause never holds within a turn, and raises if a law ever runs it.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: %{counter: counter, bumps: 0}

  def turn(%{counter: counter, bumps: bumps} = state) do
    choices do
      :skip ->
        {:ok, state}

      :bump when bumps == 0 ->
        :lists.foreach(fn message -> GenServer.call(counter, message, :infinity) end, [:bump])
        {:ok, %{state | bumps: bumps + 1}}

      :again when bumps > 0 ->
        :erlang.error(:condition_does_not_hold)

      :stop ->
        {:stop, :done, state}
    end
  end
end

defmodule Lynx.ServersTest.SeeingBumper do
  # Bumps the counter on each turn, keeping the count it was given last.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: %{counter: counter, seen: nil}

  def turn(%{counter: counter} = state) do
    seen = GenServer.call(counter, :bump, :infinity)
    {:ok, %{state | seen: seen}}
  end
end

defmodule Lynx.ServersTest.CountingBumper do
  # Bumps the counter once on each turn, or once or twice by choice when its
  # argument's `most` is 2.
  use Lynx.Recorder
  use Lynx.Client

  defstruct [:most]

  def init(%{counter: counter}, %__MODULE__{most: most}), do: {counter, most}

  def turn({counter, most} = state) do
    times = if most == 2, do: choose(1..2), else: 1
    _ = GenServer.call(counter, :bump, :infinity)
    if times == 2, do: GenServer.call(counter, :bump, :infinity)
    {:ok, state}
  end
end

defmodule Lynx.ServersTest.Pairing do
  # Defers its first caller until a second one arrives, then replies to both.
  use Lynx.Recorder
  use GenServer

  def init(nil), do: {:ok, nil}

  def handle_call(:pair, from, nil), do: {:noreply, from}

  def handle_call(:pair, _from, waiting) do
    GenServer.reply(waiting, :paired)
    {:reply, :paired, nil}
  end

  def handle_cast({:paired, _pid}, waiting), do: {:noreply, waiting}
end

defmodule Lynx.ServersTest.Pending do
  # Collects the callers a server deferred and has not replied to yet,
  # starting from the list given.
  use Lynx.Recorder
  use Lynx.Collector

  def init(pending), do: pending

  def collect({:noreply_call, _request, from}, pending), do: [from | pending]
  def collect({:reply, from, _reply}, pending), do: :lists.delete(from, pending)
  def collect(_event, pending), do: pending
end

defmodule Lynx.ServersTest.Pairer do
  # Asks to be paired once, then says so, signed.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{pairing: pairing}, _arg), do: pairing

  def turn(pairing) do
    :paired = GenServer.call(pairing, :pair, :infinity)
    GenServer.cast(pairing, {:paired, self()})
    {:ok, pairing}
  end
end

defmodule Lynx.ServersTest.StackLock do
  # A lock granted to one caller at a time, the latest to ask for it first.
  use Lynx.Recorder
  use GenServer

  def init(:ok), do: {:ok, {nil, []}}

  def handle_call(:lock, from, {nil, []}), do: {:reply, :ok, {from, []}}
  def handle_call(:lock, from, {holder, waiting}), do: {:noreply, {holder, [from | waiting]}}
  def handle_call(:unlock, _from, {_, []}), do: {:reply, :ok, {nil, []}}

  def handle_call(:unlock, _from, {_, [next | rest]}) do
    GenServer.reply(next, :ok)
    {:reply, :ok, {next, rest}}
  end
end

defmodule Lynx.ServersTest.Grants do
  # Collects the parity of the times a lock was granted, from the one given.
  use Lynx.Recorder
  use Lynx.Collector

  def init(parity), do: parity
  def collect({:call, :lock, :ok, _from}, parity), do: 1 - parity
  def collect({:reply, _from, :ok}, parity), do: 1 - parity
  def collect(_event, parity), do: parity
end

defmodule Lynx.ServersTest.Locker do
  # Takes and releases the lock on each turn, and never stops on its own.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{lock: lock}, _arg), do: lock

  def turn(lock) do
    :ok = GenServer.call(lock, :lock, :infinity)
    :ok = GenServer.call(lock, :unlock, :infinity)
    {:ok, lock}
  end
end

defmodule Lynx.ServersTest.Stall do
  # Holds one item, which a buyer reserves until it confirms it. Given `true`,
  # it monitors the buyer, so the item goes back on the shelf once the buyer
  # ends without confirming. Otherwise the item stays reserved forever.
  use Lynx.Recorder
  use GenServer

  def init(monitors?), do: {:ok, {monitors?, :shelf}}

  def handle_call(:reserve, {buyer, _tag}, {true, :shelf}),
    do: {:reply, :ok, {true, {:reserved, Process.monitor(buyer)}}}

  def handle_call(:reserve, _from, {false, :shelf}), do: {:reply, :ok, {false, {:reserved, nil}}}
  def handle_call(:reserve, _from, state), do: {:reply, :sold_out, state}

  def handle_call(:confirm, _from, {monitors?, {:reserved, ref}}) do
    if monitors?, do: Process.demonitor(ref, [:flush])
    {:reply, :ok, {monitors?, :sold}}
  end

  def handle_info({:DOWN, ref, :process, _, _}, {true, {:reserved, ref}}),
    do: {:noreply, {true, :shelf}}
end

defmodule Lynx.ServersTest.StallBuyer do
  # Reserves the item on each turn, then confirms it or ends without confirming.
  # Given `:keeps`, it keeps the item it reserves instead, and does nothing on
  # every turn after.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{stall: stall}, arg), do: {stall, arg}

  def turn({_stall, :kept} = state), do: {:ok, state}

  def turn({stall, arg} = state) do
    case GenServer.call(stall, :reserve, :infinity) do
      :ok when arg == :keeps ->
        {:ok, {stall, :kept}}

      :ok ->
        choices do
          :confirms ->
            :ok = GenServer.call(stall, :confirm, :infinity)
            {:ok, state}

          :leaves ->
            {:stop, :normal, state}
        end

      :sold_out ->
        {:ok, state}
    end
  end
end

defmodule Lynx.ServersTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Lynx.ServersTest.{
    Bumper,
    CallingBumper,
    CheckingBumper,
    ChoosingBumper,
    Counter,
    CountingBumper,
    Flipper,
    NamingBumper,
    Pairer,
    Pairing,
    Parity,
    Pending,
    SeeingBumper
  }

  # Granted to the latest first, two lockers may take the lock in turn forever
  # while the third waits, though no run deadlocks, which `lynx_counterexample`
  # reports. With `fairness: false`, the law states only that every run is
  # safe, which holds. A single locker leaves the lock free again and again,
  # but two may hand it to each other forever, so it is never free again,
  # which the last of its `infinitely_often` predicates states. Yet each of
  # the two keeps being granted it, at even and at odd grants, which its
  # other two predicates state each apart, as they do not hold at once, and
  # its several invariants and `eventually_always` predicates hold together.
  test "clients may starve, and a lock never be free again, in a fair run over any number of turns" do
    defmodule Starving do
      use ExUnit.Case, register: false
      use Lynx.Case

      alias Lynx.ServersTest.{Grants, Locker, StackLock}

      laws "stack progress" do
        server_law stack_serves_all,
          servers: [lock: {StackLock, :ok}],
          clients: [lockers: {Locker, nil}],
          bound: [turns: :infinity, instances: 3],
          trust: :native,
          proof: ~LEAN"""
          lynx_counterexample
          """

        server_law stack_is_safe,
          servers: [lock: {StackLock, :ok}],
          clients: [lockers: {Locker, nil}],
          bound: [turns: :infinity, instances: 3, fairness: false],
          trust: :native,
          proof: ~LEAN"""
          lynx_check
          """

        server_law stack_is_free_again,
          servers: [lock: {StackLock, :ok}],
          clients: [lockers: {Locker, nil}],
          bound: [turns: :infinity, instances: 1],
          infinitely_often: [lock: elem(state, 0) == nil],
          trust: :native,
          proof: ~LEAN"""
          lynx_check
          """

        server_law handed_stack_is_free_again,
          servers: [lock: {StackLock, :ok}],
          clients: [lockers: {Locker, nil}],
          bound: [turns: :infinity, instances: 2],
          history: {Grants, 0},
          invariants: [lock: is_tuple(state), lock: is_list(elem(state, 1))],
          eventually_always: [lock: history in [0, 1], lock: is_tuple(state)],
          infinitely_often: [
            lock: elem(state, 0) == nil or history == 0,
            lock: elem(state, 0) == nil or history == 1,
            lock: elem(state, 0) == nil
          ],
          trust: :native,
          proof: ~LEAN"""
          lynx_counterexample
          """
      end
    end

    assert %ExUnit.MultiError{
             errors: [
               {:error, %ExUnit.AssertionError{message: message}, _},
               {:error, %ExUnit.AssertionError{message: handed}, _}
             ]
           } = assert_raise(ExUnit.MultiError, fn -> Starving."laws stack progress"(%{}) end)

    assert message =~ "proof for law stack_serves_all() failed"
    assert message =~ ~r"found that client <0\.[234]> may wait forever in a fair run"

    assert message =~
             ~r"stays forever among \d+ configurations, .* A loop through all of them, .*:\n  1\. "s

    assert handed =~ "proof for law handed_stack_is_free_again() failed"

    assert handed =~
             ~r"found a fair run in which server <0\.1> is never again in a state its law's `infinitely_often` predicate 3 of 3 accepts.*A loop through all of them, .*:\n  1\. "s
  end

  # A stall that does not monitor its buyer keeps its item reserved forever
  # once the buyer leaves without confirming, and the run ends there, which
  # `lynx_counterexample` reports. Monitoring its buyer, the item is
  # eventually on the shelf or sold for good. Unless the buyer keeps the
  # item and runs forever, which `lynx_counterexample` reports too.
  test "servers' states may never settle in a run over any number of turns" do
    defmodule Unsettled do
      use ExUnit.Case, register: false
      use Lynx.Case

      alias Lynx.ServersTest.{Stall, StallBuyer}

      laws "stall settles" do
        server_law unmonitored_stall_settles,
          servers: [stall: {Stall, false}],
          clients: [buyer: {StallBuyer, nil}],
          bound: [turns: :infinity, instances: 1],
          eventually_always: [stall: elem(state, 1) in [:shelf, :sold]],
          trust: :native,
          proof: ~LEAN"""
          lynx_counterexample
          """

        server_law monitored_stall_settles,
          servers: [stall: {Stall, true}],
          clients: [buyer: {StallBuyer, nil}],
          bound: [turns: :infinity, instances: 1],
          eventually_always: [stall: elem(state, 1) in [:shelf, :sold]],
          trust: :native,
          proof: ~LEAN"""
          lynx_check
          """

        server_law kept_stall_settles,
          servers: [stall: {Stall, true}],
          clients: [keeper: {StallBuyer, :keeps}],
          bound: [turns: :infinity, instances: 1],
          eventually_always: [stall: elem(state, 1) in [:shelf, :sold]],
          trust: :native,
          proof: ~LEAN"""
          lynx_counterexample
          """
      end
    end

    assert %ExUnit.MultiError{
             errors: [
               {:error, %ExUnit.AssertionError{message: ending}, _},
               {:error, %ExUnit.AssertionError{message: kept}, _}
             ]
           } = assert_raise(ExUnit.MultiError, fn -> Unsettled."laws stall settles"(%{}) end)

    assert ending =~ "proof for law unmonitored_stall_settles() failed"

    assert ending =~
             ~r"A run of the law can go no further with server <0\.1> in the state \{false, \{reserved, nil\}\}, which .*:\n  1\. "s

    assert kept =~ "proof for law kept_stall_settles() failed"

    assert kept =~
             ~r"found a fair run in which server <0\.1> is again and again in the state \{true, \{reserved, .*A loop through all of them, .*:\n  1\. "s
  end

  test "server laws are not evaluated on the BEAM" do
    assert_raise RuntimeError, ~r"server law bumps_count/1 cannot be evaluated", fn ->
      bumps_count(nil)
    end
  end

  # The counter's count is the number of bumps its clients made, counted by
  # applying a function value of a program whose function values may call
  # the counter.
  def counted?([%{state: count}], bumpers),
    do: count == :lists.foldl(fn %{state: %{bumps: bumps}}, sum -> bumps + sum end, 0, bumpers)

  # Every count a client was given is below the counter's.
  def behind?([%{state: count}], bumpers), do: seen_below?(count, bumpers)

  defp seen_below?(_count, []), do: true
  defp seen_below?(count, [%{state: %{seen: nil}} | bumpers]), do: seen_below?(count, bumpers)

  defp seen_below?(count, [%{state: %{seen: seen}} | bumpers]),
    do: seen < count and seen_below?(count, bumpers)

  # Servers that defer their replies with `GenServer.reply/2` are verified in
  # examples/model_checker/lock.exs, too costly to run here.
  laws "counter" do
    # Tests: `ensures:` reading `servers` and `clients` at the end of every run, servers
    # recording their states, `Lynx.Client.choices/1` (the count
    # matches the bumps whichever way each client chooses, including
    # stopping), a check applying function values, and the kernel
    # (`lynx_check` without `trust: :native`) leaving unknown a law argument the clients receive but
    # never read.
    server_law bumps_count(argument),
      servers: [counter: {Counter, 0}],
      clients: [bumpers: {ChoosingBumper, argument}],
      bound: [turns: 1, instances: 2],
      ensures: counted?(servers.counter, clients.bumpers),
      proof: ~LEAN"""
      lynx_check
      """

    # Tests: `invariants:`, `ensures:` with a recursive helper, `trust: :native`
    # checked in compiled code, and `lynx_counterexample` on a law that holds.
    # The kernel checks of invariants are in Lean/LynxTest/Servers.lean.
    server_law clients_see_behind,
      servers: [counter: {Counter, 0}],
      clients: [bumpers: {SeeingBumper, nil}],
      bound: [turns: 1, instances: 2],
      invariants: [counter: is_integer(state) and state >= 0],
      ensures: behind?(servers.counter, clients.bumpers),
      trust: :native,
      proof: ~LEAN"""
      lynx_counterexample
      lynx_check
      """

    # Tests: `reaches:` with `lynx_check` and `Lynx.Client.choices/1`
    # exploring every clause: each client's first clause skips, so reaching a
    # run where the second one bumped needs its other clause.
    server_law bumpers_may_bump,
      servers: [counter: {Counter, 0}],
      clients: [bumpers: {ChoosingBumper, nil}],
      bound: [turns: 1, instances: 2],
      reaches: match?([_, %{state: %{bumps: 1}}], clients.bumpers),
      proof: ~LEAN"""
      lynx_check
      """

    # Tests: a law whose property reads neither `servers` nor `clients`, so no
    # server records its states, `Lynx.Client.choose/1` on a range, and a law argument the
    # clients receive in a struct and branch on, which the proof takes from
    # `requires:` case by case.
    server_law bumpers_may_finish(most),
      requires: most in [1, 2],
      servers: [counter: {Counter, 0}],
      clients: [bumpers: {CountingBumper, %CountingBumper{most: most}}],
      bound: [turns: 1, instances: 2],
      reaches: true,
      proof: ~LEAN"""
      have : most = .integer 1 ∨ most = .integer 2 := by
        simpa [«bumpers_may_finish:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
          using requires
      rcases this with rfl | rfl <;> lynx_check
      """

    # Tests: `bound: :infinity`, proven for any number of clients, each taking
    # any number of turns, and any call depth, from any start that
    # `requires:` admits.
    server_law counter_counts(start),
      requires: is_integer(start) and start >= 0,
      servers: [counter: {Counter, start}],
      clients: [bumpers: {Bumper, nil}],
      bound: :infinity,
      invariants: [counter: is_integer(state) and state >= 0],
      proof: ~LEAN"""
      intro depth turns instances
      have counted : ∀ state, «counter_counts:invariants:counter/3» start state .nil = .ok Lynx.Term.true ↔
          ∃ count : Int, 0 ≤ count ∧ state = .integer count := by
        intro state
        cases state <;> simp [«counter_counts:invariants:counter/3», Lynx.Except.andAlso, Lynx.Term.true]
      have started : ∃ count : Int, 0 ≤ count ∧ start = .integer count := by
        cases start <;> simp_all [«counter_counts:requires/1», Erlang.erlang.«is_integer/1»,
          Lynx.Except.andAlso, Lynx.Term.true]
      refine Lynx.Concurrent.Invariably.of_allowed _ _ _ _ _ _
        (.ofRecords (Lynx.Concurrent.Invariably.serversOk _) (Lynx.Concurrent.Invariably.serversCarry _))
        (fun _ _ => id) (.single (invariant := fun state => «counter_counts:invariants:counter/3» start state .nil = _)
          { allowed := fun _ holds => Lynx.Concurrent.Invariably.serversOk_self (index := 0) rfl holds
            replies := fun _ _ _ _ _ => trivial
            call := fun _ found request caller state holds _ => ?_ }
          (Lynx.Concurrent.Invariably.serversCarry_carries (index := 0) rfl) (.ok ?_))
        (fun _ _ => ⟨trivial, trivial⟩) .any
      · cases found
        obtain ⟨count, nonnegative, rfl⟩ := (counted state).mp holds
        dsimp only
        unfold Elixir.Lynx.ServersTest.Counter.«handle_call/3»
        split
        · simp only [Erlang.erlang.«+/2», Lynx.Result.ofExcept, bind, Except.bind, pure, Except.pure]
          exact .ok ⟨trivial, (counted _).mpr ⟨count + 1, by omega, rfl⟩⟩
        · exact .error fun _ found => by cases found
      · exact (counted _).mpr started
      """

    # Tests: a law over no arguments under `bound: :infinity`, and an
    # invariant applying a function
    # value that applies another, in a program whose function values may call
    # the counter, so it holds only from a call depth of its own.
    server_law counter_stays_integer,
      servers: [counter: {Counter, 0}],
      clients: [bumpers: {CallingBumper, nil}],
      bound: :infinity,
      invariants: [counter: :lists.all(fn x -> :lists.all(&is_integer/1, [x]) end, [state])],
      proof: ~LEAN"""
      have integer : ∀ n : Int, ∃ d : Nat, Lynx.apply «counter_stays_integer:invariants:counter/2»
          Erlang.program.fun_table d (.integer n) .nil = Lynx.Result.ok Lynx.Term.true :=
        fun n => ⟨2, by rfl⟩
      have other : ∀ (state : Lynx.Term) (d : Nat), (∀ n : Int, state ≠ .integer n) →
          Lynx.apply «counter_stays_integer:invariants:counter/2» Erlang.program.fun_table d
            state .nil ≠ Lynx.Result.ok Lynx.Term.true := by
        intro state d notInteger
        cases d with
        | zero => intro holds; cases holds
        | succ d =>
          cases state <;> first
            | exact absurd rfl (notInteger _)
            | simp [«counter_stays_integer:invariants:counter/2», Erlang.lists.«all/2»,
                «-counter_stays_integer:invariants:counter/2-fun-0-/1», «erlang:is_integer/1»,
                Erlang.erlang.«is_function/2», Erlang.erlang.«is_integer/1», Lynx.Result.ofExcept,
                Lynx.Result.tryWith, Lynx.Result.handle, Lynx.Result.bind]
      have integers : ∀ state, (∃ d : Nat, Lynx.apply «counter_stays_integer:invariants:counter/2»
          Erlang.program.fun_table d state .nil = Lynx.Result.ok Lynx.Term.true) ↔
          ∃ n : Int, state = .integer n := by
        intro state
        refine ⟨fun ⟨d, holds⟩ => ?_, fun ⟨n, same⟩ => same ▸ integer n⟩
        cases state <;> first
          | exact ⟨_, rfl⟩
          | exact absurd holds (other _ d fun _ same => by cases same)
      intro depth turns instances
      refine Lynx.Concurrent.Invariably.of_allowed _ _ _ _ _ _
        (.ofRecords (Lynx.Concurrent.Invariably.serversOk _) (Lynx.Concurrent.Invariably.serversCarry _))
        (fun _ _ => id) (.single (invariant := fun state => ∃ d : Nat,
            Lynx.apply «counter_stays_integer:invariants:counter/2» Erlang.program.fun_table d
              state .nil = _)
          { allowed := fun _ holds => Lynx.Concurrent.Invariably.serversOk_self (index := 0) rfl holds
            replies := fun _ _ _ _ _ => trivial
            call := fun _ found request caller state holds _ => ?_ }
          (Lynx.Concurrent.Invariably.serversCarry_carries (index := 0) rfl) (.ok ?_))
        (fun _ _ => ⟨trivial, trivial⟩) .any
      · cases found
        obtain ⟨n, rfl⟩ := (integers state).mp holds
        dsimp only
        unfold Elixir.Lynx.ServersTest.Counter.«handle_call/3»
        split
        · simp only [Erlang.erlang.«+/2», Lynx.Result.ofExcept, bind, Except.bind, pure, Except.pure]
          exact .ok ⟨trivial, (integers _).mpr ⟨n + 1, rfl⟩⟩
        · exact .error fun _ found => by cases found
      · exact (integers _).mpr ⟨0, rfl⟩
      """
  end

  laws "flipper" do
    # Tests: `bound: [turns: :infinity, instances: n]`, proven by the closure
    # search for any number of turns, with a server invariant the closure
    # relates to its renamings, with clients calling function values
    # and calling by name, from their process (`apply/3`,
    # `function_exported?/3`) and from pure code (`make_fun/3`, `apply/2`,
    # `apply/3`, `module_loaded/1`), so the program's function table and
    # these built-ins are related to their renamings. The targets called by
    # name are pure, as one that is not makes every call by name effectful.
    # Each client also starts a server of its own, in a turn, which cancels
    # timers with `info: false`, stops it, and compares with a marked built-in.
    dynamic(&:erlang.is_atom/1)

    server_law flipper_flips,
      servers: [counter: {Flipper, false}],
      clients: [bumpers: {CheckingBumper, :erlang}],
      bound: [turns: :infinity, instances: 1],
      invariants: [counter: is_boolean(state)],
      trust: :native,
      proof: ~LEAN"""
      lynx_check
      """
  end

  # The callers a server deferred and has not replied to yet, from its
  # history, oldest first.
  def pending(history), do: pending(:lists.reverse(history), [])

  defp pending([], waiting), do: waiting
  defp pending([{:noreply_call, _, from} | rest], waiting), do: pending(rest, waiting ++ [from])

  defp pending([{:reply, from, _} | rest], waiting),
    do: pending(rest, :lists.delete(from, waiting))

  defp pending([_ | rest], waiting), do: pending(rest, waiting)

  # Every cast in a history came from the process it names.
  def signed?([{:cast, {:paired, pid}, sender} | rest]), do: pid == sender and signed?(rest)
  def signed?([_ | rest]), do: signed?(rest)
  def signed?([]), do: true

  # The calls and replies of a history, without its casts.
  def calls([{:cast, _, _} | rest]), do: calls(rest)
  def calls([event | rest]), do: [event | calls(rest)]
  def calls([]), do: []

  # The pairing server ends having deferred its first caller, replied to it
  # once the second called, and taken both callers' casts.
  def paired?([%{history: history}]) do
    match?(
      [{:reply, from, :paired}, {:call, :pair, :paired, _}, {:noreply_call, :pair, from}],
      calls(history)
    ) and length(history) == 5
  end

  laws "pairing" do
    # Tests: an invariant reading the server's history, checked at every
    # callback boundary, with a call deferred by `{:noreply, ...}` and replied
    # to with `GenServer.reply/2` in a later callback, casts recorded with the
    # pid that sent them, and `ensures:` reading the history the server ends
    # with, most recent first: the reply the second call's callback sent is
    # listed before the call's own event.
    server_law pairing_pairs,
      servers: [pairing: {Pairing, nil}],
      clients: [pairers: {Pairer, nil}],
      bound: [turns: 1, instances: 2],
      history: true,
      invariants: [
        pairing: pending(history) == if(state == nil, do: [], else: [state]) and signed?(history)
      ],
      ensures: paired?(servers.pairing),
      proof: ~LEAN"""
      lynx_check
      """

    # Tests: a collector keeping only the deferred callers, started from its
    # argument, as the history invariants and `ensures:` read.
    server_law pairing_pends,
      servers: [pairing: {Pairing, nil}],
      clients: [pairers: {Pairer, nil}],
      bound: [turns: 1, instances: 2],
      history: {Pending, []},
      invariants: [pairing: history == if(state == nil, do: [], else: [state])],
      ensures: match?([%{history: []}], servers.pairing),
      proof: ~LEAN"""
      lynx_check
      """
  end

  laws "flipper by name" do
    # Tests: calls by name reaching a function that is not pure, which makes
    # every call by name effectful (`make_fun/3`, `apply/2`, `apply/3`,
    # `function_exported?/3` and `module_loaded/1` from a process), and an
    # argument the proof takes from `requires:` case by case, exploring once
    # for each. The search permutes the two instances of the role, which the
    # proof relates by evaluation (`lynx_injected_ghosts_alike`). The server
    # keeps a history with a collector started from the law's argument, which
    # the closure relates to its renamings, as its invariant reads.
    dynamic(&GenServer.call/3)

    server_law flipper_flips_by_name(start),
      requires: start in [false, true],
      servers: [counter: {Flipper, start}],
      clients: [bumpers: {NamingBumper, GenServer}],
      bound: [turns: :infinity, instances: 2],
      history: {Parity, start},
      invariants: [counter: history == state],
      trust: :native,
      proof: ~LEAN"""
      have : start = .atom "false" ∨ start = .atom "true" := by
        simpa [«flipper_flips_by_name:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
          using requires
      rcases this with rfl | rfl <;> lynx_check
      """
  end
end
