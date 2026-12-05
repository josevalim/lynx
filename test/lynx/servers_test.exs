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

defmodule Lynx.ServersTest.TimingFlipper do
  # A flipper that also starts a timer on each bump and cancels it without
  # asking what was left, so it may still tick.
  use Lynx.Recorder
  use GenServer

  def init(state), do: {:ok, state}

  def handle_call(:bump, _from, state) do
    timer = Process.send_after(self(), :tick, 1000)
    :ok = Process.cancel_timer(timer, info: false)
    {:reply, state, not state}
  end

  def handle_info(:tick, state), do: {:noreply, state}
end

defmodule Lynx.ServersTest.Bumper do
  # Bumps the counter on each move.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: counter

  def step(counter) do
    _ = GenServer.call(counter, :bump, :infinity)
    {:ok, counter}
  end
end

defmodule Lynx.ServersTest.CallingBumper do
  # Bumps the counter through a function value on each move.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: counter

  def step(counter) do
    :lists.foreach(fn message -> GenServer.call(counter, message, :infinity) end, [:bump])
    {:ok, counter}
  end
end

defmodule Lynx.ServersTest.CheckingBumper do
  # Bumps the counter through a function value on each move, after checking
  # by name, from its process and from pure code, that atoms are atoms. On its
  # first move it starts a flipper of its own, which cancels timers, bumps it
  # on its next two moves, and stops it on the one after.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, module), do: {counter, module, nil, 0}

  def step({counter, module, nil, bumps}) do
    {:ok, own} = GenServer.start_link(Lynx.ServersTest.TimingFlipper, true)
    {:ok, {counter, module, own, bumps}}
  end

  def step({counter, module, own, bumps} = state) do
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
  # Bumps the counter twice on each move, calling `GenServer.call/3` by name.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, module), do: {counter, module}

  def step({counter, module} = state) do
    true = function_exported?(module, :call, 3) and :erlang.module_loaded(module)
    call = :erlang.make_fun(module, :call, 3)
    _ = :erlang.apply(call, [counter, :bump, :infinity])
    _ = apply(module, :call, [counter, :bump, :infinity])
    {:ok, state}
  end
end

defmodule Lynx.ServersTest.ChoosingBumper do
  # On each move, skips the counter, bumps it through a function value, or
  # stops with `:done`, counting its bumps. It bumps at most once: its third
  # clause never holds within a move, and raises if a law ever runs it.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: %{counter: counter, bumps: 0}

  def step(%{counter: counter, bumps: bumps} = state) do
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
  # Bumps the counter on each move, publishing the count it was given until
  # it publishes that it forgot it.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: %{counter: counter, seen: nil}

  def step(%{counter: counter} = state) do
    seen = GenServer.call(counter, :bump, :infinity)
    _ = Lynx.Client.update(%{state | seen: seen})
    {:ok, Lynx.Client.update(%{state | seen: nil})}
  end
end

defmodule Lynx.ServersTest.CountingBumper do
  # Bumps the counter once on each move, or once or twice by choice when its
  # argument's `most` is 2.
  use Lynx.Recorder
  use Lynx.Client

  defstruct [:most]

  def init(%{counter: counter}, %__MODULE__{most: most}), do: {counter, most}

  def step({counter, most} = state) do
    times = if most == 2, do: choose(1..2), else: 1
    _ = GenServer.call(counter, :bump, :infinity)
    if times == 2, do: GenServer.call(counter, :bump, :infinity)
    {:ok, state}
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
    SeeingBumper
  }

  test "server laws are not evaluated on the BEAM" do
    assert_raise RuntimeError, ~r"server law bumps_count/1 cannot be evaluated", fn ->
      bumps_count(nil)
    end
  end

  # The counter's count is the number of bumps its clients made, counted by
  # applying a function value of a program whose function values may call
  # the counter.
  def counted?([{_, count}], bumpers),
    do: count == :lists.foldl(fn {_, %{bumps: bumps}}, sum -> bumps + sum end, 0, bumpers)

  # Every count a client was given, and has not forgotten, is below the
  # counter's.
  def behind?([{_, count}], bumpers), do: seen_below?(count, bumpers)

  defp seen_below?(_count, []), do: true
  defp seen_below?(count, [{_, %{seen: nil}} | bumpers]), do: seen_below?(count, bumpers)

  defp seen_below?(count, [{_, %{seen: seen}} | bumpers]),
    do: seen < count and seen_below?(count, bumpers)

  # The flipper holds a boolean.
  def flipped?([{_, state}]), do: is_boolean(state)

  # Servers that defer their replies with `GenServer.reply/2` are verified in
  # examples/model_checker/lock.exs, too costly to run here.
  laws "bounded" do
    # Tests: `ensures:` reading `states` at the end of every run, servers and
    # clients publishing without checks, `Lynx.Client.choices/1` (the count
    # matches the bumps whichever way each client chooses, including
    # stopping), a check applying function values, and the kernel
    # (`lynx_check_kernel`) leaving unknown a law argument the clients receive but
    # never read.
    server_law bumps_count(argument),
      config: %{
        servers: %{counter: {Counter, 0}},
        clients: %{bumpers: {ChoosingBumper, argument}}
      },
      bound: [moves: 1, instances: 2],
      ensures: counted?(states.servers.counter, states.clients.bumpers),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «bumps_count:server/1» Erlang.program.fun_table 8 argument) 1 2 256
        (by lynx_check_kernel)
      """

    # Tests: `invariants:`, `always:` (checked as servers publish and at the
    # end) with a recursive helper, `Lynx.Client.update/1`, `trust: :native` with `lynx_check_native`, and
    # `lynx_counterexample` on a law that holds. Clients forget the count
    # they were given before they finish, so only checks during runs could
    # catch a counter that forgets to count a bump. The kernel checks of
    # invariants and `always:` are in Lean/LynxTest/Servers.lean.
    server_law clients_see_behind,
      config: %{servers: %{counter: {Counter, 0}}, clients: %{bumpers: {SeeingBumper, nil}}},
      bound: [moves: 1, instances: 2],
      invariants: [counter: is_integer(state) and state >= 0],
      always: behind?(states.servers.counter, states.clients.bumpers),
      trust: :native,
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «clients_see_behind:server/0» Erlang.program.fun_table 8) 1 2 1024
        (by lynx_counterexample; lynx_check_native)
      """

    # Tests: `reaches:` with `lynx_witness` and `Lynx.Client.choices/1`
    # exploring every clause: each client's first clause skips, so reaching a
    # run where the second one bumped needs its other clause.
    server_law bumpers_may_bump,
      config: %{servers: %{counter: {Counter, 0}}, clients: %{bumpers: {ChoosingBumper, nil}}},
      bound: [moves: 1, instances: 2],
      reaches: match?([_, {_, %{bumps: 1}}], states.clients.bumpers),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.reachable_of_schedule
        (Lynx.apply «bumpers_may_bump:server/0» Erlang.program.fun_table 8) 1 2 (fun _ _ => 0)
        (by lynx_witness)
      """

    # Tests: a law whose property does not read `states`, so nothing
    # publishes, `Lynx.Client.choose/1` on a range, and a law argument the
    # clients receive in a struct and branch on, which the proof takes from
    # `requires:` case by case.
    server_law bumpers_may_finish(most),
      requires: most in [1, 2],
      config: %{
        servers: %{counter: {Counter, 0}},
        clients: %{bumpers: {CountingBumper, %CountingBumper{most: most}}}
      },
      bound: [moves: 1, instances: 2],
      reaches: true,
      proof: ~LEAN"""
      have : most = .integer 1 ∨ most = .integer 2 := by
        simpa [«bumpers_may_finish:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
          using requires
      rcases this with rfl | rfl <;>
        exact ⟨8, Lynx.Servers.reachable_of_schedule _ 1 2 (fun _ _ => 0) (by lynx_witness)⟩
      """
  end

  laws "flipper" do
    # Tests: `bound: [moves: :infinity, instances: n]`, proven by the closure
    # search for any number of moves, with clients calling function values
    # and calling by name, from their process (`apply/3`,
    # `function_exported?/3`) and from pure code (`make_fun/3`, `apply/2`,
    # `apply/3`, `module_loaded/1`), so the program's function table and
    # these built-ins are related to their renamings. The targets called by
    # name are pure, as one that is not makes every call by name effectful.
    # Each client also starts a server of its own, in a turn, which cancels
    # timers with `info: false`, stops it, and compares with a marked built-in.
    dynamic(&:erlang.is_atom/1)

    server_law flipper_flips,
      config: %{
        servers: %{counter: {Flipper, false}},
        clients: %{bumpers: {CheckingBumper, :erlang}}
      },
      bound: [moves: :infinity, instances: 1],
      always: flipped?(states.servers.counter),
      trust: :native,
      proof: ~LEAN"""
      exact ⟨8, Lynx.Servers.safely_of_closed (budget := 100000) (by lynx_check_native)⟩
      """
  end

  laws "flipper by name" do
    # Tests: calls by name reaching a function that is not pure, which makes
    # every call by name effectful (`make_fun/3`, `apply/2`, `apply/3`,
    # `function_exported?/3` and `module_loaded/1` from a process), and an
    # argument the proof takes from `requires:` case by case, exploring once
    # for each.
    dynamic(&GenServer.call/3)

    server_law flipper_flips_by_name(start),
      requires: start in [false, true],
      config: %{
        servers: %{counter: {Flipper, start}},
        clients: %{bumpers: {NamingBumper, GenServer}}
      },
      bound: [moves: :infinity, instances: 2],
      always: flipped?(states.servers.counter) and is_boolean(start),
      trust: :native,
      proof: ~LEAN"""
      have : start = .atom "false" ∨ start = .atom "true" := by
        simpa [«flipper_flips_by_name:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
          using requires
      rcases this with rfl | rfl <;>
        exact ⟨8, Lynx.Servers.safely_of_closed (budget := 100000) (by lynx_check_native)⟩
      """
  end

  laws "counter" do
    # Tests: `bound: :infinity`, proven for any number of clients, each taking
    # any number of steps, and any call depth, from any start that
    # `requires:` admits.
    server_law counter_counts(start),
      requires: is_integer(start) and start >= 0,
      config: %{servers: %{counter: {Counter, start}}, clients: %{bumpers: {Bumper, nil}}},
      bound: :infinity,
      invariants: [counter: is_integer(state) and state >= 0],
      proof: ~LEAN"""
      intro depth moves instances
      have counted : ∀ state, «counter_counts:invariant:counter/2» start state = .ok Lynx.Term.true ↔
          ∃ count : Int, 0 ≤ count ∧ state = .integer count := by
        intro state
        cases state <;> simp [«counter_counts:invariant:counter/2», Erlang.erlang.«is_integer/1»,
          Lynx.Except.andAlso, Lynx.Term.true]
      have started : ∃ count : Int, 0 ≤ count ∧ start = .integer count := by
        cases start <;> simp_all [«counter_counts:requires/1», Erlang.erlang.«is_integer/1»,
          Lynx.Except.andAlso, Lynx.Term.true]
      refine Lynx.Servers.invariably_of_allowed _ _ _ _ _ _ _
        (.ofRecords (Lynx.Servers.serversOk _) (Lynx.Servers.serversCarry _))
        (fun _ _ => id) (.single (invariant := fun state => «counter_counts:invariant:counter/2» start state = _)
          { allowed := fun _ holds => Lynx.Servers.serversOk_self (index := 0) rfl holds
            replies := fun _ _ _ _ _ => trivial
            call := fun _ found request caller state holds _ => ?_ }
          (Lynx.Servers.serversCarry_carries (index := 0) rfl) (.ok ?_))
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

    # Tests: an invariant applying a function value that applies another, in
    # a program whose function values may call the counter, so it holds only
    # from a call depth of its own.
    server_law counter_stays_integer(start),
      requires: is_integer(start),
      config: %{servers: %{counter: {Counter, start}}, clients: %{bumpers: {CallingBumper, nil}}},
      bound: :infinity,
      invariants: [counter: :lists.all(fn x -> :lists.all(&is_integer/1, [x]) end, [state])],
      proof: ~LEAN"""
      have integer : ∀ n : Int, ∃ d : Nat, Lynx.apply «counter_stays_integer:invariant:counter/2»
          Erlang.program.fun_table d start (.integer n) = Lynx.Result.ok Lynx.Term.true :=
        fun n => ⟨2, by rfl⟩
      have other : ∀ (state : Lynx.Term) (d : Nat), (∀ n : Int, state ≠ .integer n) →
          Lynx.apply «counter_stays_integer:invariant:counter/2» Erlang.program.fun_table d start
            state ≠ Lynx.Result.ok Lynx.Term.true := by
        intro state d notInteger
        cases d with
        | zero => intro holds; cases holds
        | succ d =>
          cases state <;> first
            | exact absurd rfl (notInteger _)
            | simp [«counter_stays_integer:invariant:counter/2», Erlang.lists.«all/2»,
                «-counter_stays_integer:invariant:counter/2-fun-0-/1», «erlang:is_integer/1»,
                Erlang.erlang.«is_function/2», Erlang.erlang.«is_integer/1», Lynx.Result.ofExcept,
                Lynx.Result.tryWith, Lynx.Result.handle, Lynx.Result.bind]
      have integers : ∀ state, (∃ d : Nat, Lynx.apply «counter_stays_integer:invariant:counter/2»
          Erlang.program.fun_table d start state = Lynx.Result.ok Lynx.Term.true) ↔
          ∃ n : Int, state = .integer n := by
        intro state
        refine ⟨fun ⟨d, holds⟩ => ?_, fun ⟨n, same⟩ => same ▸ integer n⟩
        cases state <;> first
          | exact ⟨_, rfl⟩
          | exact absurd holds (other _ d fun _ same => by cases same)
      have started : ∃ n : Int, start = .integer n := by
        cases start <;> simp_all [«counter_stays_integer:requires/1», Erlang.erlang.«is_integer/1»,
          Lynx.Term.true]
      intro depth moves instances
      refine Lynx.Servers.invariably_of_allowed _ _ _ _ _ _ _
        (.ofRecords (Lynx.Servers.serversOk _) (Lynx.Servers.serversCarry _))
        (fun _ _ => id) (.single (invariant := fun state => ∃ d : Nat,
            Lynx.apply «counter_stays_integer:invariant:counter/2» Erlang.program.fun_table d start
              state = _)
          { allowed := fun _ holds => Lynx.Servers.serversOk_self (index := 0) rfl holds
            replies := fun _ _ _ _ _ => trivial
            call := fun _ found request caller state holds _ => ?_ }
          (Lynx.Servers.serversCarry_carries (index := 0) rfl) (.ok ?_))
        (fun _ _ => ⟨trivial, trivial⟩) .any
      · cases found
        obtain ⟨n, rfl⟩ := (integers state).mp holds
        dsimp only
        unfold Elixir.Lynx.ServersTest.Counter.«handle_call/3»
        split
        · simp only [Erlang.erlang.«+/2», Lynx.Result.ofExcept, bind, Except.bind, pure, Except.pure]
          exact .ok ⟨trivial, (integers _).mpr ⟨n + 1, rfl⟩⟩
        · exact .error fun _ found => by cases found
      · exact (integers _).mpr started
      """
  end
end
