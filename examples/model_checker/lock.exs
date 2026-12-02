# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/model_checker/lock.exs
#
# A lock server grants itself to one caller at a time, queueing the others
# and replying to them later with GenServer.reply/2. Over every interleaving
# of two lockers taking one move each, the lock ends free whichever way each
# locker chooses, and a locker that publishes that it holds the lock is its
# holder. Two more laws find a run where the second locker takes the lock,
# and a run that finishes for each number of times the lockers may lock. The
# last law holds for any number of lockers, each taking any number of moves:
# rather than exploring runs, its proof shows that every callback keeps the
# lock's invariant, and that the lockers only call the lock. The server and
# its clients use Lynx.Recorder, as modules defined in a script have no BEAM
# file to translate.
ExUnit.start()

defmodule Lock do
  # A lock granted to one caller at a time, in the order they ask for it.
  use Lynx.Recorder
  use GenServer

  def init(:ok), do: {:ok, %{holder: nil, waiting: []}}

  def handle_call(:lock, from, %{holder: nil} = state), do: {:reply, :ok, %{state | holder: from}}

  def handle_call(:lock, from, state), do: {:noreply, %{state | waiting: state.waiting ++ [from]}}

  def handle_call(:unlock, _from, %{waiting: []} = state),
    do: {:reply, :ok, %{state | holder: nil}}

  def handle_call(:unlock, _from, %{waiting: [next | rest]} = state) do
    GenServer.reply(next, :ok)
    {:reply, :ok, %{state | holder: next, waiting: rest}}
  end
end

defmodule Locker do
  # Takes and releases the lock on each move once, or once or twice by
  # choice when its argument is 2.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{lock: lock}, most), do: {lock, most}

  def step({lock, most} = state) do
    times = if most == 2, do: choose(1..2), else: 1
    lock_once(lock)
    if times == 2, do: lock_once(lock)
    {:ok, state}
  end

  defp lock_once(lock) do
    :ok = GenServer.call(lock, :lock, :infinity)
    :ok = GenServer.call(lock, :unlock, :infinity)
  end
end

defmodule HoldingLocker do
  # Takes and releases the lock on each move, publishing whether it holds it
  # once it does, and before it asks to release it.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{lock: lock}, _arg), do: %{lock: lock, holding: false}

  def step(%{lock: lock} = state) do
    :ok = GenServer.call(lock, :lock, :infinity)
    _ = Lynx.Client.update(%{state | holding: true})
    state = Lynx.Client.update(%{state | holding: false})
    :ok = GenServer.call(lock, :unlock, :infinity)
    {:ok, state}
  end
end

defmodule ChoosingLocker do
  # On each move, skips the lock, takes and releases it, or stops with
  # `:crashed`, counting how many times it took it. It takes it at most once:
  # its third clause never holds within a move, and raises if a law ever runs it.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{lock: lock}, _arg), do: %{lock: lock, locks: 0}

  def step(%{lock: lock, locks: locks} = state) do
    choices do
      :skip ->
        {:ok, state}

      :lock when locks == 0 ->
        :ok = GenServer.call(lock, :lock, :infinity)
        :ok = GenServer.call(lock, :unlock, :infinity)
        {:ok, %{state | locks: locks + 1}}

      :again when locks > 0 ->
        :erlang.error(:condition_does_not_hold)

      :crash ->
        {:stop, :crashed, state}
    end
  end
end

defmodule LockProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # Every locker that published that it holds the lock is the lock's holder.
  def only_the_holder_holds?([{_, lock}], lockers), do: holders_hold?(lock.holder, lockers)

  defp holders_hold?(_holder, []), do: true

  defp holders_hold?(holder, [{pid, %{holding: true}} | lockers]),
    do: holder != nil and elem(holder, 0) == pid and holders_hold?(holder, lockers)

  defp holders_hold?(holder, [_ | lockers]), do: holders_hold?(holder, lockers)

  laws "lock" do
    postlude "lock/postlude"

    # The lock ends free whichever way each locker chooses, for any argument
    # the lockers receive but never read: the kernel leaves it unknown.
    server_law lockers_finish(argument),
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {ChoosingLocker, argument}}},
      bound: [moves: 1, instances: 2],
      expects: match?([{_, %{holder: nil, waiting: []}}], states.servers.lock),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «lockers_finish:server/1» [] 8 argument) 1 2 256
        (by lynx_kernel)
      """

    # The lock is held whenever someone waits for it, and only its holder
    # says it holds it, checked as the lock publishes and at the end.
    # `lynx_counterexample` first looks for a run breaking the law natively.
    server_law only_the_holder_holds,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {HoldingLocker, nil}}},
      bound: [moves: 1, instances: 2],
      invariants: [lock: state.holder != nil or state.waiting == []],
      always: only_the_holder_holds?(states.servers.lock, states.clients.lockers),
      trust: :native,
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «only_the_holder_holds:server/0» [] 8) 1 2 1024
        (by lynx_counterexample; lynx_native)
      """

    # Each locker first chooses to skip, so reaching a run where the second
    # one took the lock takes its other clause.
    server_law lockers_may_lock,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {ChoosingLocker, nil}}},
      bound: [moves: 1, instances: 2],
      reaches: match?([_, {_, %{locks: 1}}], states.clients.lockers),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.reachable_of_schedule
        (Lynx.apply «lockers_may_lock:server/0» [] 8) 1 2 (fun _ _ => 0)
        (by lynx_witness)
      """

    # Some run finishes for each number of times the lockers may lock, which
    # the proof takes from `requires:` case by case.
    server_law lockers_may_finish(most),
      requires: most in [1, 2],
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, most}}},
      bound: [moves: 1, instances: 2],
      reaches: true,
      proof: ~LEAN"""
      have : most = .integer 1 ∨ most = .integer 2 := by
        simpa [«lockers_may_finish:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
          using requires
      rcases this with rfl | rfl <;>
        exact ⟨8, Lynx.Servers.reachable_of_schedule _ 1 2 (fun _ _ => 0) (by lynx_witness)⟩
      """

    # Nobody waits for the lock unless someone holds it, however many lockers
    # run, however many moves each takes, and however many times each may
    # lock on a move. The lock keeps a stronger invariant, `Locked`
    # (lock/postlude/LockProof.lean): its holder and those waiting are
    # callers, `{Pid, Tag}`, which holds because every call names its caller,
    # as the lockers' code shows.
    server_law queues_only_while_held(most),
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, most}}},
      bound: :infinity,
      invariants: [lock: state.holder != nil or state.waiting == []],
      proof: ~LEAN"""
      intro depth moves instances
      refine Lynx.Servers.invariably_of_allowed _ _ _ _ _ _ _ lockAllowed
        (fun pid state holds index invariant found same => ?_) (fun index server found => ?_)
        (fun _ _ => ⟨fun _ _ _ same => by simp at same, fun _ _ _ same => by simp at same⟩)
        (fun role inside index above started publishing => ?_)
      · match index with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact locked_holds _ (holds 0 Locked rfl same)
        | _ + 1 => simp at found
      · match index with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact ⟨Locked, lock_keeps _, .ok lock_init⟩
        | _ + 1 => simp at found
      · simp only [List.mem_singleton] at inside
        subst inside
        refine Lynx.Servers.Client.run_publishes _ _ _ _ _ (fun recorded index' invariant found same => ?_)
          (fun _ found => ?_) (fun _ found state => ?_)
        · have bound : index' < 1 := (List.getElem?_eq_some_iff.mp found).1
          simp only [List.cons.injEq, and_true] at same
          simp at above
          omega
        · simp only [Option.some.injEq] at found
          subst found
          dsimp only
          cases Elixir.Locker.«init/2» _ _ <;> first | exact .ok | exact .error
        · simp only [Option.some.injEq] at found
          subst found
          exact locker_publishes _ _
      """
  end
end
