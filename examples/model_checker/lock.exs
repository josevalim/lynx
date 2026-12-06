# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/model_checker/lock.exs
#
# A lock server grants itself to one caller at a time, queueing the others
# and replying to them later with GenServer.reply/2. Over every interleaving
# of two lockers taking one turn each, the lock ends free whichever way each
# locker chooses, and the lock is held whenever someone waits for it. Two more
# laws find a run where the second locker takes the lock, and a run that
# finishes for each number of times the lockers may lock. Another holds for two
# lockers taking any number of turns, exploring the lock's configurations up
# to renaming their pids and references until no new one is found, in compiled
# code, which it trusts. The
# last law holds for any number of lockers, each taking any number of turns:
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
  # Takes and releases the lock on each turn once, or once or twice by
  # choice when its argument is 2.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{lock: lock}, most), do: {lock, most}

  def turn({lock, most} = state) do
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

defmodule ChoosingLocker do
  # On each turn, skips the lock, takes and releases it, or stops with
  # `:crashed`, counting how many times it took it. It takes it at most once:
  # its third clause never holds within a turn, and raises if a law ever runs it.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{lock: lock}, _arg), do: %{lock: lock, locks: 0}

  def turn(%{lock: lock, locks: locks} = state) do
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

  laws "lock" do
    postlude "lock/postlude"

    # The lock ends free whichever way each locker chooses, and is held
    # whenever someone waits for it, for any argument the lockers receive but
    # never read: the kernel leaves it unknown.
    server_law lockers_finish(argument),
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {ChoosingLocker, argument}}},
      bound: [turns: 1, instances: 2],
      invariants: [lock: state.holder != nil or state.waiting == []],
      ensures: match?([%{state: %{holder: nil, waiting: []}}], servers.lock),
      proof: ~LEAN"""
      lynx_check
      """

    # Each locker first chooses to skip, so reaching a run where the second
    # one took the lock takes its other clause.
    server_law lockers_may_lock,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {ChoosingLocker, nil}}},
      bound: [turns: 1, instances: 2],
      reaches: match?([_, %{state: %{locks: 1}}], clients.lockers),
      proof: ~LEAN"""
      lynx_check
      """

    # Some run finishes for each number of times the lockers may lock, which
    # the proof takes from `requires:` case by case.
    server_law lockers_may_finish(most),
      requires: most in [1, 2],
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, most}}},
      bound: [turns: 1, instances: 2],
      reaches: true,
      proof: ~LEAN"""
      have : most = .integer 1 ∨ most = .integer 2 := by
        simpa [«lockers_may_finish:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
          using requires
      rcases this with rfl | rfl <;> lynx_check
      """

    # The lock is held whenever someone waits for it, and no run gets stuck,
    # however many turns two lockers take.
    server_law lockers_never_stuck,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, 2}}},
      bound: [turns: :infinity, instances: 2],
      invariants: [lock: state.holder != nil or state.waiting == []],
      trust: :native,
      proof: ~LEAN"""
      first | lynx_check | lynx_counterexample
      """

    # Nobody waits for the lock unless someone holds it, however many lockers
    # run, however many turns each takes, and however many times each may
    # lock on a turn. The lock keeps a stronger invariant, `Locked`
    # (lock/postlude/LockProof.lean): its holder and those waiting are
    # callers, `{Pid, Tag}`, which holds because every call names its caller,
    # as the lockers' code shows.
    server_law queues_only_while_held(most),
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, most}}},
      bound: :infinity,
      invariants: [lock: state.holder != nil or state.waiting == []],
      proof: ~LEAN"""
      intro depth turns instances
      refine Lynx.Servers.invariably_of_receives_single _ _ _ _ _ _ Locked Called
        (fun _ => locked_holds _) (lock_keeps _ (by simp)) (.ok lock_init) fun role inside _ => ?_
      simp only [List.mem_singleton] at inside
      subst inside
      exact ⟨fun _ found _ => by cases found; exact .ofExcept _,
        fun _ found _ => by cases found; exact locker_publishes _ _⟩
      """
  end
end
