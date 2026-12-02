defmodule Lynx.ServersTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Lynx.Support.{Bumper, ChoosingLocker, Counter, HoldingLocker, Lock, Locker}

  test "server laws are not evaluated on the BEAM" do
    assert_raise RuntimeError, ~r"server law lockers_finish/1 cannot be evaluated", fn ->
      lockers_finish(nil)
    end
  end

  # Every locker that published that it holds the lock is the lock's holder.
  def only_the_holder_holds?([{_, lock}], lockers), do: holders_hold?(lock.holder, lockers)

  defp holders_hold?(_holder, []), do: true

  defp holders_hold?(holder, [{pid, %{holding: true}} | lockers]),
    do: holder != nil and elem(holder, 0) == pid and holders_hold?(holder, lockers)

  defp holders_hold?(holder, [_ | lockers]), do: holders_hold?(holder, lockers)

  laws "lock" do
    # Tests: `expects:` reading `states` at the end of every run, servers and
    # clients publishing without checks, `Lynx.Client.choices/1` (the lock
    # ends free whichever way each client chooses), and the kernel
    # (`lynx_kernel`) leaving unknown a law argument the clients receive but
    # never read.
    server_law(lockers_finish(argument),
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {ChoosingLocker, argument}}},
      bound: [moves: 1, instances: 2],
      expects: match?([{_, %{holder: nil, waiting: []}}], states.servers.lock),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «lockers_finish:server/1» [] 8 argument) 1 2 256
        (by lynx_kernel)
      """
    )

    # Tests: `invariants:`, `always:` (checked as servers publish and at the
    # end), `Lynx.Client.update/1`, `trust: :native` with `lynx_native`,
    # `lynx_counterexample` on a law that holds, and a recursive helper in a
    # property. The kernel checks of invariants and
    # `always:` are in Lean/LynxTest/Servers.lean.
    server_law(only_the_holder_holds,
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
    )

    # Tests: `Lynx.Client.choices/1` exploring every clause: each locker's
    # first clause skips, so reaching a run where the second one took the lock
    # needs its other clause.
    server_law(lockers_may_lock,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {ChoosingLocker, nil}}},
      bound: [moves: 1, instances: 2],
      reaches: match?([_, {_, %{locks: 1}}], states.clients.lockers),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.reachable_of_schedule
        (Lynx.apply «lockers_may_lock:server/0» [] 8) 1 2 (fun _ _ => 0)
        (by lynx_witness)
      """
    )

    # Tests: `reaches:` with `lynx_witness`, a law whose property does not
    # read `states`, so nothing publishes, `Lynx.Client.choose/1` on a range,
    # and a law argument the clients branch on, which the proof takes from
    # `requires:` case by case.
    server_law(lockers_may_finish(most),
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
    )
  end

  laws "counter" do
    # Tests: `bound: :infinity`, proven for any number of clients, each taking
    # any number of steps, and any call depth.
    server_law(counter_counts,
      config: %{servers: %{counter: {Counter, 0}}, clients: %{bumpers: {Bumper, nil}}},
      bound: :infinity,
      invariants: [counter: is_integer(state) and state >= 0],
      proof: ~LEAN"""
      intro depth moves instances
      have counted : ∀ state, «counter_counts:invariant:counter/1» state = .ok Lynx.Term.true ↔
          ∃ count : Int, 0 ≤ count ∧ state = .integer count := by
        intro state
        cases state <;> simp [«counter_counts:invariant:counter/1», Erlang.erlang.«is_integer/1»,
          Lynx.Except.andAlso, Lynx.Term.true]
      refine Lynx.Servers.invariably_root _ _ _ _ _ _ _ _ rfl
        (fun _ invariant found => ⟨invariant, found, fun _ holds => holds⟩)
        fun index server invariant found found' => ?_
      match index with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        refine ⟨⟨fun state holds => ?_, trivial, fun _ _ _ => trivial, fun _ _ _ => ⟨trivial, trivial⟩,
          fun _ found => (by cases found), fun call found request caller state holds _ => ?_,
          fun _ found => (by cases found), fun _ found => (by cases found), fun _ found => (by cases found),
          fun _ found => (by cases found)⟩, ?_⟩
        · intro index invariant found same
          simp only [List.cons.injEq, and_true] at same
          cases index with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at found; subst found; exact holds
          | succ => simp at found
        · simp only [Option.some.injEq] at found
          subst found
          obtain ⟨count, nonnegative, rfl⟩ := (counted state).mp holds
          dsimp only
          unfold Elixir.Lynx.Support.Counter.«handle_call/3»
          split
          · simp only [Erlang.erlang.«+/2», Lynx.Result.ofExcept, bind, Except.bind, pure, Except.pure]
            refine .ok ⟨trivial, ?_⟩
            exact (counted _).mpr ⟨count + 1, by omega, rfl⟩
          · exact .error fun _ found => by cases found
        · exact .ok ((counted _).mpr ⟨0, by omega, rfl⟩)
      | _ + 1 => simp at found
      """
    )
  end
end
