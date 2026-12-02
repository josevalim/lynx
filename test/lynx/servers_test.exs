defmodule Lynx.ServersTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Lynx.Support.{Bumper, ChoosingBumper, Counter, CountingBumper, SeeingBumper}

  test "server laws are not evaluated on the BEAM" do
    assert_raise RuntimeError, ~r"server law bumps_count/1 cannot be evaluated", fn ->
      bumps_count(nil)
    end
  end

  # The counter's count is the number of bumps its clients made.
  def counted?([{_, count}], bumpers), do: count == bumps(bumpers)

  defp bumps([]), do: 0
  defp bumps([{_, %{bumps: bumps}} | bumpers]), do: bumps + bumps(bumpers)

  # Every count a client was given, and has not forgotten, is below the
  # counter's.
  def behind?([{_, count}], bumpers), do: seen_below?(count, bumpers)

  defp seen_below?(_count, []), do: true
  defp seen_below?(count, [{_, %{seen: nil}} | bumpers]), do: seen_below?(count, bumpers)

  defp seen_below?(count, [{_, %{seen: seen}} | bumpers]),
    do: seen < count and seen_below?(count, bumpers)

  # Servers that defer their replies with `GenServer.reply/2` are verified in
  # examples/model_checker/lock.exs, too costly to run here.
  laws "bounded" do
    # Tests: `expects:` reading `states` at the end of every run, servers and
    # clients publishing without checks, `Lynx.Client.choices/1` (the count
    # matches the bumps whichever way each client chooses, including
    # stopping), a recursive helper in a property, and the kernel
    # (`lynx_kernel`) leaving unknown a law argument the clients receive but
    # never read.
    server_law bumps_count(argument),
      config: %{
        servers: %{counter: {Counter, 0}},
        clients: %{bumpers: {ChoosingBumper, argument}}
      },
      bound: [moves: 1, instances: 2],
      expects: counted?(states.servers.counter, states.clients.bumpers),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «bumps_count:server/1» [] 8 argument) 1 2 256
        (by lynx_kernel)
      """

    # Tests: `invariants:`, `always:` (checked as servers publish and at the
    # end), `Lynx.Client.update/1`, `trust: :native` with `lynx_native`, and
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
        (Lynx.apply «clients_see_behind:server/0» [] 8) 1 2 1024
        (by lynx_counterexample; lynx_native)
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
        (Lynx.apply «bumpers_may_bump:server/0» [] 8) 1 2 (fun _ _ => 0)
        (by lynx_witness)
      """

    # Tests: a law whose property does not read `states`, so nothing
    # publishes, `Lynx.Client.choose/1` on a range, and a law argument the
    # clients branch on, which the proof takes from `requires:` case by case.
    server_law bumpers_may_finish(most),
      requires: most in [1, 2],
      config: %{servers: %{counter: {Counter, 0}}, clients: %{bumpers: {CountingBumper, most}}},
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

  laws "counter" do
    # Tests: `bound: :infinity`, proven for any number of clients, each taking
    # any number of steps, and any call depth.
    server_law counter_counts,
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
  end
end
