defmodule Lynx.ServersTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Lynx.Support.{Lock, Locker}

  test "server laws are not evaluated on the BEAM" do
    assert_raise RuntimeError, ~r"server law lockers_finish/0 cannot be evaluated", fn ->
      lockers_finish()
    end
  end

  laws "lock" do
    server_law(lockers_finish,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, nil}}},
      bound: [moves: 1, instances: 2],
      expects: match?([{_, %{holder: nil, waiting: []}}], states.servers.lock),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «lockers_finish:server/0» [] 8) 1 2 256
        (by lynx_kernel)
      """
    )

    server_law(lockers_finish_natively,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, nil}}},
      bound: [moves: 1, instances: 2],
      expects: match?([{_, %{holder: nil, waiting: []}}], states.servers.lock),
      trust: :native,
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «lockers_finish_natively:server/0» [] 8) 1 2 256 (by lynx_native)
      """
    )

    server_law(nobody_waits_for_a_free_lock,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, nil}}},
      bound: [moves: 1, instances: 2],
      invariants: [lock: state.holder != nil or state.waiting == []],
      expects: true,
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «nobody_waits_for_a_free_lock:server/0» [] 8) 1 2 256
        (by lynx_kernel)
      """
    )

    server_law(lock_held_by_a_locker,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, nil}}},
      bound: [moves: 1, instances: 2],
      always:
        (
          [{_, lock}] = states.servers.lock
          lockers = states.clients.lockers

          length(lockers) == 2 and
            (lock.holder == nil or :lists.keymember(elem(lock.holder, 0), 1, lockers))
        ),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «lock_held_by_a_locker:server/0» [] 8) 1 2 256
        (by lynx_counterexample; lynx_kernel)
      """
    )

    server_law(lockers_may_finish,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, nil}}},
      bound: [moves: 1, instances: 2],
      reaches: length(states.clients.lockers) == 2,
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.reachable_of_schedule
        (Lynx.apply «lockers_may_finish:server/0» [] 8) 1 2 (fun _ _ => 0)
        (by lynx_witness)
      """
    )
  end
end
