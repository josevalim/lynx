# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/model_checker/lock.exs
#
# A lock server (examples/model_checker/lock/lock.ex) grants itself to one
# caller at a time, queueing the others and replying to them later with
# GenServer.reply/2. Over every interleaving of two lockers taking one move
# each, the lock ends free whichever way each locker chooses, and a locker
# that publishes that it holds the lock is its holder. Two more laws find a
# run where the second locker takes the lock, and a run that finishes for
# each number of times the lockers may lock.
#
# The translation reads the debug information of the server and client
# modules, so they are compiled to disk first: modules defined in a script
# live in memory only.
ebin = Path.expand("../../tmp/model_checker/lock", __DIR__)
File.rm_rf!(ebin)
File.mkdir_p!(ebin)

{:ok, _, _} =
  Kernel.ParallelCompiler.compile_to_path([Path.join(__DIR__, "lock/lock.ex")], ebin,
    return_diagnostics: true
  )

Code.prepend_path(ebin)

ExUnit.start()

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
  end
end
