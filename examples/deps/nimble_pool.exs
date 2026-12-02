# LYNX_DEBUG=lean LYNX_CACHE=0 elixir examples/deps/nimble_pool.exs
# Prove that NimblePool serves every caller that waits for a resource, over
# every interleaving of callers that check resources out and either return
# them or exit while holding them. Mix.install/2 cannot run inside a Mix
# project, so this example runs with `elixir` and installs Lynx from this
# checkout.
#
# Checked against NimblePool 1.2.0, Elixir 1.22.0-dev, Erlang/OTP 29.1.2.
# NimblePool 1.1.0 fails the law, as a lazy pool did not serve its waiting
# callers once a caller exited holding its only resource (fixed by dashbitco/nimble_pool
# 23326be). Run it with NIMBLE_POOL_VERSION=1.1.0 to see the schedule that
# leaves a caller waiting forever.

Mix.install([
  {:lynx, path: Path.expand("../..", __DIR__)},
  {:nimble_pool, System.get_env("NIMBLE_POOL_VERSION", "1.2.0")}
])

ExUnit.start()

defmodule Resource do
  # A worker holding one resource, checked out as is.
  use Lynx.Recorder
  @behaviour NimblePool

  @impl true
  def init_worker(pool_state), do: {:ok, :resource, pool_state}

  @impl true
  def handle_checkout(:checkout, _from, resource, pool_state),
    do: {:ok, resource, resource, pool_state}
end

defmodule Borrower do
  # On each move, checks a resource out and either returns it or exits while
  # holding it, which cancels the checkout, and catches its own exit.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{pool: pool}, _arg), do: pool

  def step(pool) do
    choices do
      :return ->
        :ok = NimblePool.checkout!(pool, :checkout, fn _, _ -> {:ok, :resource} end, :infinity)

      :cancel ->
        try do
          NimblePool.checkout!(pool, :checkout, fn _, _ -> exit(:cancelled) end, :infinity)
        catch
          :exit, :cancelled -> :ok
        end
    end

    {:ok, pool}
  end
end

defmodule NimblePoolProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "NimblePool" do
    # The pool calls its worker's callbacks by name, and checks which ones
    # it exports.
    dynamic &Resource.init_worker/1
    dynamic &Resource.handle_checkout/4

    # Every module of the program is loaded, as in a release, so
    # Code.ensure_loaded/1 never loads the worker's module.
    cutoff &:code.get_mode/0
    cutoff &:code.call/1
    cutoff &:code.ensure_prepare_loading/3
    cutoff &:erlang.garbage_collect/0

    # The pool is lazy, with no idle timeout, no deadlines, and callers that
    # find it by pid, so it never builds its workers from a range, reads the
    # clock, or looks up names.
    cutoff &Range.new/2
    cutoff &Enum.reduce_range/5
    cutoff_impls Enumerable, except: [List]
    cutoff &:erlang.monotonic_time/0
    cutoff &System.monotonic_time/1
    cutoff &System.convert_time_unit/3
    cutoff &NimblePool.check_idle_resources/2
    cutoff &IO.warn/1
    cutoff &Process.whereis/1
    cutoff &:global.whereis_name/1

    # The worker starts synchronously, and its callbacks return as expected
    # and never raise, so the pool never reports errors.
    cutoff &Task.Supervisor.async/2
    cutoff &ArgumentError.exception/1
    cutoff &RuntimeError.exception/1
    cutoff &Kernel.inspect/1
    cutoff &String.Chars.to_string/1
    cutoff &Exception.normalize/3
    cutoff &Exception.format/3
    cutoff &Logger.__do_log__/4

    # Two callers of a lazy pool of one resource each check it out once, and
    # either return it or exit holding it. Every caller finishes, and the pool
    # then tracks no requests or monitors. The server's argument is the one
    # NimblePool.start_link(worker: {Resource, :ok}, pool_size: 1, lazy: true)
    # passes to NimblePool.init/1.
    server_law borrowers_finish,
      config: %{
        servers: %{pool: {NimblePool, {Resource, :ok, 1, true, nil, -1}}},
        clients: %{borrowers: {Borrower, nil}}
      },
      bound: [moves: 1, instances: 2],
      expects:
        match?(
          [{_, %{requests: requests, monitors: monitors}}]
          when requests == %{} and monitors == %{},
          states.servers.pool
        ),
      proof: ~LEAN"""
      refine ⟨8, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «borrowers_finish:server/0» Erlang.program.fun_table 8) 1 2 1024
        (by lynx_counterexample; lynx_kernel)
      """
  end
end
