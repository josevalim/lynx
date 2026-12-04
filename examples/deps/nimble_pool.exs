# LYNX_DEBUG=lean LYNX_CACHE=0 elixir examples/deps/nimble_pool.exs [--trust kernel]
# Laws of NimblePool over every interleaving of callers that check workers
# out and return them, break them, close them, or exit or die while holding
# them, for lazy and eager pools.
# Mix.install/2 cannot run inside a Mix project, so this example runs with
# `elixir` and installs Lynx from this checkout.
#
# Checked against NimblePool 1.2.0, Elixir 1.22.0-dev, Erlang/OTP 29.1.2.
# NimblePool 1.1.0 fails the lazy laws, as a lazy pool did not serve its
# waiting callers once a caller exited holding its only worker (fixed by
# dashbitco/nimble_pool 23326be). Run it with NIMBLE_POOL_VERSION=1.1.0 to
# see the schedules. eager_checkouts_are_exclusive fails there too, only
# because 1.1.0 ignores the pool state handle_cancelled/2 returns, which
# 1.2.0 keeps.
#
# The laws are checked in compiled code (`trust: :native`), as they explore
# thousands of runs. With `--trust kernel`, Lean's kernel checks those it can,
# in a minute or two each: the exclusive laws enumerate maps, whose order the
# kernel cannot evaluate, so they are always checked in compiled code.

Mix.install([
  {:lynx, path: Path.expand("../..", __DIR__)},
  {:nimble_pool, System.get_env("NIMBLE_POOL_VERSION", "1.2.0")}
])

ExUnit.start()

defmodule Resource do
  # A worker `{id, status}`, numbered by the pool state as it starts. A caller
  # may break it while it holds it, and the pool removes broken workers when
  # it next checks them out. Checking it in with `:close` removes it. The pool
  # state also counts the workers checked out, as NimblePool's documentation
  # of handle_cancelled/2 suggests.
  use Lynx.Recorder
  @behaviour NimblePool

  @impl true
  def init_worker(%{next: id} = pool), do: {:ok, {id, :fresh}, %{pool | next: id + 1}}

  @impl true
  def handle_checkout(:checkout, _from, {_id, :broken}, pool), do: {:remove, :broken, pool}

  def handle_checkout(:checkout, _from, {id, :fresh} = worker, pool),
    do: {:ok, id, worker, %{pool | out: pool.out + 1}}

  @impl true
  def handle_checkin(:ok, _from, worker, pool), do: {:ok, worker, %{pool | out: pool.out - 1}}

  def handle_checkin(:broken, _from, {id, _}, pool),
    do: {:ok, {id, :broken}, %{pool | out: pool.out - 1}}

  def handle_checkin(:close, _from, _worker, pool),
    do: {:remove, :closed, %{pool | out: pool.out - 1}}

  @impl true
  def handle_cancelled(:checked_out, pool), do: {:ok, %{pool | out: pool.out - 1}}
  def handle_cancelled(:queued, pool), do: {:ok, pool}

  @impl true
  def terminate_worker(_reason, _worker, pool), do: {:ok, pool}
end

defmodule Borrower do
  # On each move, checks a worker out, publishes that it holds it and then
  # that it holds none, and chooses to return it, break it, close it, or exit
  # while holding it, which cancels the checkout, catching its own exit. Or it
  # checks a worker out from a process of its own that is killed while holding
  # it, and waits for it. Choosing once it holds a worker explores the
  # checkout once for every way to give it back.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{pool: pool}, _arg), do: %{pool: pool, holding: nil}

  def step(%{pool: pool} = state) do
    choices do
      :borrow ->
        try do
          NimblePool.checkout!(
            pool,
            :checkout,
            fn _from, id ->
              _ = Lynx.Client.update(%{state | holding: id})
              _ = Lynx.Client.update(state)

              case choose([:ok, :broken, :close, :cancel]) do
                :cancel -> exit(:cancelled)
                checkin -> {:ok, checkin}
              end
            end,
            :infinity
          )
        catch
          :exit, :cancelled -> :ok
        end

      :kill ->
        {pid, ref} =
          spawn_monitor(fn ->
            NimblePool.checkout!(
              pool,
              :checkout,
              fn _, _ ->
                Process.exit(self(), :kill)
                Process.sleep(:infinity)
              end,
              :infinity
            )
          end)

        receive do
          {:DOWN, ^ref, _, ^pid, :killed} -> :ok
        end
    end

    {:ok, state}
  end
end

defmodule NimblePoolProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case
  # Checking the laws in the kernel takes minutes.
  @moduletag timeout: :infinity

  # What checks the laws the kernel can check, from `--trust kernel`, and
  # otherwise compiled code.
  {options, _} = OptionParser.parse!(System.argv(), strict: [trust: :string])

  @trust (case Keyword.get(options, :trust, "native") do
            "native" -> :native
            "kernel" -> :kernel
            other -> raise ArgumentError, "--trust must be native or kernel, got: #{other}"
          end)

  # The pool holds no more workers than its size, idle or checked out, nor
  # the same worker twice, and its Resource pool state counts those checked
  # out. A lazy pool holds exactly its size, counting the workers it may
  # still start, while an eager pool holds fewer as it starts the workers it
  # replaces. Callers wait only while no worker is idle and, in a lazy pool,
  # none can be started. The checks recurse rather than use Enum, which
  # brings more code into every run and takes longer to check.
  def pool_ok?(%{resources: resources, requests: requests, lazy: lazy, state: pool}, size) do
    requests = Map.values(requests)
    idle = idle(:queue.to_list(resources))
    out = for_out(requests)
    held = length(idle) + length(out)

    if(lazy, do: held + lazy == size, else: held <= size) and distinct?(idle ++ ids(out)) and
      pool.out == length(out) and
      (not waiting?(requests) or (idle == [] and (lazy == nil or lazy == 0)))
  end

  # Every worker a borrower says it holds is checked out to it.
  def holders_hold?([{_, %{requests: requests}}], borrowers) do
    held(borrowers) -- for_out(Map.values(requests)) == []
  end

  # The pool tracks no requests or monitors, and can again start or hand out
  # as many workers as its size.
  def drained?([{_, %{requests: requests, monitors: monitors} = pool}], size) do
    requests == %{} and monitors == %{} and
      :queue.len(pool.resources) + (pool.lazy || 0) == size
  end

  defp idle([]), do: []
  defp idle([{{id, _}, _} | resources]), do: [id | idle(resources)]

  defp for_out([]), do: []
  defp for_out([{pid, _, :state, {id, _}} | requests]), do: [{pid, id} | for_out(requests)]
  defp for_out([_ | requests]), do: for_out(requests)

  defp ids([]), do: []
  defp ids([{_, id} | out]), do: [id | ids(out)]

  defp waiting?([]), do: false
  defp waiting?([{_, _, :command, _, _} | _]), do: true
  defp waiting?([_ | requests]), do: waiting?(requests)

  defp held([]), do: []
  defp held([{_, %{holding: nil}} | borrowers]), do: held(borrowers)
  defp held([{pid, %{holding: id}} | borrowers]), do: [{pid, id} | held(borrowers)]

  defp distinct?([]), do: true
  defp distinct?([id | ids]), do: not :lists.member(id, ids) and distinct?(ids)

  laws "NimblePool" do
    # The pool calls its worker's callbacks by name, and checks which ones
    # it exports.
    dynamic &Resource.init_worker/1
    dynamic &Resource.handle_checkout/4
    dynamic &Resource.handle_checkin/4
    dynamic &Resource.handle_cancelled/2
    dynamic &Resource.terminate_worker/3

    # Every module of the program is loaded, as in a release, so
    # Code.ensure_loaded/1 never loads the worker's module.
    cutoff &:code.get_mode/0
    cutoff &:code.call/1
    cutoff &:code.ensure_prepare_loading/3
    cutoff &:erlang.garbage_collect/0

    # The pool has no idle timeout, no deadlines, and callers that find it by
    # pid, so it never reads the clock or looks up names. An eager pool builds
    # its workers from an increasing range, which never warns, and which
    # Enum.reduce/3 walks without Enumerable.
    cutoff_impls Enumerable, except: [List]
    cutoff &IO.warn_once/3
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

    # Two borrowers of a pool of one worker, lazy or eager, each take one
    # move. The server's argument is the one NimblePool.start_link(worker:
    # {Resource, %{next: 0, out: 0}}, pool_size: 1, lazy: lazy) passes to
    # NimblePool.init/1.

    # Whatever each borrower chooses, a borrower holds only a worker the pool
    # checked out to it, and the pool keeps pool_ok?/2 as it runs.
    server_law lazy_checkouts_are_exclusive,
      config: %{
        servers: %{pool: {NimblePool, {Resource, %{next: 0, out: 0}, 1, true, nil, -1}}},
        clients: %{borrowers: {Borrower, nil}}
      },
      bound: [moves: 1, instances: 2],
      invariants: [pool: pool_ok?(state, 1)],
      always: holders_hold?(states.servers.pool, states.clients.borrowers),
      trust: :native,
      proof: ~LEAN"""
      refine ⟨16, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «lazy_checkouts_are_exclusive:server/0» Erlang.program.fun_table 16) 1 2 4096
        (by first | lynx_check | lynx_counterexample)
      """

    server_law eager_checkouts_are_exclusive,
      config: %{
        servers: %{pool: {NimblePool, {Resource, %{next: 0, out: 0}, 1, false, nil, -1}}},
        clients: %{borrowers: {Borrower, nil}}
      },
      bound: [moves: 1, instances: 2],
      invariants: [pool: pool_ok?(state, 1)],
      always: holders_hold?(states.servers.pool, states.clients.borrowers),
      trust: :native,
      proof: ~LEAN"""
      refine ⟨16, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «eager_checkouts_are_exclusive:server/0» Erlang.program.fun_table 16) 1 2 4096
        (by first | lynx_check | lynx_counterexample)
      """

    # Every borrower finishes, and the pool ends drained?/2.
    server_law lazy_borrowers_finish,
      config: %{
        servers: %{pool: {NimblePool, {Resource, %{next: 0, out: 0}, 1, true, nil, -1}}},
        clients: %{borrowers: {Borrower, nil}}
      },
      bound: [moves: 1, instances: 2],
      ensures: drained?(states.servers.pool, 1),
      trust: @trust,
      proof: ~LEAN"""
      refine ⟨16, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «lazy_borrowers_finish:server/0» Erlang.program.fun_table 16) 1 2 4096
        (by first | lynx_check | lynx_counterexample)
      """

    server_law eager_borrowers_finish,
      config: %{
        servers: %{pool: {NimblePool, {Resource, %{next: 0, out: 0}, 1, false, nil, -1}}},
        clients: %{borrowers: {Borrower, nil}}
      },
      bound: [moves: 1, instances: 2],
      ensures: drained?(states.servers.pool, 1),
      trust: @trust,
      proof: ~LEAN"""
      refine ⟨16, ?_⟩
      exact Lynx.Servers.concurrent_of_check
        (Lynx.apply «eager_borrowers_finish:server/0» Erlang.program.fun_table 16) 1 2 4096
        (by first | lynx_check | lynx_counterexample)
      """
  end
end
