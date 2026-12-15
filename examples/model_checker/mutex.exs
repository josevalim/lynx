# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/model_checker/mutex.exs
#
# Mutual exclusion through a lock server. A worker calls the server to take
# the lock, which replies at once when it is free, or later, when the holder
# casts it an unlock and the worker is next in line. A worker holding the lock
# first records that it no longer does, with Lynx.Client.update/1, and then
# casts the unlock naming itself.
#
# The first law checks two workers, two turns each. The second holds for any
# number of workers, each taking any number of turns: at every point of every
# run, at most one worker carries a state holding the lock. Its proof
# (mutex/postlude) counts messages: a worker holding the lock received more
# grants than it sent unlocks, so the server sent it more grants than it
# received its unlocks, and the server grants only while every other worker
# was granted no more than it unlocked. A grant is a reply like any other, so
# what the server guarantees depends on whom each grant goes to. The modules
# use Lynx.Recorder, as modules defined in a script have no BEAM file to
# translate.
ExUnit.start()

defmodule Mutex do
  use Lynx.Recorder
  use GenServer

  def init(_), do: {:ok, %{holder: nil, waiting: []}}

  # Grants the lock to a caller when free, or queues it.
  def handle_call(:lock, {pid, _tag}, %{holder: nil} = state),
    do: {:reply, :ok, %{state | holder: pid}}

  def handle_call(:lock, from, %{waiting: waiting} = state),
    do: {:noreply, %{state | waiting: waiting ++ [from]}}

  # Releases the lock its holder names, handing it to the next caller.
  def handle_cast({:unlock, pid}, %{holder: pid, waiting: []} = state),
    do: {:noreply, %{state | holder: nil}}

  def handle_cast({:unlock, pid}, %{holder: pid, waiting: [{next, _tag} = from | rest]} = state) do
    GenServer.reply(from, :ok)
    {:noreply, %{state | holder: next, waiting: rest}}
  end

  def handle_cast(_, state), do: {:noreply, state}
end

defmodule Worker do
  use Lynx.Recorder
  use Lynx.Client

  def init(%{lock: lock}, _), do: %{lock: lock, holding: false}

  def turn(%{lock: lock, holding: false} = worker) do
    :ok = GenServer.call(lock, :lock, :infinity)
    {:ok, %{worker | holding: true}}
  end

  def turn(%{lock: lock, holding: true} = worker) do
    worker = update(%{worker | holding: false})
    GenServer.cast(lock, {:unlock, self()})
    {:ok, worker}
  end
end

defmodule MutexProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

  laws "mutex" do
    postlude "mutex/postlude"

    def holders([]), do: 0
    def holders([%{state: %{holding: true}} | rest]), do: 1 + holders(rest)
    def holders([_ | rest]), do: holders(rest)

    server_law exclusive,
      servers: [lock: {Mutex, nil}],
      clients: [workers: {Worker, nil}],
      turns: 2,
      instances: 2,
      ensures: holders(clients.workers) <= 1,
      proof: ~LEAN"""
      lynx_check
      """

    unbounded_server_law exclusive_any,
      servers: [lock: {Mutex, nil}],
      clients: [workers: {Worker, nil}],
      always: holders(clients.workers) <= 1,
      proof: ~LEAN"""
      intro depth turns instances
      exact MutexProof.always_root _ (.integer instances)
      """
  end
end
