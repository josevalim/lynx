defmodule Lynx.Support.Lock do
  @moduledoc false
  # A lock granted to one caller at a time, in the order they ask for it.
  use GenServer

  def init(:ok), do: {:ok, %{holder: nil, waiting: []}}

  def handle_call(:lock, from, %{holder: nil} = state), do: {:reply, :ok, %{state | holder: from}}

  def handle_call(:lock, from, %{waiting: waiting} = state),
    do: {:noreply, %{state | waiting: waiting ++ [from]}}

  def handle_call(:unlock, _from, %{waiting: []} = state),
    do: {:reply, :ok, %{state | holder: nil}}

  def handle_call(:unlock, _from, %{waiting: [next | rest]} = state) do
    GenServer.reply(next, :ok)
    {:reply, :ok, %{state | holder: next, waiting: rest}}
  end
end

defmodule Lynx.Support.Locker do
  @moduledoc false
  # Takes and releases the lock on each move.
  @behaviour Lynx.Client

  def init(%{lock: lock}, _arg), do: lock

  def step(lock) do
    :ok = GenServer.call(lock, :lock, :infinity)
    :ok = GenServer.call(lock, :unlock, :infinity)
    {:ok, lock}
  end
end
