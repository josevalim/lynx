defmodule Lynx.Support.Lock do
  @moduledoc false
  # A lock granted to one caller at a time, in the order they ask for it.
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

defmodule Lynx.Support.HoldingLocker do
  @moduledoc false
  # Takes and releases the lock on each move, publishing whether it holds it
  # once it does, and before it asks to release it.
  @behaviour Lynx.Client

  def init(%{lock: lock}, _arg), do: %{lock: lock, holding: false}

  def step(%{lock: lock} = state) do
    :ok = GenServer.call(lock, :lock, :infinity)
    _ = Lynx.Client.update(%{state | holding: true})
    state = Lynx.Client.update(%{state | holding: false})
    :ok = GenServer.call(lock, :unlock, :infinity)
    {:ok, state}
  end
end

defmodule Lynx.Support.ChoosingLocker do
  @moduledoc false
  # On each move, takes and releases the lock, or skips it, counting how
  # many times it took it.
  @behaviour Lynx.Client

  def init(%{lock: lock}, _arg), do: %{lock: lock, locks: 0}

  def step(%{lock: lock, locks: locks} = state) do
    if Lynx.Client.choose([false, true]) do
      :ok = GenServer.call(lock, :lock, :infinity)
      :ok = GenServer.call(lock, :unlock, :infinity)
      {:ok, %{state | locks: locks + 1}}
    else
      {:ok, state}
    end
  end
end
