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
  # Takes and releases the lock on each move once, or once or twice by
  # choice when its argument is 2.
  use Lynx.Client

  def init(%{lock: lock}, most), do: {lock, most}

  def step({lock, most} = state) do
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

defmodule Lynx.Support.HoldingLocker do
  @moduledoc false
  # Takes and releases the lock on each move, publishing whether it holds it
  # once it does, and before it asks to release it.
  use Lynx.Client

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
  # On each move, skips the lock, takes and releases it, or stops with
  # `:crashed`, counting how many times it took it. It takes it at most once: its third clause
  # never holds within a move, and raises if a law ever runs it.
  use Lynx.Client

  def init(%{lock: lock}, _arg), do: %{lock: lock, locks: 0}

  def step(%{lock: lock, locks: locks} = state) do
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

defmodule Lynx.Support.Counter do
  @moduledoc false
  # Replies to each bump with its count, and increments it.
  use GenServer

  def init(count), do: {:ok, count}

  def handle_call(:bump, _from, count), do: {:reply, count, count + 1}
end

defmodule Lynx.Support.Bumper do
  @moduledoc false
  # Bumps the counter on each move.
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: counter

  def step(counter) do
    _ = GenServer.call(counter, :bump, :infinity)
    {:ok, counter}
  end
end
