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

defmodule Lynx.Support.ChoosingBumper do
  @moduledoc false
  # On each move, skips the counter, bumps it, or stops with `:done`,
  # counting its bumps. It bumps at most once: its third clause never holds
  # within a move, and raises if a law ever runs it.
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: %{counter: counter, bumps: 0}

  def step(%{counter: counter, bumps: bumps} = state) do
    choices do
      :skip ->
        {:ok, state}

      :bump when bumps == 0 ->
        _ = GenServer.call(counter, :bump, :infinity)
        {:ok, %{state | bumps: bumps + 1}}

      :again when bumps > 0 ->
        :erlang.error(:condition_does_not_hold)

      :stop ->
        {:stop, :done, state}
    end
  end
end

defmodule Lynx.Support.SeeingBumper do
  @moduledoc false
  # Bumps the counter on each move, publishing the count it was given until
  # it publishes that it forgot it.
  use Lynx.Client

  def init(%{counter: counter}, _arg), do: %{counter: counter, seen: nil}

  def step(%{counter: counter} = state) do
    seen = GenServer.call(counter, :bump, :infinity)
    _ = Lynx.Client.update(%{state | seen: seen})
    {:ok, Lynx.Client.update(%{state | seen: nil})}
  end
end

defmodule Lynx.Support.CountingBumper do
  @moduledoc false
  # Bumps the counter once on each move, or once or twice by choice when its
  # argument is 2.
  use Lynx.Client

  def init(%{counter: counter}, most), do: {counter, most}

  def step({counter, most} = state) do
    times = if most == 2, do: choose(1..2), else: 1
    _ = GenServer.call(counter, :bump, :infinity)
    if times == 2, do: GenServer.call(counter, :bump, :infinity)
    {:ok, state}
  end
end
