defmodule Lynx.Client do
  @moduledoc """
  A behaviour for the clients of the servers a law runs.

  A client is a process that runs its module's callbacks: `c:init/2` once, then
  `c:step/1` on each of its turns, up to its budget of moves. It exits with
  reason `:normal` once the moves are used.

      defmodule Locker do
        @behaviour Lynx.Client

        def init(%{lock: lock}, _arg), do: %{lock: lock}

        def step(%{lock: lock} = state) do
          :ok = GenServer.call(lock, :lock)
          :ok = GenServer.call(lock, :unlock)
          {:ok, state}
        end
      end
  """

  @doc """
  Returns the client's initial state, given the pids of the servers, keyed by
  their names, and the client's argument.
  """
  @callback init(servers :: %{atom() => pid()}, arg :: term()) :: state :: term()

  @doc """
  Takes one move of the client from its state.

  Return `{:ok, state}` to continue with the new state, or
  `{:stop, reason, state}` to exit with `reason`. Any other return exits with
  `{:bad_return_value, value}`.
  """
  @callback step(state :: term()) ::
              {:ok, state :: term()} | {:stop, reason :: term(), state :: term()}

  @doc """
  Publishes the client's state in the middle of a step, and returns it.

  In a law with an `:always` property, a client's state is published when
  `c:init/2` and `c:step/1` return, for the property to read. While a step
  waits, for example on a call, the property sees the state from before the
  step. Publish the state before such a call when its effects must be visible
  first, as a client releasing a lock does before asking to unlock:

      state = Lynx.Client.update(%{state | holding: false})
      :ok = GenServer.call(state.lock, :unlock)

  It is meant for `c:step/1`. Servers evaluate `:always` properties only when
  they publish, so a state that a later update replaces before any server
  callback is never seen. A law publishes the update even when its property
  does not read the states, so in a law whose `:expects` or `:reaches` read
  them, it is the client's last state if the client exits in the middle of a
  step. Outside a law, it returns the state.
  """
  @spec update(state) :: state when state: term()
  def update(state), do: state

  @doc """
  Chooses a value of a list, or of a range of step 1 that is not empty.

  In a law, the exploration follows every value, so a law holds whichever
  value a client chooses. Outside a law, it returns a random value, as
  `Enum.random/1` does. An empty list raises `Enum.EmptyError`.

      def step(state) do
        amount = Lynx.Client.choose(1..3)
        :ok = GenServer.call(state.counter, {:add, amount})
        {:ok, state}
      end

  Each value is a run of its own, so the number of runs grows with the size
  of every list or range a client chooses from.
  """
  @spec choose(list() | Range.t()) :: term()
  def choose(enumerable)
      when is_list(enumerable)
      when is_struct(enumerable, Range) and enumerable.step === 1 and
             enumerable.last >= enumerable.first,
      do: Enum.random(enumerable)
end
