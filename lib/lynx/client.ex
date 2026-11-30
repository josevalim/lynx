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
end
