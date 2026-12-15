defmodule Lynx.Client do
  @moduledoc """
  A behaviour for the clients of the servers a law runs.

  A client is a process that runs its module's callbacks: `c:init/2` once, then
  `c:turn/1` for each of its turns, up to its budget of turns. It exits with
  reason `:normal` once they are used.

  `use Lynx.Client` declares the behaviour and imports `choose/1` and
  `choices/1`, which a client uses to try every alternative in a law, and
  `update/1`, which records its state in the middle of a turn.

      defmodule Locker do
        use Lynx.Client

        def init(%{lock: lock}, _arg), do: %{lock: lock}

        def turn(%{lock: lock} = state) do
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
  Takes one turn of the client from its state.

  Return `{:ok, state}` to continue with the new state, or
  `{:stop, reason, state}` to exit with `reason`. In a law, stopping is never
  a failure, whatever the reason, while raising or any other return fails the law.
  Any other return exits with `{:bad_return_value, value}`. 

      choices do
        :work -> {:ok, work(state)}
        :quit -> {:stop, :normal, state}
        :crash -> {:stop, :crashed, state}
      end
  """
  @callback turn(state :: term()) ::
              {:ok, state :: term()} | {:stop, reason :: term(), state :: term()}

  @doc """
  Records the state the client is in, in the middle of a turn, and returns it.

  A law that states `:always` (see `Lynx.Case.unbounded_server_law/2`) reads the state
  each turn starts with and the state each client ends with. Updating the
  state records it before what comes next in the turn, so the law reads it
  from then on:

      def turn(%{lock: lock, holding: true} = state) do
        state = Lynx.Client.update(%{state | holding: false})
        GenServer.cast(lock, {:unlock, self()})
        {:ok, state}
      end

  Outside a law, it returns the state.
  """
  @spec update(state) :: state when state: term()
  def update(state), do: state

  @doc """
  Chooses a value of a list, or of a range of step 1 that is not empty.

  In a law, the exploration follows every value, so a law holds whichever
  value a client chooses. Outside a law, it returns a random value, as
  `Enum.random/1` does. An empty list raises `Enum.EmptyError`.

      def turn(state) do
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

  @doc """
  Runs the body of one of the clauses whose condition holds.

  Each clause has an atom naming it, an optional condition after `when`, and
  a body:

      use Lynx.Client

      def turn(state) do
        choices do
          :skip ->
            {:ok, state}

          :unlock when state.holding ->
            :ok = GenServer.call(state.lock, :unlock, :infinity)
            {:ok, %{state | holding: false}}
        end
      end

  Conditions are expressions, which hold as in `if/2` unless they are `false`
  or `nil`. They are evaluated once each, before choosing, and variables they
  bind are visible in every body and after `choices`, as with `if/2`. In a law, the exploration
  follows every clause whose condition holds. Outside a law, it runs one at
  random. When no condition holds, it raises `Enum.EmptyError`.

  Names must be distinct, and show which clause a run took.
  """
  defmacro choices(do: block) do
    clauses =
      for clause <- List.wrap(block) do
        case clause do
          {:->, _, [[{:when, _, [_name, {:when, _, _}]}], _body]} ->
            raise ArgumentError, "choices expects a single condition after when"

          {:->, _, [[{:when, _, [name, condition]}], body]} when is_atom(name) ->
            {name, condition, body}

          {:->, _, [[name], body]} when is_atom(name) ->
            {name, true, body}

          other ->
            raise ArgumentError,
                  "choices expects clauses of the form name -> body, named by atoms, " <>
                    "got: #{Macro.to_string(other)}"
        end
      end

    Enum.reduce(clauses, MapSet.new(), fn {name, _condition, _body}, seen ->
      if name in seen do
        raise ArgumentError, "choices expects distinct names, got #{inspect(name)} twice"
      end

      MapSet.put(seen, name)
    end)

    {entries, branches} =
      clauses
      |> Enum.with_index(fn {name, condition, body}, index ->
        entry = {:{}, [], [name, index, condition]}
        branch = hd(quote generated: true, do: (unquote(index) -> unquote(body)))
        {entry, branch}
      end)
      |> Enum.unzip()

    quote generated: true do
      case Lynx.Client.__choices__(unquote(entries)) do
        unquote(branches)
      end
    end
  end

  @doc false
  # The index of one of the `{name, index, condition}` clauses of
  # `choices/1` whose condition holds.
  def __choices__(clauses) when is_list(clauses) do
    available =
      for {name, index, condition} <- clauses, condition not in [false, nil], do: {name, index}

    elem(choose(available), 1)
  end

  @doc """
  Declares the `Lynx.Client` behaviour, and imports `choose/1`, `choices/1`
  and `update/1`.
  """
  defmacro __using__(options) do
    if options != [] do
      raise ArgumentError, "use Lynx.Client expects no options, got: #{inspect(options)}"
    end

    quote do
      @behaviour Lynx.Client
      import Lynx.Client, only: [choose: 1, choices: 1, update: 1]
    end
  end
end
