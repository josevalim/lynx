defmodule Lynx.ClientTest do
  use ExUnit.Case, async: true

  defmodule Picker do
    use Lynx.Client

    def init(_servers, holds), do: holds

    def turn(holds) do
      choices do
        :always -> {:ok, :always}
        :held when holds -> {:ok, :held}
        :never when nil -> {:ok, :never}
      end
    end

    def pick(enumerable), do: choose(enumerable)

    def counted do
      choices do
        :a when send(self(), :a) -> :a
        :b when send(self(), :b) -> :b
      end
    end

    def nothing do
      choices do
        :never when false -> :never
      end
    end
  end

  # Compiles a client whose turn is the given choices.
  defp compile_client(clauses, name) do
    Code.compile_string("""
    defmodule #{inspect(Module.concat(__MODULE__, name))} do
      use Lynx.Client
      def init(_servers, x), do: x
      def turn(x) do
        choices do
          #{clauses}
        end
      end
    end
    """)

    Module.concat(__MODULE__, name)
  end

  test "choose/1 chooses from lists and increasing ranges of step 1" do
    assert Picker.pick([:a]) == :a
    assert Picker.pick(1..3) in 1..3
    assert_raise Enum.EmptyError, fn -> Picker.pick([]) end

    for enumerable <- [3..1//-1, 1..5//2, 1..0//1, %{a: 1}] do
      assert_raise FunctionClauseError, fn -> Picker.pick(enumerable) end
    end
  end

  test "update/1 returns the state outside a law" do
    assert Lynx.Client.update(%{holding: false}) == %{holding: false}
  end

  test "choices/1 runs only clauses whose condition holds" do
    assert Enum.uniq(for _ <- 1..50, do: Picker.turn(false)) == [{:ok, :always}]

    assert Enum.sort(Enum.uniq(for _ <- 1..50, do: Picker.turn(true))) ==
             [{:ok, :always}, {:ok, :held}]

    assert_raise Enum.EmptyError, fn -> Picker.nothing() end
  end

  test "choices/1 evaluates each condition once" do
    assert Picker.counted() in [:a, :b]
    assert_received :a
    assert_received :b
    refute_received _
  end

  test "choices/1 grows linearly with clauses" do
    clauses = Enum.map_join(1..30, "\n", &":c#{&1} when x == #{&1} -> #{&1}")
    assert compile_client(clauses, Many).turn(7) == 7
  end

  test "choices/1 rejects clauses that are not named by distinct atoms" do
    assert_raise ArgumentError, ~r/named by atoms/, fn ->
      defmodule Bad0 do
        use Lynx.Client
        def init(_servers, x), do: x

        def turn(x) do
          choices do
            x -> 1
          end
        end
      end
    end

    assert_raise ArgumentError, ~r/expects distinct names/, fn ->
      defmodule Bad1 do
        use Lynx.Client
        def init(_servers, x), do: x

        def turn(x) do
          choices do
            :a -> 1
            :a -> 2
          end
        end
      end
    end

    assert_raise ArgumentError, ~r/expects clauses of the form name -> body/, fn ->
      defmodule Bad2 do
        use Lynx.Client
        def init(_servers, x), do: x

        def turn(x) do
          choices do
            :a, :b -> 1
          end
        end
      end
    end

    assert_raise ArgumentError, ~r/expects a single condition after when/, fn ->
      defmodule Bad3 do
        use Lynx.Client
        def init(_servers, x), do: x

        def turn(x) do
          choices do
            :a when true when false -> 1
          end
        end
      end
    end
  end
end
