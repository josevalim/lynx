defmodule LynxTest do
  use ExUnit.Case, async: true

  import Lynx.Lean, only: [sigil_LEAN: 2]

  describe "translate/3" do
    @tag :tmp_dir
    test "translates functions and their callees without laws", %{tmp_dir: tmp_dir} do
      defmodule Translated do
        use Lynx.Recorder

        def total(list), do: :lists.sum(list) + helper()
        def unused, do: make_ref()

        defp helper, do: 1
      end

      assert [
               %{status: :ok, module: "Erlang.lists", theorems: []},
               %{status: :ok, module: "Elixir.LynxTest.Translated", theorems: [], file: file}
             ] = Lynx.translate([{Translated, :total, 1}], tmp_dir)

      assert file == __ENV__.file
      assert File.exists?(Path.join(tmp_dir, "Erlang/lists.lean"))

      source = File.read!(Path.join(tmp_dir, "Elixir/LynxTest/Translated.lean"))
      assert source =~ "public import Erlang.lists"
      assert source =~ "def «total/1»"
      assert source =~ "def «helper/0»"
      refute source =~ "unused"
    end

    test "rejects invalid functions" do
      assert_raise ArgumentError, "no functions given to translate", fn ->
        Lynx.translate([], "lean")
      end

      assert_raise ArgumentError, "expected {module, function, arity}, got: :lists", fn ->
        Lynx.translate([:lists], "lean")
      end
    end
  end

  describe "verify/3" do
    @tag :tmp_dir
    test "verifies laws about a module compiled in memory", %{tmp_dir: tmp_dir} do
      {:module, _module, binary, _} =
        defmodule Laws do
          @compile :debug_info

          def checked, do: identity(true)
          def another, do: true
          def unused, do: make_ref()

          defp identity(value), do: value
        end

      laws = [
        %{name: {:checked, []}, ensures: :checked, proof: "rfl"},
        %{name: {:another, []}, ensures: :another, proof: ~LEAN"exact «checked/0»"}
      ]

      assert [
               %{
                 status: :ok,
                 diagnostics: [],
                 module: "Elixir.LynxTest.Laws",
                 file: file,
                 time_ms: time,
                 cached: cached
               },
               %{status: :ok, diagnostics: [], module: "Elixir.LynxTest.Laws._laws", file: file}
             ] = Lynx.verify(binary, laws, debug_dir: tmp_dir, debug: :lean)

      source = File.read!(Path.join(tmp_dir, "Elixir/LynxTest/Laws.lean"))
      laws = File.read!(Path.join(tmp_dir, "Elixir/LynxTest/Laws/_laws.lean"))

      assert file == __ENV__.file
      assert is_integer(time) and time >= 0
      assert is_boolean(cached)
      assert laws =~ "«checked/0»"
      assert laws =~ "«another/0»"
      assert source =~ "«identity/1»"
      refute source =~ "«unused/0»"
    end

    @tag :tmp_dir
    test "verifies laws with termination suffix options", %{tmp_dir: tmp_dir} do
      {:module, module, binary, _} =
        defmodule TerminationSuffix do
          @compile :debug_info

          def increment(value) when is_integer(value), do: increment(value + 1)
          def increment(_value), do: true

          def stops_requires(value), do: is_atom(value)
          def stops_ensures(value), do: increment(value)
        end

      laws = [
        %{
          name: {:stops, [Lynx.var(:value)]},
          requires: :stops_requires,
          ensures: :stops_ensures,
          proof: ~LEAN"""
          cases value <;> simp [«stops_requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«stops_ensures/1», «increment/1».eq_def]
          """
        }
      ]

      suffix = ~LEAN"""
      partial_fixpoint monotonicity by
        intro f g h n
        cases n <;> simp
        all_goals first | exact h _ | exact Lean.Order.PartialOrder.rel_refl
      """

      assert [%{status: :ok, diagnostics: []}, %{status: :ok, diagnostics: []}] =
               Lynx.verify(binary, laws,
                 termination_suffixes: %{{module, :increment, 1} => suffix},
                 debug_dir: tmp_dir,
                 debug: :lean
               )

      path = Path.join([tmp_dir | String.split(Atom.to_string(module), ".")]) <> ".lean"
      assert File.read!(path) =~ "partial_fixpoint monotonicity by"
    end

    test "reports proof failures at the location of their Lean source" do
      {:module, _module, binary, _} =
        defmodule Failing do
          @compile :debug_info
          def falsehood, do: false
        end

      line = __ENV__.line + 1
      proof = ~LEAN"exact ("

      assert [
               %{status: :ok},
               %{status: :error, diagnostics: [%{file: file, line: ^line, severity: :error}]}
             ] =
               Lynx.verify(binary, [%{name: {:falsehood, []}, ensures: :falsehood, proof: proof}],
                 cache: false
               )

      assert file == __ENV__.file
    end

    test "rejects invalid laws" do
      {:module, _module, binary, _} =
        defmodule Invalid do
          @compile :debug_info
          def truth(_), do: true
        end

      for {laws, message} <- [
            {[], "no laws given for LynxTest.Invalid"},
            {[:truth], "law must be a map with :name as {name, params}, got: :truth"},
            {[%{name: {:law, [Lynx.var(:x)]}, ensures: :truth}],
             "law law requires a :proof, as a binary or Lynx.Lean value"},
            {[%{name: {:law, [Lynx.var(:x)]}, proof: "rfl"}],
             "law law requires an :ensures, :reaches, or :always function name"},
            {[%{name: {:law, [Lynx.var(:x)]}, ensures: :truth, reaches: :truth, proof: "rfl"}],
             "law law accepts only one of :ensures, :reaches, and :always"},
            {[%{name: {:law, [Lynx.var(:x), Lynx.var(:x)]}, ensures: :truth, proof: "rfl"}],
             "law parameters must be variables with unique names, got: " <>
               "[%Lynx.Var{name: :x}, %Lynx.Var{name: :x}]"},
            {[%{name: {:law, [:x]}, ensures: :truth, proof: "rfl"}],
             "law parameters must be variables with unique names, got: [:x]"},
            {[%{name: {:law, [Lynx.var(:x)]}, ensures: :truth, proof: "rfl", expects: :truth}],
             ~r/unknown law key :expects/},
            {[
               %{name: {:law, [Lynx.var(:x)]}, ensures: :truth, proof: "rfl"},
               %{name: {:law, [Lynx.var(:y)]}, ensures: :truth, proof: "rfl"}
             ], "law law/1 is given more than once"}
          ] do
        assert_raise ArgumentError, message, fn -> Lynx.verify(binary, laws) end
      end

      assert_raise CompileError, ~r"undefined function LynxTest.Invalid.missing/1", fn ->
        Lynx.verify(binary, [%{name: {:law, [Lynx.var(:x)]}, ensures: :missing, proof: "rfl"}])
      end
    end
  end

  describe "~LEAN" do
    test "preserves inline positions" do
      line = __ENV__.line + 1
      proof = ~LEAN"rfl"

      assert %Lynx.Lean{source: "rfl", indentation: 0, span: {^line, 21}, file: file} = proof
      assert file == __ENV__.file
    end

    test "preserves heredoc positions and indentation" do
      line = __ENV__.line + 3

      proof = ~LEAN"""
      rfl
      """

      assert %Lynx.Lean{source: "rfl\n", indentation: 6, span: {^line, 7}} = proof
    end
  end
end
