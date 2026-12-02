defmodule Lynx.CaseTest do
  use ExUnit.Case

  import ExUnit.CaptureIO

  setup_all do
    old_opts = ExUnit.configuration()

    ExUnit.configure(
      autorun: false,
      seed: 0,
      colors: [enabled: false],
      include: [],
      exclude: [],
      only_test_ids: nil,
      max_failures: :infinity
    )

    on_exit(fn -> ExUnit.configure(old_opts) end)
  end

  test "cutoffs allow unreachable dependencies but cannot prove a reached call returns" do
    defmodule Cutoffs do
      use ExUnit.Case, register: false
      use Lynx.Case

      def choose(true), do: true
      def choose(value), do: unavailable(value)
      def unavailable(value), do: :erlang.nif_error(value)

      laws "unreached" do
        cutoff &__MODULE__.unavailable/1

        law returns(value),
          requires: value,
          expects: choose(value),
          proof: ~LEAN"""
          have actual : value = .atom "true" := by simpa [«returns:requires/1»] using requires
          subst value
          simp [«returns:ensures/1», «choose/1»]
          """
      end

      laws "reached" do
        cutoff &__MODULE__.unavailable/1

        law cannot_claim_return,
          expects: choose(false),
          proof: ~LEAN"""
          simp [«cannot_claim_return:ensures/0», «choose/1», «unavailable/1»]
          """
      end
    end

    output =
      capture_io(fn ->
        send(self(), {:cutoff_results, ExUnit.run([Cutoffs])})
      end)

    assert_receive {:cutoff_results, results}
    assert results == %{failures: 1, skipped: 0, total: 2, excluded: 0}, output
    assert output =~ "laws reached"
    assert output =~ "proof for law cannot_claim_return() failed"
    refute output =~ "CompileError"
  end

  test "cutoff_impls cuts off the implementations a protocol call does not reach" do
    defmodule CutoffImpls do
      use ExUnit.Case, register: false
      use Lynx.Case

      def unique(list) when is_list(list), do: Enum.uniq(list)

      laws "uncut" do
        law uncut, expects: unique([]) == []
      end

      laws "cut" do
        cutoff_impls Enumerable, except: [List]
        cutoff &Enum.reduce_range/5

        law unique_lists(value),
          requires: value == [],
          expects: unique(value) == [],
          proof: ~LEAN"""
          have actual : value = .nil := by
            simpa [«unique_lists:requires/1», Erlang.erlang.«==/2»] using requires
          subst value
          exact ⟨0, fun _ _ => by
            simp [«unique_lists:ensures/1», «unique/1», Elixir.Enum.«uniq/1»,
              Elixir.Enum.«uniq_by/2», Elixir.Enum.«uniq_list/3»,
              Erlang.erlang.«is_list/1»,
              Erlang.erlang.«==/2»]⟩
          """
      end
    end

    output =
      capture_io(fn ->
        send(self(), {:cutoff_impls_results, ExUnit.run([CutoffImpls])})
      end)

    assert_receive {:cutoff_impls_results, results}
    assert results == %{failures: 1, skipped: 0, total: 2, excluded: 0}, output
    assert output =~ "laws uncut"
    assert output =~ "Enumerable.File.Stream.reduce/3"
    refute output =~ "laws cut"
  end

  test "reports translation failures" do
    defmodule TranslationFailure do
      use ExUnit.Case, register: false
      use Lynx.Case

      laws "valid" do
        law valid, expects: true
      end

      laws "unsupported" do
        law unsupported, expects: :erlang.nif_error(:unsupported)
      end
    end

    output =
      capture_io(fn ->
        assert ExUnit.run([TranslationFailure]) ==
                 %{failures: 1, skipped: 0, total: 2, excluded: 0}
      end)

    assert output =~ "laws unsupported"
    assert output =~ "CompileError"
    assert output =~ "unsupported built-in function :erlang.nif_error/1"
  end

  test "prints Lean warnings of verified laws" do
    defmodule Warnings do
      use ExUnit.Case, register: false
      use Lynx.Case

      laws "unused simp argument" do
        law valid,
          expects: true,
          proof: ~LEAN"""
          simp [«valid:ensures/0», Nat.add_zero]
          """
      end
    end

    output =
      capture_io(:stderr, fn ->
        capture_io(fn ->
          assert ExUnit.run([Warnings]) ==
                   %{failures: 0, skipped: 0, total: 1, excluded: 0}
        end)
      end)

    assert output =~ "warning: This simp argument is unused"
    assert output =~ "Nat.add_zero"
    assert output =~ "└─ test/lynx/case_test.exs:"
  end

  test "verifies termination suffixes within their laws group" do
    defmodule TerminationSuffix do
      use ExUnit.Case, register: false
      use Lynx.Case

      def increment(value) when is_integer(value), do: increment(value + 1)
      def increment(_value), do: true

      laws "partial recursion" do
        termination_suffix &__MODULE__.increment/1, ~LEAN"partial_fixpoint"

        law stops(value),
          requires: is_atom(value),
          expects: increment(value),
          proof: ~LEAN"""
          cases value <;> simp [«stops:requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«stops:ensures/1», «increment/1».eq_def]
          """
      end

      laws "without annotation" do
        law valid, expects: true
      end
    end

    capture_io(fn ->
      assert ExUnit.run([TerminationSuffix]) ==
               %{failures: 0, skipped: 0, total: 2, excluded: 0}
    end)
  end

  test "bounds by the depth the recursion Lean cannot show terminates" do
    defmodule DepthSuffix do
      use ExUnit.Case, register: false
      use Lynx.Case

      # Recursion on an integer is not structural, and sending rules out
      # partial fixpoints, so each call takes one level of the depth.
      def countdown(count) when count > 0 do
        send(self(), count)
        countdown(count - 1)
      end

      def countdown(_count), do: :ok

      # Mutually recursive functions are bounded together.
      def ping(count) when count > 0 do
        send(self(), count)
        pong(count - 1)
      end

      def ping(_count), do: :ok

      def pong(count), do: ping(count)

      def received do
        receive do
          first ->
            receive do
              second -> [first, second]
            end
        end
      end

      def sent(count) do
        :ok = countdown(count)
        received()
      end

      laws "depth" do
        law sends_in_order,
          expects: sent(2) == [2, 1],
          proof: ~LEAN"""
          -- The three nested calls to countdown/1 take one level each, and the
          -- two nested receives after them take two.
          refine ⟨3, ?_⟩
          exact Lynx.concurrent_of_check
            (Lynx.apply «sends_in_order:ensures/0» [] 3)
            Lynx.Outcome.isTrue 16
            (by lynx_kernel)
            fun _ => Lynx.Outcome.eq_of_isTrue
          """

        law pings,
          expects: ping(1) == :ok,
          proof: ~LEAN"""
          -- ping/1, pong/1, and ping/1 again, one level each.
          refine ⟨3, ?_⟩
          exact Lynx.concurrent_of_check
            (Lynx.apply «pings:ensures/0» [] 3)
            Lynx.Outcome.isTrue 16
            (by lynx_kernel)
            fun _ => Lynx.Outcome.eq_of_isTrue
          """
      end
    end

    output =
      capture_io(fn ->
        send(self(), {:depth_results, ExUnit.run([DepthSuffix])})
      end)

    assert_receive {:depth_results, results}
    assert results == %{failures: 0, skipped: 0, total: 1, excluded: 0}, output
    assert output =~ "Lean cannot show that «countdown/1» terminates"
    assert output =~ ~r/Lean cannot show that «p[io]ng\/1» and «p[io]ng\/1» terminate/
  end

  test "recursive suffixes extend to their mutually recursive group" do
    defmodule RecursiveSuffix do
      use ExUnit.Case, register: false
      use Lynx.Case

      def ping(value) when is_integer(value), do: pong(value + 1)
      def ping(_value), do: true

      def pong(value), do: ping(value)

      laws "shared partial fixpoint" do
        termination_suffix(&__MODULE__.ping/1, ~LEAN"partial_fixpoint", recur: true)

        law stops(value),
          requires: is_atom(value),
          expects: pong(value),
          proof: ~LEAN"""
          cases value <;> simp [«stops:requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«stops:ensures/1», «pong/1».eq_def, «ping/1».eq_def]
          """
      end
    end

    capture_io(fn ->
      assert ExUnit.run([RecursiveSuffix]) ==
               %{failures: 0, skipped: 0, total: 1, excluded: 0}
    end)
  end

  test "partial fixpoints recurse from exception handlers" do
    defmodule HandlerRecursion do
      use ExUnit.Case, register: false
      use Lynx.Case

      def skip([head | tail]) do
        if head == :skip, do: throw(:skip), else: head
      catch
        :skip -> skip(tail)
      end

      def skip([]), do: nil

      laws "handler recursion" do
        termination_suffix &__MODULE__.skip/1, ~LEAN"partial_fixpoint"

        law empty,
          expects: skip([]) == nil,
          proof: ~LEAN"simp [«empty:ensures/0», «skip/1».eq_def, Erlang.erlang.«==/2»]"
      end
    end

    capture_io(fn ->
      assert ExUnit.run([HandlerRecursion]) ==
               %{failures: 0, skipped: 0, total: 1, excluded: 0}
    end)
  end

  test "preludes are available to suffixes and remain group scoped" do
    defmodule Elaborators do
      use ExUnit.Case, register: false
      use Lynx.Case

      def increment(value) when is_integer(value), do: increment(value + 1)
      def increment(_value), do: true

      laws "custom syntax" do
        prelude "case_test/prelude"

        termination_suffix &__MODULE__.increment/1, ~LEAN"""
        partial_fixpoint monotonicity by test_partial_again
        """

        law stops(value),
          requires: is_atom(value),
          expects: increment(value),
          proof: ~LEAN"""
          cases value <;> simp [«stops:requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«stops:ensures/1», «increment/1».eq_def]
          """

        law finished, expects: true, proof: ~LEAN"have := PreludeTest.truth; test_finish"
      end

      laws "independent registration" do
        prelude "case_test/independent"

        law independent,
          expects: true,
          proof: ~LEAN"""
          fail_if_success test_finish
          rfl
          """
      end

      laws "without registration" do
        law unavailable, expects: true, proof: ~LEAN"test_finish"
      end
    end

    output =
      capture_io(fn ->
        assert ExUnit.run([Elaborators]) ==
                 %{failures: 1, skipped: 0, total: 3, excluded: 0}
      end)

    assert output =~ "laws without registration"
    refute output =~ "laws custom syntax ("
    assert output =~ "proof for law unavailable() failed"
  end

  test "postludes share lemmas about translated code and remain group scoped" do
    defmodule Postludes do
      use ExUnit.Case, register: false
      use Lynx.Case

      def double(value) when is_integer(value), do: value + value

      laws "shared" do
        postlude "case_test/postlude"

        law doubles_zero,
          expects: double(0) == 0,
          proof: ~LEAN"simp [«doubles_zero:ensures/0», double_zero, Erlang.erlang.«==/2»]"

        law doubles_one,
          expects: double(1) == 2,
          proof: ~LEAN"simp [«doubles_one:ensures/0», double_integer, Erlang.erlang.«==/2»]"
      end

      laws "without postlude" do
        law unavailable,
          expects: double(0) == 0,
          proof: ~LEAN"simp [«unavailable:ensures/0», double_zero, Erlang.erlang.«==/2»]"
      end
    end

    output =
      capture_io(fn ->
        assert ExUnit.run([Postludes]) == %{failures: 1, skipped: 0, total: 2, excluded: 0}
      end)

    refute output =~ "laws shared ("
    assert output =~ "laws without postlude"
    assert output =~ "Unknown identifier `double_zero`"
  end

  test "reports multiple failed laws as separate assertions" do
    defmodule LawFailure do
      use ExUnit.Case, register: false
      use Lynx.Case

      laws "valid" do
        law valid, expects: true
      end

      laws "invalid / proof: [errors]" do
        law passing, expects: Function.identity(true)
        law invalid, expects: false
        law sum_bar(a, b), requires: a and b, expects: false
      end

      laws "syntax" do
        law invalid_syntax, expects: true, proof: ~LEAN"exact ("
      end
    end

    error =
      assert_raise ExUnit.MultiError, fn ->
        LawFailure."laws invalid / proof: [errors]"(%{})
      end

    assert [
             {:error, %ExUnit.AssertionError{message: first}, [_ | _]},
             {:error, %ExUnit.AssertionError{message: second}, [_ | _]}
           ] = error.errors

    assert first =~ "proof for law invalid() failed"
    refute first =~ "proof for law sum_bar(a, b) failed"
    assert second =~ "proof for law sum_bar(a, b) failed"
    refute second =~ "proof for law invalid() failed"
    refute first =~ "The translated .lean files are available at"

    output =
      capture_io(fn ->
        assert ExUnit.run([LawFailure]) == %{failures: 2, skipped: 0, total: 3, excluded: 0}
      end)

    assert output =~ "laws invalid"
    assert output =~ "proof for law invalid() failed\n"
    assert output =~ "proof for law sum_bar(a, b) failed\n"
    assert output =~ "proof for law invalid_syntax() failed\n"

    assert output =~
             ~r/test\/lynx\/case_test\.exs:\d+:\d+: proof for law invalid_syntax\(\) failed/

    refute output =~ "proof for law passing() failed"
    assert output =~ "test/lynx/case_test.exs:"
    refute output =~ Path.expand(__ENV__.file)
    assert output =~ "`rfl` failed"
    assert output =~ "unexpected end of input"

    path = "tmp/Lynx.CaseTest.LawFailure/laws-invalid---proof---errors-"
    assert String.ends_with?(second, "The translated .lean files are available at #{path}")

    assert path |> Path.join("**/*.lean") |> Path.wildcard() |> Enum.sort() == [
             "#{path}/Elixir/Function.lean",
             "#{path}/Elixir/Lynx/CaseTest/LawFailure.lean",
             "#{path}/Elixir/Lynx/CaseTest/LawFailure/_laws.lean"
           ]

    assert File.read!(Path.join(path, "Elixir/Function.lean")) =~ "identity/1"

    assert File.read!(Path.join(path, "Elixir/Lynx/CaseTest/LawFailure/_laws.lean")) =~
             "sum_bar/2"
  end

  describe "law evaluation" do
    test "laws return true or raise with the invalid predicate value" do
      defmodule Callable do
        use ExUnit.Case, register: false
        use Lynx.Case

        laws "callable" do
          law checked(x), requires: x, expects: true
          law expected(x), expects: x
          law pair(a, b), requires: a, expects: b
          law reached(x), reaches: x
        end
      end

      assert Callable.checked(true)
      assert Callable.expected(true)
      assert Callable.pair(true, true)
      assert Callable.reached(true)

      for {function, args, exception, message} <- [
            {:pair, [false, true], ArgumentError, "law pair/2 requires returned false"},
            {:pair, [true, false], RuntimeError, "law pair/2 expects returned false"},
            {:checked, [false], ArgumentError, "law checked/1 requires returned false"},
            {:checked, [:invalid], ArgumentError, "law checked/1 requires returned :invalid"},
            {:expected, [false], RuntimeError, "law expected/1 expects returned false"},
            {:expected, [42], RuntimeError, "law expected/1 expects returned 42"},
            {:reached, [false], RuntimeError, "law reached/1 reaches returned false"}
          ] do
        assert_raise exception, message, fn -> apply(Callable, function, args) end
      end
    end

    test "a failed precondition does not evaluate the expected expression" do
      defmodule Precondition do
        use ExUnit.Case, register: false
        use Lynx.Case

        laws "precondition" do
          law checked, requires: false, expects: send(self(), :evaluated)
        end
      end

      assert_raise ArgumentError, fn -> Precondition.checked() end
      refute_received :evaluated
    end

    test "keeps predicate helpers private and persists no law attributes" do
      defmodule Reflection do
        use ExUnit.Case, register: false
        use Lynx.Case

        laws "reflection" do
          law checked(x), requires: x, expects: true
          law pair(a, b), requires: a, expects: b
        end
      end

      functions = Reflection.__info__(:functions)
      assert {:checked, 1} in functions and {:pair, 2} in functions
      refute {:"checked:requires", 1} in functions
      refute {:"pair:ensures", 2} in functions
      refute Keyword.has_key?(Reflection.__info__(:attributes), :law)
    end
  end

  describe "errors" do
    test "requires local calls with unique named variable arguments" do
      for {call, reason} <- [
            {quote(do: Other.checked(x)), "law must be a local function call"},
            {quote(do: checked(1)), "law arguments must be named variables"},
            {quote(do: checked({x, y})), "law arguments must be named variables"},
            {quote(do: checked(_)), "law arguments must be named variables"},
            {quote(do: checked(x, x)), "law arguments must be unique"}
          ] do
        error =
          assert_raise CompileError, fn ->
            Code.eval_quoted(
              quote do
                defmodule InvalidArguments do
                  use ExUnit.Case, register: false
                  use Lynx.Case

                  laws "invalid" do
                    law unquote(call), expects: true
                  end
                end
              end
            )
          end

        assert %CompileError{description: ^reason} = error
      end
    end

    test "requires an expectation and a Lean proof value" do
      for {options, reason} <- [
            {:invalid, "law options must be a keyword list"},
            {[requires: true], "law requires the :expects or :reaches option to be given"},
            {[expects: true, reaches: true], "law accepts only one of :expects and :reaches"},
            {quote(do: [expects: true, proof: ~LEAN"rfl"x]),
             "~LEAN requires a literal string without modifiers"},
            {[expects: true, trust: :compiler], "law option :trust must be :kernel or :native"}
          ] do
        error =
          assert_raise CompileError, fn ->
            Code.eval_quoted(
              quote do
                defmodule InvalidOptions do
                  use ExUnit.Case, register: false
                  use Lynx.Case

                  laws "invalid" do
                    law checked, unquote(options)
                  end
                end
              end
            )
          end

        assert %CompileError{description: ^reason} = error
      end

      assert_raise ArgumentError, "proof must be a Lynx.Lean value", fn ->
        defmodule InvalidProof do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "invalid" do
            law checked, expects: true, proof: "rfl"
          end
        end
      end
    end

    test "requires invariants to map server names to properties" do
      for {options, reason} <- [
            {quote(do: [invariants: true]),
             "server law :invariants must be a keyword list from server names to properties"},
            {quote(do: [invariants: [lock: true, lock: false]]),
             "server law :invariants must be a keyword list from server names to properties"},
            {quote(do: [always: true]), "law accepts only one of :always, :expects, and :reaches"}
          ] do
        options =
          quote(do: [config: %{}, bound: [moves: 1, instances: 1], expects: true]) ++ options

        error =
          assert_raise CompileError, fn ->
            Code.eval_quoted(
              quote do
                defmodule InvalidInvariants do
                  use ExUnit.Case, register: false
                  use Lynx.Case

                  laws "invalid" do
                    server_law checked, unquote(options)
                  end
                end
              end
            )
          end

        assert %CompileError{description: ^reason} = error
      end

      error =
        assert_raise CompileError, fn ->
          Code.eval_quoted(
            quote do
              defmodule InvalidStateArgument do
                use ExUnit.Case, register: false
                use Lynx.Case

                laws "invalid" do
                  server_law checked(state),
                    config: %{},
                    bound: [moves: 1, instances: 1],
                    expects: true
                end
              end
            end
          )
        end

      assert %CompileError{description: "server law arguments cannot be named state"} = error

      # A law over any number of clients and moves states only its invariants.
      for {options, reason} <- [
            {quote(do: [invariants: [lock: true], expects: true]),
             "server law with bound: :infinity states only its :invariants, " <>
               "so it accepts no :always, :expects, or :reaches"},
            {quote(do: [invariants: [lock: true], reaches: true]),
             "server law with bound: :infinity states only its :invariants, " <>
               "so it accepts no :always, :expects, or :reaches"},
            {quote(do: [invariants: [lock: true], always: true]),
             "server law with bound: :infinity states only its :invariants, " <>
               "so it accepts no :always, :expects, or :reaches"},
            {quote(do: []), "server law with bound: :infinity requires :invariants"}
          ] do
        options = quote(do: [config: %{}, bound: :infinity]) ++ options

        error =
          assert_raise CompileError, fn ->
            Code.eval_quoted(
              quote do
                defmodule InvalidUnbounded do
                  use ExUnit.Case, register: false
                  use Lynx.Case

                  laws "invalid" do
                    server_law checked, unquote(options)
                  end
                end
              end
            )
          end

        assert %CompileError{description: ^reason} = error
      end
    end

    test "binds states only for properties that read them" do
      defmodule HiddenStates do
        defmacro states, do: quote(do: var!(states))
      end

      # The expectation does not mention `states`, so nothing publishes and a
      # macro reading them cannot see them.
      diagnostics =
        ExUnit.CaptureIO.capture_io(:stderr, fn ->
          assert_raise CompileError, fn ->
            Code.eval_quoted(
              quote do
                defmodule InvalidHiddenStates do
                  use ExUnit.Case, register: false
                  use Lynx.Case
                  require HiddenStates

                  laws "invalid" do
                    server_law checked,
                      config: %{},
                      bound: [moves: 1, instances: 1],
                      expects: HiddenStates.states() == []
                  end
                end
              end
            )
          end
        end)

      assert diagnostics =~ ~s(undefined variable "states")
    end

    test "rejects laws outside a group" do
      assert_raise ArgumentError, "law must be defined inside a laws group", fn ->
        defmodule Ungrouped do
          use ExUnit.Case, register: false
          use Lynx.Case

          law ungrouped, expects: true
        end
      end

      assert_raise ArgumentError, "law must be defined inside a laws group", fn ->
        defmodule AfterGroup do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "grouped" do
            law grouped, expects: true
          end

          law ungrouped, expects: true
        end
      end
    end

    test "rejects cutoffs of missing modules" do
      assert_raise ArgumentError, ~r/could not load module Missing.Module/, fn ->
        defmodule MissingCutoff do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "group" do
            cutoff Missing.Module
            law grouped, expects: true
          end
        end
      end
    end

    test "rejects invalid cutoff_impls" do
      assert_raise ArgumentError, "cutoff_impls expects a protocol, got: Enum", fn ->
        defmodule NotProtocol do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "group" do
            cutoff_impls Enum
            law grouped, expects: true
          end
        end
      end

      assert_raise ArgumentError, "cutoff_impls must be defined inside a laws group", fn ->
        defmodule UngroupedImpls do
          use ExUnit.Case, register: false
          use Lynx.Case

          cutoff_impls Enumerable, except: [List]
        end
      end

      assert_raise ArgumentError, "Enumerable has no implementation for Integer", fn ->
        defmodule UnknownImpl do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "group" do
            cutoff_impls Enumerable, except: [List, Integer]
            law grouped, expects: true
          end
        end
      end
    end

    test "rejects empty groups" do
      assert_raise CompileError, ~r/laws group must contain a law/, fn ->
        defmodule Empty do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "empty" do
          end
        end
      end
    end

    test "rejects invalid group options" do
      assert_raise ArgumentError, "unknown laws option :timeout", fn ->
        defmodule UnknownOption do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "unknown", timeout: 1 do
            law unknown_option, expects: true
          end
        end
      end

      assert_raise ArgumentError, ~r/laws options must be Lean option names/, fn ->
        defmodule InvalidOption do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "invalid", options: [maxRecDepth: 1.5] do
            law invalid_option, expects: true
          end
        end
      end
    end

    test "rejects preludes and postludes that are not one directory" do
      assert_raise ArgumentError, ~r/prelude expects a directory, got: ".*missing"/, fn ->
        defmodule MissingPrelude do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "missing" do
            prelude "case_test/missing"
            law missing, expects: true
          end
        end
      end

      assert_raise ArgumentError, "a laws group may have one postlude directory", fn ->
        defmodule TwoPostludes do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "two" do
            postlude "case_test/postlude"
            postlude "case_test/postlude"
            law two, expects: true
          end
        end
      end

      assert_raise ArgumentError, "postlude must be defined inside a laws group", fn ->
        defmodule UngroupedPostlude do
          use ExUnit.Case, register: false
          use Lynx.Case

          postlude "case_test/postlude"
        end
      end
    end

    test "rejects nested groups" do
      assert_raise ArgumentError, "laws groups cannot be nested", fn ->
        defmodule Nested do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "outer" do
            laws "inner" do
              law nested, expects: true
            end
          end
        end
      end
    end
  end
end
