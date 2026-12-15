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
      max_failures: :infinity,
      trace: false,
      slowest: 0,
      slowest_modules: 0
    )

    on_exit(fn -> ExUnit.configure(old_opts) end)
  end

  test "cutoff_impls cuts off what a protocol call does not reach, and a reached cutoff cannot be proven to return" do
    defmodule Cutoffs do
      use ExUnit.Case, register: false
      use Lynx.Case

      def choose(true), do: true
      def choose(value), do: unavailable(value)
      def unavailable(value), do: :erlang.nif_error(value)

      def unique(list) when is_list(list), do: Enum.uniq(list)

      laws "cut" do
        cutoff_impls Enumerable, except: [List]
        cutoff &Enum.reduce_range/5

        law unique_lists(value),
          requires: value == [],
          ensures: unique(value) == [],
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

      laws "reached" do
        cutoff &__MODULE__.unavailable/1

        law cannot_claim_return(value),
          requires: value === false,
          ensures: choose(value),
          proof: ~LEAN"""
          cases value <;> simp [«cannot_claim_return:requires/1», Erlang.erlang.«=:=/2»] at requires
          subst requires
          simp [«cannot_claim_return:ensures/1», «choose/1», «unavailable/1»]
          """
      end

      # Without cutting off its implementations, a protocol call reaches
      # functions that cannot be translated.
      laws "uncut" do
        law uncut(value), requires: value == [], ensures: unique(value) == []
      end
    end

    output =
      capture_io(fn ->
        send(self(), {:cutoff_results, ExUnit.run([Cutoffs])})
      end)

    assert_receive {:cutoff_results, results}
    assert results == %{failures: 2, skipped: 0, total: 3, excluded: 0}, output
    refute output =~ "laws cut"
    assert output =~ "laws reached"
    assert output =~ "proof for law cannot_claim_return(value) failed"
    assert output =~ "laws uncut"
    assert output =~ "CompileError"
    assert output =~ "Enumerable.File.Stream.reduce/3"
  end

  test "termination suffixes, depth bounds and Lean warnings of verified laws" do
    defmodule Suffixes do
      use ExUnit.Case, register: false
      use Lynx.Case

      def increment(value) when is_integer(value), do: increment(value + 1)
      def increment(_value), do: true

      # A recursive suffix extends to its mutually recursive group.
      def ping(value) when is_integer(value), do: pong(value + 1)
      def ping(_value), do: true

      def pong(value), do: ping(value)

      # Partial fixpoints recurse from exception handlers.
      def skip([head | tail]) do
        if head == :skip, do: throw(:skip), else: head
      catch
        :skip -> skip(tail)
      end

      def skip([]), do: nil

      # Recursion on an integer is not structural, and sending rules out
      # partial fixpoints, so each call takes one level of the depth.
      def countdown(count) when count > 0 do
        send(self(), count)
        countdown(count - 1)
      end

      def countdown(_count), do: :ok

      # Mutually recursive functions are bounded together.
      def tick(count) when count > 0 do
        send(self(), count)
        tock(count - 1)
      end

      def tick(_count), do: :ok

      def tock(count), do: tick(count)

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

      laws "suffixes" do
        termination_suffix &__MODULE__.increment/1, ~LEAN"partial_fixpoint"
        termination_suffix(&__MODULE__.ping/1, ~LEAN"partial_fixpoint", recur: true)
        termination_suffix &__MODULE__.skip/1, ~LEAN"partial_fixpoint"

        law stops(value),
          requires: is_atom(value),
          ensures: increment(value),
          proof: ~LEAN"""
          cases value <;> simp [«stops:requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«stops:ensures/1», «increment/1».eq_def]
          """

        law pongs(value),
          requires: is_atom(value),
          ensures: pong(value),
          proof: ~LEAN"""
          cases value <;> simp [«pongs:requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«pongs:ensures/1», «pong/1».eq_def, «ping/1».eq_def]
          """

        law empty(list),
          requires: list == [],
          ensures: skip(list) == nil,
          proof: ~LEAN"""
          have empty : list = .nil := by
            simpa [«empty:requires/1», Erlang.erlang.«==/2»] using requires
          subst list
          simp [«empty:ensures/1», «skip/1».eq_def, Erlang.erlang.«==/2»]
          """

        law sends_in_order,
          ensures: sent(2) == [2, 1],
          proof: ~LEAN"""
          -- The three nested calls to countdown/1 take one level each, and the
          -- two nested receives after them take two.
          lynx_check (depth := 3)
          """

        law ticks,
          ensures: tick(1) == :ok,
          proof: ~LEAN"""
          -- tick/1, tock/1, and tick/1 again, one level each.
          lynx_check (depth := 3)
          """

        law warns(value),
          ensures: true,
          proof: ~LEAN"""
          simp [«warns:ensures/1», Nat.add_zero]
          """
      end
    end

    warnings =
      capture_io(:stderr, fn ->
        output = capture_io(fn -> send(self(), {:results, ExUnit.run([Suffixes])}) end)
        send(self(), {:output, output})
      end)

    assert_receive {:results, results}
    assert_receive {:output, output}
    assert results == %{failures: 0, skipped: 0, total: 1, excluded: 0}, output
    assert output =~ "Lean cannot show that «countdown/1» terminates"
    assert output =~ ~r/Lean cannot show that «t[io]ck\/1» and «t[io]ck\/1» terminate/
    assert warnings =~ "warning: This simp argument is unused"
    assert warnings =~ "Nat.add_zero"
    assert warnings =~ "└─ test/lynx/case_test.exs:"
    refute warnings =~ "has no variables"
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
          ensures: increment(value),
          proof: ~LEAN"""
          cases value <;> simp [«stops:requires/1», Erlang.erlang.«is_atom/1»] at requires
          simp [«stops:ensures/1», «increment/1».eq_def]
          """

        law finished(value), ensures: true, proof: ~LEAN"have := PreludeTest.truth; test_finish"
      end

      laws "independent registration" do
        prelude "case_test/independent"

        law independent(value),
          ensures: true,
          proof: ~LEAN"""
          fail_if_success test_finish
          rfl
          """
      end

      laws "without registration" do
        law unavailable(value), ensures: true, proof: ~LEAN"test_finish"
      end
    end

    output =
      capture_io(fn ->
        assert ExUnit.run([Elaborators]) ==
                 %{failures: 1, skipped: 0, total: 3, excluded: 0}
      end)

    assert output =~ "laws without registration"
    refute output =~ "laws custom syntax ("
    assert output =~ "proof for law unavailable(value) failed"
  end

  test "postludes share lemmas about translated code and remain group scoped" do
    defmodule Postludes do
      use ExUnit.Case, register: false
      use Lynx.Case

      def double(value) when is_integer(value), do: value + value

      laws "shared" do
        postlude "case_test/postlude"

        law doubles_zero(value),
          requires: value === 0,
          ensures: double(value) == 0,
          proof: ~LEAN"""
          cases value <;> simp [«doubles_zero:requires/1», Erlang.erlang.«=:=/2»] at requires
          subst requires
          simp [«doubles_zero:ensures/1», double_zero, Erlang.erlang.«==/2»]
          """

        law doubles(value),
          requires: is_integer(value),
          ensures: double(value) == value + value,
          proof: ~LEAN"""
          cases value <;> simp [«doubles:requires/1»] at requires
          simp [«doubles:ensures/1», double_integer, Erlang.erlang.«==/2»]
          """
      end

      laws "without postlude" do
        law unavailable(value),
          requires: value === 0,
          ensures: double(value) == 0,
          proof: ~LEAN"""
          cases value <;> simp [«unavailable:requires/1», Erlang.erlang.«=:=/2»] at requires
          subst requires
          simp [«unavailable:ensures/1», double_zero, Erlang.erlang.«==/2»]
          """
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

      laws "invalid / proof: [errors]" do
        law passing(value), ensures: Function.identity(true)
        law invalid(value), ensures: false
        law sum_bar(a, b), requires: a and b, ensures: false
        law invalid_syntax(value), ensures: true, proof: ~LEAN"exact ("
      end
    end

    error =
      assert_raise ExUnit.MultiError, fn ->
        LawFailure."laws invalid / proof: [errors]"(%{})
      end

    # Proofs that do not parse are reported first.
    assert [
             {:error, %ExUnit.AssertionError{message: syntax}, [_ | _]},
             {:error, %ExUnit.AssertionError{message: first}, [_ | _]},
             {:error, %ExUnit.AssertionError{message: second}, [_ | _]}
           ] = error.errors

    assert syntax =~ "proof for law invalid_syntax(value) failed"
    assert first =~ "proof for law invalid(value) failed"
    refute first =~ "proof for law sum_bar(a, b) failed"
    assert second =~ "proof for law sum_bar(a, b) failed"
    refute second =~ "proof for law invalid(value) failed"
    refute syntax =~ "The translated .lean files are available at"
    refute first =~ "The translated .lean files are available at"

    output =
      capture_io(fn ->
        assert ExUnit.run([LawFailure]) == %{failures: 1, skipped: 0, total: 1, excluded: 0}
      end)

    assert output =~ "laws invalid"
    assert output =~ "proof for law invalid(value) failed\n"
    assert output =~ "proof for law sum_bar(a, b) failed\n"
    assert output =~ "proof for law invalid_syntax(value) failed\n"

    assert output =~
             ~r/test\/lynx\/case_test\.exs:\d+:\d+: proof for law invalid_syntax\(value\) failed/

    refute output =~ "proof for law passing(value) failed"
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
          law checked(x), requires: x, ensures: true
          law expected(x), ensures: x
          law pair(a, b), requires: a, ensures: b
          law reached(x), reaches: x
        end
      end

      assert Callable.checked(true)
      assert Callable.expected(true)
      assert Callable.pair(true, true)
      assert Callable.reached(true)

      for {function, args, exception, message} <- [
            {:pair, [false, true], ArgumentError, "law pair/2 requires returned false"},
            {:pair, [true, false], RuntimeError, "law pair/2 ensures returned false"},
            {:checked, [false], ArgumentError, "law checked/1 requires returned false"},
            {:checked, [:invalid], ArgumentError, "law checked/1 requires returned :invalid"},
            {:expected, [false], RuntimeError, "law expected/1 ensures returned false"},
            {:expected, [42], RuntimeError, "law expected/1 ensures returned 42"},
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
          law checked, requires: false, ensures: send(self(), :evaluated)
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
          law checked(x), requires: x, ensures: true
          law pair(a, b), requires: a, ensures: b
        end
      end

      functions = Reflection.__info__(:functions)
      assert {:checked, 1} in functions and {:pair, 2} in functions
      refute {:"checked:requires", 1} in functions
      refute {:"pair:ensures", 2} in functions
      refute Keyword.has_key?(Reflection.__info__(:attributes), :law)
    end

    test "names the predicates of a server given several times apart from other servers'" do
      defmodule Repeated do
        use ExUnit.Case, register: false
        use Lynx.Case

        laws "repeated" do
          server_law checked,
            servers: [lock: {:lock, nil}, "lock:1": {:lock, nil}],
            clients: [],
            turns: 1,
            instances: 1,
            invariants: [lock: true, lock: :second, "lock:1": :other],
            ensures: true
        end
      end

      assert Repeated."checked:invariants#1:lock"(nil, nil) == true
      assert Repeated."checked:invariants#2:lock"(nil, nil) == :second
      assert Repeated."checked:invariants:lock:1"(nil, nil) == :other
    end
  end

  describe "errors" do
    # The description of the error that compiling a module raises.
    defp description(compile), do: assert_raise(CompileError, compile).description

    test "requires local calls with unique named variable arguments" do
      assert description(fn ->
               defmodule InvalidArguments do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law Other.checked(x), ensures: true
                 end
               end
             end) == "law must be a local function call"

      assert description(fn ->
               defmodule InvalidArguments do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked(1), ensures: true
                 end
               end
             end) == "law arguments must be named variables"

      assert description(fn ->
               defmodule InvalidArguments do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked({x, y}), ensures: true
                 end
               end
             end) == "law arguments must be named variables"

      assert description(fn ->
               defmodule InvalidArguments do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked(_), ensures: true
                 end
               end
             end) == "law arguments must be named variables"

      assert description(fn ->
               defmodule InvalidArguments do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked(x, x), ensures: true
                 end
               end
             end) == "law arguments must be unique"
    end

    test "rejects a law with the name and arity of a function defined before it" do
      assert_raise ArgumentError, ~r/law checked\/1 has the same name and arity/, fn ->
        defmodule RefutableHelper do
          use ExUnit.Case, register: false
          use Lynx.Case

          def checked(:skipped), do: true

          laws "shadowed" do
            law checked(x), ensures: x == x
          end
        end
      end
    end

    test "requires an ensures or reaches property and a Lean proof value" do
      assert description(fn ->
               defmodule InvalidOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked, :invalid
                 end
               end
             end) == "law options must be a keyword list"

      assert description(fn ->
               defmodule InvalidOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked, requires: true
                 end
               end
             end) == "law requires the :ensures or :reaches option to be given"

      assert description(fn ->
               defmodule InvalidOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked, ensures: true, reaches: true
                 end
               end
             end) == "law accepts only one of :ensures and :reaches"

      assert description(fn ->
               defmodule InvalidOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   law checked, ensures: true, proof: ~LEAN"rfl"x
                 end
               end
             end) == "~LEAN requires a literal string without modifiers"

      assert_raise ArgumentError, "proof must be a Lynx.Lean value", fn ->
        defmodule InvalidProof do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "invalid" do
            law checked, ensures: true, proof: "rfl"
          end
        end
      end
    end

    test "requires servers, clients, turns and instances" do
      assert description(fn ->
               defmodule MissingOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked, clients: [], turns: 1, instances: 1, ensures: true
                 end
               end
             end) == "server law requires the :servers option to be given"

      assert description(fn ->
               defmodule MissingOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked, servers: [], turns: 1, instances: 1, ensures: true
                 end
               end
             end) == "server law requires the :clients option to be given"

      assert description(fn ->
               defmodule MissingOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked, servers: [], clients: [], instances: 1, ensures: true
                 end
               end
             end) == "server law requires the :turns option to be given"

      assert description(fn ->
               defmodule MissingOptions do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked, servers: [], clients: [], turns: 1, ensures: true
                 end
               end
             end) == "server law requires the :instances option to be given"
    end

    test "separates laws for any number of clients" do
      assert description(fn ->
               defmodule InfiniteBound do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: :infinity,
                     instances: :infinity,
                     invariants: []
                 end
               end
             end) ==
               "server law cannot have instances: :infinity, use unbounded_server_law/2 " <>
                 "for any number of clients and turns"

      assert description(fn ->
               defmodule BoundedAlways do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: 1,
                     instances: 1,
                     always: true
                 end
               end
             end) == "server law does not accept :always, use unbounded_server_law/2"

      assert_raise ArgumentError, ~r/server law cannot have instances: :infinity/, fn ->
        defmodule ComputedInstances do
          use ExUnit.Case, register: false
          use Lynx.Case

          @instances :infinity

          laws "invalid" do
            server_law checked,
              servers: [],
              clients: [],
              turns: :infinity,
              instances: @instances,
              invariants: []
          end
        end
      end

      assert description(fn ->
               defmodule UnboundedTurns do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   unbounded_server_law checked, servers: [], clients: [], turns: 1, instances: 1
                 end
               end
             end) ==
               "unbounded server law takes no :turns, as it holds for any number of " <>
                 "clients and turns"

      assert description(fn ->
               defmodule UnboundedEnsures do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   unbounded_server_law checked, servers: [], clients: [], ensures: true
                 end
               end
             end) == "unknown unbounded server law option :ensures"

      assert description(fn ->
               defmodule UnboundedHistory do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   unbounded_server_law checked, servers: [], clients: [], history: true
                 end
               end
             end) == "unknown unbounded server law option :history"
    end

    test "requires server predicates to map server names to properties" do
      assert description(fn ->
               defmodule InvalidInvariants do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: 1,
                     instances: 1,
                     ensures: true,
                     invariants: true
                 end
               end
             end) ==
               "server law :invariants must be a keyword list from server names to properties"

      assert description(fn ->
               defmodule RepeatedInvariants do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: 1,
                     instances: 1,
                     ensures: true,
                     invariants: [lock: true],
                     invariants: [lock: false]
                 end
               end
             end) == "law option :invariants is given more than once"

      assert description(fn ->
               defmodule InvalidSettles do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: :infinity,
                     instances: 1,
                     eventually_always: true
                 end
               end
             end) ==
               "server law :eventually_always must be a keyword list from server names to properties"

      assert description(fn ->
               defmodule InvalidRecurs do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: :infinity,
                     instances: 1,
                     infinitely_often: [:lock]
                 end
               end
             end) ==
               "server law :infinitely_often must be a keyword list from server names to properties"

      assert description(fn ->
               defmodule InvalidHistory do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: 1,
                     instances: 1,
                     ensures: true,
                     history: false
                 end
               end
             end) == "server law :history must be true or {collector, argument}, got: false"

      assert description(fn ->
               defmodule InvalidHistory do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked,
                     servers: [],
                     clients: [],
                     turns: 1,
                     instances: 1,
                     ensures: true,
                     history: :foo != :bar
                 end
               end
             end) ==
               "server law :history must be true or {collector, argument}, got: :foo != :bar"

      assert description(fn ->
               defmodule InvalidStateArgument do
                 use ExUnit.Case, register: false
                 use Lynx.Case

                 laws "invalid" do
                   server_law checked(state),
                     servers: [],
                     clients: [],
                     turns: 1,
                     instances: 1,
                     ensures: true
                 end
               end
             end) == "server law arguments cannot be named state"
    end

    test "evaluates options that are data in the module body, as the group verifies them" do
      defmodule AttributeOptions do
        use ExUnit.Case, register: false
        use Lynx.Case

        @trust :compiler
        @turns -1

        laws "trust" do
          law checked, ensures: true, trust: @trust
        end

        laws "bound" do
          server_law unbounded,
            servers: [],
            clients: [],
            turns: @turns,
            instances: 1,
            ensures: true
        end
      end

      assert_raise ArgumentError,
                   "law checked :trust must be :kernel or :native, got: :compiler",
                   fn ->
                     AttributeOptions."laws trust"(%{})
                   end

      assert_raise ArgumentError,
                   "law unbounded :turns must be a positive integer or :infinity, got: -1",
                   fn -> AttributeOptions."laws bound"(%{}) end
    end

    test "binds servers and clients only for properties that read them" do
      defmodule HiddenStates do
        defmacro servers, do: quote(do: var!(servers))
      end

      # The postcondition mentions neither `servers` nor `clients`, so nothing
      # publishes and a macro reading them cannot see them.
      diagnostics =
        ExUnit.CaptureIO.capture_io(:stderr, fn ->
          assert_raise CompileError, fn ->
            defmodule InvalidHiddenStates do
              use ExUnit.Case, register: false
              use Lynx.Case
              require HiddenStates

              laws "invalid" do
                server_law checked,
                  servers: [],
                  clients: [],
                  turns: 1,
                  instances: 1,
                  ensures: HiddenStates.servers() == []
              end
            end
          end
        end)

      assert diagnostics =~ ~s(undefined variable "servers")
    end

    test "binds history only in laws that keep histories" do
      diagnostics =
        ExUnit.CaptureIO.capture_io(:stderr, fn ->
          assert_raise CompileError, fn ->
            defmodule InvalidHistory do
              use ExUnit.Case, register: false
              use Lynx.Case

              laws "invalid" do
                server_law checked,
                  servers: [],
                  clients: [],
                  turns: 1,
                  instances: 1,
                  invariants: [counter: history == []],
                  ensures: true
              end
            end
          end
        end)

      assert diagnostics =~ ~s(undefined variable "history")
    end

    test "rejects laws outside a group" do
      assert_raise ArgumentError, "law must be defined inside a laws group", fn ->
        defmodule Ungrouped do
          use ExUnit.Case, register: false
          use Lynx.Case

          law ungrouped, ensures: true
        end
      end

      assert_raise ArgumentError, "law must be defined inside a laws group", fn ->
        defmodule AfterGroup do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "grouped" do
            law grouped, ensures: true
          end

          law ungrouped, ensures: true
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
            law grouped, ensures: true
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
            law grouped, ensures: true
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
            law grouped, ensures: true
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
            law unknown_option, ensures: true
          end
        end
      end

      assert_raise ArgumentError, ~r/laws options must be Lean option names/, fn ->
        defmodule InvalidOption do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "invalid", options: [maxRecDepth: 1.5] do
            law invalid_option, ensures: true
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
            law missing, ensures: true
          end
        end
      end

      assert_raise ArgumentError, "a laws group may have one postlude", fn ->
        defmodule TwoPostludes do
          use ExUnit.Case, register: false
          use Lynx.Case

          laws "two" do
            postlude "case_test/postlude"
            postlude "case_test/postlude"
            law two, ensures: true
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
              law nested, ensures: true
            end
          end
        end
      end
    end
  end
end
