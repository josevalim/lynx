defmodule Lynx.TranslationTest do
  use ExUnit.Case, async: true

  alias Lynx.Translation

  test "clusters cycles separately and emits dependencies before callers" do
    core =
      cerl("""
      -module(example).
      -export([caller/1, identity/1, self/1]).

      caller(X) ->
          Y = odd(X),
          Z = first(Y),
          Z + even(X).
      odd([]) -> false;
      odd([_ | Xs]) -> even(Xs).
      even([]) -> true;
      even([_ | Xs]) -> odd(Xs).
      first([]) -> 0;
      first([_ | Xs]) -> second(Xs).
      second([]) -> 1;
      second([_ | Xs]) -> third(Xs).
      third([]) -> 2;
      third([_ | Xs]) -> first(Xs).
      identity(X) -> X.
      self(X) -> self(X).
      """)

    assert [%{"module" => "Erlang.example", "contents" => commands}] =
             Translation.new()
             |> Translation.add({"example.erl", core})
             |> Translation.translate(:example, [{:caller, 1}, {:identity, 1}, {:self, 1}])
             |> Translation.assemble()

    groups =
      Enum.map(commands, fn expr ->
        case expr do
          %{"kind" => "mutual", "defs" => defs} -> Enum.map(defs, & &1["name"])
          %{"kind" => "def", "name" => name} -> [name]
        end
      end)

    assert Enum.sort(groups) == [
             ["caller"],
             ["first", "second", "third"],
             ["identity"],
             ["odd", "even"],
             ["self"]
           ]

    caller = Enum.find_index(groups, &("caller" in &1))
    assert Enum.find_index(groups, &("odd" in &1)) < caller
    assert Enum.find_index(groups, &("first" in &1)) < caller
  end

  test "termination suffixes take precedence over inferred group measures" do
    core =
      cerl("""
      -module(example).
      -export([outer/3]).

      outer([X | Xs], Ys, Zs) -> middle(Ys, Xs, Ys, Zs, X);
      outer([], _, _) -> [].
      middle([Y | Rest], Xs, Ys, Zs, X) -> inner(Zs, Rest, Xs, Ys, Zs, {X, Y});
      middle([], Xs, Ys, Zs, _) -> outer(Xs, Ys, Zs).
      inner([Z | Rest], Pending, Xs, Ys, Zs, Pair) ->
          [{Pair, Z} | inner(Rest, Pending, Xs, Ys, Zs, Pair)];
      inner([], Pending, Xs, Ys, Zs, {X, _}) -> middle(Pending, Xs, Ys, Zs, X).
      """)

    measures = fn suffixes ->
      assert [%{"contents" => [%{"kind" => "mutual", "defs" => defs}]}] =
               Translation.new(termination_suffixes: suffixes)
               |> Translation.add({"example.erl", core})
               |> Translation.translate(:example, [{:outer, 3}])
               |> Translation.assemble()

      Map.new(defs, &{&1["name"], &1["measure"]})
    end

    assert %{
             "outer" => [%{"param" => 0, "offset" => 0}, %{"const" => 0}, %{"const" => 0}],
             "middle" => [_, _, _],
             "inner" => [_, _, _]
           } = measures.(%{})

    suffix = %Lynx.Lean{source: "termination_by 0", file: "example.erl", span: 1, indentation: 0}

    assert %{"outer" => nil, "middle" => nil, "inner" => nil} =
             measures.(%{{:example, :inner, 6} => suffix})
  end

  test "acyclic calls passing a parameter unchanged share one rank coordinate" do
    core =
      cerl("""
      -module(example).
      -export([start/1]).

      start(<<$a, Rest/binary>>) -> start(Rest);
      start(Bin) -> middle(Bin).
      middle(<<$b, Rest/binary>>) -> start(Rest);
      middle(Bin) -> finish(Bin).
      finish(<<$c, Rest/binary>>) -> start(Rest);
      finish(_) -> done.
      """)

    assert [%{"contents" => [%{"kind" => "mutual", "defs" => defs}]}] =
             Translation.new()
             |> Translation.add({"example.erl", core})
             |> Translation.translate(:example, [{:start, 1}])
             |> Translation.assemble()

    assert %{
             "start" => [%{"param" => 0, "offset" => 0}, %{"const" => 2}],
             "middle" => [%{"param" => 0, "offset" => 0}, %{"const" => 1}],
             "finish" => [%{"param" => 0, "offset" => 0}, %{"const" => 0}]
           } = Map.new(defs, &{&1["name"], &1["measure"]})
  end

  test "only translates requested roots" do
    core =
      cerl("""
      -module(example).
      -export([identity/1]).
      identity(X) -> X.
      """)

    assert [%{"module" => "Erlang.example", "contents" => []}] =
             Translation.new()
             |> Translation.add({"example.erl", core})
             |> Translation.translate(:example, [])
             |> Translation.assemble()
  end

  test "follows remote calls and orders external modules before callers" do
    caller =
      cerl("""
      -module(a_caller).
      -export([entry/1, identity/1]).
      entry(X) -> helper(X).
      helper(X) -> z_dependency:entry(X).
      identity(X) -> X.
      """)

    dependency =
      cerl("""
      -module(z_dependency).
      -export([entry/1]).
      entry(X) -> X.
      """)

    translation =
      Translation.new()
      |> Translation.add({"caller.erl", caller})
      |> Translation.add({"dependency.erl", dependency})
      |> Translation.translate(:a_caller, [{:identity, 1}])
      |> Translation.translate(:a_caller, [{:entry, 1}])

    assert Translation.translate(translation, :a_caller, [{:entry, 1}]) == translation
    assert Map.keys(translation.modules.z_dependency.translations) == [{:entry, 1}]
    assert translation.external_calls == %{a_caller: MapSet.new([:z_dependency])}
    assert translation.stack == []

    assert [
             %{
               "module" => "Erlang.z_dependency",
               "file" => "dependency.erl",
               "imports" => [],
               "contents" => [%{"name" => "entry", "purity" => "pure"}]
             },
             %{
               "module" => "Erlang.a_caller",
               "file" => "caller.erl",
               "imports" => ["Erlang.z_dependency"]
             }
           ] = Translation.assemble(translation)
  end

  test "keeps Elixir namespaces in module names and imports" do
    caller =
      cerl("""
      -module(caller).
      -export([entry/1]).
      entry(X) -> 'Elixir.Foo.Bar':entry(X).
      """)

    dependency =
      cerl("""
      -module('Elixir.Foo.Bar').
      -export([entry/1]).
      entry(X) -> X.
      """)

    files =
      Translation.new()
      |> Translation.add({"caller.erl", caller})
      |> Translation.add({"bar.ex", dependency})
      |> Translation.translate(:caller, [{:entry, 1}])
      |> Translation.assemble()

    assert [
             %{"module" => "Elixir.Foo.Bar", "imports" => []},
             %{"module" => "Erlang.caller", "imports" => ["Elixir.Foo.Bar"]}
           ] = files
  end

  test "marks calls to built-ins observing pids or references" do
    caller =
      cerl("""
      -module(caller).
      -export([entry/2]).
      entry(X, Y) -> {X < Y, X == Y, maps:keys(X), erlang:phash2(Y), z_dependency:entry(X)}.
      """)

    dependency =
      cerl("""
      -module(z_dependency).
      -export([entry/1]).
      entry(X) -> X > 0.
      """)

    translate = fn opts ->
      Translation.new(opts)
      |> Translation.add({"caller.erl", caller})
      |> Translation.add({"dependency.erl", dependency})
      |> Translation.translate(:caller, [{:entry, 2}])
      |> Translation.assemble()
      |> Enum.reduce(MapSet.new(), &MapSet.union(remote_calls(&1), &2))
    end

    # Marked calls reach the built-ins' marked variants, in every module.
    assert translate.(marked: true) ==
             MapSet.new([
               {"Erlang.erlang", "<", true},
               {"Erlang.erlang", "==", false},
               {"Erlang.maps", "keys", true},
               {"Erlang.erlang", "phash2", true},
               {"Erlang.z_dependency", "entry", false},
               {"Erlang.erlang", ">", true}
             ])

    # Nothing is marked by default.
    refute Enum.any?(translate.([]), &elem(&1, 2))

    assert_raise ArgumentError, ~r/marked must be a boolean/, fn ->
      Translation.new(marked: [{:erlang, :<, 2}])
    end
  end

  defp remote_calls(%{"kind" => "remote_call", "module" => module, "name" => name} = call),
    do:
      MapSet.put(
        remote_calls(Map.delete(call, "kind")),
        {module, name, Map.get(call, "marked", false)}
      )

  defp remote_calls(%{} = node),
    do:
      node
      |> Map.values()
      |> Enum.map(&remote_calls/1)
      |> Enum.reduce(MapSet.new(), &MapSet.union/2)

  defp remote_calls(nodes) when is_list(nodes),
    do: nodes |> Enum.map(&remote_calls/1) |> Enum.reduce(MapSet.new(), &MapSet.union/2)

  defp remote_calls(_), do: MapSet.new()

  test "imports runtime functions without requiring their Core definitions" do
    core =
      cerl("""
      -module(example).
      -export([entry/1]).
      entry(X) -> maps:put(key, X + 1, maps:merge(X, X)).
      """)

    translation =
      Translation.new()
      |> Translation.add({"example.erl", core})
      |> Translation.translate(:example, [{:entry, 1}])

    assert Map.keys(translation.modules) == [:example]
    assert translation.external_calls == %{example: MapSet.new([:erlang, :maps])}

    assert [%{"imports" => ["Erlang.erlang", "Erlang.maps"], "contents" => [_]}] =
             Translation.assemble(translation)
  end

  test "translates laws and recursively includes both predicates' callees" do
    core =
      cerl(~S"""
      -module(example).
      -export([allowed/1, identity_ensures/1]).
      identity_ensures(X) -> identity(X) == X.
      allowed(_) -> true.
      identity(X) -> X.
      """)

    translation =
      Translation.new()
      |> Translation.add({"example.erl", core})
      |> Translation.verify(:example, [
        %{
          name: {:identity_law, [Lynx.var(:value)]},
          requires: :allowed,
          ensures: :identity_ensures,
          proof: "rfl"
        }
      ])

    assert Enum.sort(Map.keys(translation.modules.example.translations)) ==
             [{:allowed, 1}, {:identity, 1}, {:identity_ensures, 1}]

    assert [
             %{
               "module" => "Erlang.example",
               "contents" => [
                 %{"name" => "allowed"},
                 %{"name" => "identity"},
                 %{"name" => "identity_ensures"}
               ]
             },
             %{
               "module" => "Erlang.example._laws",
               "imports" => ["Erlang.example"],
               "contents" => [
                 %{
                   "kind" => "theorem",
                   "name" => "identity_law",
                   "params" => ["value"],
                   "requires" => %{"name" => "allowed", "purity" => "pure"},
                   "ensures" => %{"name" => "identity_ensures", "purity" => "pure"},
                   "proof" => %{"source" => "rfl", "indentation" => 0, "span" => []}
                 } = law
               ]
             }
           ] = Translation.assemble(translation)

    refute Map.has_key?(law, "table")
  end

  test "translates laws in the given order with their proofs" do
    core =
      cerl(~S"""
      -module(example).
      -export([expected/0, expected/1, sends/0, run/1, unused/1]).
      expected() -> true.
      expected(_) -> true.
      sends() -> run(fun() -> self() ! sent end) == sent.
      run(Fun) -> Fun().
      unused(X) -> {unsupported, X}.
      """)

    proof = %Lynx.Lean{source: "rfl\n", file: "proofs.exs", indentation: 4, span: {7, 9}}

    translation =
      Translation.new()
      |> Translation.add({"example.erl", core})
      |> Translation.verify(:example, [
        %{name: {:second, [Lynx.var(:y)]}, ensures: :expected, proof: proof},
        %{name: {:first, [Lynx.var(:x)]}, requires: :expected, ensures: :expected, proof: "rfl"},
        # Laws over no variables warn, unless they run concurrent code, as
        # the function value that sends.
        %{name: {:closed, []}, ensures: :expected, proof: proof},
        %{name: {:concurrent, []}, ensures: :sends, proof: "lynx_check"}
      ])

    assert Map.keys(translation.modules.example.translations) ==
             [{:"-sends/0-fun-0-", 0}, {:expected, 0}, {:expected, 1}, {:run, 1}, {:sends, 0}]

    {files, warnings} =
      ExUnit.CaptureIO.with_io(:stderr, fn -> Translation.assemble(translation) end)

    assert [
             %{"module" => "Erlang.example"},
             %{"module" => "Erlang.program"},
             %{
               "dispatcher_purity" => "concurrent",
               "contents" => [
                 %{
                   "kind" => "theorem",
                   "name" => "second",
                   "params" => ["y"],
                   "ensures" => %{"name" => "expected", "purity" => "pure"},
                   "proof" => %{
                     "source" => "rfl\n",
                     "file" => "proofs.exs",
                     "indentation" => 4,
                     "span" => [7, 9]
                   },
                   "span" => []
                 },
                 %{
                   "name" => "first",
                   "requires" => %{"name" => "expected"},
                   "ensures" => %{"name" => "expected"}
                 },
                 %{"name" => "closed", "ensures" => %{"purity" => "pure"}},
                 %{
                   "name" => "concurrent",
                   "ensures" => %{"purity" => "pure", "dispatches" => true}
                 }
               ]
             }
           ] = files

    assert warnings =~
             "law closed/0 has no variables and does not run concurrent code, " <>
               "so it checks a single example. Write it as a test, or make it range over variables"

    assert warnings =~ "proofs.exs:7"
    refute warnings =~ "law concurrent"
  end

  describe "server laws" do
    setup do
      laws =
        cerl("""
        -module(laws).
        -export([ensures/3]).
        ensures(_, Servers, _Clients) -> is_map(Servers).
        """)

      translation =
        Translation.new()
        |> Translation.add({"server.erl", server_core()})
        |> Translation.add({"client.erl", client_core()})
        |> Translation.add({"laws.erl", laws})

      law = %{
        name: {:law, [Lynx.var(:n)]},
        ensures: :ensures,
        servers: [counter: {:server, Lynx.var(:n)}],
        clients: [callers: {:client, {Lynx.var(:n), [1]}}],
        turns: 2,
        instances: 3,
        proof: "sorry"
      }

      %{translation: translation, law: law}
    end

    test "carry their servers and client roles", %{translation: translation, law: law} do
      files = translation |> Translation.verify(:laws, [law]) |> Translation.assemble()

      # The run of the servers is in the runtime module of erlang.
      assert [%{"imports" => imports}] =
               for(%{"module" => "Erlang.laws"} = file <- files, do: file)

      assert "Erlang.erlang" in imports
      refute "Erlang.gen_statem" in imports

      assert [
               %{
                 "name" => "law",
                 "params" => ["n"],
                 "ensures" => %{"name" => "ensures", "purity" => "pure"},
                 "server" => %{
                   "module" => "Erlang.laws",
                   "servers" => [
                     %{
                       "name" => %{"kind" => "atom", "value" => "counter"},
                       "module" => %{"kind" => "atom", "value" => "server"},
                       "callbacks" => [%{"name" => "init", "arity" => 1}],
                       "argument" => %{"kind" => "var", "name" => "n"}
                     }
                   ],
                   "roles" => [
                     %{
                       "name" => %{"kind" => "atom", "value" => "callers"},
                       "callbacks" => [
                         %{"name" => "turn", "arity" => 1},
                         %{"name" => "init", "arity" => 2}
                       ],
                       "argument" => %{
                         "kind" => "tuple",
                         "elements" => [%{"kind" => "var", "name" => "n"}, _]
                       }
                     }
                   ],
                   "turns" => 2,
                   "instances" => 3
                 }
               }
             ] =
               for(
                 %{"contents" => contents} <- files,
                 %{"kind" => "theorem"} = theorem <- contents,
                 do: theorem
               )
    end

    test "detect gen_statem behaviour attributes, record format_status without translating it, and import Erlang.gen_statem",
         %{law: law} do
      statem =
        cerl("""
        -module(statem_srv).
        -behavior(gen_statem).
        -export([callback_mode/0, init/1, handle_event/4, format_status/1]).
        callback_mode() -> handle_event_function.
        init(N) -> {ok, idle, N}.
        handle_event(_, _, _, _) -> keep_state_and_data.
        format_status(_) -> erlang:system_info(otp_release).
        """)

      laws =
        cerl("""
        -module(laws).
        -export([ensures/3]).
        ensures(_, Servers, _Clients) -> is_map(Servers).
        """)

      law = %{law | servers: [machine: {:statem_srv, Lynx.var(:n)}], clients: []}

      files =
        Translation.new()
        |> Translation.add({"statem_srv.erl", statem})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [law])
        |> Translation.assemble()

      assert [%{"imports" => imports}] =
               for(%{"module" => "Erlang.laws"} = file <- files, do: file)

      assert "Erlang.erlang" in imports
      assert "Erlang.gen_statem" in imports

      assert [
               %{
                 "server" => %{
                   "servers" => [
                     %{
                       "name" => %{"kind" => "atom", "value" => "machine"},
                       "module" => %{"kind" => "atom", "value" => "statem_srv"},
                       "behaviour" => "gen_statem",
                       "has_format_status" => true,
                       "callbacks" => [
                         %{"name" => "init", "arity" => 1},
                         %{"name" => "callback_mode", "arity" => 0},
                         %{"name" => "handle_event", "arity" => 4}
                       ]
                     }
                   ]
                 }
               }
             ] =
               for(
                 %{"contents" => contents} <- files,
                 %{"kind" => "theorem"} = theorem <- contents,
                 do: theorem
               )
    end

    test "reject server modules declaring conflicting or unsupported server behaviours", %{
      law: law
    } do
      ambiguous =
        cerl("""
        -module(ambiguous_srv).
        -behaviour(gen_server).
        -behaviour(gen_statem).
        -export([init/1]).
        init(X) -> {ok, X}.
        """)

      unsupported =
        cerl("""
        -module(event_srv).
        -behaviour(gen_event).
        -export([init/1]).
        init(X) -> {ok, X}.
        """)

      laws =
        cerl("""
        -module(laws).
        -export([ensures/3]).
        ensures(_, Servers, _Clients) -> is_map(Servers).
        """)

      ambiguous_law = %{law | servers: [srv: {:ambiguous_srv, Lynx.var(:n)}], clients: []}

      assert_raise CompileError, ~r"declares both :gen_server and :gen_statem behaviours", fn ->
        Translation.new()
        |> Translation.add({"ambiguous_srv.erl", ambiguous})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [ambiguous_law])
      end

      unsupported_law = %{law | servers: [srv: {:event_srv, Lynx.var(:n)}], clients: []}

      assert_raise CompileError, ~r"declares unsupported server behaviour :gen_event", fn ->
        Translation.new()
        |> Translation.add({"event_srv.erl", unsupported})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [unsupported_law])
      end
    end

    test "accept server modules declaring additional behaviours alongside gen_server or gen_statem",
         %{law: law} do
      multi_gs =
        cerl("""
        -module(multi_gs).
        -behaviour(gen_server).
        -behaviour(gen_event).
        -export([init/1]).
        init(X) -> {ok, X}.
        """)

      multi_sm =
        cerl("""
        -module(multi_sm).
        -behaviour(gen_statem).
        -behaviour(gen_event).
        -export([callback_mode/0, init/1, handle_event/4]).
        callback_mode() -> handle_event_function.
        init(X) -> {ok, s0, X}.
        handle_event(_, _, _, _) -> keep_state_and_data.
        """)

      laws =
        cerl("""
        -module(laws).
        -export([ensures/3]).
        ensures(_, Servers, _Clients) -> is_map(Servers).
        """)

      gs_law = %{law | servers: [srv: {:multi_gs, Lynx.var(:n)}], clients: []}

      gs_files =
        Translation.new()
        |> Translation.add({"multi_gs.erl", multi_gs})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [gs_law])
        |> Translation.assemble()

      assert [%{"imports" => gs_imports}] =
               for(%{"module" => "Erlang.laws"} = file <- gs_files, do: file)

      refute "Erlang.gen_statem" in gs_imports

      assert [%{"server" => %{"servers" => [gs_server]}}] =
               for(
                 %{"contents" => contents} <- gs_files,
                 %{"kind" => "theorem"} = theorem <- contents,
                 do: theorem
               )

      refute Map.has_key?(gs_server, "behaviour")

      sm_law = %{law | servers: [srv: {:multi_sm, Lynx.var(:n)}], clients: []}

      sm_files =
        Translation.new()
        |> Translation.add({"multi_sm.erl", multi_sm})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [sm_law])
        |> Translation.assemble()

      assert [%{"server" => %{"servers" => [%{"behaviour" => "gen_statem"}]}}] =
               for(
                 %{"contents" => contents} <- sm_files,
                 %{"kind" => "theorem"} = theorem <- contents,
                 do: theorem
               )
    end

    test "reach outcomes of their runs", %{translation: translation, law: law} do
      law = law |> Map.delete(:ensures) |> Map.put(:reaches, :ensures)

      files = translation |> Translation.verify(:laws, [law]) |> Translation.assemble()

      assert [
               %{
                 "reaches" => %{"name" => "ensures", "purity" => "pure"},
                 "server" => %{"publishes" => true}
               } = theorem
             ] =
               for(
                 %{"contents" => contents} <- files,
                 %{"kind" => "theorem"} = law <- contents,
                 do: law
               )

      refute Map.has_key?(theorem, "ensures")
    end

    test "state what holds at every point, given the instances of each role",
         %{translation: translation, law: law} do
      instances = %{law | servers: [counter: {:server, Lynx.var(:lynx_instances)}]}

      always =
        instances
        |> Map.drop([:ensures, :turns, :instances])
        |> Map.merge(%{
          name: {:always, [Lynx.var(:n)]},
          always: :ensures
        })

      files =
        translation |> Translation.verify(:laws, [instances, always]) |> Translation.assemble()

      assert [
               %{
                 "name" => "law",
                 "server" => %{
                   "servers" => [%{"argument" => %{"kind" => "integer", "value" => 3}}],
                   "instances" => 3
                 }
               },
               %{
                 "name" => "always",
                 "always" => %{"name" => "ensures", "purity" => "pure"},
                 "server" => %{
                   "servers" => [%{"argument" => %{"kind" => "var", "name" => "lynx_instances"}}],
                   "instances" => "infinity"
                 }
               } = theorem
             ] =
               for(
                 %{"contents" => contents} <- files,
                 %{"kind" => "theorem"} = law <- contents,
                 do: law
               )

      refute Map.has_key?(theorem, "ensures")
    end

    test "declare callbacks that call function values", %{law: law} do
      server =
        cerl("""
        -module(server).
        -export([init/1]).
        init(X) -> {ok, erlang:apply(X, [1])}.
        """)

      laws =
        cerl("""
        -module(laws).
        -export([ensures/3]).
        ensures(_, Servers, _Clients) -> is_map(Servers).
        """)

      law = %{law | servers: [counter: {:server, Lynx.var(:n)}], clients: []}

      files =
        Translation.new()
        |> Translation.add({"server.erl", server})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [law])
        |> Translation.assemble()

      assert [%{"dispatcher_purity" => _, "contents" => [%{"server" => %{"dispatches" => true}}]}] =
               for(%{"module" => "Erlang.laws._laws"} = file <- files, do: file)

      # The module's own file defines the run, which calls the callbacks, and
      # keeps none of what only the law's proof needs.
      assert [%{"dispatcher_purity" => _, "contents" => contents}] =
               for(%{"module" => "Erlang.laws"} = file <- files, do: file)

      assert [%{"law" => run}] = for(%{"kind" => "server_run"} = run <- contents, do: run)
      assert %{"server" => %{"dispatches" => true}} = run
      refute Map.has_key?(run, "proof")
    end

    test "reject ensures and reaches properties that are concurrent", %{law: law} do
      server =
        cerl("""
        -module(server).
        -export([init/1]).
        init(X) -> {ok, X}.
        """)

      laws =
        cerl("""
        -module(laws).
        -export([ensures/3]).
        ensures(_, \#{counter := [\#{pid := Pid}]}, _) -> Pid ! hello, true.
        """)

      law = %{law | servers: [counter: {:server, Lynx.var(:n)}], clients: []}

      translation =
        Translation.new()
        |> Translation.add({"server.erl", server})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [law])

      assert_raise CompileError,
                   ~r/runs servers, so its ensures or reaches property may only depend on/,
                   fn ->
                     Translation.assemble(translation)
                   end

      reaches = law |> Map.delete(:ensures) |> Map.put(:reaches, :ensures)

      assert_raise CompileError,
                   ~r/runs servers, so its ensures or reaches property may only depend on/,
                   fn ->
                     Translation.new()
                     |> Translation.add({"server.erl", server})
                     |> Translation.add({"laws.erl", laws})
                     |> Translation.verify(:laws, [reaches])
                     |> Translation.assemble()
                   end
    end

    test "check invariants of servers' states", %{law: law} do
      laws =
        cerl("""
        -module(laws).
        -export([ensures/3, invariant/3]).
        ensures(_, _, _) -> true.
        invariant(N, State, _History) -> State =:= N.
        """)

      law = Map.put(law, :invariants, counter: :invariant)

      files =
        Translation.new()
        |> Translation.add({"server.erl", server_core()})
        |> Translation.add({"client.erl", client_core()})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [law])
        |> Translation.assemble()

      assert [
               %{
                 "server" => %{
                   "servers" => [
                     %{"invariants" => [%{"name" => "invariant", "purity" => "pure"}]}
                   ]
                 }
               }
             ] =
               for(
                 %{"contents" => contents} <- files,
                 %{"kind" => "theorem"} = law <- contents,
                 do: law
               )

      # Each invariant is encoded with its server, which run in the order given.
      servers = [b: {:server, nil}, a: {:server, nil}]
      law = %{law | servers: servers, invariants: [b: :invariant]}

      files =
        Translation.new()
        |> Translation.add({"server.erl", server_core()})
        |> Translation.add({"client.erl", client_core()})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [law])
        |> Translation.assemble()

      assert [
               %{
                 "server" => %{
                   "servers" => [
                     %{"name" => b, "invariants" => [%{"name" => "invariant"}]},
                     %{"name" => a} = second
                   ]
                 }
               }
             ] =
               for(
                 %{"contents" => contents} <- files,
                 %{"kind" => "theorem"} = law <- contents,
                 do: law
               )

      assert {%{"value" => "a"}, %{"value" => "b"}} = {a, b}
      refute Map.has_key?(second, "invariants")

      # What a law whose clients take any number of turns states each server
      # settles into, or returns to, is encoded with the server as its
      # invariant is, as the list of helpers the law gives the server.
      settling =
        law
        |> settling(b: :invariant)
        |> settling([b: :invariant, b: :ensures], :infinitely_often)

      files =
        Translation.new()
        |> Translation.add({"server.erl", server_core()})
        |> Translation.add({"client.erl", client_core()})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [settling])
        |> Translation.assemble()

      assert [
               %{
                 "server" => %{
                   "servers" => [
                     %{
                       "invariants" => [%{"name" => "invariant"}],
                       "eventually_always" => [%{"name" => "invariant", "purity" => "pure"}],
                       "infinitely_often" => [
                         %{"name" => "invariant", "purity" => "pure"},
                         %{"name" => "ensures", "purity" => "pure"}
                       ]
                     },
                     second
                   ]
                 }
               }
             ] =
               for(
                 %{"contents" => contents} <- files,
                 %{"kind" => "theorem"} = law <- contents,
                 do: law
               )

      refute Map.has_key?(second, "eventually_always")
      refute Map.has_key?(second, "infinitely_often")

      concurrent =
        cerl("""
        -module(laws).
        -export([ensures/3, invariant/3]).
        ensures(_, _, _) -> true.
        invariant(_, State, _History) -> self() ! State, true.
        """)

      sequential =
        cerl("""
        -module(laws).
        -export([ensures/3, invariant/3]).
        ensures(_, _, _) -> true.
        invariant(_, State, _History) -> put(last, State), true.
        """)

      for {laws, purity} <- [{concurrent, "concurrent"}, {sequential, "sequential"}],
          {law, what} <- [
            {law, ":invariants"},
            {Map.drop(%{settling | servers: [b: {:server, nil}]}, [:invariants, :infinitely_often]),
             ":eventually_always"},
            {Map.drop(%{settling | servers: [b: {:server, nil}]}, [
               :invariants,
               :eventually_always
             ]), ":infinitely_often"}
          ] do
        assert_raise CompileError, ~r/#{what} invariant may only .* but it is #{purity}$/, fn ->
          Translation.new()
          |> Translation.add({"server.erl", server_core()})
          |> Translation.add({"client.erl", client_core()})
          |> Translation.add({"laws.erl", laws})
          |> Translation.verify(:laws, [law])
          |> Translation.assemble()
        end
      end
    end

    test "encode collectors, whose callbacks must not use the process", %{law: law} do
      laws =
        cerl("""
        -module(laws).
        -export([ensures/3]).
        ensures(_, _, _) -> true.
        """)

      law = Map.put(law, :history, {:collector, {Lynx.var(:n)}})

      translate = fn collector ->
        Translation.new()
        |> Translation.add({"server.erl", server_core()})
        |> Translation.add({"client.erl", client_core()})
        |> Translation.add({"collector.erl", collector})
        |> Translation.add({"laws.erl", laws})
        |> Translation.verify(:laws, [law])
        |> Translation.assemble()
      end

      pure =
        cerl("""
        -module(collector).
        -export([init/1, collect/2]).
        init(X) -> [X].
        collect(Event, History) -> [Event | History].
        """)

      assert [
               %{
                 "server" => %{
                   "histories" => true,
                   "collector" => %{
                     "callbacks" => [%{"name" => "init"}, %{"name" => "collect"}],
                     "argument" => %{"kind" => "tuple"}
                   }
                 }
               }
             ] =
               for(
                 %{"contents" => contents} <- translate.(pure),
                 %{"kind" => "theorem"} = law <- contents,
                 do: law
               )

      concurrent =
        cerl("""
        -module(collector).
        -export([init/1, collect/2]).
        init(X) -> X.
        collect(Event, History) -> self() ! Event, History.
        """)

      sequential =
        cerl("""
        -module(collector).
        -export([init/1, collect/2]).
        init(X) -> put(start, X), X.
        collect(_Event, History) -> History.
        """)

      for {collector, callback, purity} <- [
            {concurrent, "collect/2", "concurrent"},
            {sequential, "init/1", "sequential"}
          ] do
        assert_raise CompileError,
                     ~r/collector's #{callback} may only depend on its arguments, but it is #{purity}$/,
                     fn -> translate.(collector) end
      end
    end

    test "reject invalid invariants", %{translation: translation, law: law} do
      law = Map.put(law, :invariants, counter: :invariant)

      for {law, message} <- [
            {%{law | invariants: [other: :invariant]},
             "law law :invariants must map names in its :servers to function names, " <>
               "got: {:other, :invariant}"},
            {%{law | invariants: [callers: :invariant]},
             "law law :invariants must map names in its :servers to function names, " <>
               "got: {:callers, :invariant}"},
            {%{law | name: {:law, [Lynx.var(:n), Lynx.var(:state)]}},
             "law law runs servers, so no variable may be named state"},
            {Map.drop(law, [:servers, :clients, :turns, :instances]),
             "law law :invariants must map names in its :servers to function names, " <>
               "got: [counter: :invariant]"},
            {settling(law, other: :invariant),
             "law law :eventually_always must map names in its :servers to function names, " <>
               "got: {:other, :invariant}"},
            {Map.put(law, :eventually_always, counter: :invariant),
             "law law :eventually_always requires turns: :infinity for a given number of " <>
               "instances, without fairness: false"},
            {Map.drop(settling(law, counter: :invariant), [:turns, :instances]),
             "law law :eventually_always requires turns: :infinity for a given number of " <>
               "instances, without fairness: false"},
            {Map.merge(settling(law, counter: :invariant), %{
               turns: :infinity,
               instances: 2,
               fairness: false
             }),
             "law law :eventually_always requires turns: :infinity for a given number of " <>
               "instances, without fairness: false"},
            {settling(law, [other: :invariant], :infinitely_often),
             "law law :infinitely_often must map names in its :servers to function names, " <>
               "got: {:other, :invariant}"},
            {Map.put(law, :infinitely_often, counter: :invariant),
             "law law :infinitely_often requires turns: :infinity for a given number of " <>
               "instances, without fairness: false"}
          ] do
        assert_raise ArgumentError, message, fn ->
          Translation.verify(translation, :laws, [law])
        end
      end
    end

    test "reject variables named state, servers, clients or instances",
         %{translation: translation, law: law} do
      for var <- [:state, :servers, :clients, :instances] do
        law = %{law | name: {:law, [Lynx.var(var)]}}

        assert_raise ArgumentError,
                     "law law runs servers, so no variable may be named #{var}",
                     fn ->
                       Translation.verify(translation, :laws, [law])
                     end
      end
    end

    test "reject servers and clients in the law's module", %{translation: translation, law: law} do
      law = %{law | servers: [counter: {:laws, nil}]}

      assert_raise ArgumentError, ~r"law law uses :laws, the module of the law", fn ->
        Translation.verify(translation, :laws, [law])
      end

      law = Map.put(law, :history, {:laws, nil})

      assert_raise ArgumentError, ~r"law law uses :laws, the module of the law", fn ->
        Translation.verify(translation, :laws, [law])
      end
    end

    test "mark built-ins for laws whose clients take any number of turns",
         %{translation: translation, law: law} do
      equivariant? = fn law ->
        translation
        |> Translation.verify(:laws, [law])
        |> Translation.assemble()
        |> Enum.any?(& &1["equivariant"])
      end

      assert equivariant?.(%{Map.delete(law, :ensures) | turns: :infinity})
      refute equivariant?.(law)
    end

    test "encode fairness only when opting out", %{translation: translation, law: law} do
      law = law |> Map.delete(:ensures) |> Map.merge(%{turns: :infinity, instances: 2})

      servers = fn law ->
        for file <- translation |> Translation.verify(:laws, [law]) |> Translation.assemble(),
            %{"kind" => "theorem", "server" => server} <- file["contents"],
            do: server
      end

      assert [%{"turns" => "infinity", "fairness" => false}] =
               servers.(Map.merge(law, %{turns: :infinity, instances: 2, fairness: false}))

      for law <- [law, Map.merge(law, %{turns: :infinity, instances: 2, fairness: true})] do
        assert [%{"turns" => "infinity"} = server] = servers.(law)
        refute Map.has_key?(server, "fairness")
      end
    end

    test "reject invalid servers, clients, turns and instances", %{
      translation: translation,
      law: law
    } do
      for {law, message} <- [
            {Map.delete(law, :clients), "law law runs servers, so it requires :clients"},
            {Map.delete(law, :servers), "law law runs clients, so it requires :servers"},
            {%{law | servers: %{counter: {:server, nil}}},
             "law law :servers must be a keyword list of unique names, " <>
               "got: %{counter: {:server, nil}}"},
            {%{law | clients: [callers: {:client, nil}, callers: {:client, nil}]},
             "law law :clients must be a keyword list of unique names, " <>
               "got: [callers: {:client, nil}, callers: {:client, nil}]"},
            {%{law | turns: 0}, "law law :turns must be a positive integer or :infinity, got: 0"},
            {%{law | instances: 0}, "law law :instances must be a positive integer, got: 0"},
            {%{law | instances: :infinity},
             "law law :instances must be a positive integer, got: :infinity"},
            {%{law | turns: :infinity, instances: 2},
             "law law runs its clients for any number of turns, so it states that " <>
               "every point of every run is safe, and accepts no :ensures"},
            {Map.drop(law, [:turns, :instances]),
             "law law without :instances, for any number of clients, states only its " <>
               ":invariants and :always, so it accepts no :ensures"},
            {Map.put(law, :always, :ensures),
             "law law accepts :always only without :instances, for any number of clients"},
            {law
             |> Map.delete(:ensures)
             |> Map.drop([:turns, :instances])
             |> Map.put(:always, "ensures"),
             "law law :always must be a function name, got: \"ensures\""},
            {Map.put(
               Map.delete(%{law | turns: :infinity, instances: 2}, :ensures),
               :history,
               true
             ),
             "law law runs its clients for any number of turns, so its :history must be " <>
               "{collector, argument}, as a list of events grows with every turn"},
            {Map.put(
               Map.drop(law, [:ensures, :turns, :instances]),
               :history,
               {:collector, nil}
             ),
             "law law runs any number of clients for any number of turns, so it accepts " <>
               "no :history yet"},
            {Map.put(law, :history, false),
             "law law :history must be true or {collector, argument} with :servers, got: false"},
            {Map.put(law, :history, {:collector, Lynx.var(:m)}),
             "law law :history uses an unknown variable: %Lynx.Var{name: :m}"},
            {Map.put(law, :history, {:collector, self()}),
             "law law :history must contain only data, got: #{inspect(self())}"},
            {Map.put(law, :history, {Lynx.var(:n), nil}),
             "law law :history collector must be a module, got: %Lynx.Var{name: :n}"},
            {Map.put(law, :history, {true, nil}),
             "law law :history collector must be a module, got: true"},
            {Map.delete(law, :ensures), "law law requires an :ensures or :reaches function name"},
            {Map.drop(law, [:ensures, :turns, :instances]),
             "law law without :instances, for any number of clients, requires " <>
               ":invariants or :always"},
            {%{law | servers: [counter: {:server, Lynx.var(:m)}]},
             "law law :servers uses an unknown variable: %Lynx.Var{name: :m}"},
            {%{law | clients: [callers: {:client, self()}]},
             "law law :clients must contain only data, got: #{inspect(self())}"},
            {%{law | servers: [counter: :server]},
             "law law :servers must map names to {module, argument}, got: {:counter, :server}"},
            {%{law | servers: [counter: {Lynx.var(:n), nil}]},
             "law law :servers must map names to {module, argument}, got: " <>
               "{:counter, {%Lynx.Var{name: :n}, nil}}"},
            {Map.drop(law, [:servers, :clients]),
             "law law accepts :turns only with :servers and :clients"},
            {Map.delete(law, :turns),
             "law law :turns must be a positive integer or :infinity, got: nil"},
            {Map.delete(law, :instances), "law law accepts :turns only with :instances, got: 2"},
            {Map.put(law, :trust, :compiler),
             "law law :trust must be :kernel or :native, got: :compiler"},
            {Map.put(%{law | turns: 2, instances: 3}, :fairness, false),
             "law law accepts :fairness only with turns: :infinity, got: false"},
            {Map.put(
               Map.delete(%{law | turns: :infinity, instances: 2}, :ensures),
               :fairness,
               :yes
             ), "law law :fairness must be a boolean, got: :yes"}
          ] do
        assert_raise ArgumentError, message, fn ->
          Translation.verify(translation, :laws, [law])
        end
      end
    end

    test "require an ensures function receiving the servers and clients",
         %{translation: translation, law: law} do
      law = %{law | name: {:ensures, []}, servers: [], clients: []}

      assert_raise CompileError, ~r"undefined function :laws.ensures/2", fn ->
        Translation.verify(translation, :laws, [law])
      end
    end
  end

  test "rejects reaches over code that is not concurrent" do
    core =
      cerl(~S"""
      -module(example).
      -export([two/0]).
      two() -> 1 + 1 == 2.
      """)

    translation =
      Translation.new()
      |> Translation.add({"example.erl", core})
      |> Translation.verify(:example, [%{name: {:two, []}, reaches: :two, proof: "rfl"}])

    assert_raise CompileError, ~r/uses reaches, which requires concurrent code/, fn ->
      Translation.assemble(translation)
    end
  end

  test "verify raises with undefined predicates" do
    core =
      cerl("""
      -module(example).
      -export([truth/0]).
      truth() -> true.
      """)

    translation = Translation.new() |> Translation.add({"example.erl", core})

    error =
      assert_raise CompileError, ~r"undefined function :example.missing/0", fn ->
        Translation.verify(translation, :example, [
          %{name: {:law, []}, ensures: :missing, proof: "rfl"}
        ])
      end

    assert error.file == "example.erl"
  end

  test "ignores law attributes" do
    core =
      cerl(~S"""
      -module(example).
      -law #{name => {entry, [x]}, ensures => expected}.
      -proof "rfl".
      -export([expected/1]).
      expected(_) -> true.
      """)

    translation =
      Translation.new()
      |> Translation.add({"example.erl", core})
      |> Translation.translate(:example, [{:expected, 1}])

    assert translation.modules.example.laws == []
    assert [%{"module" => "Erlang.example"}] = Translation.assemble(translation)
  end

  test "keeps explicit apply when its argument list is dynamic" do
    core =
      cerl("""
      -module(example).
      -export([entry/2]).
      entry(F, Args) -> erlang:apply(F, Args).
      """)

    translation =
      Translation.new()
      |> Translation.add({"example.erl", core})
      |> Translation.translate(:example, [{:entry, 2}])

    assert %{
             purity: :pure,
             dispatches: true,
             translation: %{
               "body" => %{
                 "kind" => "remote_call",
                 "module" => "Erlang.erlang",
                 "name" => "apply"
               }
             }
           } = translation.modules.example.translations[{:entry, 2}]

    assert translation.builtin_modules == %{erlang: true}
  end

  test "propagates impurity through recursive groups and their callers only" do
    core =
      cerl("""
      -module(example).
      -export([entry/1, pure/1, later/1]).
      entry(X) -> first(X).
      first([]) -> erlang:get(key);
      first([_ | Xs]) -> second(Xs).
      second([]) -> 0;
      second([_ | Xs]) -> first(Xs).
      pure(X) -> X + 1.
      later(X) -> entry(X).
      """)

    for roots <- [[{:entry, 1}, {:pure, 1}], [{:pure, 1}, {:entry, 1}]] do
      translation =
        Translation.new()
        |> Translation.add({"example.erl", core})
        |> Translation.translate(:example, roots)

      translation = Translation.translate(translation, :example, [{:later, 1}])
      functions = translation.modules.example.translations

      assert %{purity: :pure} = functions[{:pure, 1}]

      for name <- [:entry, :first, :second, :later],
          do: assert(%{purity: :sequential} = functions[{name, 1}])

      assert Translation.translate(translation, :example, roots) == translation

      assert [%{"contents" => contents}] = Translation.assemble(translation)
      assert Enum.count(contents, &(&1["purity"] == "pure")) == 1
      assert Enum.any?(contents, &(&1["kind"] == "mutual"))

      for %{"kind" => "mutual", "purity" => purity, "defs" => defs} <- contents do
        assert Enum.all?(defs, &(&1["purity"] == purity))
      end
    end
  end

  test "tracks purity per function across remote and local call chains" do
    caller =
      cerl("""
      -module(caller).
      -export([pure/1, impure/1]).
      pure(X) -> middle:pure(X).
      impure(X) -> middle:impure(X).
      """)

    middle =
      cerl("""
      -module(middle).
      -export([pure/1, impure/1]).
      pure(X) -> dependency:pure(X).
      impure(X) -> helper(X).
      helper(X) -> dependency:impure(X).
      """)

    dependency =
      cerl("""
      -module(dependency).
      -export([pure/1, impure/1]).
      pure(X) -> X + 1.
      impure(X) -> erlang:get(X).
      """)

    translation =
      Translation.new()
      |> Translation.add({"caller.erl", caller})
      |> Translation.add({"middle.erl", middle})
      |> Translation.add({"dependency.erl", dependency})
      |> Translation.translate(:caller, [{:impure, 1}])
      |> Translation.translate(:caller, [{:pure, 1}])

    for module <- [:caller, :middle, :dependency] do
      assert %{
               {:pure, 1} => %{purity: :pure},
               {:impure, 1} => %{purity: :sequential}
             } = translation.modules[module].translations
    end

    for %{"contents" => contents} <- Translation.assemble(translation) do
      assert Enum.any?(
               contents,
               &match?(%{"kind" => "def", "name" => "pure", "purity" => "pure"}, &1)
             )

      assert Enum.any?(contents, &match?(%{"kind" => "def", "name" => "impure"}, &1))
    end
  end

  test "dynamic application marks local, remote, and recursive callers as dispatching" do
    dependency =
      cerl("""
      -module(dependency).
      -export([entry/1]).
      entry(F) -> X = dynamic(F), Y = explicit(X), first(Y).
      dynamic(F) -> F(7, F).
      explicit(F) -> erlang:apply(F, [7, F]).
      zero(F) -> F().
      first([]) -> second([]);
      first(F) -> zero(F).
      second(F) -> first(F).
      """)

    for {body, caller_imports} <- [
          {"dependency:entry(F)", [:dependency]},
          {"X = erlang:get(key), dependency:entry(X)", [:dependency, :erlang]},
          {"X = dependency:entry(F), erlang:get(X)", [:dependency, :erlang]}
        ] do
      caller =
        cerl("""
        -module(caller).
        -export([entry/1, pure/1]).
        entry(F) -> helper(F).
        helper(F) -> #{body}.
        pure(X) -> X.
        """)

      base =
        Translation.new()
        |> Translation.add({"caller.erl", caller})
        |> Translation.add({"dependency.erl", dependency})

      dependency_only = Translation.translate(base, :dependency, [{:entry, 1}])

      for %{"contents" => contents} <- Translation.assemble(dependency_only) do
        assert Enum.all?(contents, &(&1["kind"] in ["def", "mutual"]))
      end

      translation = Translation.translate(dependency_only, :caller, [{:entry, 1}, {:pure, 1}])
      direct = Translation.translate(base, :caller, [{:entry, 1}, {:pure, 1}])
      assert Translation.assemble(translation) == Translation.assemble(direct)

      # Reading the process dictionary remains sequential whatever the table holds.
      purity = if :erlang in caller_imports, do: :sequential, else: :pure

      for name <- [:entry, :helper] do
        assert %{purity: ^purity, dispatches: true} =
                 translation.modules.caller.translations[{name, 1}]
      end

      for {_, definition} <- translation.modules.dependency.translations do
        assert %{purity: :pure, dispatches: true} = definition
      end

      assert translation.builtin_modules ==
               if(:erlang in caller_imports, do: %{erlang: true}, else: %{})

      assert translation.external_calls == %{caller: MapSet.new(caller_imports)}

      functions = translation.modules.dependency.translations

      for name <- [:dynamic, :explicit, :zero] do
        assert %{local_calls: []} = functions[{name, 1}]
      end

      for name <- [:dynamic, :explicit] do
        assert %{
                 "body" => %{
                   "kind" => "fun_call",
                   "function" => %{"kind" => "var", "name" => 0},
                   "args" => [
                     %{"kind" => "integer", "value" => 7},
                     %{"kind" => "var", "name" => 0}
                   ]
                 }
               } = functions[{name, 1}].translation
      end

      assert %{
               "body" => %{
                 "kind" => "fun_call",
                 "function" => %{"kind" => "var", "name" => 0},
                 "args" => []
               }
             } = functions[{:zero, 1}].translation

      files = Translation.assemble(translation)

      commands =
        for %{"contents" => contents} <- files,
            %{"purity" => "pure"} = command <- contents,
            not Map.has_key?(command, "dispatches"),
            do: command

      assert [%{"kind" => "def", "name" => "pure", "purity" => "pure"}] = commands
    end
  end

  test "dynamic calls are as impure as the program's table entries" do
    core =
      cerl("""
      -module(example).
      -export([call/1, waiter/0, reader/0, sender/0]).
      call(F) -> F(1).
      waiter() -> fun(_) -> receive Message -> Message end end.
      reader() -> fun(Key) -> erlang:get(Key) end.
      sender() -> fun(X) -> X end.
      """)

    base = Translation.new() |> Translation.add({"example.erl", core})

    for {roots, purity} <- [
          {[{:call, 1}], "apply"},
          {[{:call, 1}, {:sender, 0}], "apply"},
          {[{:call, 1}, {:sender, 0}, {:reader, 0}], "sequential"},
          {[{:call, 1}, {:sender, 0}, {:waiter, 0}], "concurrent"}
        ] do
      translation = Translation.translate(base, :example, roots)

      assert %{purity: :pure, dispatches: true} =
               translation.modules.example.translations[{:call, 1}]

      # The runner raises the calling definition to the program's dispatcher purity.
      assert [%{"contents" => contents, "dispatcher_purity" => ^purity} | _] =
               Translation.assemble(translation)

      assert %{"purity" => "pure", "dispatches" => true} =
               Enum.find(contents, &(&1["name"] == "call"))
    end
  end

  test "generates a function table named by functions across modules and incremental roots" do
    caller =
      cerl("""
      -module(caller).
      -export([entry/1, extra/1, again/0]).
      entry(X) -> F = fun local/1, G = dependency:entry(F), fun(Y) -> G(X + Y) end.
      local(X) -> X.
      extra(X) -> fun() -> erlang:get(X) end.
      again() -> fun local/1.
      """)

    dependency =
      cerl("""
      -module(dependency).
      -export([entry/1]).
      entry(F) -> G = fun local/1, fun(X) -> F(G(X)) end.
      local(X) -> X + 1.
      """)

    translation =
      Translation.new()
      |> Translation.add({"caller.erl", caller})
      |> Translation.add({"dependency.erl", dependency})
      |> Translation.translate(:caller, [{:entry, 1}])

    # Anonymous functions take the name the compiler gave them.
    assert %{
             {:caller, :local, 1} => %{module: :caller, name: {:local, 1}, captures: []},
             {:dependency, :local, 1} => %{module: :dependency, name: {:local, 1}, captures: []},
             {:dependency, :"-entry/1-fun-0-", 1} => %{
               module: :dependency,
               name: {:"-entry/1-fun-0-", 3},
               arity: 1,
               captures: [_, _]
             },
             {:caller, :"-entry/1-fun-0-", 1} => %{
               module: :caller,
               name: {:"-entry/1-fun-0-", 3},
               arity: 1,
               captures: [_, _]
             }
           } = translation.funs

    assert map_size(translation.funs) == 4

    assert Translation.translate(translation, :caller, [{:entry, 1}]) == translation

    updated = Translation.translate(translation, :caller, [{:again, 0}, {:extra, 1}])
    assert map_size(updated.funs) == 5
    assert Map.take(updated.funs, Map.keys(translation.funs)) == translation.funs

    assert %{module: :caller, name: {:"-extra/1-fun-0-", 1}, arity: 0, captures: [_]} =
             updated.funs[{:caller, :"-extra/1-fun-0-", 0}]

    assert %{purity: :pure, local_calls: []} = updated.modules.caller.translations[{:extra, 1}]

    assert %{purity: :sequential} =
             updated.modules.caller.translations[{:"-extra/1-fun-0-", 1}]

    assert %{purity: :pure, dispatches: true} =
             updated.modules.dependency.translations[{:"-entry/1-fun-0-", 3}]

    assert %{
             "body" => %{"kind" => "return", "values" => [function]}
           } =
             updated.modules.caller.translations[{:again, 0}].translation

    assert %{
             "kind" => "function",
             "module" => "caller",
             "name" => "local",
             "arity" => 1,
             "captures" => []
           } = function

    files = Translation.assemble(updated)

    assert %{
             "module" => "Erlang.program",
             "dispatcher_purity" => "sequential",
             "contents" => [
               %{"kind" => "fun_table", "entries" => entries} =
                 table
             ]
           } = List.last(files)

    refute Map.has_key?(table, "purity")

    %{"contents" => contents} = Enum.find(files, &(&1["module"] == "Erlang.caller"))

    assert Enum.any?(
             contents,
             &match?(%{"kind" => "def", "name" => "extra", "purity" => "pure"}, &1)
           )

    # Entries are sorted by their module, name and arity; the runner orders the table for the kernel.
    assert Enum.map(entries, &{&1["module"], &1["name"]}) == [
             {"caller", "-entry/1-fun-0-"},
             {"caller", "-extra/1-fun-0-"},
             {"caller", "local"},
             {"dependency", "-entry/1-fun-0-"},
             {"dependency", "local"}
           ]

    assert Enum.map(entries, fn %{
                                  "body" => %{
                                    "kind" => "remote_call",
                                    "module" => module,
                                    "name" => name
                                  }
                                } ->
             {module, name}
           end) == [
             {"Erlang.caller", "-entry/1-fun-0-"},
             {"Erlang.caller", "-extra/1-fun-0-"},
             {"Erlang.caller", "local"},
             {"Erlang.dependency", "-entry/1-fun-0-"},
             {"Erlang.dependency", "local"}
           ]

    # Entries calling function values run at the program's dispatcher purity.
    assert Enum.map(entries, &{&1["purity"], Map.has_key?(&1, "dispatches")}) ==
             [
               {"pure", true},
               {"sequential", false},
               {"pure", false},
               {"pure", true},
               {"pure", false}
             ]
  end

  test "imports a module BIF if used" do
    lists =
      cerl("""
      -module(lists).
      -export([sum/1, reverse/2]).
      sum([]) -> 0;
      sum([X | Xs]) -> X + sum(Xs).
      reverse(_, _) -> erlang:nif_error(undef).
      """)

    caller =
      cerl("""
      -module(caller).
      -export([sum/1, reverse/1]).
      sum(X) -> lists:sum(X).
      reverse(X) -> lists:reverse(X, []).
      """)

    translation =
      Translation.new()
      |> Translation.add({"lists.erl", lists})
      |> Translation.add({"caller.erl", caller})

    sum_only = Translation.translate(translation, :caller, [{:sum, 1}])
    assert sum_only.builtin_modules == %{erlang: true}

    assert [
             %{"module" => "Erlang.lists", "imports" => ["Erlang.erlang"]},
             %{"module" => "Erlang.caller", "imports" => ["Erlang.lists"]}
           ] = Translation.assemble(sum_only)

    for roots <- [[{:sum, 1}, {:reverse, 1}], [{:reverse, 1}, {:sum, 1}]] do
      mixed =
        Enum.reduce(roots, translation, fn root, acc ->
          Translation.translate(acc, :caller, [root])
        end)

      assert mixed.builtin_modules == %{erlang: true, lists: true}
      assert Map.keys(mixed.modules.lists.translations) == [{:sum, 1}]

      assert [
               %{
                 "module" => "Erlang.lists",
                 "imports" => ["Erlang.erlang", "Erlang.lists"],
                 "contents" => [%{"name" => "sum", "purity" => "pure"}]
               },
               %{"module" => "Erlang.caller", "imports" => ["Erlang.lists"]}
             ] = Translation.assemble(mixed)
    end
  end

  test "qualified self calls resolve builtins before local definitions" do
    lists =
      cerl("""
      -module(lists).
      -export([reverse/1, reverse/2]).
      reverse(X) -> lists:reverse(X, []).
      reverse(_, _) -> erlang:nif_error(undef).
      """)

    translation =
      Translation.new()
      |> Translation.add({"lists.erl", lists})
      |> Translation.translate(:lists, [{:reverse, 1}])

    assert translation.builtin_modules == %{lists: true}
    assert translation.external_calls == %{}
    assert Map.keys(translation.modules.lists.translations) == [{:reverse, 1}]

    assert %{purity: :pure, local_calls: []} =
             translation.modules.lists.translations[{:reverse, 1}]

    assert [%{"imports" => ["Erlang.lists"], "contents" => [definition]}] =
             Translation.assemble(translation)

    assert %{"body" => call} = definition
    assert %{"kind" => "remote_call", "module" => "Erlang.lists", "name" => "reverse"} = call
  end

  test "orders map keys with erts_internal:cmp_term/2" do
    caller =
      cerl("""
      -module(caller).
      -export([ordered/1]).
      ordered(Map) -> maps:iterator(Map, ordered).
      """)

    assert [
             %{"module" => "Erlang.lists"},
             %{
               "module" => "Erlang.maps",
               "imports" => [
                 "Erlang.erlang",
                 "Erlang.erts_internal",
                 "Erlang.lists",
                 "Erlang.maps"
               ]
             },
             %{"module" => "Erlang.caller", "imports" => ["Erlang.maps"]},
             %{"module" => "Erlang.program"}
           ] =
             Translation.new()
             |> Translation.add({"caller.erl", caller})
             |> Translation.translate(:caller, [{:ordered, 1}])
             |> Translation.assemble()
  end

  @tag :tmp_dir
  test "loads modules from code path", %{tmp_dir: tmp_dir} do
    {_beam, source} =
      write_beam(
        :lynx_lookup_root,
        """
        -export([entry/1]).
        entry(X) -> X.
        """,
        tmp_dir
      )

    assert [%{"module" => "Erlang.lynx_lookup_root", "file" => ^source, "contents" => [_]}] =
             Translation.new()
             |> Translation.translate(:lynx_lookup_root, [{:entry, 1}])
             |> Translation.assemble()
  end

  describe "errors" do
    test "rejects chunk_clauses below 2" do
      core =
        cerl("""
        -module(example).
        -export([count/1]).
        count(0) -> 0;
        count(N) -> count(N - 1).
        """)

      suffix = %Lynx.Lean{
        source: "partial_fixpoint",
        file: "example.exs",
        span: 3,
        indentation: 0
      }

      assert_raise CompileError,
                   "example.exs:3: expected :chunk_clauses to be an integer of at least 2, got: 1",
                   fn ->
                     Translation.new(
                       termination_suffixes: %{
                         {:example, :count, 1} => {suffix, chunk_clauses: 1}
                       }
                     )
                     |> Translation.add({"example.erl", core})
                     |> Translation.translate(:example, [{:count, 1}])
                     |> Translation.assemble()
                   end
    end

    @tag :tmp_dir
    test "reports missing debug information at the caller", %{tmp_dir: tmp_dir} do
      write_beam(
        :lynx_lookup_no_debug,
        """
        -export([entry/1]).
        entry(X) -> X.
        """,
        tmp_dir,
        [:no_debug_info]
      )

      caller =
        cerl("""
        -module(caller).
        -export([entry/1]).
        -file("lookup_caller.erl", 1).
        entry(X) -> lynx_lookup_no_debug:entry(X).
        """)

      error =
        assert_raise CompileError, fn ->
          Translation.new()
          |> Translation.add({"caller.erl", caller})
          |> Translation.translate(:caller, [{:entry, 1}])
        end

      assert %CompileError{file: "lookup_caller.erl", line: 4} = error
      assert error.description =~ "debug information"
      assert error.description =~ ":lynx_lookup_no_debug"
    end

    @tag :tmp_dir
    test "reports invalid BEAM files at the caller", %{tmp_dir: tmp_dir} do
      File.write!(Path.join(tmp_dir, "lynx_lookup_invalid.beam"), "not a BEAM")
      add_code_path(tmp_dir)

      caller =
        cerl("""
        -module(caller).
        -export([entry/1]).
        entry(X) -> lynx_lookup_invalid:entry(X).
        """)

      error =
        assert_raise CompileError, fn ->
          Translation.new()
          |> Translation.add({"caller.erl", caller})
          |> Translation.translate(:caller, [{:entry, 1}])
        end

      assert %CompileError{file: "caller.erl", line: 3} = error
      assert error.description =~ "cannot read BEAM for :lynx_lookup_invalid"
    end

    test "does not skip a runtime function with the wrong arity" do
      core =
        cerl("""
        -module(example).
        -export([entry/1]).
        entry(X) -> maps:new(X).
        """)

      assert_raise CompileError, "example.erl:3: undefined function :maps.new/1", fn ->
        Translation.new()
        |> Translation.add({"example.erl", core})
        |> Translation.translate(:example, [{:entry, 1}])
      end
    end

    test "names unsupported built-in functions" do
      core =
        cerl("""
        -module(example).
        -export([entry/1]).
        entry(X) -> erlang:phash(X, 8).
        """)

      assert_raise CompileError,
                   "example.erl:3: unsupported built-in function :erlang.phash/2. " <>
                     "If the laws' inputs never reach it, cut it off with " <>
                     "`cutoff &:erlang.phash/2` in the laws group (cutoffs can also be " <>
                     "supplied to Lynx.verify/3 as `cutoffs: [{:erlang, :phash, 2}]`)",
                   fn ->
                     Translation.new()
                     |> Translation.add({"example.erl", core})
                     |> Translation.translate(:example, [{:entry, 1}])
                   end
    end

    # OTP ships the BEAMs of preloaded modules with debug information, so
    # their Erlang code translates, calling the built-ins Lean implements.
    test "translates preloaded modules from their BEAMs" do
      core =
        cerl("""
        -module(example).
        -export([entry/2]).
        entry(Array, Decrement) -> atomics:sub_get(Array, 1, Decrement).
        """)

      translation =
        Translation.new()
        |> Translation.add({"example.erl", core})
        |> Translation.translate(:example, [{:entry, 2}])

      assert %{purity: :concurrent} = translation.modules.atomics.translations[{:sub_get, 3}]
    end

    # Cutting off a function of a preloaded module, or all of it, which keeps its
    # functions built into Lean, defines what the program reaches apart.
    test "defines cut-off functions of preloaded modules as cutoffs" do
      core =
        cerl("""
        -module(example).
        -export([entry/1, capture/0]).
        entry(X) -> {erlang:abs(X), erlang:system_info(X)}.
        capture() -> fun erlang:system_info/1.
        """)

      for cutoffs <- [[{:erlang, :system_info, 1}], [:erlang]] do
        translation =
          Translation.new(cutoffs: cutoffs)
          |> Translation.add({"example.erl", core})
          |> Translation.translate(:example, [{:entry, 1}, {:capture, 0}])

        assert Map.keys(translation.cut) == [{:erlang, :system_info, 1}]
        assert Map.keys(translation.funs) == [{:erlang, :system_info, 1}]

        # Cut off functions are defined in a file of their own for their module,
        # in its namespace, which the example imports beside the functions built
        # into Lean.
        assert [
                 %{
                   "module" => "Erlang.erlang._cutoffs",
                   "imports" => [],
                   "contents" => [
                     %{
                       "module" => "Erlang.erlang",
                       "name" => "system_info",
                       "params" => [_],
                       "body" => %{"kind" => "cutoff"}
                     }
                   ]
                 },
                 %{
                   "module" => "Erlang.example",
                   "imports" => ["Erlang.erlang", "Erlang.erlang._cutoffs"]
                 },
                 %{"module" => "Erlang.program"}
               ] = Translation.assemble(translation)
      end
    end

    test "does not cut off functions built into Lean" do
      assert_raise ArgumentError, "cannot cut off :erlang.abs/1, which is built into Lean", fn ->
        Translation.new(cutoffs: [{:erlang, :abs, 1}])
      end
    end

    test "cuts off every function of cut-off modules without traversing them" do
      entry =
        cerl("""
        -module(example).
        -export([entry/1]).
        entry(X) -> {dependency:first(X), dependency:second(X), prim_file:get_cwd(X)}.
        """)

      dependency =
        cerl("""
        -module(dependency).
        -export([first/1, second/1]).
        first(X) -> erlang:phash(X, 8).
        second(X) -> helper(X).
        helper(X) -> erlang:phash(X, 8).
        """)

      translation =
        Translation.new(cutoffs: [:dependency, :prim_file])
        |> Translation.add({"example.erl", entry})
        |> Translation.add({"dependency.erl", dependency})
        |> Translation.translate(:example, [{:entry, 1}])

      # Neither module is translated: their functions are defined as cut off.
      assert Map.keys(translation.modules.dependency.translations) == []

      assert Enum.sort(Map.keys(translation.cut)) ==
               [{:dependency, :first, 1}, {:dependency, :second, 1}, {:prim_file, :get_cwd, 1}]

      # Modules holding only cut off functions have no file of their own.
      assert [
               %{
                 "module" => "Erlang.dependency._cutoffs",
                 "contents" => [
                   %{
                     "module" => "Erlang.dependency",
                     "name" => "first",
                     "body" => %{"kind" => "cutoff"}
                   },
                   %{
                     "module" => "Erlang.dependency",
                     "name" => "second",
                     "body" => %{"kind" => "cutoff"}
                   }
                 ]
               },
               %{
                 "module" => "Erlang.prim_file._cutoffs",
                 "contents" => [
                   %{
                     "module" => "Erlang.prim_file",
                     "name" => "get_cwd",
                     "body" => %{"kind" => "cutoff"}
                   }
                 ]
               },
               %{
                 "module" => "Erlang.example",
                 "imports" => ["Erlang.dependency._cutoffs", "Erlang.prim_file._cutoffs"]
               }
             ] = Translation.assemble(translation)
    end

    test "closures capture variables used as keys in map patterns" do
      core =
        cerl("""
        -module(example).
        -export([entry/1]).
        entry(Key) -> fun(\#{Key := Value}) -> Value end.
        """)

      translation =
        Translation.new()
        |> Translation.add({"example.erl", core})
        |> Translation.translate(:example, [{:entry, 1}])

      assert [%{captures: [_key]}] = Map.values(translation.funs)
    end

    # The module is translated but never loaded, so its exports come from its code.
    test "lists the exports of dynamic modules once the program asks for them" do
      {:ok, :lynx_exported_target, binary} =
        :compile.forms(
          [
            {:attribute, 1, :module, :lynx_exported_target},
            {:attribute, 1, :export, [called: 0, other: 1]},
            {:function, 1, :called, 0, [{:clause, 1, [], [], [{:atom, 1, :ok}]}]},
            {:function, 1, :other, 1, [{:clause, 1, [{:var, 1, :X}], [], [{:var, 1, :X}]}]}
          ],
          [:binary, :debug_info]
        )

      table = fn source ->
        Translation.new(dynamic: [{:lynx_exported_target, :called, 0}])
        |> Translation.add({"example.erl", cerl(source)})
        |> Translation.add(binary)
        |> Translation.translate(:example, [{:entry, 1}])
        |> Translation.assemble()
        |> List.last()
        |> then(fn %{"contents" => [%{"entries" => entries}]} -> entries end)
        |> Enum.map(&{&1["name"], &1["arity"] || length(&1["args"]), &1["exported"]})
        |> Enum.sort()
      end

      assert table.("""
             -module(example).
             -export([entry/1]).
             entry(M) -> apply(M, called, []).
             """) == [{"called", 0, nil}]

      assert table.("""
             -module(example).
             -export([entry/1]).
             entry(M) -> {erlang:function_exported(M, other, 1), apply(M, called, [])}.
             """) == [
               {"called", 0, true},
               {"module_info", 0, true},
               {"module_info", 1, true},
               {"other", 1, true}
             ]

      # Without function values, the table lists only the exports.
      assert table.("""
             -module(example).
             -export([entry/1]).
             entry(M) -> erlang:module_loaded(M).
             """) == [
               {"called", 0, true},
               {"module_info", 0, true},
               {"module_info", 1, true},
               {"other", 1, true}
             ]
    end

    test "rejects cutoffs that are neither modules nor functions" do
      assert_raise ArgumentError,
                   "cutoffs must be modules or {module, function, arity}, got: {:erlang, :abs}",
                   fn -> Translation.new(cutoffs: [{:erlang, :abs}]) end
    end

    # A module calls and captures its own cut off function, and calls a module
    # that calls back another of its cut off functions while it is translated.
    test "modules using cut off functions import them, apart from their modules" do
      example =
        cerl("""
        -module(example).
        -export([entry/1, helper/1, describe/1]).
        entry(X) -> {helper(X), fun helper/1, dependency:wrap(X)}.
        helper(X) -> X.
        describe(X) -> X.
        """)

      dependency =
        cerl("""
        -module(dependency).
        -export([wrap/1]).
        wrap(X) -> {example:describe(X)}.
        """)

      files =
        Translation.new(cutoffs: [{:example, :helper, 1}, {:example, :describe, 1}])
        |> Translation.add({"example.erl", example})
        |> Translation.add({"dependency.erl", dependency})
        |> Translation.translate(:example, [{:entry, 1}])
        |> Translation.assemble()

      assert [
               %{
                 "module" => "Erlang.example._cutoffs",
                 "imports" => [],
                 "contents" => [
                   %{"module" => "Erlang.example", "name" => "describe"},
                   %{"module" => "Erlang.example", "name" => "helper"}
                 ]
               },
               %{"module" => "Erlang.dependency", "imports" => ["Erlang.example._cutoffs"]},
               %{
                 "module" => "Erlang.example",
                 "imports" => ["Erlang.dependency", "Erlang.example._cutoffs"],
                 "contents" => [%{"name" => "entry"}]
               },
               %{
                 "module" => "Erlang.program",
                 "imports" => [
                   "Erlang.example._cutoffs",
                   "Erlang.dependency",
                   "Erlang.example"
                 ],
                 "contents" => [%{"kind" => "fun_table", "entries" => [entry]}]
               }
             ] = files

      assert %{
               "module" => "example",
               "name" => "helper",
               "body" => %{
                 "kind" => "remote_call",
                 "module" => "Erlang.example",
                 "name" => "helper"
               }
             } = entry
    end

    test "laws may call cut off helpers" do
      core =
        cerl(~S"""
        -module(example).
        -export([allowed/1, ensures/1]).
        ensures(X) -> X == X.
        allowed(_) -> true.
        """)

      files =
        Translation.new(cutoffs: [{:example, :allowed, 1}])
        |> Translation.add({"example.erl", core})
        |> Translation.verify(:example, [
          %{name: {:law, [Lynx.var(:value)]}, requires: :allowed, ensures: :ensures, proof: "rfl"}
        ])
        |> Translation.assemble()

      assert [
               %{
                 "module" => "Erlang.example._cutoffs",
                 "contents" => [%{"module" => "Erlang.example", "name" => "allowed"}]
               },
               %{"module" => "Erlang.example", "contents" => [%{"name" => "ensures"}]},
               %{
                 "module" => "Erlang.example._laws",
                 "imports" => ["Erlang.example._cutoffs", "Erlang.example"],
                 "contents" => [%{"requires" => %{"name" => "allowed", "purity" => "pure"}}]
               }
             ] = files
    end

    test "modules holding only cut off functions are not imported" do
      caller =
        cerl("""
        -module(caller).
        -export([entry/1]).
        entry(X) -> 'Elixir.GenServer':start_link(server, X).
        """)

      server =
        cerl("""
        -module(server).
        -export([init/1, handle_call/3]).
        init(X) -> {ok, X}.
        handle_call(_, _, X) -> {reply, X, X}.
        """)

      files =
        Translation.new(cutoffs: [{:server, :init, 1}, {:server, :handle_call, 3}])
        |> Translation.add({"caller.erl", caller})
        |> Translation.add({"server.erl", server})
        |> Translation.translate(:caller, [{:entry, 1}])
        |> Translation.assemble()

      assert [
               %{"module" => "Erlang.server._cutoffs"},
               %{"module" => "Erlang.caller", "imports" => imports}
             ] =
               files

      refute "Erlang.server" in imports
    end

    test "rejects termination suffixes on cut off functions" do
      core =
        cerl("""
        -module(example).
        -export([entry/1, helper/1]).
        entry(X) -> helper(X).
        helper(X) -> X.
        """)

      suffix = %Lynx.Lean{
        source: "partial_fixpoint",
        file: "example.exs",
        span: 3,
        indentation: 0
      }

      translation =
        Translation.new(
          cutoffs: [{:example, :helper, 1}],
          termination_suffixes: %{{:example, :helper, 1} => {suffix, recur: true}}
        )
        |> Translation.add({"example.erl", core})
        |> Translation.translate(:example, [{:entry, 1}])

      assert_raise CompileError, ~r/:example.helper\/1: function is cut off/, fn ->
        Translation.assemble(translation)
      end
    end

    test "raises on unsupported binary segments" do
      # No source syntax yields an unknown segment type, so rewrite the Core.
      unknown_type = fn node ->
        if :cerl.type(node) == :bitstr do
          :cerl.update_c_bitstr(
            node,
            :cerl.bitstr_val(node),
            :cerl.bitstr_size(node),
            :cerl.bitstr_unit(node),
            :cerl.c_atom(:unknown),
            :cerl.bitstr_flags(node)
          )
        else
          node
        end
      end

      core =
        :cerl_trees.map(
          unknown_type,
          cerl("""
          -module(example).
          -export([entry/1]).
          entry(X) -> <<X:8>>.
          """)
        )

      error =
        assert_raise CompileError, fn ->
          Translation.translate(
            Translation.new() |> Translation.add({"example.erl", core}),
            :example,
            [{:entry, 1}]
          )
        end

      assert %CompileError{file: "example.erl", line: 3} = error
      assert Exception.message(error) =~ "example.erl:3: unsupported binary segment"
      assert error.description =~ "unsupported binary segment"
    end

    test "falls back to the function line for compiler-generated NIF primops" do
      core =
        cerl("""
        -module(example).
        -export([entry/0]).
        entry() -> erlang:load_nif("example_nif", 0).
        """)

      error =
        assert_raise CompileError, fn ->
          Translation.new()
          |> Translation.add({"example.erl", core})
          |> Translation.translate(:example, [{:entry, 0}])
        end

      assert %CompileError{file: "example.erl", line: 3} = error

      assert error.description ==
               "unsupported Core expression:\n    \n    primop 'nif_start'\n        ()"
    end

    test "validates remote modules" do
      caller =
        cerl("""
        -module(a_caller).
        -export([entry/1]).
        entry(X) -> z_dependency:entry(X).
        """)

      assert_raise CompileError,
                   "caller.erl:3: unknown module :z_dependency",
                   fn ->
                     Translation.new()
                     |> Translation.add({"caller.erl", caller})
                     |> Translation.translate(:a_caller, [{:entry, 1}])
                   end
    end

    test "validates remote functions" do
      caller =
        cerl("""
        -module(caller).
        -export([entry/1]).
        entry(X) -> other:entry(X).
        """)

      missing =
        cerl("""
        -module(other).
        -export([different/1]).
        different(X) -> X.
        """)

      assert_raise CompileError, "caller.erl:3: undefined function :other.entry/1", fn ->
        Translation.new()
        |> Translation.add({"caller.erl", caller})
        |> Translation.add({"other.erl", missing})
        |> Translation.translate(:caller, [{:entry, 1}])
      end
    end

    test "rejects calls by module name to functions the module does not export" do
      caller =
        cerl("""
        -module(caller).
        -export([entry/1]).
        entry(X) -> other:hidden(X).
        """)

      other =
        cerl("""
        -module(other).
        -export([visible/1]).
        visible(X) -> hidden(X).
        hidden(X) -> X.
        """)

      assert_raise CompileError, "caller.erl:3: undefined function :other.hidden/1", fn ->
        Translation.new()
        |> Translation.add({"caller.erl", caller})
        |> Translation.add({"other.erl", other})
        |> Translation.translate(:caller, [{:entry, 1}])
      end
    end

    test "passes servers only the callbacks their module exports" do
      server =
        cerl("""
        -module(server).
        -export([start/1, init/1]).
        start(X) -> 'Elixir.GenServer':start_link(server, X).
        init(X) -> {ok, X}.
        handle_info(_, S) -> {stop, private, S}.
        """)

      [%{"contents" => contents}] =
        Translation.new()
        |> Translation.add({"server.erl", server})
        |> Translation.translate(:server, [{:start, 1}])
        |> Translation.assemble()

      assert [%{"body" => %{"kind" => "gen_server", "callbacks" => [%{"name" => "init"}]}}] =
               for(%{"name" => "start"} = definition <- contents, do: definition)
    end

    test "passes gen_statem only exported modeled callbacks and records format_status without translating it" do
      starter =
        cerl("""
        -module(starter).
        -export([start/1]).
        start(X) -> gen_statem:start_link(statem, X, []).
        """)

      statem =
        cerl("""
        -module(statem).
        -export([callback_mode/0, init/1, format_status/1, code_change/4]).
        callback_mode() -> handle_event_function.
        init(X) -> {ok, s0, X}.
        handle_event(_, _, _, _) -> keep_state_and_data.
        format_status(_) -> erlang:system_info(otp_release).
        code_change(_, S, D, _) -> {ok, S, D}.
        """)

      files =
        Translation.new()
        |> Translation.add({"starter.erl", starter})
        |> Translation.add({"statem.erl", statem})
        |> Translation.translate(:starter, [{:start, 1}])
        |> Translation.assemble()

      assert [
               %{
                 "imports" => ["Erlang.gen_statem", "Erlang.statem"],
                 "contents" => [
                   %{
                     "name" => "start",
                     "purity" => "concurrent",
                     "body" => %{
                       "kind" => "gen_statem",
                       "has_format_status" => true,
                       "callbacks" => [
                         %{"name" => "init", "arity" => 1},
                         %{"name" => "callback_mode", "arity" => 0}
                       ]
                     }
                   }
                 ]
               }
             ] = for(%{"module" => "Erlang.starter"} = file <- files, do: file)

      assert [%{"contents" => statem_defs}] =
               for(%{"module" => "Erlang.statem"} = file <- files, do: file)

      assert Enum.sort(Enum.map(statem_defs, & &1["name"])) == ["callback_mode", "init"]
    end

    test "private format_status does not set has_format_status" do
      statem =
        cerl("""
        -module(statem).
        -export([start/1, callback_mode/0, init/1]).
        start(X) -> gen_statem:start_link(statem, X, []).
        callback_mode() -> handle_event_function.
        init(X) -> {ok, s0, X}.
        format_status(_) -> erlang:system_info(otp_release).
        """)

      [%{"imports" => ["Erlang.gen_statem"], "contents" => contents}] =
        Translation.new()
        |> Translation.add({"statem.erl", statem})
        |> Translation.translate(:statem, [{:start, 1}])
        |> Translation.assemble()

      assert [%{"body" => %{"kind" => "gen_statem"} = body}] =
               for(%{"name" => "start"} = definition <- contents, do: definition)

      refute Map.has_key?(body, "has_format_status")
    end

    test "statically invalid gen_statem start options skip loading the callback module" do
      caller =
        cerl("""
        -module(caller).
        -export([start/1]).
        start(X) -> gen_statem:start_link(nonexistent_statem_mod, X, not_a_list).
        """)

      [%{"imports" => ["Erlang.gen_statem"], "contents" => contents}] =
        Translation.new()
        |> Translation.add({"caller.erl", caller})
        |> Translation.translate(:caller, [{:start, 1}])
        |> Translation.assemble()

      assert [
               %{
                 "body" => %{
                   "kind" => "gen_statem",
                   "module" => %{"kind" => "atom", "value" => "nonexistent_statem_mod"},
                   "callbacks" => [],
                   "options" => %{"kind" => "atom", "value" => "not_a_list"}
                 }
               }
             ] = for(%{"name" => "start"} = definition <- contents, do: definition)
    end

    test "cutting off gen_statem:start_link/3 emits a cutoff stub instead of intercepting" do
      caller =
        cerl("""
        -module(caller).
        -export([dynamic_start/2, literal_start/1, mixed/2]).
        dynamic_start(Mod, X) -> gen_statem:start_link(Mod, X, []).
        literal_start(X) -> gen_statem:start_link(nonexistent_statem_mod, X, []).
        mixed(Pid, Mod) ->
          case Pid of
            none -> gen_statem:start_link(Mod, ok, []);
            _ -> gen_statem:call(Pid, ping)
          end.
        """)

      for cutoffs <- [[{:gen_statem, :start_link, 3}], [:gen_statem]] do
        files =
          Translation.new(cutoffs: cutoffs)
          |> Translation.add({"caller.erl", caller})
          |> Translation.translate(:caller, [
            {:dynamic_start, 2},
            {:literal_start, 1},
            {:mixed, 2}
          ])
          |> Translation.assemble()

        assert [
                 %{
                   "module" => "Erlang.gen_statem._cutoffs",
                   "contents" => [
                     %{
                       "kind" => "def",
                       "module" => "Erlang.gen_statem",
                       "name" => "start_link",
                       "body" => %{
                         "kind" => "cutoff",
                         "function" => ":gen_statem.start_link/3"
                       }
                     }
                   ]
                 }
               ] =
                 for(%{"module" => "Erlang.gen_statem._cutoffs"} = file <- files, do: file)

        assert [%{"imports" => imports, "contents" => contents}] =
                 for(%{"module" => "Erlang.caller"} = file <- files, do: file)

        assert "Erlang.gen_statem._cutoffs" in imports
        assert "Erlang.gen_statem" in imports

        assert [
                 %{
                   "name" => "dynamic_start",
                   "body" => %{
                     "kind" => "remote_call",
                     "module" => "Erlang.gen_statem",
                     "name" => "start_link"
                   }
                 }
               ] = for(%{"name" => "dynamic_start"} = definition <- contents, do: definition)

        assert [
                 %{
                   "name" => "literal_start",
                   "body" => %{
                     "kind" => "remote_call",
                     "module" => "Erlang.gen_statem",
                     "name" => "start_link"
                   }
                 }
               ] = for(%{"name" => "literal_start"} = definition <- contents, do: definition)
      end
    end

    test "leaves out the callbacks use GenServer injected, in any module" do
      starter =
        cerl("""
        -module(starter).
        -export([start/1]).
        start(X) -> 'Elixir.GenServer':start_link(server, X).
        """)

      # Elixir places injected callbacks in GenServer's source.
      server =
        cerl("""
        -module(server).
        -export([init/1, handle_call/3, handle_info/2]).
        init(X) -> {ok, X}.
        handle_info(_, S) -> {noreply, S}.
        -file("#{GenServer.module_info(:compile)[:source]}", 1).
        handle_call(_, _, S) -> {reply, ok, S}.
        """)

      files =
        Translation.new()
        |> Translation.add({"starter.erl", starter})
        |> Translation.add({"server.erl", server})
        |> Translation.translate(:starter, [{:start, 1}])
        |> Translation.assemble()

      assert [
               %{
                 "body" => %{
                   "kind" => "gen_server",
                   "callbacks" => [%{"name" => "init"}, %{"name" => "handle_info"}]
                 }
               }
             ] =
               for(
                 %{"module" => "Erlang.starter", "contents" => contents} <- files,
                 %{"name" => "start"} = definition <- contents,
                 do: definition
               )
    end

    test "keeps functions use GenServer injects that are not callbacks" do
      caller =
        cerl("""
        -module(caller).
        -export([entry/1]).
        entry(X) -> server:child_spec(X).
        """)

      server =
        cerl("""
        -module(server).
        -export([child_spec/1]).
        -file("#{GenServer.module_info(:compile)[:source]}", 1).
        child_spec(X) -> X.
        """)

      assert [_ | _] =
               Translation.new()
               |> Translation.add({"caller.erl", caller})
               |> Translation.add({"server.erl", server})
               |> Translation.translate(:caller, [{:entry, 1}])
               |> Translation.assemble()
    end

    test "rejects cycles between modules" do
      first =
        cerl("""
        -module(first).
        -export([entry/1]).
        entry(X) -> second:entry(X).
        """)

      second =
        cerl("""
        -module(second).
        -export([entry/1]).
        entry(X) -> first:entry(X).
        """)

      assert_raise CompileError,
                   """
                   second.erl:3: cyclic module call to :first.entry/1 (:first -> :second -> :first)
                       first.erl:3: :second.entry/1\
                   """,
                   fn ->
                     Translation.new()
                     |> Translation.add({"first.erl", first})
                     |> Translation.add({"second.erl", second})
                     |> Translation.translate(:first, [{:entry, 1}])
                   end

      # The cycle closes through second, which is no longer being translated,
      # so it is found when the modules are sorted.
      first =
        cerl("""
        -module(first).
        -export([entry/1]).
        entry(X) -> {second:outer(X), third:outer(X)}.
        """)

      second =
        cerl("""
        -module(second).
        -export([outer/1, inner/1]).
        outer(X) -> third:inner(X).
        inner(X) -> X.
        """)

      third =
        cerl("""
        -module(third).
        -export([outer/1, inner/1]).
        outer(X) -> second:inner(X).
        inner(X) -> X.
        """)

      assert_raise CompileError, "cyclic module call (:second -> :third -> :second)", fn ->
        Translation.new()
        |> Translation.add({"first.erl", first})
        |> Translation.add({"second.erl", second})
        |> Translation.add({"third.erl", third})
        |> Translation.translate(:first, [{:entry, 1}])
        |> Translation.assemble()
      end
    end

    test "translates modules compiled in memory from their recorded bytecode" do
      defmodule Recorded do
        use Lynx.Recorder
        def double(x), do: x * 2
      end

      assert :code.which(Lynx.TranslationTest.Recorded) == []

      caller =
        cerl("""
        -module(recorded_caller).
        -export([entry/1]).
        entry(X) -> 'Elixir.Lynx.TranslationTest.Recorded':double(X).
        """)

      assert %Translation{} =
               Translation.new()
               |> Translation.add({"caller.erl", caller})
               |> Translation.translate(:recorded_caller, [{:entry, 1}])
    end

    test "translates cover-compiled modules from the BEAM file they were compiled from" do
      Mix.ensure_application!(:tools)
      {:ok, Lynx.Support.Covered} = :cover.compile_beam(Lynx.Support.Covered)
      assert :code.which(Lynx.Support.Covered) == :cover_compiled

      caller =
        cerl("""
        -module(covered_caller).
        -export([entry/1]).
        entry(X) -> 'Elixir.Lynx.Support.Covered':double(X).
        """)

      assert %Translation{} =
               Translation.new()
               |> Translation.add({"caller.erl", caller})
               |> Translation.translate(:covered_caller, [{:entry, 1}])
    end

    test "asks modules compiled in memory to use Lynx.Recorder" do
      defmodule Unrecorded do
        def double(x), do: x * 2
      end

      caller =
        cerl("""
        -module(unrecorded_caller).
        -export([entry/1]).
        entry(X) -> 'Elixir.Lynx.TranslationTest.Unrecorded':double(X).
        """)

      assert_raise CompileError,
                   "caller.erl:3: Lynx.TranslationTest.Unrecorded was compiled in memory " <>
                     "without a BEAM file; add `use Lynx.Recorder` to it, and compile it " <>
                     "while the :lynx application runs",
                   fn ->
                     Translation.new()
                     |> Translation.add({"caller.erl", caller})
                     |> Translation.translate(:unrecorded_caller, [{:entry, 1}])
                   end
    end

    test "uses the file directive for unknown remote module errors" do
      core =
        cerl("""
        -module(example).
        -export([entry/1]).
        -file("foo", 1).
        entry(X) -> missing:entry(X).
        """)

      error =
        assert_raise CompileError, "foo:4: unknown module :missing", fn ->
          Translation.new()
          |> Translation.add({"example.erl", core})
          |> Translation.translate(:example, [{:entry, 1}])
        end

      assert %CompileError{file: "foo", line: 4} = error
    end
  end

  describe "cache" do
    @describetag :cache
    @describetag :tmp_dir

    test "checks files without persistent caching without a cache directory" do
      core =
        cerl("""
        -module(uncached).
        -export([value/0]).
        value() -> true.
        """)

      translation =
        Translation.new()
        |> Translation.add({"uncached.erl", core})
        |> Translation.translate(:uncached, [{:value, 0}])

      request = %{
        "command" => "verify",
        "version" => "1.0",
        "files" => Translation.assemble(translation)
      }

      lean_dir = Path.expand("../../Lean", __DIR__)

      for _ <- 1..2 do
        assert [%{"status" => "ok", "cached" => false}] =
                 Lynx.Commands.runner!(lean_dir, request)
      end
    end

    test "reuses verified files and invalidates dependents when their input changes", %{
      tmp_dir: cache_dir
    } do
      dependent =
        cerl("""
        -module(cached_dependent).
        -export([ensures/1]).
        ensures(_) -> cached_source:value().
        """)

      unrelated =
        cerl("""
        -module(cached_unrelated).
        -export([value/0]).
        value() -> true.
        """)

      assemble = fn value ->
        source =
          cerl("""
          -module(cached_source).
          -export([value/0]).
          value() -> #{value}.
          """)

        Translation.new()
        |> Translation.add({"source.erl", source})
        |> Translation.add({"dependent.erl", dependent})
        |> Translation.add({"unrelated.erl", unrelated})
        |> Translation.verify(:cached_dependent, [
          %{name: {:law, [Lynx.var(:x)]}, ensures: :ensures, proof: "rfl"}
        ])
        |> Translation.translate(:cached_unrelated, [{:value, 0}])
        |> Translation.assemble()
      end

      files = assemble.(true)

      request = %{
        "command" => "verify",
        "version" => "1.0",
        "cache_dir" => cache_dir,
        "files" => files
      }

      lean_dir = Path.expand("../../Lean", __DIR__)
      cold = Lynx.Commands.runner!(lean_dir, request)
      assert [_, cold_unrelated, _, _] = cold
      assert Enum.all?(cold, &match?(%{"status" => "ok", "cached" => false}, &1))

      changed = assemble.(false)
      assert [_source, unrelated, _dependent, _laws] = files
      assert [_, ^unrelated, _, _] = changed
      results = Path.join([cache_dir, "lean-*", "*", "result.json"])
      assert length(Path.wildcard(results)) == 4
      changed_request = Map.put(request, "files", changed)

      assert [
               %{"status" => "ok", "cached" => false},
               %{"status" => "ok", "cached" => true} = warm_unrelated,
               %{"status" => "ok", "cached" => false},
               %{"status" => "error", "cached" => false}
             ] = Lynx.Commands.runner!(lean_dir, changed_request)

      # Each file imports in a fresh worker, where even runtime modules take time to import.
      assert Map.drop(cold_unrelated, ["cached", "time_ms", "import_ms"]) ==
               Map.drop(warm_unrelated, ["cached", "time_ms", "import_ms"])

      # The changed source and its dependent are cached again, but failed proofs
      # must not leave reusable artifacts on disk.
      assert length(Path.wildcard(results)) == 6
    end
  end

  defp write_beam(module, body, directory, options \\ [:debug_info]) do
    source = Path.join(directory, "#{module}.erl")
    beam = Path.join(directory, "#{module}.beam")
    File.write!(source, "-module(#{module}).\n" <> body)
    assert {:ok, ^module, binary} = :compile.file(String.to_charlist(source), [:binary | options])
    File.write!(beam, binary)
    add_code_path(directory)
    {beam, source}
  end

  defp add_code_path(directory) do
    path = String.to_charlist(directory)
    assert :code.add_patha(path) == true
    on_exit(fn -> :code.del_path(path) end)
  end

  # A law over any number of turns stating what its servers settle into, or
  # return to with `:infinitely_often`.
  defp settling(law, settles, option \\ :eventually_always) do
    law
    |> Map.delete(:ensures)
    |> Map.merge(%{turns: :infinity, instances: 2})
    |> Map.put(option, settles)
  end

  defp server_core do
    cerl("""
    -module(server).
    -export([init/1]).
    init(X) -> {ok, X}.
    """)
  end

  defp client_core do
    cerl("""
    -module(client).
    -export([init/2, turn/1]).
    init(_, X) -> X.
    turn(X) -> {ok, X}.
    """)
  end

  defp cerl(source) do
    forms =
      {String.to_charlist(source), {1, 1}}
      |> Stream.unfold(fn {chars, line} ->
        result =
          case :erl_scan.tokens([], chars, line) do
            {:more, continuation} -> :erl_scan.tokens(continuation, :eof, line)
            done -> done
          end

        case result do
          {:done, {:eof, _}, _} ->
            nil

          {:done, {:ok, tokens, next_line}, rest} ->
            assert {:ok, form} = :erl_parse.parse_form(tokens)
            {form, {rest, next_line}}
        end
      end)
      |> Enum.to_list()

    assert {:ok, _module, core, _warnings} =
             :compile.forms(forms, [:to_core, :return_errors, :return_warnings])

    core
  end
end
