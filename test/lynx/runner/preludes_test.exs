defmodule Lynx.Runner.PreludesTest do
  use ExUnit.Case, async: true

  import Lynx.Support.Runner

  @lean_dir Path.expand("../../../Lean", __DIR__)
  @literal_erl "../test/fixtures/translations/literal.erl"
  @moduletag timeout: to_timeout(minute: 10)

  @tag :tmp_dir
  test "renders preludes with the imports they elaborate with", %{tmp_dir: tmp_dir} do
    prelude =
      write_modules(tmp_dir, "prelude", %{
        "Rendered.lean" => """
        module
        public import Lynx.Modules.Erlang.maps

        @[expose] public section

        def value := @Erlang.maps.«new/0»
        """,
        # Lean builds `List.zipWith.induct` on demand, which workers do with the
        # request's options, though they are set only in translated modules.
        "Realized.lean" => """
        module
        public import Lynx

        public section

        theorem realized : True := by
          have := @List.zipWith.induct.{0, 0}
          trivial
        """
      })

    debug_dir = Path.join(tmp_dir, "debug")

    assert [
             %{status: :error, module: "Realized", diagnostics: [%{message: message}]},
             %{status: :ok, module: "Rendered", file: file}
           ] =
             Lynx.Commands.verify!(@lean_dir, [],
               prelude: prelude,
               options: [maxRecDepth: 1],
               debug_dir: debug_dir,
               debug: :lean
             )

    assert message =~ "maximum recursion depth"

    assert file == Path.join(prelude, "Rendered.lean")

    assert File.read!(Path.join(debug_dir, "Rendered.lean")) == """
           module
           public import Lynx.Modules.Erlang.maps
           public import Lynx
           import Lynx.Runner.Elab

           @[expose] public section

           def value := @Erlang.maps.«new/0»
           """
  end

  @tag :tmp_dir
  test "rejects directory modules that cannot be ordered or named", %{tmp_dir: tmp_dir} do
    header = "module\npublic import Lynx\n"
    files = [file(@literal_erl, "Elixir.Named", [definition("value", success())])]

    cycle =
      write_modules(tmp_dir, "cycle", %{
        "A.lean" => header <> "import B\n",
        "B.lean" => header <> "import A\n"
      })

    assert_raise RuntimeError, ~r/modules import each other in a cycle: A, B/, fn ->
      Lynx.Commands.verify!(@lean_dir, files, postlude: cycle)
    end

    early = write_modules(tmp_dir, "early", %{"Early.lean" => header <> "import Elixir.Named\n"})

    assert_raise RuntimeError,
                 ~r/preludes verify first, so they cannot import Elixir.Named/,
                 fn ->
                   Lynx.Commands.verify!(@lean_dir, files, prelude: early)
                 end

    clash = write_modules(tmp_dir, "clash", %{"Elixir/Named.lean" => header})

    assert_raise RuntimeError, ~r/is already defined/, fn ->
      Lynx.Commands.verify!(@lean_dir, files, postlude: clash)
    end

    # The second Shared imports a module, so it would sort after the first.
    once = write_modules(tmp_dir, "once", %{"Shared.lean" => header})

    twice =
      write_modules(tmp_dir, "twice", %{
        "Shared.lean" => header <> "import Helper\n",
        "Helper.lean" => header
      })

    assert_raise RuntimeError, ~r/module Shared is already defined/, fn ->
      Lynx.Commands.verify!(@lean_dir, files, postlude: [once, twice])
    end

    names = write_modules(tmp_dir, "names", %{"my-file.lean" => header})

    assert_raise RuntimeError, ~r/module paths must be Lean identifiers/, fn ->
      Lynx.Commands.verify!(@lean_dir, files, postlude: names)
    end

    laws = [
      file(@literal_erl, "Elixir.Named._laws", [
        definition("ensures", success()),
        theorem("law", "rfl")
      ])
    ]

    late =
      write_modules(tmp_dir, "late", %{"Late.lean" => header <> "import Elixir.Named._laws\n"})

    assert_raise RuntimeError, ~r/postludes cannot import Elixir.Named._laws/, fn ->
      Lynx.Commands.verify!(@lean_dir, laws, postlude: late)
    end
  end

  @tag :tmp_dir
  test "skips hidden files and fails alone a module whose header cannot be imported", %{
    tmp_dir: tmp_dir
  } do
    header = "module\npublic import Lynx\n"

    postlude =
      write_modules(tmp_dir, "postlude", %{
        ".#Editing.lean" => "not Lean",
        "Missing.lean" => header <> "import Not.A.Module\n",
        # Translated modules are imported by their names in source.
        "Fine.lean" => header <> "import Erlang.«a@b»\n"
      })

    # Modules of several directories may import each other.
    dependent =
      write_modules(tmp_dir, "dependent", %{"Dependent.lean" => header <> "import Missing\n"})

    files = [file(@literal_erl, "Erlang.a@b", [definition("value", success())])]

    assert [
             %{module: "Erlang.a@b", status: :ok},
             %{module: "Fine", status: :ok},
             %{
               module: "Missing",
               status: :error,
               diagnostics: [
                 %{
                   message:
                     "import 'Not.A.Module' is not a module of the listed prelude and postlude directories, nor of Lynx or Lean"
                 }
               ]
             },
             %{module: "Dependent", status: :skipped}
           ] = Lynx.Commands.verify!(@lean_dir, files, postlude: [postlude, dependent])

    # Without the directory of the module it imports, a module fails alone too.
    assert [
             %{
               module: "Dependent",
               status: :error,
               diagnostics: [
                 %{
                   message:
                     "import 'Missing' is not a module of the listed prelude and postlude directories, nor of Lynx or Lean"
                 }
               ]
             }
           ] = Lynx.Commands.verify!(@lean_dir, [], postlude: dependent)
  end
end
