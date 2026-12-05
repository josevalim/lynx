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
        """
      })

    debug_dir = Path.join(tmp_dir, "debug")

    assert [%{status: :ok, module: "Rendered", file: file}] =
             Lynx.Commands.verify!(@lean_dir, [],
               prelude: prelude,
               debug_dir: debug_dir,
               debug: :lean
             )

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

    for {name, path} <- [{"clash", "Elixir/Named.lean"}, {"runtime", "Lynx.lean"}] do
      dir = write_modules(tmp_dir, name, %{path => header})

      assert_raise RuntimeError, ~r/is already defined/, fn ->
        Lynx.Commands.verify!(@lean_dir, files, postlude: dir)
      end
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
        "Dependent.lean" => header <> "import Missing\n",
        "Fine.lean" => header
      })

    files = [file(@literal_erl, "Elixir.Alone", [definition("value", success())])]

    assert [
             %{module: "Elixir.Alone", status: :ok},
             %{module: "Fine", status: :ok},
             %{module: "Missing", status: :error, diagnostics: [%{message: message}]},
             %{module: "Dependent", status: :skipped}
           ] = Lynx.Commands.verify!(@lean_dir, files, postlude: postlude)

    assert message =~ "unknown module prefix 'Not'"
  end
end
