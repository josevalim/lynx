defmodule Lynx.Runner.CacheTest do
  use ExUnit.Case, async: true

  import Lynx.Support.Runner

  @lean_dir Path.expand("../../../Lean", __DIR__)
  @literal_erl "../test/fixtures/translations/literal.erl"
  @moduletag timeout: to_timeout(minute: 10)

  @tag :tmp_dir
  test "imports both dependency branches and theorems from their shared dependency", %{
    tmp_dir: tmp_dir
  } do
    contents = [
      definition("ensures", success()),
      theorem("law", "exact Elixir.Source.«law/0»")
    ]

    files = [
      file(@literal_erl, "Elixir.Source", [
        definition("ensures", success()),
        theorem("law", "rfl")
      ]),
      file(@literal_erl, "Elixir.Left", contents, ["Elixir.Source"]),
      file(@literal_erl, "Elixir.Right", contents, ["Elixir.Source"]),
      file(
        @literal_erl,
        "Elixir.Join",
        [
          definition("ensures", success()),
          theorem("left", "exact Elixir.Left.«law/0»"),
          theorem("right", "exact Elixir.Right.«law/0»"),
          theorem("source", "exact Elixir.Source.«law/0»")
        ],
        ["Elixir.Left", "Elixir.Right"]
      )
    ]

    cache = Path.join(tmp_dir, "cache")
    reports = Lynx.Commands.verify!(@lean_dir, files, cache: cache)

    assert [
             %{
               status: :ok,
               module: "Elixir.Source",
               cached: false,
               diagnostics: []
             },
             %{
               status: :ok,
               module: "Elixir.Left",
               cached: false,
               diagnostics: []
             },
             %{status: :ok, module: "Elixir.Right", diagnostics: []},
             %{status: :ok, module: "Elixir.Join", diagnostics: []}
           ] = reports

    assert [%{name: "left/0"}, %{name: "right/0"}, %{name: "source/0"}] =
             List.last(reports).theorems

    for report <- reports do
      for theorem <- report.theorems do
        # Laws elaborate in parallel, so only each one is bounded by its module.
        assert is_integer(theorem.time_ms) and theorem.time_ms in 0..report.time_ms
      end
    end

    # Lean options are set in translated modules, which are cached apart.
    assert [%{status: :error, cached: false} | _] =
             Lynx.Commands.verify!(@lean_dir, files,
               options: [maxRecDepth: 1],
               debug_dir: tmp_dir,
               cache: cache
             )

    assert File.read!(Path.join(tmp_dir, "Elixir/Source.lean")) =~ "set_option maxRecDepth 1"

    assert Enum.all?(Lynx.Commands.verify!(@lean_dir, files, cache: cache), fn report ->
             report.cached and report.theorems == []
           end)
  end

  @tag :tmp_dir
  test "verifies again only the modules that import a changed module", %{tmp_dir: tmp_dir} do
    source = fn name, body ->
      "module\npublic import Elixir.Keyed\npublic section\ntheorem #{name} : True := #{body}\n"
    end

    # Laws verify last, whatever their order.
    files = [
      file(@literal_erl, "Elixir.Keyed._laws", [
        definition("ensures", success()),
        theorem("law", "rfl")
      ]),
      file(@literal_erl, "Elixir.Keyed", [definition("value", success())])
    ]

    write = fn body ->
      write_modules(tmp_dir, "postlude", %{
        "Stable.lean" => source.("stable", "trivial"),
        "Edited.lean" => source.("edited", body)
      })
    end

    cache = Path.join(tmp_dir, "cache")
    verify = &Lynx.Commands.verify!(@lean_dir, files, postlude: &1, cache: cache)

    assert Enum.all?(verify.(write.("trivial")), &match?(%{status: :ok, cached: false}, &1))

    assert [
             %{module: "Elixir.Keyed", cached: true},
             %{module: "Edited", cached: false},
             %{module: "Stable", cached: true},
             %{module: "Elixir.Keyed._laws", cached: false}
           ] = verify.(write.("True.intro"))

    # A prelude reaches every translated file, so changing it verifies all of
    # them again. Cached, it brings back its elaborators and the runtime
    # modules it imports.
    prelude = fn body ->
      write_modules(tmp_dir, "prelude", %{
        "Base.lean" =>
          "module\npublic import Lynx.Modules.Erlang.erlang\npublic section\n" <>
            "def runtimeCall := @Erlang.erlang.«is_atom/1»\n" <>
            "open Lean Elab Tactic\n" <>
            "elab \"custom_finish\" : tactic => do evalTactic (← `(tactic| rfl))\n" <> body
      })
    end

    postlude = write.("True.intro")

    verify =
      &Lynx.Commands.verify!(@lean_dir, files, prelude: &1, postlude: postlude, cache: cache)

    assert [%{module: "Base"} | _] = verify.(prelude.(""))
    assert Enum.all?(verify.(prelude.("")), & &1.cached)
    assert Enum.all?(verify.(prelude.("-- changed\n")), &(not &1.cached))
  end
end
