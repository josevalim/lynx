defmodule Lynx.Runner.VerificationTest do
  use ExUnit.Case, async: true

  import Lynx.Support.Runner

  @lean_dir Path.expand("../../../Lean", __DIR__)
  @translations_dir Path.expand("../../fixtures/translations", __DIR__)
  @literal_erl "../test/fixtures/translations/literal.erl"
  @moduletag timeout: to_timeout(minute: 10)

  @tag :tmp_dir
  test "only exposes declared imports and their dependencies", %{tmp_dir: tmp_dir} do
    calls = [
      definition("source", call("Erlang.maps", "value")),
      definition("runtime", call("Erlang.maps", "new"))
    ]

    files = [
      file(@literal_erl, "Erlang.maps", [definition("value", call("Erlang.maps", "new"))], [
        "Erlang.maps"
      ]),
      file(@literal_erl, "Elixir.Undeclared", calls),
      file(@literal_erl, "Elixir.Declared", calls, ["Erlang.maps"])
    ]

    assert [
             %{status: :ok, diagnostics: []},
             %{status: :error, diagnostics: [source, runtime]},
             %{status: :ok, diagnostics: []}
           ] = Lynx.Commands.verify!(@lean_dir, files, debug_dir: tmp_dir, debug: :olean)

    # Compiled modules are written next to their sources in olean mode.
    assert File.exists?(Path.join(tmp_dir, "Elixir/Declared.olean"))

    assert File.read!(Path.join(tmp_dir, "Erlang/maps.lean")) =~
             "public import Lynx.Modules.Erlang.maps"

    assert File.read!(Path.join(tmp_dir, "Elixir/Declared.lean")) =~ "public import Erlang.maps"

    assert %{
             file: @literal_erl,
             module: "Elixir.Undeclared",
             declaration: "source/0",
             severity: :error,
             line: 4,
             column: 15
           } = source

    assert source.message =~ "Unknown identifier `Erlang.maps.«value/0»`"
    assert %{module: "Elixir.Undeclared", declaration: "runtime/0"} = runtime
    assert runtime.message =~ "Unknown identifier `Erlang.maps.«new/0»`"
  end

  @tag :tmp_dir
  test "exports verified declarations only when every file verifies", %{tmp_dir: tmp_dir} do
    files = [file(@literal_erl, "Elixir.Exported", [definition("value", success())])]
    path = Path.join([tmp_dir, "nested", "export.ndjson"])

    assert [%{status: :ok}] = Lynx.Commands.verify!(@lean_dir, files, export: path)
    [metadata | records] = path |> File.read!() |> String.split("\n", trim: true)
    assert %{"meta" => %{"lean" => %{"version" => _}}} = JSON.decode!(metadata)
    assert Enum.any?(records, &match?(%{"str" => %{"str" => "value/0"}}, JSON.decode!(&1)))

    File.rm!(path)

    # Laws that trust native evaluation are never exported.
    native =
      "exact (fun (_ : (1 + 1 == 2) = true) => rfl) (by lynx_concurrent_native)"
      |> then(&theorem("law", &1))
      |> Map.put("trust", "native")

    files = [file(@literal_erl, "Elixir.Native", [definition("ensures", success()), native])]

    assert [
             %{
               status: :error,
               diagnostics: [%{message: "laws that trust native evaluation" <> _}]
             }
           ] = Lynx.Commands.verify!(@lean_dir, files, export: path)

    refute File.exists?(path)
  end

  test "evaluates natively only in laws that trust it" do
    # The kernel cannot evaluate String.hash, which compiled code computes.
    proof =
      ~S{exact (fun (_ : (String.hash "a" == String.hash "a") = true) => rfl) (by lynx_check)}

    native = Map.put(theorem("law", proof), "trust", "native")

    untrusted =
      theorem("law", "exact (fun (_ : (1 + 1 == 2) = true) => rfl) (by lynx_concurrent_native)")

    files = [
      file(@literal_erl, "Elixir.Checked", [
        definition("ensures", success()),
        theorem("law", proof)
      ]),
      file(@literal_erl, "Elixir.Trusted", [definition("ensures", success()), native]),
      file(@literal_erl, "Elixir.Untrusted", [definition("ensures", success()), untrusted])
    ]

    # `lynx_check` checks in the kernel, which fails, rather than in compiled
    # code, which the law would reject for its axiom, as it rejects
    # `lynx_concurrent_native`.
    assert [
             %{
               status: :error,
               diagnostics: [
                 %{message: "lynx_concurrent_kernel: the kernel did not evaluate" <> _}
               ]
             },
             %{status: :ok},
             %{status: :error, diagnostics: [%{message: "unexpected axiom: " <> _}]}
           ] = Lynx.Commands.verify!(@lean_dir, files)
  end

  test "skips dependents of failed modules and continues verifying unrelated files" do
    files = [
      file(@literal_erl, "Elixir.Failed", [
        definition("value", %{
          "kind" => "return",
          "span" => [4, 15],
          "values" => [%{"kind" => "var", "name" => "missing", "span" => [4, 15]}]
        })
      ]),
      file(@literal_erl, "Elixir.Unrelated", [definition("value", success())]),
      file(
        @literal_erl,
        "Elixir.Dependent",
        [definition("value", call("Elixir.Failed", "value"))],
        ["Elixir.Failed"]
      )
    ]

    assert [
             %{status: :error, module: "Elixir.Failed", diagnostics: [failed]},
             %{status: :ok, module: "Elixir.Unrelated", diagnostics: []},
             %{
               status: :skipped,
               module: "Elixir.Dependent",
               diagnostics: [dependent]
             }
           ] = Lynx.Commands.verify!(@lean_dir, files)

    assert failed.message =~ "Unknown identifier `vmissing`"

    assert dependent == %{
             file: @literal_erl,
             module: "Elixir.Dependent",
             declaration: nil,
             severity: :error,
             message: "import 'Elixir.Failed' must precede this file and verify successfully"
           }
  end

  @tag :tmp_dir
  test "declares definitions in the namespace of the module they name", %{tmp_dir: tmp_dir} do
    cutoff =
      definition("helper", %{"kind" => "cutoff", "span" => []})
      |> Map.put("module", "Elixir.Owner")

    files = [
      file(@literal_erl, "Elixir.Owner._cutoffs", [cutoff]),
      # The owner and other modules call it by its qualified name.
      file(@literal_erl, "Elixir.Owner", [definition("value", call("Elixir.Owner", "helper"))], [
        "Elixir.Owner._cutoffs"
      ]),
      file(
        @literal_erl,
        "Elixir.Caller",
        [definition("value", call("Elixir.Owner", "helper"))],
        ["Elixir.Owner._cutoffs"]
      )
    ]

    assert [
             %{status: :ok, diagnostics: []},
             %{status: :ok, diagnostics: []},
             %{status: :ok, diagnostics: []}
           ] =
             Lynx.Commands.verify!(@lean_dir, files,
               debug_dir: tmp_dir,
               debug: :lean,
               check_source: true
             )

    assert File.read!(Path.join(tmp_dir, "Elixir/Owner/_cutoffs.lean")) =~
             "def _root_.Elixir.Owner.«helper/0»"
  end

  test "function table purity metadata is checked rather than trusted" do
    %{"files" => files} = JSON.decode!(File.read!(Path.join(@translations_dir, "functions.json")))
    [source_file, table_file] = files
    [table] = table_file["contents"]
    entries = table["entries"]
    entry = Enum.find(entries, &(&1["body"]["name"] == "remember"))
    assert %{"purity" => "sequential"} = entry

    # Only the effectful callee and its falsely pure entry are needed here;
    # the translation integration test verifies the complete function table.
    source_file =
      Map.update!(
        source_file,
        "contents",
        &Enum.filter(&1, fn defn -> defn["name"] == "remember" end)
      )

    # Purity metadata only decides how calls are embedded. Claiming that an
    # effectful callee is pure omits the dispatcher it receives, a type error.
    wrong_entry =
      entry
      |> Map.put("purity", "pure")
      |> put_in(["body", "purity"], "pure")

    wrong_table = Map.put(table, "entries", [wrong_entry])
    wrong_file = Map.update!(source_file, "contents", &(&1 ++ [wrong_table]))

    assert [
             %{status: :error, diagnostics: diagnostics}
           ] = Lynx.Commands.verify!(@lean_dir, [wrong_file])

    assert Enum.any?(diagnostics, fn diagnostic ->
             diagnostic.severity == :error and diagnostic.module == source_file["module"] and
               diagnostic.message =~ "expected to have type\n  Lynx.Dispatcher"
           end)
  end
end
