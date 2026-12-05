defmodule Lynx.Runner.DiagnosticsTest do
  use ExUnit.Case, async: true

  import Lynx.Support.Runner

  @lean_dir Path.expand("../../../Lean", __DIR__)
  @literal_erl "../test/fixtures/translations/literal.erl"
  @moduletag timeout: to_timeout(minute: 10)

  @header "module\npublic import Lynx\npublic section\n"

  @tag :tmp_dir
  test "reports the errors of preludes at their source, and their axioms", %{tmp_dir: tmp_dir} do
    # Each file of a prelude reports its own errors: one with syntax that
    # does not elaborate and proofs that fail, elaborated in parallel, and
    # another without a module header.
    broken =
      write_modules(tmp_dir, "broken", %{
        "Broken.lean" =>
          @header <>
            "open Lean Elab Tactic\nelab \"broken\" : tactic => missing\n" <>
            "theorem first : 1 = 2 := by decide\ntheorem fine : 1 = 1 := rfl\n" <>
            "theorem second : 1 = 1 := fine\ntheorem third : 2 = 3 := by decide\n",
        "Headless.lean" => "theorem truth : True := trivial\n"
      })

    assert [
             %{module: "Broken", status: :error, diagnostics: diagnostics},
             %{
               module: "Headless",
               status: :error,
               diagnostics: [
                 %{message: "a prelude or postlude file must begin with a module header"}
               ]
             }
           ] = Lynx.Commands.verify!(@lean_dir, [], prelude: broken)

    assert [
             %{
               file: file,
               declaration: nil,
               line: 5,
               column: 27,
               message: "Unknown identifier `missing`"
             },
             %{line: 6, message: "Tactic `decide` proved" <> _},
             %{line: 9, message: "Tactic `decide` proved" <> _}
           ] = Enum.sort_by(diagnostics, & &1.line)

    assert file == Path.join(broken, "Broken.lean")

    untrusted =
      write_modules(tmp_dir, "untrusted", %{
        "Untrusted.lean" =>
          @header <>
            "open Lean Elab Tactic\n" <>
            "elab \"untrusted\" : tactic => do evalTactic (← `(tactic| sorry))\n"
      })

    client =
      file(@literal_erl, "Elixir.UntrustedClient", [
        definition("ensures", success()),
        theorem("law", "untrusted")
      ])

    assert [%{status: :ok}, %{status: :error, diagnostics: diagnostics}] =
             Lynx.Commands.verify!(@lean_dir, [client], prelude: untrusted)

    assert Enum.any?(diagnostics, &(&1.message =~ "unexpected axiom: sorryAx"))
  end

  test "reports expected and actual values for ensures and requires" do
    receive_body = fn timeout ->
      %{
        "kind" => "receive",
        "message" => %{"kind" => "var", "name" => %{"generated" => 0}, "span" => []},
        "cases" => [],
        "timeout" => timeout,
        "after" => success(),
        "span" => []
      }
    end

    infinite = receive_body.(%{"kind" => "atom", "value" => "infinity", "span" => []})
    finite = receive_body.(%{"kind" => "integer", "value" => 10, "span" => []})
    zero = receive_body.(%{"kind" => "integer", "value" => 0, "span" => []})
    invalid = receive_body.(%{"kind" => "atom", "value" => "invalid", "span" => []})

    effect = %{
      "kind" => "bind",
      "vars" => [%{"kind" => "wildcard", "span" => []}],
      "computation" => call("Erlang.erlang", "self", "sequential"),
      "body" => infinite,
      "span" => []
    }

    false_body = put_in(success(), ["values", Access.at(0), "value"], "false")
    proof = "simp [«ensures/0», Lynx.Result.receiveWith, Lynx.ReceiveTimeout.ofTerm]"

    cases = [
      {"Infinite", infinite, "ReceiveTimeout.infinity"},
      {"Finite", finite, "ReceiveTimeout.finite"},
      {"Zero", zero, "ReceiveTimeout.immediate"},
      {"Invalid", invalid, "timeout_value"},
      {"Effect", effect, "Result.get"},
      {"False", false_body, ~s(Term.atom "false")},
      {"Success", success(), ~s(Term.atom "true")}
    ]

    files =
      for {name, body, _actual} <- cases do
        file(
          @literal_erl,
          "Elixir.#{name}",
          [
            definition("ensures", body, "concurrent"),
            theorem(
              "law",
              if(name == "Success", do: "fail \"deliberate failure\"", else: proof),
              "concurrent"
            )
          ],
          ["Erlang.erlang"]
        )
      end

    requirements =
      for {name, requirement} <- [
            {"FalseRequirement", false_body},
            {"TrueRequirement", success()}
          ] do
        law =
          Map.merge(theorem("law", "fail \"deliberate failure\"", "sequential"), %{
            "requires" => %{"name" => "requires", "purity" => "sequential"}
          })

        file(@literal_erl, "Elixir.#{name}", [
          definition("requires", requirement, "sequential"),
          definition("ensures", false_body, "sequential"),
          law
        ])
      end

    {reports, required} =
      Lynx.Commands.verify!(@lean_dir, files ++ requirements) |> Enum.split(length(files))

    for {report, {_name, _body, actual}} <- Enum.zip(reports, cases) do
      assert report.status == :error
      assert [diagnostic] = Enum.filter(report.diagnostics, &(&1.severity == :error))
      assert diagnostic.declaration == "law/0"
      assert diagnostic.message =~ "Ensures (definitionally reduced):"
      assert [expected, got] = String.split(diagnostic.message, "got:      ", parts: 2)
      assert expected =~ "Outcome.ok"
      assert expected =~ ~s(Term.atom "true")
      assert got =~ actual
      refute diagnostic.message =~ "Deadlock:"
      refute diagnostic.message =~ "Requires (definitionally reduced):"
    end

    for {report, actual} <- Enum.zip(required, ["false", "true"]) do
      assert report.status == :error
      assert [diagnostic] = report.diagnostics
      assert diagnostic.message =~ "deliberate failure"

      assert [ensures, requirement] =
               String.split(diagnostic.message, "Requires (definitionally reduced):", parts: 2)

      assert ensures =~ ~s(Term.atom "false")
      assert [expected, got] = String.split(requirement, "got:      ", parts: 2)
      assert expected =~ ~s(Term.atom "true")
      assert got =~ ~s(Term.atom "#{actual}")
    end
  end

  test "reports definition errors at the location of their node" do
    elaboration = [
      file(@literal_erl, "Erlang.literal", [
        %{
          "kind" => "def",
          "name" => "broken",
          "params" => [],
          "purity" => "sequential",
          "span" => [4, 1],
          "body" => %{
            "kind" => "return",
            "span" => [4, 15],
            "values" => [%{"kind" => "var", "name" => "missing", "span" => []}]
          }
        }
      ])
    ]

    path = "invalid_match.erl"

    mismatch = [
      file(
        path,
        "Erlang.invalid_match",
        [
          definition(
            "broken",
            %{
              "kind" => "match",
              "span" => [3, 1],
              "expressions" => [
                %{
                  "kind" => "remote_call",
                  "module" => "Erlang.erlang",
                  "name" => "+",
                  "args" => [
                    %{"kind" => "integer", "value" => 1, "span" => [3, 10]},
                    %{"kind" => "integer", "value" => 2, "span" => [3, 14]}
                  ],
                  "purity" => "pure",
                  "span" => [3, 8]
                }
              ],
              "cases" => [
                %{
                  "patterns" => [%{"kind" => "integer", "value" => 3, "span" => [4, 5]}],
                  "body" => success(),
                  "span" => [4, 1]
                }
              ]
            },
            "sequential"
          )
        ],
        ["Erlang.erlang"]
      )
    ]

    argument = %{"kind" => "var", "name" => 0, "span" => []}

    elaboration_suffix =
      definition(
        "broken",
        %{
          "kind" => "remote_call",
          "module" => "Erlang.suffix_elaboration",
          "name" => "broken",
          "args" => [argument],
          "purity" => "sequential",
          "span" => []
        },
        "sequential"
      )
      |> Map.put("params", [argument])
      |> Map.put("termination_suffix", %{
        "source" => "partial_fixpoint monotonicity by\n  exact (let hé := True; missing)\n",
        "file" => "suffixes.exs",
        "span" => [10, 7],
        "indentation" => 4
      })

    parsing_suffix =
      definition("broken", success(), "sequential")
      |> Map.put("termination_suffix", %{
        "source" => "termination_by )",
        "file" => "suffixes.exs",
        "span" => [20, 7],
        "indentation" => 4
      })

    # Termination suffixes report their errors at their original file and
    # position.
    suffixes = [
      file(@literal_erl, "Erlang.suffix_elaboration", [elaboration_suffix]),
      file(@literal_erl, "Erlang.suffix_parsing", [parsing_suffix])
    ]

    assert [
             %{status: :error, diagnostics: [diagnostic]},
             %{status: :error, diagnostics: [mismatched]},
             %{
               status: :error,
               diagnostics: [
                 %{
                   file: "suffixes.exs",
                   module: "Erlang.suffix_elaboration",
                   declaration: "broken/1",
                   severity: :error,
                   line: 11,
                   column: 30,
                   message: "Unknown identifier `missing`"
                 }
               ]
             },
             %{
               status: :error,
               diagnostics: [
                 %{
                   file: "suffixes.exs",
                   module: "Erlang.suffix_parsing",
                   declaration: "broken/0",
                   severity: :error,
                   line: 20,
                   column: 22,
                   message: "expected term"
                 }
               ]
             }
           ] = Lynx.Commands.verify!(@lean_dir, elaboration ++ mismatch ++ suffixes)

    assert diagnostic == %{
             file: @literal_erl,
             module: "Erlang.literal",
             declaration: "broken/0",
             severity: :error,
             line: 4,
             column: 15,
             message: "Unknown identifier `vmissing`"
           }

    assert %{
             file: ^path,
             module: "Erlang.invalid_match",
             declaration: "broken/0",
             severity: :error,
             line: 4,
             column: 5,
             message: message
           } =
             mismatched

    assert message ==
             String.trim_trailing("""
             Type mismatch
               Lynx.Term.integer 3
             has type
               Lynx.Term
             of sort `Type` but is expected to have type
               Lynx.Result
             of sort `Type 1`
             """)
  end

  test "reports proof errors at the location of their source" do
    precision_path = "proofs.ex"
    proof = "have h₀ : True := by trivial\nexact (let hé := True; missing)\n"

    precision_laws =
      for {name, span} <- [
            {"columns", [10, 7]},
            {"line", [20]},
            {"unknown", []}
          ] do
        %{
          "kind" => "theorem",
          "name" => name,
          "params" => [],
          "ensures" => %{"name" => "ensures", "purity" => "sequential"},
          "span" => [],
          "proof" => %{"source" => proof, "indentation" => 4, "span" => span}
        }
      end

    precision_files = [
      file(precision_path, "Elixir.Precision", [
        definition("ensures", success(), "sequential") | precision_laws
      ])
    ]

    parsing_path = "syntax.ex"

    parsing_laws =
      for {name, span} <- [{"columns", [10, 7]}, {"line", [20]}, {"unknown", []}] do
        %{
          "kind" => "theorem",
          "name" => name,
          "params" => [],
          "ensures" => %{"name" => "ensures", "purity" => "sequential"},
          "span" => [],
          "proof" => %{"source" => "exact )", "indentation" => 4, "span" => span}
        }
      end

    parsing_files = [
      file(parsing_path, "Elixir.Syntax", [definition("ensures", success()) | parsing_laws])
    ]

    axioms_path = "axioms.ex"

    axioms_files = [
      file(axioms_path, "Elixir.Axioms", [
        definition("ensures", success()),
        theorem("valid", "rfl"),
        theorem("untrusted", "sorry")
      ])
    ]

    assert [
             %{status: :error, diagnostics: precision_diagnostics},
             %{status: :error, diagnostics: parsing_diagnostics},
             %{
               status: :error,
               diagnostics: [
                 %{
                   severity: :warning,
                   module: "Elixir.Axioms",
                   declaration: "untrusted/0"
                 },
                 %{severity: :error} = axioms_diagnostic
               ]
             }
           ] =
             Lynx.Commands.verify!(@lean_dir, precision_files ++ parsing_files ++ axioms_files)

    for diagnostic <- precision_diagnostics do
      assert diagnostic.message =~ "Ensures (definitionally reduced):"
      assert diagnostic.message =~ "expected:"
      assert diagnostic.message =~ "got:"
      assert diagnostic.message =~ ~s(Term.atom "true")
      assert String.ends_with?(diagnostic.message, "Unknown identifier `missing`")
    end

    assert Enum.map(precision_diagnostics, &Map.delete(&1, :message)) == [
             %{
               file: precision_path,
               module: "Elixir.Precision",
               declaration: "columns/0",
               severity: :error,
               line: 11,
               column: 28
             },
             %{
               file: precision_path,
               module: "Elixir.Precision",
               declaration: "line/0",
               severity: :error,
               line: 21
             },
             %{
               file: precision_path,
               module: "Elixir.Precision",
               declaration: "unknown/0",
               severity: :error
             }
           ]

    assert parsing_diagnostics == [
             %{
               file: parsing_path,
               severity: :error,
               line: 10,
               column: 13,
               module: "Elixir.Syntax",
               declaration: "columns/0",
               message: "expected term"
             },
             %{
               file: parsing_path,
               severity: :error,
               line: 20,
               module: "Elixir.Syntax",
               declaration: "line/0",
               message: "expected term"
             },
             %{
               file: parsing_path,
               severity: :error,
               module: "Elixir.Syntax",
               declaration: "unknown/0",
               message: "expected term"
             }
           ]

    assert axioms_diagnostic == %{
             file: axioms_path,
             severity: :error,
             line: 4,
             column: 15,
             module: "Elixir.Axioms",
             declaration: "untrusted/0",
             message: "unexpected axiom: sorryAx"
           }
  end
end
