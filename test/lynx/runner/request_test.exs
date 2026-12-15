defmodule Lynx.Runner.RequestTest do
  use ExUnit.Case, async: true

  import Lynx.Support.Runner

  @lean_dir Path.expand("../../../Lean", __DIR__)
  @literal_erl "../test/fixtures/translations/literal.erl"
  @moduletag timeout: to_timeout(minute: 10)

  test "rejects unsupported versions before reading files" do
    error =
      assert_raise RuntimeError, fn ->
        Lynx.Commands.runner!(@lean_dir, %{"command" => "verify", "version" => "2.0"})
      end

    assert error.message == "unsupported version"
  end

  test "rejects missing files" do
    error =
      assert_raise RuntimeError, fn ->
        Lynx.Commands.runner!(@lean_dir, %{"command" => "verify", "version" => "1.0"})
      end

    assert error.message =~ "files"
  end

  test "rejects invalid instructions" do
    files = [file(@literal_erl, "Erlang.literal", [%{"kind" => "unknown", "span" => []}])]

    error =
      assert_raise RuntimeError, fn ->
        Lynx.Commands.verify!(@lean_dir, files)
      end

    assert error.message =~ @literal_erl
    assert error.message =~ "unsupported command kind 'unknown'"
  end

  test "rejects non-finite exponents and oversized float fractions" do
    for {field, value, message} <- [
          {"exponent", 2047, "float exponent must be less than 2047"},
          {"fraction", 4_503_599_627_370_496, "float fraction must be less than 2^52"}
        ] do
      literal =
        %{
          "kind" => "float",
          "negative" => false,
          "exponent" => 0,
          "fraction" => 0,
          "span" => []
        }
        |> Map.put(field, value)

      body = %{"kind" => "return", "values" => [literal], "span" => []}
      files = [file(@literal_erl, "Erlang.literal", [definition("invalid", body)])]

      error = assert_raise RuntimeError, fn -> Lynx.Commands.verify!(@lean_dir, files) end
      assert error.message =~ message
    end
  end

  test "rejects unknown server behaviours regardless of position in servers_root" do
    server = fn name, behaviour ->
      %{
        "name" => %{"kind" => "atom", "value" => name, "span" => []},
        "module" => %{"kind" => "atom", "value" => name, "span" => []},
        "callbacks" => [],
        "argument" => %{"kind" => "nil", "span" => []},
        "behaviour" => behaviour
      }
    end

    body = %{
      "kind" => "servers_root",
      "servers" => [server.("sm", "gen_statem"), server.("bad", "gen_event")],
      "roles" => [],
      "turns" => 1,
      "instances" => 1,
      "publishes" => false,
      "unlimited" => false,
      "histories" => false,
      "span" => []
    }

    files = [file(@literal_erl, "Erlang.literal", [definition("invalid", body, "concurrent")])]

    error = assert_raise RuntimeError, fn -> Lynx.Commands.verify!(@lean_dir, files) end
    assert error.message =~ "unsupported server behaviour 'gen_event'"
  end
end
