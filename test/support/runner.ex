defmodule Lynx.Support.Runner do
  @moduledoc false

  # Builders of runner requests, as the translator assembles them.

  def definition(name, body, purity \\ "pure") do
    %{
      "kind" => "def",
      "name" => name,
      "params" => [],
      "purity" => purity,
      "span" => [4, 1],
      "body" => body
    }
  end

  def success do
    %{
      "kind" => "return",
      "span" => [],
      "values" => [%{"kind" => "atom", "value" => "true", "span" => []}]
    }
  end

  def call(module, name, purity \\ "pure") do
    %{
      "kind" => "remote_call",
      "module" => module,
      "name" => name,
      "args" => [],
      "purity" => purity,
      "span" => [4, 15]
    }
  end

  def theorem(name, proof, purity \\ "pure") do
    %{
      "kind" => "theorem",
      "name" => name,
      "params" => [],
      "ensures" => %{"name" => "ensures", "purity" => purity},
      "span" => [4, 1],
      "proof" => %{"source" => proof, "indentation" => 0, "span" => [4, 15]}
    }
  end

  def file(path, module, contents, imports \\ []) do
    %{"file" => path, "module" => module, "contents" => contents, "imports" => imports}
  end

  def write_modules(tmp_dir, name, modules) do
    dir = Path.join(tmp_dir, name)

    for {path, source} <- modules do
      path = Path.join(dir, path)
      File.mkdir_p!(Path.dirname(path))
      File.write!(path, source)
    end

    dir
  end
end
