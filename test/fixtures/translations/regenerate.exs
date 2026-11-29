# Run from the project root:
#   MIX_ENV=test mix run test/fixtures/translations/regenerate.exs json
#   MIX_ENV=test mix run test/fixtures/translations/regenerate.exs lean
defmodule Lynx.Fixtures.Regenerate do
  @lean_dir Path.expand("../../../Lean", __DIR__)

  def run(["json"]) do
    for fixture <- Path.wildcard(Path.join(__DIR__, "*.erl")) do
      source = "../test/fixtures/translations/#{Path.basename(fixture)}"
      {module, core} = core(fixture, source)

      files = Lynx.Support.Fixtures.translate(source, module, core)

      write(
        Path.rootname(fixture) <> ".json",
        JSON.encode!(%{"version" => "1.0", "files" => files}) <> "\n"
      )
    end
  end

  def run(["lean"]) do
    case Lynx.Commands.lake(@lean_dir, ["build", "Lynx"]) do
      {0, _output} -> :ok
      {_status, output} -> Mix.raise("cannot build the Lean runtime:\n#{output}")
    end

    for fixture <- Path.wildcard(Path.join(__DIR__, "*.json")) do
      %{"files" => files} = fixture |> File.read!() |> JSON.decode!()
      # The runner writes the rendered sources, cleared first so none are stale.
      dir = Path.join(["tmp", "fixtures", Path.basename(fixture, ".json")])
      File.rm_rf!(dir)
      updates = Lynx.Commands.verify!(@lean_dir, files, debug_dir: dir, debug: :lean)

      unless Enum.all?(updates, &(&1.status == :ok)) do
        Mix.raise("cannot verify #{fixture}: #{inspect(updates)}")
      end

      for %{module: module} <- updates do
        source = File.read!(Path.join([dir | String.split(module, ".")]) <> ".lean")
        write(Path.rootname(fixture) <> "." <> module <> ".lean", source)
      end
    end
  end

  def run(_),
    do:
      Mix.raise("usage: MIX_ENV=test mix run test/fixtures/translations/regenerate.exs json|lean")

  defp core(fixture, source) do
    {:ok, module, beam} =
      :compile.file(String.to_charlist(fixture), [
        :binary,
        :debug_info,
        :return_errors,
        {:source, String.to_charlist(source)}
      ])

    {:ok, {^module, [debug_info: {:debug_info_v1, backend, data}]}} =
      :beam_lib.chunks(beam, [:debug_info])

    {:ok, core} = backend.debug_info(:core_v1, module, data, [])
    {module, core}
  end

  defp write(path, content) do
    File.write!(path, content)
    IO.puts("Updated #{Path.basename(path)}")
  end
end

Lynx.Fixtures.Regenerate.run(System.argv())
