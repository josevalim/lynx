defmodule Lynx.Commands do
  @moduledoc "Invokes the Lean runner and Lake."

  @protocol_version "1.0"
  @statuses %{"ok" => :ok, "error" => :error, "skipped" => :skipped}
  @severities %{"error" => :error, "warning" => :warning, "information" => :information}

  @doc """
  Runs a protocol request and collects its JSON updates in order.

  Each update includes elapsed milliseconds and diagnostics.
  Returns verification errors and skipped files as updates. Raises on failure responses,
  invalid JSON output, or unexpected exit statuses.
  The caller supplies the complete request, including its command and version.
  Updates retain the JSON protocol's string keys and values.
  """
  @spec runner!(String.t(), map()) :: [map()]
  def runner!(project_dir, request) do
    port = open_lake(project_dir, ["--quiet", "exe", "Lynx/Lynx.Runner"], [{:line, 1_000_000}])
    ref = Port.monitor(port)

    try do
      Port.command(port, JSON.encode!(request) <> "\n")
      collect_responses(port, ref, [])
    after
      # The runner serves requests until its stdin closes, unless it already exited.
      if Port.demonitor(ref, [:flush, :info]), do: Port.close(port)
    end
  end

  @doc """
  Verifies assembled files and returns their timings and diagnostics.

  Verification errors and skipped files are returned as updates. Runner failures raise.
  Reports and diagnostics have atom keys; statuses and severities are atoms.
  Module names, declarations, paths, and messages remain strings.
  Uses the current Mix build directory for cached artifacts, falling back to `_build/dev`.

  ## Options

    * `:prelude` and `:postlude` - a directory, or a list of directories, of Lean
      modules verified before and after the translated modules, as with
      `Lynx.Case.prelude/1` and `Lynx.Case.postlude/1`.

    * `:cache` - set to `false` to verify every module without the persistent
      cache, or to a directory to cache there instead of the Mix build directory.
      Defaults to `true`.

    * `:options` - a keyword list of Lean options, such as `[maxRecDepth: 10_000]`,
      set at the top of every translated module. Values are integers, booleans, or
      strings. They are part of every cache key.

    * `:debug_dir` - a directory where the rendered Lean source of every module is
      written by module path, such as `Erlang/json.lean`, when a module does not verify.

    * `:debug` - set to `:lean` to write the sources to `:debug_dir` even when every
      module verifies. Set to `:olean` to also write the compiled files of every
      verified module next to its source, such as `Erlang/json.olean`.

    * `:check_source` - when `true`, parses each module's rendered source and reports
      an error where it differs from the elaborated commands. Used by Lynx's own tests.

    * `:export` - a path where the declarations of the verified modules and their
      dependencies are written in Lean's export format, for `lake check --from-export`.
      It is written only when every module verifies.

  """
  @spec verify!(String.t(), [map()], keyword()) :: [Lynx.report()]
  def verify!(project_dir, files, opts \\ []) when is_list(files) and is_list(opts) do
    options =
      opts
      |> Keyword.get(:options, [])
      |> Map.new(fn
        {name, value}
        when is_atom(name) and (is_integer(value) or is_boolean(value) or is_binary(value)) ->
          {Atom.to_string(name), value}

        option ->
          raise ArgumentError, "invalid Lean option: #{inspect(option)}"
      end)

    request = %{
      "command" => "verify",
      "version" => @protocol_version,
      "options" => options,
      "files" => files
    }

    # The runner computes cache keys only when given a cache directory.
    request =
      case Keyword.get(opts, :cache, true) do
        true ->
          Map.put(request, "cache_dir", cache_dir())

        false ->
          request

        dir when is_binary(dir) ->
          Map.put(request, "cache_dir", Path.expand(dir))

        other ->
          raise ArgumentError, ":cache must be a boolean or a directory, got: #{inspect(other)}"
      end

    request =
      for {kind, key} <- [prelude: "prelude_dirs", postlude: "postlude_dirs"],
          dirs = List.wrap(opts[kind]),
          dirs != [],
          reduce: request,
          do: (request -> Map.put(request, key, Enum.map(dirs, &Path.expand/1)))

    request =
      case Keyword.fetch(opts, :export) do
        {:ok, path} ->
          path = Path.expand(path)
          File.mkdir_p!(Path.dirname(path))
          Map.put(request, "export", path)

        :error ->
          request
      end

    request =
      case Keyword.fetch(opts, :debug_dir) do
        {:ok, dir} ->
          Map.merge(request, %{"debug_dir" => Path.expand(dir), "debug" => "#{opts[:debug]}"})

        :error ->
          request
      end

    request =
      if Keyword.get(opts, :check_source, false),
        do: Map.put(request, "check_source", true),
        else: request

    runner!(project_dir, request)
    |> Enum.map(&decode_verify!/1)
  end

  @spec decode_verify!(map()) :: Lynx.report()
  defp decode_verify!(%{
         "status" => status,
         "file" => file,
         "module" => module,
         "time_ms" => time,
         "import_ms" => import_time,
         "cached" => cached,
         "theorems" => theorems,
         "diagnostics" => diagnostics
       })
       when status in ["ok", "error", "skipped"] and is_binary(file) and is_binary(module) and
              is_integer(time) and time >= 0 and is_integer(import_time) and
              import_time in 0..time//1 and is_boolean(cached) and
              is_list(diagnostics) and is_list(theorems) do
    %{
      status: Map.fetch!(@statuses, status),
      file: file,
      module: module,
      time_ms: time,
      import_ms: import_time,
      cached: cached,
      theorems: Enum.map(theorems, &decode_theorem!/1),
      diagnostics: Enum.map(diagnostics, &decode_diagnostic!/1)
    }
  end

  defp decode_verify!(response),
    do: raise("lynx runner returned an unexpected response: #{inspect(response)}")

  defp decode_theorem!(%{"name" => name, "time_ms" => time})
       when is_binary(name) and is_integer(time) and time >= 0 do
    %{name: name, time_ms: time}
  end

  defp decode_theorem!(theorem),
    do: raise("lynx runner returned an unexpected theorem timing: #{inspect(theorem)}")

  defp decode_diagnostic!(
         %{
           "file" => file,
           "module" => module,
           "declaration" => declaration,
           "severity" => severity,
           "message" => message
         } = diagnostic
       )
       when is_binary(file) and is_binary(module) and
              (is_binary(declaration) or is_nil(declaration)) and
              severity in ["error", "warning", "information"] and is_binary(message) do
    decoded = %{
      file: file,
      module: module,
      declaration: declaration,
      severity: Map.fetch!(@severities, severity),
      message: message
    }

    Enum.reduce([{"line", :line}, {"column", :column}], decoded, fn {key, atom}, decoded ->
      case Map.fetch(diagnostic, key) do
        :error -> decoded
        {:ok, value} when is_integer(value) and value > 0 -> Map.put(decoded, atom, value)
        _ -> raise "lynx runner returned an unexpected diagnostic: #{inspect(diagnostic)}"
      end
    end)
  end

  defp decode_diagnostic!(diagnostic),
    do: raise("lynx runner returned an unexpected diagnostic: #{inspect(diagnostic)}")

  defp cache_dir do
    build_path =
      try do
        Mix.Project.build_path()
      rescue
        _ -> "_build/dev"
      catch
        _, _ -> "_build/dev"
      end

    Path.join(build_path, "lynx") |> Path.expand()
  end

  defp collect_responses(port, ref, responses) do
    output = collect_response(port, ref, [])

    response =
      case JSON.decode(output) do
        {:ok, response} ->
          response

        {:error, reason} ->
          raise "lynx runner returned invalid JSON (#{json_error(reason)}): #{inspect(output, printable_limit: 200)}"
      end

    case response do
      %{"status" => "failure", "message" => message} ->
        raise message

      %{"status" => "done"} ->
        Enum.reverse(responses)

      %{"status" => status} when is_binary(status) ->
        collect_responses(port, ref, [response | responses])

      _ ->
        raise "lynx runner returned an unexpected response: #{output}"
    end
  end

  defp json_error({:unexpected_end, offset}), do: "input ends at byte #{offset}"
  defp json_error({:invalid_byte, offset, byte}), do: "invalid byte #{byte} at offset #{offset}"
  defp json_error(reason), do: inspect(reason)

  defp collect_response(port, ref, chunks) do
    receive do
      {^port, {:data, {:eol, data}}} ->
        [data | chunks] |> Enum.reverse() |> IO.iodata_to_binary()

      {^port, {:data, {:noeol, data}}} ->
        collect_response(port, ref, [data | chunks])

      {^port, {:exit_status, status}} ->
        receive do
          {:DOWN, ^ref, :port, ^port, _reason} -> :ok
        end

        raise "lynx runner exited with status #{status} before responding"
    end
  end

  @doc """
  Runs Lake and returns `{exit_status, stdout}`. Stderr is inherited.

  Uses the caller's active toolchain and selects `project_dir` with Lake's `--dir` option.
  Arguments are passed directly to the executable.

  Commands reading stdin must use framing (such as a terminating newline),
  since ports cannot close stdin alone.
  """
  @spec lake(String.t(), [String.t()], binary()) :: {non_neg_integer(), binary()}
  def lake(project_dir, args, stdin \\ "")
      when is_binary(project_dir) and is_list(args) and is_binary(stdin) do
    port = open_lake(project_dir, args)
    if stdin != "", do: Port.command(port, stdin)
    collect(port, [])
  end

  defp open_lake(project_dir, args, options \\ []) do
    executable =
      System.find_executable("lake") ||
        raise(
          "lake command line executable could not be found, make sure it is installed and available in $PATH"
        )

    project_dir = Path.expand(project_dir)

    Port.open(
      {:spawn_executable, String.to_charlist(executable)},
      [
        :binary,
        :exit_status,
        :use_stdio,
        :hide,
        args: ["--dir", project_dir | args]
      ] ++ options
    )
  end

  defp collect(port, chunks) do
    receive do
      {^port, {:data, data}} ->
        collect(port, [data | chunks])

      {^port, {:exit_status, status}} ->
        {status, chunks |> Enum.reverse() |> IO.iodata_to_binary()}
    end
  end
end
