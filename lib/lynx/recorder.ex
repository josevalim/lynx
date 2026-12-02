defmodule Lynx.Recorder do
  @moduledoc """
  Records the bytecode of modules compiled in memory, so laws can translate them.

  Laws translate the modules they reach from their debug information, which
  they read from each module's BEAM file. Modules defined in scripts, such as
  `.exs` files run with `elixir`, and during tests, are compiled in memory and
  have no BEAM file. `use Lynx.Recorder` compiles such a module with debug
  information and records its bytecode as it is compiled:

      defmodule Counter do
        use Lynx.Recorder
        use GenServer

        def init(count), do: {:ok, count}
        def handle_call(:bump, _from, count), do: {:reply, count, count + 1}
      end

  Modules compiled to BEAM files, such as those of a Mix project, need not use
  it. Bytecode is recorded only while the `:lynx` application runs, as it does
  under `mix run`, `mix test`, and `Mix.install/2`, and not under
  `mix compile`, which writes BEAM files. `Lynx.Case` records the bytecode of
  the test module itself by default.
  """

  use Agent

  defmacro __using__(_opts) do
    quote do
      @after_compile Lynx.Recorder
      @compile :debug_info
    end
  end

  @doc false
  def start_link(_opts) do
    Agent.start_link(fn -> %{} end, name: __MODULE__)
  end

  @doc false
  def __after_compile__(env, beam) do
    # Recompiling a module replaces its recorded bytecode. Without the
    # application, as under `mix compile`, modules are written to BEAM files.
    if Process.whereis(__MODULE__) do
      Agent.update(__MODULE__, &Map.put(&1, env.module, beam))
    end
  end

  @doc false
  def fetch(module) when is_atom(module) do
    Agent.get(__MODULE__, &Map.fetch(&1, module))
  end

  @doc false
  def fetch!(module) do
    case fetch(module) do
      {:ok, beam} -> beam
      :error -> raise KeyError, key: module
    end
  end
end
