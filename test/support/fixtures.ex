defmodule Lynx.Support.Fixtures do
  @moduledoc false

  # Translation fixtures declare their laws in `-law` attributes, each holding
  # a law in the shape `Lynx.verify/3` takes, with atoms naming its variables.
  # The translator ignores them.
  def laws(core) do
    for {key, value} <- :cerl.module_attrs(core),
        :cerl.atom_val(key) == :law,
        law <- :cerl.concrete(value),
        do:
          Map.update!(law, :name, fn {name, params} -> {name, Enum.map(params, &Lynx.var/1)} end)
  end

  # Translation fixtures declare termination suffixes in `-termination_suffix`
  # attributes, each a map with the `function` as `{name, arity}`, its Lean
  # `source`, and the options of `Lynx.Case.termination_suffix/3`.
  def termination_suffixes(source, module, core) do
    for {key, value} <- :cerl.module_attrs(core),
        :cerl.atom_val(key) == :termination_suffix,
        %{function: {name, arity}, source: lean} = suffix <- :cerl.concrete(value),
        into: %{} do
      lean = %Lynx.Lean{source: lean, file: source, span: 1, indentation: 0}
      {{module, name, arity}, {lean, suffix |> Map.drop([:function, :source]) |> Enum.sort()}}
    end
  end

  # Translation fixtures declare `-cutoff` attributes, each a list of
  # functions, as `{module, name, arity}`, or modules, as `Lynx.Case.cutoff/1`.
  def cutoffs(core) do
    for {key, value} <- :cerl.module_attrs(core),
        :cerl.atom_val(key) == :cutoff,
        cutoff <- List.flatten(:cerl.concrete(value)),
        do: cutoff
  end

  # Translation fixtures translated with marked built-ins, and proven
  # equivariant, declare `-marked(true)`.
  def marked?(core) do
    Enum.any?(:cerl.module_attrs(core), fn {key, value} ->
      :cerl.atom_val(key) == :marked and :cerl.concrete(value) == [true]
    end)
  end

  # Translates the exported functions and the laws of a fixture.
  def translate(source, module, core) do
    exports =
      core
      |> :cerl.module_exports()
      |> Enum.map(&:cerl.var_name/1)
      |> Kernel.--([{:module_info, 0}, {:module_info, 1}])

    translation =
      Lynx.Translation.new(
        termination_suffixes: termination_suffixes(source, module, core),
        cutoffs: cutoffs(core),
        marked: marked?(core)
      )
      |> Lynx.Translation.add({source, core})
      |> Lynx.Translation.translate(module, exports)

    translation =
      case laws(core) do
        [] -> translation
        laws -> Lynx.Translation.verify(translation, module, laws)
      end

    Lynx.Translation.assemble(translation)
  end
end
