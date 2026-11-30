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

  # Translates the exported functions and the laws of a fixture.
  def translate(source, module, core) do
    exports =
      core
      |> :cerl.module_exports()
      |> Enum.map(&:cerl.var_name/1)
      |> Kernel.--([{:module_info, 0}, {:module_info, 1}])

    translation =
      Lynx.Translation.new()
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
