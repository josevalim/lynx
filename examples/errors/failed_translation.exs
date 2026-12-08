# mix run examples/errors/failed_translation.exs
ExUnit.start()

defmodule FailedTranslationTest do
  use ExUnit.Case
  use Lynx.Case

  # Loading native code is not supported by the translator.
  def load_native_code(path), do: :erlang.load_nif(path, 0)

  laws "failed translation" do
    law load_nif_succeeds(path),
      ensures: load_native_code(path) == :ok,
      proof: ~LEAN"rfl"
  end
end
