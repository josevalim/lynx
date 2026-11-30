defmodule Lynx.Var do
  @moduledoc """
  A symbolic variable of a law, built with `Lynx.var/1`.

  Variables are given as law arguments to `Lynx.verify/3`, where they become the
  parameters of the Lean theorem.
  """

  @enforce_keys [:name]
  defstruct [:name]

  @type t :: %__MODULE__{name: atom()}
end
