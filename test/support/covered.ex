defmodule Lynx.Support.Covered do
  @moduledoc false

  # Cover-compiled by a translation test, which needs a module whose BEAM file is
  # on the code path; nothing else may use it.
  def double(x), do: x * 2
end
