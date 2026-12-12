defmodule Lynx.Runner.OptionsTest do
  use ExUnit.Case, async: true

  import Lynx.Support.Runner

  @lean_dir Path.expand("../../../Lean", __DIR__)
  @moduletag timeout: to_timeout(minute: 10)

  # Lean stores no `induct` principle for `List.zipWith`. It builds one the
  # first time a proof refers to it, under the options the imports were
  # finalized with, not the file's own `set_option`s.
  @tag :tmp_dir
  test "applies the request's options to what Lean builds from imports", %{tmp_dir: tmp_dir} do
    postlude =
      write_modules(tmp_dir, "postlude", %{
        "Realized.lean" => ~S"""
        module
        public import Lynx
        public section

        theorem realized : True := by
          have := @List.zipWith.induct.{0, 0}
          trivial
        """
      })

    verify = fn options ->
      Lynx.Commands.verify!(@lean_dir, [], postlude: postlude, options: options)
    end

    assert [%{module: "Realized", status: :ok}] = verify.([])

    # Building the principle takes more than 20 thousand heartbeats.
    assert [%{module: "Realized", status: :error, diagnostics: diagnostics}] =
             verify.(maxHeartbeats: 20)

    assert Enum.any?(diagnostics, &(&1.message =~ "maximum number of heartbeats (20)"))
  end
end
