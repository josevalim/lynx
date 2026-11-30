defmodule Lynx.ServersTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Lynx.Support.{Lock, Locker}

  test "server laws are not evaluated on the BEAM" do
    assert_raise RuntimeError, ~r"server law lockers_finish/0 cannot be evaluated", fn ->
      lockers_finish()
    end
  end

  laws "lock" do
    server_law(lockers_finish,
      config: %{servers: %{lock: {Lock, :ok}}, clients: %{lockers: {Locker, nil}}},
      bound: [moves: 1, instances: 2],
      expects: length(config.clients.lockers) == 2,
      proof: ~LEAN"""
      refine ⟨8, fun depth deep => ?_⟩
      obtain ⟨depth, rfl⟩ := Nat.exists_eq_add_of_le' deep
      exact Lynx.concurrent_of_check
        (Lynx.apply «lockers_finish:server/0» [] (depth + 8))
        Lynx.Outcome.isTrue 256
        (fun _ => by lynx_kernel)
        fun _ => Lynx.Outcome.eq_of_isTrue
      """
    )
  end
end
