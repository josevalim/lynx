# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/concurrency/server.exs
#
# A client spawns a server, sends it every element of a list, and collects the
# replies. The law holds for every run, for each of the lists input/1 gives:
# the list decides how many messages the processes exchange, so the proof
# takes the three `requires:` admits one by one, and checks every run of each
# with lynx_check.
ExUnit.start()

defmodule ServerProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # A server process answers each request with the doubled value.
  def double_all(xs) do
    parent = self()
    server = spawn(fn -> serve(parent, xs) end)
    request(server, xs)
    collect(xs)
  end

  defp serve(_parent, []), do: :ok

  defp serve(parent, [_ | rest]) do
    receive do
      {:request, x} ->
        send(parent, {:reply, x * 2})
        serve(parent, rest)
    end
  end

  defp request(_server, []), do: :ok

  defp request(server, [x | rest]) do
    send(server, {:request, x})
    request(server, rest)
  end

  defp collect([]), do: []

  defp collect([_ | rest]) do
    receive do
      {:reply, y} -> [y | collect(rest)]
    end
  end

  def double([]), do: []
  def double([x | rest]), do: [x * 2 | double(rest)]

  # The lists the law checks.
  def input(0), do: []
  def input(1), do: [1, 2]
  def input(2), do: [3, 4, 5]

  laws "server" do
    law double_all_doubles(n),
      requires: n in [0, 1, 2],
      ensures: double_all(input(n)) == double(input(n)),
      proof: ~LEAN"""
      -- Each list is a program of its own, whose every run is checked.
      have : n = .integer 0 ∨ n = .integer 1 ∨ n = .integer 2 := by
        simpa [«double_all_doubles:requires/1», Lynx.Term.true, Classical.or_iff_not_imp_left]
          using requires
      rcases this with rfl | rfl | rfl <;> lynx_check
      """
  end
end
