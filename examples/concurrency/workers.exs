# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/concurrency/workers.exs
#
# Two workers race to report to their parent, so the parent receives their
# results in either order. The sum is the same in every run. The
# program has no inputs, so the proof evaluates every interleaving with
# Lynx.concurrent_of_check.
ExUnit.start()

defmodule WorkersProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  def sum_workers do
    parent = self()
    spawn(fn -> send(parent, 1) end)
    spawn(fn -> send(parent, 2) end)

    receive do
      first ->
        receive do
          second -> first + second
        end
    end
  end

  laws "workers" do
    law sum_workers_is_three,
      expects: sum_workers() == 3,
      proof: ~LEAN"""
      -- Spawning a worker calls its function one level down, and each of the
      -- parent's two nested receives runs one level further down.
      refine ⟨2, ?_⟩
      -- Evaluate every interleaving: the workers report in either order.
      exact Lynx.concurrent_of_check
        (Lynx.apply «sum_workers_is_three:ensures/0» Erlang.program.fun_table 2)
        Lynx.Outcome.isTrue 64
        (fun _ => by lynx_kernel)
        fun _ => Lynx.Outcome.eq_of_isTrue
      """
  end
end
