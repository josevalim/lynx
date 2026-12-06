# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/concurrency/self_kill.exs
#
# A linked child sends itself an exit signal, then tells its trapping parent
# that it survived. With :erlang.exit/2, the child ends before the call
# returns, so the parent always gets its exit reason. With
# :erlang.exit_signal/2, the child acts on its own signal later, so either
# message may arrive first, and each does in some run.
ExUnit.start()

defmodule SelfKillProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  def self_kill do
    parent = self()
    Process.flag(:trap_exit, true)

    child =
      spawn_link(fn ->
        :erlang.exit(self(), :alma)
        send(parent, :survived)
      end)

    receive do
      :survived -> :erlang.error(:oops)
      {:EXIT, ^child, :alma} -> :ok
    end
  end

  def self_signal do
    parent = self()
    Process.flag(:trap_exit, true)

    child =
      spawn_link(fn ->
        :erlang.exit_signal(self(), :alma)
        send(parent, :survived)
      end)

    receive do
      :survived -> :survived
      {:EXIT, ^child, :alma} -> :exited
    end
  end

  laws "self kill" do
    law self_kill_is_final,
      ensures: self_kill() == :ok,
      proof: ~LEAN"""
      -- Spawning the child calls its function one level down, and the
      -- parent's receive runs one level further down.
      -- Evaluate every interleaving: the child dies before it can send.
      lynx_check (depth := 2)
      """

    law self_signal_is_either,
      ensures: self_signal() in [:survived, :exited],
      proof: ~LEAN"""
      lynx_check (depth := 2)
      """

    law self_signal_may_survive,
      reaches: self_signal() == :survived,
      proof: ~LEAN"""
      -- Find a run, and check it in the kernel.
      lynx_check (depth := 2)
      """

    law self_signal_may_exit,
      reaches: self_signal() == :exited,
      proof: ~LEAN"""
      lynx_check (depth := 2)
      """
  end
end
