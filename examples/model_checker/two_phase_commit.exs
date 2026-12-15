# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/model_checker/two_phase_commit.exs
#
# Two-phase commit, after TwoPhase.tla in the TLA+ examples (Gray and
# Lamport, "Consensus on Transaction Commit"), as translated in TLAPS-Bench.
# Each resource manager either prepares, asking the transaction manager for
# the outcome, or aborts on its own. The transaction manager commits once
# every resource manager has prepared, and may abort at any time before
# that, when its timer fires. Over every interleaving of two resource
# managers, whatever each one chooses and whenever the timer fires, no
# resource manager commits while another aborts. Two more laws find a
# run where everyone commits, and one where the timer aborts a transaction
# a resource manager prepared.
#
# The protocol is one-shot, so one turn per resource manager covers every
# run for that many resource managers. The last law holds for any number of
# them, each taking any number of turns: no resource manager carries
# `committed` while another carries `aborted`, at every point of every run,
# TwoPhase's TCConsistent. Its proof (two_phase_commit/postlude) shows what
# each process guarantees of its own events, the transaction manager that it
# commits only once every resource manager prepared and never after aborting,
# and each resource manager that it carries an outcome only once it received
# it, or aborts only without preparing, and derives the law from the messages
# between them.
#
# The model allows fewer behaviors than TwoPhase: the transaction manager
# commits as the last resource manager prepares, so it never aborts once all
# have prepared, and only the resource managers that prepared learn the
# outcome, as the reply to their call. The modules use Lynx.Recorder, as
# modules defined in a script have no BEAM file to translate.
ExUnit.start()

defmodule TransactionManager do
  # Commits once all `rms` resource managers have prepared, replying the
  # outcome to each caller waiting for it, and aborts if its timer fires
  # first. It keeps the resource managers that prepared as a set of pids, as
  # the spec's tmPrepared.
  use Lynx.Recorder
  use GenServer

  def init(rms) do
    Process.send_after(self(), :timeout, 1000)
    {:ok, %{rms: rms, prepared: [], waiting: [], outcome: nil}}
  end

  def handle_call(:prepared, {pid, _tag} = from, %{outcome: nil} = state) do
    %{rms: rms, prepared: prepared, waiting: waiting} = state
    prepared = if member?(prepared, pid), do: prepared, else: [pid | prepared]
    waiting = [from | waiting]

    if length(prepared) == rms do
      reply_all(waiting, :commit)
      {:noreply, %{state | prepared: prepared, waiting: [], outcome: :commit}}
    else
      {:noreply, %{state | prepared: prepared, waiting: waiting}}
    end
  end

  def handle_call(:prepared, _from, %{outcome: outcome} = state), do: {:reply, outcome, state}

  def handle_info(:timeout, %{outcome: nil, waiting: waiting} = state) do
    reply_all(waiting, :abort)
    {:noreply, %{state | waiting: [], outcome: :abort}}
  end

  def handle_info(:timeout, state), do: {:noreply, state}

  defp member?([], _pid), do: false
  defp member?([pid | _], pid), do: true
  defp member?([_ | pids], pid), do: member?(pids, pid)

  defp reply_all([], _outcome), do: :ok

  defp reply_all([from | rest], outcome) do
    GenServer.reply(from, outcome)
    reply_all(rest, outcome)
  end
end

defmodule ResourceManager do
  # Prepares and waits for the outcome, or aborts without telling anyone.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{tm: tm}, _arg), do: %{tm: tm, state: :working}

  def turn(%{tm: tm, state: :working} = rm) do
    choices do
      :prepare ->
        case GenServer.call(tm, :prepared, :infinity) do
          :commit -> {:ok, %{rm | state: :committed}}
          :abort -> {:ok, %{rm | state: :aborted}}
        end

      :abort ->
        {:ok, %{rm | state: :aborted}}
    end
  end

  # Once it knows the outcome, it is done.
  def turn(rm), do: {:stop, :normal, rm}
end

defmodule TwoPhaseCommitProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  laws "two_phase_commit" do
    postlude "two_phase_commit/postlude"

    def any?([], _state), do: false
    def any?([%{state: %{state: state}} | _], state), do: true
    def any?([_ | rms], state), do: any?(rms, state)

    # TCConsistent: no resource manager commits while another aborts.
    def consistent?(rms), do: not (any?(rms, :committed) and any?(rms, :aborted))

    server_law consistent,
      servers: [tm: {TransactionManager, instances}],
      clients: [rms: {ResourceManager, nil}],
      bound: [turns: 1, instances: 2],
      ensures: consistent?(clients.rms),
      proof: ~LEAN"""
      first | lynx_check | lynx_counterexample
      """

    # The transaction may commit.
    server_law may_commit,
      servers: [tm: {TransactionManager, instances}],
      clients: [rms: {ResourceManager, nil}],
      bound: [turns: 1, instances: 2],
      reaches: match?([%{state: %{state: :committed}}, %{state: %{state: :committed}}], clients.rms),
      proof: ~LEAN"""
      lynx_check
      """

    # The timer may abort a transaction a resource manager prepared: the
    # transaction manager commits on the last prepare it receives, so the
    # timer fires while it waits for the other.
    server_law may_abort_prepared,
      servers: [tm: {TransactionManager, instances}],
      clients: [rms: {ResourceManager, nil}],
      bound: [turns: 1, instances: 2],
      reaches:
        match?([%{state: %{state: :aborted}}, %{state: %{state: :aborted}}], clients.rms) and
          match?([%{state: %{prepared: [_]}}], servers.tm),
      proof: ~LEAN"""
      lynx_check
      """

    # TCConsistent for any number of resource managers, each taking any number
    # of turns: at every point of every run, no resource manager carries
    # `committed` while another carries `aborted`. The proof
    # (two_phase_commit/postlude) shows what each process guarantees of its own
    # events, and derives the law from the messages between them.
    server_law consistent_any,
      servers: [tm: {TransactionManager, instances}],
      clients: [rms: {ResourceManager, nil}],
      bound: :infinity,
      always: consistent?(clients.rms),
      proof: ~LEAN"""
      intro depth turns instances
      exact TPC.always_root (by simp) _ (.integer instances)
      """
  end
end
