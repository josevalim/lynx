# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/model_checker/two_phase_commit.exs
#
# Two-phase commit, as TwoPhase.tla in the TLA+ examples (Gray and Lamport,
# "Consensus on Transaction Commit") and TLAPS-Bench specify it. Each
# resource manager, while working, prepares, casting `prepared` to the
# transaction manager (RMPrepare), or aborts on its own (RMChooseToAbort).
# The transaction manager records who prepared (TMRcvPrepared), commits once
# all have (TMCommit), as a message to itself, so that its timer may abort
# first (TMAbort), and sends the outcome to every resource manager that
# prepared, as soon as it decides or later, as they prepare. A prepared
# resource manager learns the outcome (RMRcvCommitMsg, RMRcvAbortMsg).
#
# The spec lets any resource manager receive an outcome. Here only those that
# prepared do: a working resource manager receiving `abort` moves to
# `aborted`, as RMChooseToAbort already lets it, and none receives `commit`
# while working, which needs every one of them prepared. So each change of a
# resource manager's state the spec allows, this model allows too.
#
# The first three laws check two resource managers, two turns each: no
# resource manager commits while another aborts, all may commit, and the
# timer may abort a transaction all of them prepared. The last law states
# TCConsistent for any number of resource managers, each taking any number of
# turns: at every point of every run, no resource manager carries
# `committed` while another carries `aborted`. Its proof
# (two_phase_commit/postlude) shows what each process guarantees of its own
# events, the transaction manager that it commits only once every resource
# manager prepared and never after aborting, and each resource manager that
# it carries an outcome only once it received it, or aborts only without
# preparing, and derives the law from the messages between them. The modules
# use Lynx.Recorder, as modules defined in a script have no BEAM file to
# translate.
ExUnit.start()

defmodule TransactionManager do
  # Records the resource managers that prepared, as a set of pids, the spec's
  # tmPrepared, and commits once all `rms` of them have, unless its timer
  # aborts first. It sends the outcome, the spec's msgCommit or msgAbort, to
  # every resource manager that prepared, whenever it prepared.
  use Lynx.Recorder
  use GenServer

  def init(rms) do
    Process.send_after(self(), :abort, 1000)
    {:ok, %{rms: rms, prepared: [], outcome: nil}}
  end

  # TMRcvPrepared, which sends TMCommit to itself once every resource manager
  # prepared, so that TMAbort may still come first.
  def handle_cast({:prepared, pid}, %{outcome: nil, rms: rms, prepared: prepared} = state) do
    if member?(prepared, pid) do
      {:noreply, state}
    else
      prepared = [pid | prepared]
      if length(prepared) == rms, do: send(self(), :commit)
      {:noreply, %{state | prepared: prepared}}
    end
  end

  def handle_cast({:prepared, pid}, %{outcome: outcome} = state) do
    send(pid, {:outcome, outcome})
    {:noreply, state}
  end

  # TMCommit, once every resource manager prepared, and TMAbort.
  def handle_info(:commit, %{outcome: nil, rms: rms, prepared: prepared} = state)
      when length(prepared) == rms do
    decide(state, :commit)
  end

  def handle_info(:abort, %{outcome: nil} = state), do: decide(state, :abort)

  def handle_info(_decided, state), do: {:noreply, state}

  defp decide(%{prepared: prepared} = state, outcome) do
    send_all(prepared, outcome)
    {:noreply, %{state | outcome: outcome}}
  end

  defp member?([], _pid), do: false
  defp member?([pid | _], pid), do: true
  defp member?([_ | pids], pid), do: member?(pids, pid)

  defp send_all([], _outcome), do: :ok

  defp send_all([pid | pids], outcome) do
    send(pid, {:outcome, outcome})
    send_all(pids, outcome)
  end
end

defmodule ResourceManager do
  # Prepares or aborts while working, and once prepared, waits for the outcome.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{tm: tm}, _arg), do: %{tm: tm, state: :working}

  def turn(%{tm: tm, state: :working} = rm) do
    choices do
      # RMPrepare
      :prepare ->
        GenServer.cast(tm, {:prepared, self()})
        {:ok, %{rm | state: :prepared}}

      # RMChooseToAbort
      :abort ->
        {:ok, %{rm | state: :aborted}}
    end
  end

  # RMRcvCommitMsg and RMRcvAbortMsg
  def turn(%{state: :prepared} = rm) do
    receive do
      {:outcome, :commit} -> {:ok, %{rm | state: :committed}}
      {:outcome, :abort} -> {:ok, %{rm | state: :aborted}}
    end
  end

  def turn(rm), do: {:stop, :normal, rm}
end

defmodule TwoPhaseCommitProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: :infinity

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
      bound: [turns: 2, instances: 2],
      ensures: consistent?(clients.rms),
      proof: ~LEAN"""
      first | lynx_check | lynx_counterexample
      """

    # The transaction may commit.
    server_law may_commit,
      servers: [tm: {TransactionManager, instances}],
      clients: [rms: {ResourceManager, nil}],
      bound: [turns: 2, instances: 2],
      reaches: match?([%{state: %{state: :committed}}, %{state: %{state: :committed}}], clients.rms),
      proof: ~LEAN"""
      lynx_check
      """

    # The timer may abort a transaction every resource manager prepared,
    # before the transaction manager commits it.
    server_law may_abort_prepared,
      servers: [tm: {TransactionManager, instances}],
      clients: [rms: {ResourceManager, nil}],
      bound: [turns: 2, instances: 2],
      reaches:
        match?([%{state: %{state: :aborted}}, %{state: %{state: :aborted}}], clients.rms) and
          match?([%{state: %{prepared: [_, _]}}], servers.tm),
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
      exact TwoPhaseCommit.always_consistent _ turns instances
      """
  end
end
