defmodule Lynx.GenStatemServersTest.ToggleStatem do
  # Toggles between :closed and :open on each :bump call, counting bumps, with
  # state_enter enabled and an unmodeled format_status/1 to confirm its body is
  # never translated.
  use Lynx.Recorder
  @behaviour :gen_statem

  @impl :gen_statem
  def callback_mode, do: [:handle_event_function, :state_enter]

  @impl :gen_statem
  def init(count), do: {:ok, :closed, count}

  @impl :gen_statem
  def handle_event(:enter, _old_state, _state, _data), do: :keep_state_and_data

  def handle_event({:call, from}, :bump, :closed, count) do
    {:next_state, :open, count + 1, [{:reply, from, :closed}]}
  end

  def handle_event({:call, from}, :bump, :open, count) do
    {:next_state, :closed, count + 1, [{:reply, from, :open}]}
  end

  def handle_event(_, _, _, _), do: :keep_state_and_data

  @impl :gen_statem
  def format_status(_status), do: :erlang.system_info(:otp_release)
end

defmodule Lynx.GenStatemServersTest.EventCounter do
  # Counts enter, call, and reply events observed by a gen_statem server.
  use Lynx.Recorder
  use Lynx.Collector

  def init(start), do: start

  def collect({:enter, _old}, counts), do: %{counts | enters: counts.enters + 1}
  def collect({:noreply_call, :bump, _from}, counts), do: %{counts | calls: counts.calls + 1}
  def collect({:reply, _from, _reply}, counts), do: %{counts | replies: counts.replies + 1}
  def collect(_event, counts), do: counts
end

defmodule Lynx.GenStatemServersTest.ToggleCaller do
  use Lynx.Recorder
  use Lynx.Client

  def init(%{toggle: toggle}, _arg), do: %{toggle: toggle, seen: []}

  def turn(%{toggle: toggle, seen: seen} = state) do
    prev = :gen_statem.call(toggle, :bump, :infinity)
    {:ok, %{state | seen: [prev | seen]}}
  end
end

defmodule Lynx.GenStatemServersTest.ChoosingToggleCaller do
  use Lynx.Recorder
  use Lynx.Client

  def init(%{toggle: toggle}, _arg), do: toggle

  def turn(toggle) do
    choices do
      :skip ->
        {:ok, toggle}

      :bump ->
        _ = :gen_statem.call(toggle, :bump, :infinity)
        {:ok, toggle}
    end
  end
end

defmodule Lynx.GenStatemServersTest.GateStatem do
  # Exercises state_enter, next_event, postpone, state_timeout, and a generic
  # {:timeout, :audit} timer over unbounded turns.
  use Lynx.Recorder
  @behaviour :gen_statem

  @impl :gen_statem
  def callback_mode, do: [:handle_event_function, :state_enter]

  @impl :gen_statem
  def init(_arg), do: {:ok, :ready, :idle}

  @impl :gen_statem
  def handle_event(:enter, _old, :working, data) do
    {:keep_state, data, [{{:timeout, :audit}, 10, :audited}]}
  end

  def handle_event(:enter, _old, :draining, data) do
    {:keep_state, data, [{:state_timeout, 10, :done}]}
  end

  def handle_event(:enter, _old, _state, _data), do: :keep_state_and_data

  def handle_event({:call, from}, :work, :ready, _data) do
    {:next_state, :working, from, [{:next_event, :internal, :ack}]}
  end

  def handle_event(:internal, :ack, :working, _data), do: :keep_state_and_data

  def handle_event({:call, _from}, :work, :working, _data) do
    {:keep_state_and_data, [:postpone]}
  end

  def handle_event({:call, _from}, :work, :draining, _data) do
    {:keep_state_and_data, [:postpone]}
  end

  def handle_event({:timeout, :audit}, :audited, :working, data) do
    {:next_state, :draining, data}
  end

  def handle_event(:state_timeout, :done, :draining, from) do
    {:next_state, :ready, :idle, [{:reply, from, :ok}]}
  end

  def handle_event(_, _, _, _), do: :keep_state_and_data
end

defmodule Lynx.GenStatemServersTest.PhaseCollector do
  # Bounded collector tracking whether state_enter has run.
  use Lynx.Recorder
  use Lynx.Collector

  def init(initial), do: initial
  def collect({:enter, _old}, _phase), do: :entered
  def collect(_event, phase), do: phase
end

defmodule Lynx.GenStatemServersTest.GateWorker do
  use Lynx.Recorder
  use Lynx.Client

  def init(%{gate: gate}, _arg), do: gate

  def turn(gate) do
    :ok = :gen_statem.call(gate, :work, :infinity)
    {:ok, gate}
  end
end

defmodule Lynx.GenStatemServersTest.Ledger do
  # GenServer paired with a gen_statem in mixed server_law tests.
  use Lynx.Recorder
  use GenServer

  def init(state), do: {:ok, state}

  def handle_call(:bump, _from, count) when is_integer(count), do: {:reply, :ok, count + 1}
  def handle_call(:flip, _from, :even), do: {:reply, :ok, :odd}
  def handle_call(:flip, _from, :odd), do: {:reply, :ok, :even}
end

defmodule Lynx.GenStatemServersTest.FlipStatem do
  # Bounded gen_statem toggling :off <-> :on for mixed unbounded-turn tests.
  use Lynx.Recorder
  @behaviour :gen_statem

  @impl :gen_statem
  def callback_mode, do: :handle_event_function

  @impl :gen_statem
  def init(tag), do: {:ok, :off, tag}

  @impl :gen_statem
  def handle_event({:call, from}, :flip, :off, tag) do
    {:next_state, :on, tag, [{:reply, from, :ok}]}
  end

  def handle_event({:call, from}, :flip, :on, tag) do
    {:next_state, :off, tag, [{:reply, from, :ok}]}
  end

  def handle_event(_, _, _, _), do: :keep_state_and_data
end

defmodule Lynx.GenStatemServersTest.MixedCaller do
  use Lynx.Recorder
  use Lynx.Client

  def init(%{ledger: ledger, toggle: toggle}, mode), do: {ledger, toggle, mode}

  def turn({ledger, toggle, :bump} = state) do
    :ok = GenServer.call(ledger, :bump, :infinity)
    _ = :gen_statem.call(toggle, :bump, :infinity)
    {:ok, state}
  end

  def turn({ledger, toggle, :flip} = state) do
    :ok = GenServer.call(ledger, :flip, :infinity)
    :ok = :gen_statem.call(toggle, :flip, :infinity)
    :ok = GenServer.call(ledger, :flip, :infinity)
    :ok = :gen_statem.call(toggle, :flip, :infinity)
    {:ok, state}
  end
end

defmodule Lynx.GenStatemServersTest.StateFunctionsStatem do
  use Lynx.Recorder
  @behaviour :gen_statem

  @impl :gen_statem
  def callback_mode, do: :state_functions

  @impl :gen_statem
  def init(data), do: {:ok, :idle, data}
end

defmodule Lynx.GenStatemServersTest.OscillatingStatem do
  # Alternates between {:a, 0} and {:b, 1} on each :step call, so an
  # eventually_always check for :a fails and reports {:b, 1}.
  use Lynx.Recorder
  @behaviour :gen_statem

  @impl :gen_statem
  def callback_mode, do: :handle_event_function

  @impl :gen_statem
  def init(_arg), do: {:ok, :a, 0}

  @impl :gen_statem
  def handle_event({:call, from}, :step, :a, _data) do
    {:next_state, :b, 1, [{:reply, from, :ok}]}
  end

  def handle_event({:call, from}, :step, :b, _data) do
    {:next_state, :a, 0, [{:reply, from, :ok}]}
  end

  def handle_event(_, _, _, _), do: :keep_state_and_data
end

defmodule Lynx.GenStatemServersTest.Stepper do
  use Lynx.Recorder
  use Lynx.Client

  def init(%{osc: osc}, _arg), do: osc

  def turn(osc) do
    :ok = :gen_statem.call(osc, :step, :infinity)
    {:ok, osc}
  end
end

defmodule Lynx.GenStatemServersTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Lynx.GenStatemServersTest.{
    ChoosingToggleCaller,
    EventCounter,
    FlipStatem,
    GateStatem,
    GateWorker,
    Ledger,
    MixedCaller,
    PhaseCollector,
    ToggleCaller,
    ToggleStatem
  }

  def valid_toggle_state?({fsm, count}), do: fsm in [:closed, :open] and is_integer(count)
  def valid_toggle_state?(_), do: false

  def valid_gate_state?({:ready, :idle}), do: true
  def valid_gate_state?({:working, {pid, _tag}}) when is_pid(pid), do: true
  def valid_gate_state?({:draining, {pid, _tag}}) when is_pid(pid), do: true
  def valid_gate_state?(_), do: false

  # Expected history shape (most recent first) for 1 bump of ToggleStatem with
  # state_enter: enter(:closed -> :open), reply, noreply_call, initial enter(:closed).
  def single_bump_history?([
        %{
          state: {:open, 1},
          history: [
            {:enter, :closed},
            {:reply, from, :closed},
            {:noreply_call, :bump, from},
            {:enter, :closed}
          ]
        }
      ]),
      do: true

  def single_bump_history?(_), do: false

  laws "bounded gen_statem server_law" do
    server_law toggle_bounded_ensures,
      servers: [toggle: {ToggleStatem, 0}],
      clients: [callers: {ToggleCaller, nil}],
      turns: 1,
      instances: 2,
      invariants: [toggle: valid_toggle_state?(state)],
      ensures: match?([%{state: {:closed, 2}}], servers.toggle) and length(clients.callers) == 2,
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """

    server_law toggle_bounded_reaches,
      servers: [toggle: {ToggleStatem, 0}],
      clients: [callers: {ChoosingToggleCaller, nil}],
      turns: 1,
      instances: 2,
      reaches: match?([%{state: {:open, 1}}], servers.toggle),
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """

    server_law toggle_history_true,
      servers: [toggle: {ToggleStatem, 0}],
      clients: [callers: {ToggleCaller, nil}],
      turns: 1,
      instances: 1,
      history: true,
      invariants: [toggle: valid_toggle_state?(state) and is_list(history)],
      ensures: single_bump_history?(servers.toggle),
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """

    server_law toggle_history_collector,
      servers: [toggle: {ToggleStatem, 0}],
      clients: [callers: {ToggleCaller, nil}],
      turns: 1,
      instances: 2,
      history: {EventCounter, %{enters: 0, calls: 0, replies: 0}},
      invariants: [
        toggle:
          valid_toggle_state?(state) and
            history.calls == elem(state, 1) and
            history.replies == elem(state, 1)
      ],
      ensures:
        match?(
          [%{state: {:closed, 2}, history: %{enters: 3, calls: 2, replies: 2}}],
          servers.toggle
        ),
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """
  end

  laws "unbounded turns gen_statem server_law" do
    server_law gate_unbounded_liveness,
      servers: [gate: {GateStatem, nil}],
      clients: [workers: {GateWorker, nil}],
      turns: :infinity,
      instances: 2,
      history: {PhaseCollector, :init},
      invariants: [gate: valid_gate_state?(state) and history in [:init, :entered]],
      eventually_always: [gate: history == :entered],
      infinitely_often: [gate: elem(state, 0) == :ready],
      trust: :native,
      proof: ~LEAN"""
      lynx_check
      """
  end

  laws "mixed bounded GenServer and gen_statem server_law" do
    server_law mixed_bounded,
      servers: [ledger: {Ledger, 0}, toggle: {ToggleStatem, 0}],
      clients: [callers: {MixedCaller, :bump}],
      turns: 1,
      instances: 2,
      invariants: [
        ledger: is_integer(state) and state >= 0,
        toggle: valid_toggle_state?(state)
      ],
      ensures:
        match?([%{state: 2}], servers.ledger) and match?([%{state: {:closed, 2}}], servers.toggle),
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """
  end

  laws "mixed unbounded turns GenServer and gen_statem server_law" do
    server_law mixed_unbounded_turns,
      servers: [ledger: {Ledger, :even}, toggle: {FlipStatem, :tag}],
      clients: [callers: {MixedCaller, :flip}],
      turns: :infinity,
      instances: 2,
      invariants: [
        ledger: state in [:even, :odd],
        toggle: elem(state, 0) in [:off, :on] and elem(state, 1) == :tag
      ],
      infinitely_often: [
        ledger: state == :even,
        toggle: elem(state, 0) == :off
      ],
      trust: :native,
      proof: ~LEAN"""
      lynx_check
      """
  end

  test "state_functions callback mode exhausts with a clear diagnostic" do
    defmodule StateFunctionsFailure do
      use ExUnit.Case, register: false
      use Lynx.Case

      alias Lynx.GenStatemServersTest.StateFunctionsStatem

      laws "state_functions" do
        server_law state_functions_exhausts,
          servers: [sm: {StateFunctionsStatem, :data}],
          clients: [],
          turns: 1,
          instances: 1,
          ensures: true,
          proof: ~LEAN"""
          lynx_counterexample (depth := 8)
          """
      end
    end

    assert %ExUnit.MultiError{
             errors: [{:error, %ExUnit.AssertionError{message: message}, _}]
           } =
             assert_raise(ExUnit.MultiError, fn ->
               StateFunctionsFailure."laws state_functions"(%{})
             end)

    assert message =~ "gen_statem state_functions callback mode is not modeled"
  end

  test "ambiguous server module declaring both gen_server and gen_statem raises CompileError" do
    forms = [
      {:attribute, 1, :module, :lynx_test_ambiguous_server},
      {:attribute, 2, :behaviour, :gen_server},
      {:attribute, 3, :behaviour, :gen_statem},
      {:attribute, 4, :export, [init: 1]},
      {:function, 5, :init, 1,
       [{:clause, 5, [{:var, 5, :X}], [], [{:tuple, 5, [{:atom, 5, :ok}, {:var, 5, :X}]}]}]}
    ]

    {:ok, :lynx_test_ambiguous_server, beam} = :compile.forms(forms, [:debug_info, :binary])

    {:module, :lynx_test_ambiguous_server} =
      :code.load_binary(:lynx_test_ambiguous_server, ~c"", beam)

    Lynx.Recorder.__after_compile__(%{module: :lynx_test_ambiguous_server}, beam)

    defmodule AmbiguousLaw do
      use ExUnit.Case, register: false
      use Lynx.Case

      laws "ambiguous" do
        server_law ambiguous_server,
          servers: [srv: {:lynx_test_ambiguous_server, :ok}],
          clients: [],
          turns: 1,
          instances: 1,
          ensures: true,
          proof: ~LEAN"""
          lynx_check
          """
      end
    end

    assert_raise CompileError, ~r"declares both :gen_server and :gen_statem behaviours", fn ->
      AmbiguousLaw."laws ambiguous"(%{})
    end
  end

  test "failing gen_statem invariant and liveness counterexamples report {state, data}" do
    defmodule FailingStatemLaws do
      use ExUnit.Case, register: false
      use Lynx.Case

      alias Lynx.GenStatemServersTest.{OscillatingStatem, Stepper, ToggleCaller, ToggleStatem}

      laws "failing bounded gen_statem" do
        server_law toggle_bounded_invariant,
          servers: [toggle: {ToggleStatem, 0}],
          clients: [callers: {ToggleCaller, nil}],
          turns: 1,
          instances: 1,
          invariants: [toggle: elem(state, 0) == :closed],
          ensures: true,
          proof: ~LEAN"""
          lynx_counterexample (depth := 10)
          """

        unbounded_server_law toggle_unbounded_invariant,
          servers: [toggle: {ToggleStatem, 0}],
          clients: [callers: {ToggleCaller, nil}],
          invariants: [toggle: elem(state, 0) == :closed],
          proof: ~LEAN"""
          lynx_counterexample
          """
      end

      laws "failing liveness gen_statem" do
        server_law osc_settles_on_a,
          servers: [osc: {OscillatingStatem, nil}],
          clients: [steppers: {Stepper, nil}],
          turns: :infinity,
          instances: 1,
          eventually_always: [osc: elem(state, 0) == :a],
          trust: :native,
          proof: ~LEAN"""
          lynx_counterexample
          """
      end
    end

    assert %ExUnit.MultiError{
             errors: [
               {:error, %ExUnit.AssertionError{message: bounded_msg}, _},
               {:error, %ExUnit.AssertionError{message: unbounded_msg}, _}
             ]
           } =
             assert_raise(ExUnit.MultiError, fn ->
               FailingStatemLaws."laws failing bounded gen_statem"(%{})
             end)

    assert bounded_msg =~ "proof for law toggle_bounded_invariant() failed"
    assert bounded_msg =~ "{lynx_invariant, false}"

    assert unbounded_msg =~ "proof for law toggle_unbounded_invariant() failed"
    assert unbounded_msg =~ "breaks its invariant, {open, 1}"

    assert %ExUnit.MultiError{
             errors: [
               {:error, %ExUnit.AssertionError{message: live_msg}, _}
             ]
           } =
             assert_raise(ExUnit.MultiError, fn ->
               FailingStatemLaws."laws failing liveness gen_statem"(%{})
             end)

    assert live_msg =~ "proof for law osc_settles_on_a() failed"

    assert live_msg =~
             ~r"server <0\.1> in the state \{b, 1\}, which its law's `eventually_always` rejects"
  end
end
