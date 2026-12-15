defmodule Lynx.GenStatemTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  import ExUnit.CaptureIO

  # Compile an Erlang gen_statem callback module in memory and record its BEAM
  # so end-to-end laws can start both Erlang and Elixir callback modules.
  @erl_statem_source ~c"""
  -module(lynx_test_erl_statem).
  -behaviour(gen_statem).
  -export([callback_mode/0, init/1, handle_event/4, terminate/3]).

  callback_mode() -> handle_event_function.

  init({Parent, Init}) ->
      {ok, idle, {Parent, Init}}.

  handle_event({call, From}, get, State, {Parent, Val}) ->
      {keep_state, {Parent, Val}, [{reply, From, {State, Val}}]};
  handle_event(cast, {add, N}, _State, {Parent, Val}) ->
      {next_state, active, {Parent, Val + N}};
  handle_event(_, _, _, _) ->
      keep_state_and_data.

  terminate(Reason, State, {Parent, Val}) ->
      Parent ! {erl_terminated, Reason, State, Val},
      ok.
  """

  defp compile_erl_statem! do
    {:ok, tokens, _} = :erl_scan.string(@erl_statem_source)

    forms =
      tokens
      |> split_forms([])
      |> Enum.map(fn form_tokens ->
        {:ok, form} = :erl_parse.parse_form(form_tokens)
        form
      end)

    {:ok, :lynx_test_erl_statem, beam} = :compile.forms(forms, [:debug_info, :binary])
    {:module, :lynx_test_erl_statem} = :code.load_binary(:lynx_test_erl_statem, ~c"", beam)
    Lynx.Recorder.__after_compile__(%{module: :lynx_test_erl_statem}, beam)
    :ok
  end

  defp split_forms([], []), do: []
  defp split_forms([], acc), do: [Enum.reverse(acc)]

  defp split_forms([{:dot, _} = dot | rest], acc),
    do: [Enum.reverse([dot | acc]) | split_forms(rest, [])]

  defp split_forms([token | rest], acc), do: split_forms(rest, [token | acc])

  # Elixir gen_statem exercising state_enter, postpone, next_event, reply/1,2,
  # all three timer kinds, stop_and_reply, terminate/3, and dynamic opts.
  defmodule Machine do
    use Lynx.Recorder
    @behaviour :gen_statem

    def start_link(arg, opts \\ []) do
      :gen_statem.start_link(__MODULE__, arg, opts)
    end

    @impl :gen_statem
    def callback_mode, do: [:handle_event_function, :state_enter]

    @impl :gen_statem
    def init(parent) do
      {:ok, :locked, %{parent: parent, enters: [], log: [], pending: nil}}
    end

    @impl :gen_statem
    def handle_event(:enter, old_state, state, data) do
      {:keep_state, %{data | enters: [{old_state, state} | data.enters]}}
    end

    def handle_event({:call, from}, :unlock, :locked, data) do
      {:next_state, :open, data,
       [
         {:reply, from, :unlocked},
         {:next_event, :internal, :after_unlock}
       ]}
    end

    def handle_event({:call, from}, :unlock_with_timers, :locked, data) do
      {:next_state, :open, data,
       [
         {:reply, from, :unlocked},
         {:state_timeout, 5, :relock},
         {{:timeout, :hb}, 10, :beat}
       ]}
    end

    def handle_event({:call, _from}, :only_when_open, :locked, data) do
      send(data.parent, :postponed)
      {:keep_state_and_data, [:postpone]}
    end

    def handle_event({:call, from}, :only_when_open, :open, data) do
      {:keep_state, %{data | log: [:served_open | data.log]}, [{:reply, from, :ok_open}]}
    end

    def handle_event(:internal, :after_unlock, :open, data) do
      {:keep_state, %{data | log: [:internal | data.log]}}
    end

    def handle_event({:call, from}, :defer, _state, data) do
      send(data.parent, :deferred_armed)
      {:keep_state, %{data | pending: from}}
    end

    def handle_event(:cast, {:flush_reply, val}, _state, %{pending: from} = data)
        when from != nil do
      :gen_statem.reply(from, {:deferred, val})
      {:keep_state, %{data | pending: nil}}
    end

    def handle_event({:call, from}, :batch_reply, _state, data) do
      :gen_statem.reply([{:reply, from, :batched}])
      {:keep_state, data}
    end

    def handle_event({:call, from}, :arm_event_timeout, _state, data) do
      {:keep_state, data, [{:reply, from, :armed}, {:timeout, 5, :ev_fired}]}
    end

    def handle_event(:timeout, :ev_fired, _state, data) do
      send(data.parent, :got_ev_timeout)
      :keep_state_and_data
    end

    def handle_event(:state_timeout, :relock, :open, data) do
      send(data.parent, :got_state_timeout)
      {:next_state, :locked, data}
    end

    def handle_event({:timeout, :hb}, :beat, _state, data) do
      send(data.parent, :got_hb)
      :keep_state_and_data
    end

    def handle_event({:call, from}, :cancel_hb, _state, data) do
      {:keep_state, data, [{:reply, from, :cancelled}, {{:timeout, :hb}, :cancel}]}
    end

    def handle_event({:call, from}, :snapshot, state, data) do
      {:keep_state_and_data, [{:reply, from, {state, data.enters, data.log}}]}
    end

    def handle_event({:call, from}, :stop_now, _state, data) do
      {:stop_and_reply, :normal, [{:reply, from, :stopping}], data}
    end

    def handle_event(:cast, :crash_boom, _state, data) do
      {:stop, :boom, data}
    end

    def handle_event(_type, _content, _state, _data) do
      :keep_state_and_data
    end

    @impl :gen_statem
    def terminate(reason, state, data) do
      send(data.parent, {:terminated, reason, state})
      :ok
    end
  end

  # Module exporting format_status/1 with an unmodeled BIF in its body.
  defmodule WithFormatStatus do
    use Lynx.Recorder
    @behaviour :gen_statem

    @impl :gen_statem
    def callback_mode, do: :handle_event_function

    @impl :gen_statem
    def init(arg), do: {:ok, :ready, arg}

    @impl :gen_statem
    def handle_event({:call, from}, :ping, _state, data) do
      {:keep_state, data, [{:reply, from, :pong}]}
    end

    def handle_event(:cast, :boom, _state, data) do
      {:stop, :boom, data}
    end

    def handle_event(_, _, _, _), do: :keep_state_and_data

    # Calls an unsupported BIF to confirm format_status/1 is never translated.
    @impl :gen_statem
    def format_status(_status), do: :erlang.system_info(:otp_release)
  end

  # Minimal statem for client-started unbounded-turn equivariance test.
  defmodule TinyStatem do
    use Lynx.Recorder
    @behaviour :gen_statem

    @impl :gen_statem
    def callback_mode, do: :handle_event_function

    @impl :gen_statem
    def init(val) do
      Process.flag(:trap_exit, true)
      {:ok, :s0, val}
    end

    @impl :gen_statem
    def handle_event({:call, from}, :flip, :s0, val) do
      {:next_state, :s1, not val, [{:reply, from, val}]}
    end

    def handle_event({:call, from}, :flip, :s1, val) do
      {:next_state, :s0, not val, [{:reply, from, val}]}
    end

    def handle_event(_, _, _, _), do: :keep_state_and_data
  end

  defmodule HostServer do
    use Lynx.Recorder
    use GenServer

    def init(flag), do: {:ok, flag}
    def handle_call(:ping, _from, flag), do: {:reply, flag, not flag}
  end

  defmodule StatemClient do
    use Lynx.Recorder
    use Lynx.Client

    def init(%{host: host}, _arg), do: {host, nil, 0}

    def turn({host, nil, bumps}) do
      {:ok, sm} = :gen_statem.start_link(TinyStatem, true, [])
      {:ok, {host, sm, bumps}}
    end

    def turn({host, sm, bumps} = state) do
      true = is_boolean(GenServer.call(host, :ping, :infinity))

      cond do
        bumps < 2 ->
          true = is_boolean(:gen_statem.call(sm, :flip))
          {:ok, {host, sm, bumps + 1}}

        bumps == 2 ->
          :ok = :gen_statem.stop(sm)
          {:ok, {host, sm, bumps + 1}}

        true ->
          {:ok, state}
      end
    end
  end

  def run_postpone_and_next_event do
    Process.flag(:trap_exit, true)
    parent = self()
    {:ok, pid} = :gen_statem.start_link(Machine, parent, [])

    # Spawn a caller that sends :only_when_open while locked (postponed until :open).
    caller =
      spawn_link(fn ->
        reply = :gen_statem.call(pid, :only_when_open, {:clean_timeout, :infinity})
        send(parent, {:caller_reply, reply})
      end)

    receive do
      :postponed -> :ok
    end

    # Unlock via dirty_timeout; internal :after_unlock runs before the replayed postponed call.
    :unlocked = :gen_statem.call(pid, :unlock, {:dirty_timeout, :infinity})

    reply =
      receive do
        {:caller_reply, r} -> r
      end

    receive do
      {:EXIT, ^caller, :normal} -> :ok
    end

    :ok_open = reply
    {:open, enters, log} = :gen_statem.call(pid, :snapshot)
    :ok = :gen_statem.stop(pid, :shutdown, :infinity)

    receive do
      {:terminated, :shutdown, :open} -> :ok
    end

    receive do
      {:EXIT, ^pid, :shutdown} -> :ok
    end

    enters == [{:locked, :open}, {:locked, :locked}] and log == [:served_open, :internal]
  end

  def run_replies_and_stop_and_reply do
    parent = self()
    # Start through Machine.start_link/1 (passes dynamic opts \\ [] -> []).
    {:ok, pid} = Machine.start_link(parent)

    spawn_link(fn ->
      res = :gen_statem.call(pid, :defer)
      send(parent, {:deferred_got, res})
    end)

    receive do
      :deferred_armed -> :ok
    end

    :batched = :gen_statem.call(pid, :batch_reply)
    :ok = :gen_statem.cast(pid, {:flush_reply, 42})

    receive do
      {:deferred_got, {:deferred, 42}} -> :ok
    end

    :stopping = :gen_statem.call(pid, :stop_now)

    receive do
      {:terminated, :normal, :locked} -> :ok
    end

    true
  end

  def run_timers do
    parent = self()
    {:ok, pid} = :gen_statem.start_link(Machine, parent, [])

    :armed = :gen_statem.call(pid, :arm_event_timeout)

    receive do
      :got_ev_timeout -> :ok
    end

    :unlocked = :gen_statem.call(pid, :unlock_with_timers)

    # Both state_timeout (relocks to :locked) and generic {:timeout, :hb} fire.
    t1 =
      receive do
        :got_state_timeout -> :st
        :got_hb -> :hb
      end

    t2 =
      receive do
        :got_state_timeout -> :st
        :got_hb -> :hb
      end

    {:locked, _enters, _log} = :gen_statem.call(pid, :snapshot)
    :ok = :gen_statem.stop(pid)

    receive do
      {:terminated, :normal, :locked} -> :ok
    end

    (t1 == :st and t2 == :hb) or (t1 == :hb and t2 == :st)
  end

  def run_abnormal_exit_without_format_status do
    Process.flag(:trap_exit, true)
    parent = self()
    {:ok, pid} = :gen_statem.start_link(Machine, parent, [])
    :ok = :gen_statem.cast(pid, :crash_boom)

    receive do
      {:terminated, :boom, :locked} -> :ok
    end

    receive do
      {:EXIT, ^pid, :boom} -> true
    end
  end

  def run_format_status_normal_stop do
    {:ok, pid} = :gen_statem.start_link(WithFormatStatus, :init_data, [])
    :pong = :gen_statem.call(pid, :ping)
    :ok = :gen_statem.stop(pid)
    true
  end

  def run_non_list_options_badarg do
    bad_opts =
      try do
        :gen_statem.start_link(TinyStatem, true, :not_a_list)
        false
      catch
        :error, :badarg -> true
      end

    bad_mod =
      try do
        :gen_statem.start_link(123, true, [])
        false
      catch
        :error, :badarg -> true
      end

    bad_opts and bad_mod
  end

  def run_erl_statem do
    parent = self()
    {:ok, pid} = :gen_statem.start_link(:lynx_test_erl_statem, {parent, 10}, [])
    {:idle, 10} = :gen_statem.call(pid, :get)
    :ok = :gen_statem.cast(pid, {:add, 5})
    {:active, 15} = :gen_statem.call(pid, :get)
    :ok = :gen_statem.stop(pid)

    receive do
      {:erl_terminated, :normal, :active, 15} -> true
    end
  end

  # Compile the in-memory Erlang statem before laws run.
  setup_all do
    compile_erl_statem!()
  end

  laws "gen_statem start_link" do
    law postpone_and_next_event,
      ensures: run_postpone_and_next_event(),
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """

    law replies_and_stop_and_reply,
      ensures: run_replies_and_stop_and_reply(),
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """

    law timers_fire_and_relock,
      ensures: run_timers(),
      proof: ~LEAN"""
      lynx_check (depth := 12)
      """

    law abnormal_exit_without_format_status,
      ensures: run_abnormal_exit_without_format_status(),
      proof: ~LEAN"""
      lynx_check (depth := 10)
      """

    law format_status_normal_stop,
      ensures: run_format_status_normal_stop(),
      proof: ~LEAN"""
      lynx_check (depth := 10)
      """

    law non_list_options_raise_badarg,
      ensures: run_non_list_options_badarg(),
      proof: ~LEAN"""
      lynx_check (depth := 4)
      """

    law erlang_callback_module,
      ensures: run_erl_statem(),
      proof: ~LEAN"""
      lynx_check (depth := 10)
      """

    server_law client_starts_statem_unbounded_turns,
      servers: [host: {HostServer, false}],
      clients: [workers: {StatemClient, nil}],
      turns: :infinity,
      instances: 1,
      invariants: [host: is_boolean(state)],
      trust: :native,
      proof: ~LEAN"""
      lynx_check
      """
  end

  def dynamic_start_branch(true, _mod), do: :ok
  def dynamic_start_branch(false, mod), do: :gen_statem.start_link(mod, :arg, [])

  laws "gen_statem cutoff" do
    cutoff &:gen_statem.start_link/3

    law unreachable_dynamic_start_link_can_be_cut_off(mod),
      ensures: dynamic_start_branch(true, mod) == :ok,
      proof: ~LEAN"""
      rfl
      """
  end

  test "abnormal exit with format_status and non-empty start options exhaust rather than verifying" do
    defmodule ExhaustedCases do
      use ExUnit.Case, register: false
      use Lynx.Case

      def format_status_crash do
        Process.flag(:trap_exit, true)
        {:ok, pid} = :gen_statem.start_link(Lynx.GenStatemTest.WithFormatStatus, :data, [])
        :ok = :gen_statem.cast(pid, :boom)

        receive do
          {:EXIT, ^pid, :boom} -> true
        end
      end

      def non_empty_options do
        {:ok, pid} = :gen_statem.start_link(Lynx.GenStatemTest.TinyStatem, true, timeout: 100)
        :ok = :gen_statem.stop(pid)
        true
      end

      laws "format_status_exhausts" do
        law crashes_exhaust,
          ensures: format_status_crash(),
          proof: ~LEAN"""
          lynx_counterexample (depth := 10)
          """
      end

      laws "options_exhaust" do
        law non_empty_opts_exhaust,
          ensures: non_empty_options(),
          proof: ~LEAN"""
          lynx_counterexample (depth := 6)
          """
      end
    end

    old_opts = ExUnit.configuration()

    ExUnit.configure(
      autorun: false,
      seed: 0,
      colors: [enabled: false],
      include: [],
      exclude: [],
      only_test_ids: nil,
      max_failures: :infinity,
      trace: false,
      slowest: 0,
      slowest_modules: 0
    )

    try do
      output =
        capture_io(fn ->
          send(self(), {:gen_statem_exhaust_results, ExUnit.run([ExhaustedCases])})
        end)

      assert_receive {:gen_statem_exhaust_results, results}
      assert results == %{failures: 2, skipped: 0, total: 2, excluded: 0}, output
      assert output =~ "format_status callbacks are not modeled"
      assert output =~ "Lynx.Result.error Lynx.Exception.exhausted"
    after
      ExUnit.configure(old_opts)
    end
  end
end
