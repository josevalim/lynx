defmodule Lynx.Collector do
  @moduledoc """
  A behaviour for collecting the histories of the servers a law runs.

  A server law with `history: {collector, arg}` gives each of its servers a
  history that `collector` keeps: `c:init/1` starts it from `arg` once the
  server's `c:GenServer.init/1` returns, and `c:collect/2` adds each event of
  the server's conversation to it, as the server's later callbacks finish.
  A `c:GenServer.handle_continue/2` that `c:GenServer.init/1` asks for is the
  first event, `{:continue, continuation}`. Invariants read the
  history as `history`, and `:ensures` and `:reaches` as the `history` key of
  each server's entry. `history: true` keeps the list of events, most recent
  first.

  A collector that keeps only what a law needs, rather than every event,
  keeps the runs that reach the same server states by different
  conversations together, so a law explores fewer configurations. A law
  whose clients take any number of turns keeps histories only with a
  collector, whose histories must then be finitely many once pids and
  references are renamed, as the servers' states must.

      defmodule Pending do
        use Lynx.Collector

        def init(_arg), do: []

        def collect({:noreply_call, _request, from}, pending), do: [from | pending]
        def collect({:reply, from, _reply}, pending), do: List.delete(pending, from)
        def collect(_event, pending), do: pending
      end

  The callbacks run in the server's process, so, like invariants, they may
  not use it, as `self/0`, `make_ref/0`, or the process dictionary do, nor
  send or receive messages. A callback that raises ends the server as a
  crash does, which fails the run.

  ## Events

  At the end of each callback, the server collects the callback's event, and
  then each reply the callback sent with `GenServer.reply/2` and each message
  it sent, in the order it sent them. See `t:event/0`. Later versions may add
  events, so a collector should accept and ignore events it does not know.
  """

  @typedoc """
  An event of a server's conversation.

    * `{:call, request, reply, from}` — a call `c:GenServer.handle_call/3`
      replied to, by returning `{:reply, ...}` or `{:stop, _, reply, _}`.

    * `{:noreply_call, request, from}` — a call it did not reply to. Pair it
      with its `:reply` by `from`.

    * `{:reply, from, reply}` — a reply the server sent with
      `GenServer.reply/2`, in the callback or a later one. Replies sent in
      `c:GenServer.init/1`, and replies of other processes, are not
      collected.

    * `{:send, destination, message}` — a message the server sent with
      `send/2`, `Process.send/3` or `!`, or as a call or cast to another
      server, which sends `{:"$gen_call", from, request}` or
      `{:"$gen_cast", request}`, or as it stops another server with
      `GenServer.stop/3`, to the pid or alias it was given. Messages sent in
      `c:GenServer.init/1`, those timers deliver later, and those of other
      processes, are not collected.

    * `{:cast, request, sender}` — a cast, with the pid that sent it.

    * `{:info, message, sender}` — a message `c:GenServer.handle_info/2`
      handles, with the pid that sent it, which for `:DOWN` and `:EXIT`
      messages is the process their signal came from.

    * `{:timer, message}` — a message no process sent, which a timer, a
      timeout or a `{:timeout, 0, message}` action delivers, even a cast,
      as `{:timer, {:"$gen_cast", request}}`.

    * `{:continue, continuation}` — a `c:GenServer.handle_continue/2`.

  Replies and messages a server sends in `c:GenServer.terminate/2`, or in a
  callback that raises, are not collected, as the server ends without
  collecting them.
  """
  @type event ::
          {:call, request :: term(), reply :: term(), from :: GenServer.from()}
          | {:noreply_call, request :: term(), from :: GenServer.from()}
          | {:reply, from :: GenServer.from(), reply :: term()}
          | {:send, destination :: pid() | reference(), message :: term()}
          | {:cast, request :: term(), sender :: pid()}
          | {:info, message :: term(), sender :: pid()}
          | {:timer, message :: term()}
          | {:continue, continuation :: term()}

  @doc """
  Returns the history of a server as it starts, given the collector's
  argument.
  """
  @callback init(arg :: term()) :: history :: term()

  @doc """
  Returns the history with one more event.
  """
  @callback collect(event(), history :: term()) :: history :: term()

  @doc false
  defmacro __using__(options) do
    if options != [] do
      raise ArgumentError, "use Lynx.Collector expects no options, got: #{inspect(options)}"
    end

    quote do
      @behaviour Lynx.Collector
    end
  end
end
