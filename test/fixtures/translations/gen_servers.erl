-module(gen_servers).
-export([start/1, init/1, handle_call/3, handle_cast/2, handle_info/2]).

start(Arg) -> 'Elixir.GenServer':start_link(gen_servers, Arg).

init(Parent) when is_pid(Parent) -> Parent ! started, {ok, Parent};
init(Arg) -> {ok, Arg}.

handle_call(Request, _From, State) -> {reply, Request, State}.
handle_cast(_Request, State) -> {noreply, State}.
handle_info(_Message, State) -> {noreply, State}.
