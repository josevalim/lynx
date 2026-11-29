-module(gen_servers).
-export([start/1, init/1]).

start(Arg) -> 'Elixir.GenServer':start_link(gen_servers, Arg).

init(Parent) when is_pid(Parent) -> Parent ! started, {ok, Parent};
init(Arg) -> {ok, Arg}.
