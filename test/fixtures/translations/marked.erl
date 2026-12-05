-module(marked).
-export([tagged/2, keyed/2, ordered/2, alternate/1, pairs/2]).

%% Translated with marked built-ins, so every function is proven equivariant,
%% through the marked variants of the built-ins that observe pids and
%% references. Each theorem recurses as its definition does, structurally or
%% well-founded, in mutual groups.
-marked(true).

%% Comparing pids for equality alone needs no marked variant.
tagged(Pid, Map) when is_map(Map) ->
    Pid ! {self(), maps:get(key, Map)},
    case Pid == self() of
        true -> [Pid | maps:put(key, Pid, Map)];
        false -> [Pid, Map]
    end.

%% Enumerating a map keyed by references.
keyed(Ref, Pid) ->
    Map = #{Ref => Pid, other => make_ref()},
    {maps:keys(Map), maps:values(Map), maps:to_list(Map)}.

%% Ordering pids and references.
ordered(Left, Right) ->
    {Left < Right, Left >= Right, min(Left, Right), max(Left, Right)}.

%% Mutual structural recursion over pids.
alternate([Pid | Pids]) -> [Pid | tag(Pids)];
alternate([]) -> [].

tag([Pid | Pids]) -> [{self(), Pid} | alternate(Pids)];
tag([]) -> [].

%% Well-founded recursion: the inner traversal resumes the outer one once its
%% own list is exhausted.
pairs(Pids, Refs) -> outer(Pids, Refs).

outer([Pid | Pids], Refs) -> inner(Refs, Pids, Refs, Pid);
outer([], _) -> [].

inner([Ref | Rest], Pids, Refs, Pid) -> [{Pid, Ref} | inner(Rest, Pids, Refs, Pid)];
inner([], Pids, Refs, _) -> outer(Pids, Refs).
