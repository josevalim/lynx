-module('higher@order').
-export([map/2, proper_list/1, map_returns_list_requires/2, map_returns_list_ensures/2]).

%% Laws cannot quantify over arbitrary functions: a function parameter is
%% restricted to the listed functions, which the proof resolves through the
%% program's function table.
-law #{name => {map_returns_list, [list, callback]},
       requires => map_returns_list_requires, ensures => map_returns_list_ensures,
       proof => ~"""
have valid : «proper_list/1» list = .ok Lynx.Term.true ∧
    (callback = .function false "higher@order" "-map_returns_list_requires/2-fun-0-" 1 #[] ∨ callback = .function false "higher@order" "-map_returns_list_requires/2-fun-1-" 1 #[]) := by
  cases proper : «proper_list/1» list <;>
    simp [«map_returns_list_requires/2», proper, Lynx.Except.andAlso_eq] at requires
  split at requires <;> simp_all [Erlang.lists.«member/2»]
  by_cases first : callback = .function false "higher@order" "-map_returns_list_requires/2-fun-0-" 1 #[] <;> simp_all
-- Each listed function is pure, so calling it consumes no depth, and any depth works.
refine ⟨0, fun depth _ => ?_⟩
have maps : ∀ input, «proper_list/1» input = .ok Lynx.Term.true →
    ∃ out, «map/2» (Lynx.Dispatcher.ofTable Erlang.program.fun_table depth) input callback = .ok out ∧
      Erlang.erlang.«is_list/1» out = .ok Lynx.Term.true := by
  intro input proper
  induction input using «proper_list/1».induct with
  | case1 => exact ⟨.nil, by simp [«map/2»], rfl⟩
  | case2 head tail ih =>
    obtain ⟨out, returned, _⟩ := ih (by simpa [«proper_list/1»] using proper)
    rcases valid.2 with rfl | rfl
    · exact ⟨.cons (.tuple #[head]) out, by simp [«map/2», returned, «-map_returns_list_requires/2-fun-0-/1»], rfl⟩
    · exact ⟨.cons head out, by simp [«map/2», returned, «-map_returns_list_requires/2-fun-1-/1»], rfl⟩
  | case3 => simp_all [«proper_list/1»]
obtain ⟨out, returned, list⟩ := maps list valid.1
simp [«map_returns_list_ensures/2», returned, list]
"""}.

map([], _F) -> [];
map([Head | Tail], F) -> [F(Head) | map(Tail, F)].

proper_list([]) -> true;
proper_list([_ | Tail]) -> proper_list(Tail);
proper_list(_) -> false.

map_returns_list_requires(List, F) ->
    proper_list(List) andalso lists:member(F, [fun(X) -> X end, fun(X) -> {X} end]).

map_returns_list_ensures(List, F) -> is_list(map(List, F)).
