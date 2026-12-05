-module(cutoff_termination).
-export([count/1, pow10/1, pair/1, choose/1, returns_requires/1, returns_ensures/1]).

%% A cut off function keeps its signature without its body, so code that
%% never reaches it is still proven.
-cutoff([{cutoff_termination, unavailable, 1}]).

-law #{name => {returns, [value]}, requires => returns_requires, ensures => returns_ensures,
       proof => ~"""
have actual : value = .atom "true" := by simpa [«returns_requires/1»] using requires
subst value
simp [«returns_ensures/1», «choose/1»]
"""}.

-termination_suffix #{function => {count, 1}, source => ~"partial_fixpoint"}.

-termination_suffix #{function => {pow10, 1}, source => ~"partial_fixpoint", chunk_clauses => 3}.

-termination_suffix #{function => {pair, 1}, source => ~"partial_fixpoint", chunk_clauses => 2}.

count(0) -> 0;
count(N) -> count(N - 1).

pow10(0) -> 1;
pow10(1) -> 10;
pow10(2) -> 100;
pow10(3) -> 1000;
pow10(4) -> 10000;
pow10(N) when N > 4 -> 10 * pow10(N - 1).

pair(X) ->
    case {X, X} of
        {1, _} -> a;
        {_, 2} -> b;
        {3, 3} -> c;
        _ -> pair(X - 1)
    end.

choose(true) -> true;
choose(Value) -> unavailable(Value).

unavailable(Value) -> erlang:nif_error(Value).

returns_requires(Value) -> Value.
returns_ensures(Value) -> choose(Value).
