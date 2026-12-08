-module(cutoff_termination).
-export([count/1, pow10/1, pair/1, shrink/1, countdown/1, choose/1, returns_requires/1, returns_ensures/1]).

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

-termination_suffix #{function => {shrink, 1}, source => ~"partial_fixpoint"}.

-termination_suffix #{function => {countdown, 1}, source => ~"""
termination_by match _0 with | .integer n => n.toNat | _ => 0
decreasing_by
  have passed : Lynx.Except.guardPassed (Erlang.erlang.«>/2» vN (.integer 0)) = true := by assumption
  have next : Erlang.erlang.«div/2» vN (.integer 2) = .ok _1 := by assumption
  cases vN with
  | integer n => ?_
  | _ => simp [Erlang.erlang.«div/2»] at next
  simp [Erlang.erlang.«div/2»] at next
  subst next
  simp [Erlang.erlang.«>/2», Lynx.Except.guardPassed] at passed
  have positive : 0 < n := by
    by_cases h : compare n 0 = .gt
    · simpa [Int.compare_eq_gt] using h
    · simp [h] at passed
  show (n.tdiv 2).toNat < n.toNat
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt positive)]
  omega
"""}.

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

%% Guarded clauses, and the clause after them, bind the argument again, and
%% partial_fixpoint must still prove monotone a match on that binding.
shrink(Value) when Value =/= none ->
    case Value of
        top -> shrink(none);
        _ -> Value
    end;
shrink(Value) ->
    case Value of
        [top] -> shrink(top)
    end.

%% A guard on the argument holds of the clause's binding in termination proofs.
countdown(N) when N > 0 -> countdown(N div 2);
countdown(_) -> done.

choose(true) -> true;
choose(Value) -> unavailable(Value).

unavailable(Value) -> erlang:nif_error(Value).

returns_requires(Value) -> Value.
returns_ensures(Value) -> choose(Value).
