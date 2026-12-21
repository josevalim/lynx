module

public meta import Lean
public import Lynx.Servers.Traced
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.maps
public import Lynx.Modules.Elixir.GenServer
public import Lynx.Modules.Elixir.Lynx.Client

/-! `lynx_traced`, which steps through code judged by `Lynx.Concurrent.Always.Returns`.

It depends on Lean's elaborator, so it lives with the runner rather than in
`Lynx`, as `lynx_check` does. Proofs import it themselves: the runner's
elaborators import it privately, so translated modules see none of what it
imports. -/

namespace Lynx.Concurrent

open Lean Meta Elab Tactic

/-- Step through code judged by `Lynx.Concurrent.Always.Returns`: evaluate its pure
steps by simplification, with the given lemmas, follow each effect by its
rule, and split on what it matches, until each goal is an obligation of a
step: what `ok` allows a process to receive or record, what the guarantee
says of an event, what the code returns or raises, or a computation the
tactic cannot step through, such as a call of a recursive function, which a
lemma about it handles with `Lynx.Concurrent.Always.Returns.bind`.

    lynx_traced [Elixir.MyServer.«helper/1», found] using [helper_returns]

A computation it cannot step through, alone or followed by more code, is
judged by the first lemma after `using` that applies, or else by the lemmas
of `GenServer.call/3` with timeout `infinity` (`Lynx.Concurrent.Always.call_returns`),
`GenServer.reply/2` (`Lynx.Concurrent.Always.reply_returns`) and the loop's
replies (`Lynx.Concurrent.Always.respond_returns`): its continuation goes on
from what the lemma returns, what the lemma assumes and what it raises are
left as obligations, and what it returns is named `lynx_returned`.
Reading the environment binds the current pid to the process judged. After a
split, the hypotheses the case adds are simplified, and equations of
variables among them substituted, so the case's variables give way to what it
matched. A substitution may also bring back older equations, which it may
substitute in turn. -/
syntax (name := tracedTactic) "lynx_traced" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  (" using " "[" term,* "]")? : tactic

/-- The computation a `Lynx.Concurrent.Always.Returns` goal judges, if it is one. -/
private meta def judged? (goal : MVarId) : MetaM (Option Expr) := do
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOf `Lynx.Concurrent.Always.Returns do return none
  return target.getAppArgs.back?

/-- How `Result` and `Except` computations step, and the history after a request. -/
private meta def stepping : List Name :=
  [``Lynx.Result.ok_bind, ``Lynx.Result.error_bind, ``Lynx.Result.get_bind, ``Lynx.Result.set_bind,
    ``Lynx.Result.send_bind, ``Lynx.Result.request_bind, ``Lynx.Result.receive_bind,
    ``Lynx.Result.schedule_bind, ``Lynx.Term.recordEvent_bind, ``Lynx.Result.pure_eq_ok, ``Lynx.Result.ofExcept_ok,
    ``Lynx.Result.ofExcept_error, ``Lynx.Result.guard_eq, ``Lynx.Result.tryWith_ok,
    ``Lynx.Result.tryWith_error, ``Lynx.Result.get_eq, ``Lynx.Result.receiveWith, ``Lynx.Result.throw_eq,
    ``Lynx.ReceiveTimeout.ofTerm, ``Lynx.Except.ok_bind, ``Lynx.Except.error_bind, ``Lynx.Except.guard_eq,
    ``Lynx.Except.tryWith_ok, ``Lynx.Except.tryWith_error, ``Lynx.Term.list_nil, ``Lynx.Term.list_cons,
    ``Lynx.Except.pure_eq_ok, ``Lynx.Except.throw_eq_error, ``Lynx.Term.true, ``Lynx.Term.false,
    ``List.mapM_cons, ``List.mapM_nil, ``Option.pure_def, ``Option.bind_eq_bind, ``Option.bind_some,
    ``Option.getD_some, ``Option.isSome_some, ``String.reduceEq, ``decide_eq_true_eq, ``Lynx.Term.atom.injEq,
    ``Lynx.Concurrent.Always.ownAfter, ``Lynx.Concurrent.Event.own, ``beq_self_eq_true, ``Request.isPersistentAwait,
    ``Bool.not_false, ``Bool.and_self, ``ite_true, ``ite_false, ``List.reverse_singleton, ``List.singleton_append]

/-- How patterns read maps: the keys a pattern names, looked up in a map
written out or updated, and how maps written out are updated. -/
private meta def mapPatterns : List Name :=
  [``Lynx.Term.getMapKeys_map, ``Lynx.Term.mapLookup_mapPut, ``Lynx.Term.mapLookup_cons, ``Lynx.Term.mapLookup_nil,
    ``Lynx.Term.mapPut_cons_same, ``Lynx.Term.mapPut_cons_other, ``Lynx.Term.isMember, ``Lynx.Term.equalExact_eq_decide, ``Lynx.Term.compareExact_eq_atom,
    ``Lynx.Term.atom_compareExact_eq, ``Lynx.Term.compareExact_eq_pid, ``Lynx.Term.pid_compareExact_eq,
    ``Option.map_some, ``Option.map_none, ``Erlang.maps.«update/3»]

/-- Erlang's guard built-ins, by their lemmas, or else by their definitions:
comparisons and arithmetic of integers become those of Lean integers, and
other equalities a comparison returning `.eq`. -/
private meta def guards : List Name :=
  [``Erlang.erlang.«==/2_integers», ``Erlang.erlang.«/=/2_integers», ``Erlang.erlang.«=:=/2_integers»,
    ``Erlang.erlang.«=/=/2_integers», ``Erlang.erlang.«</2_integers», ``Erlang.erlang.«=</2_integers»,
    ``Erlang.erlang.«>/2_integers», ``Erlang.erlang.«>=/2_integers», ``Erlang.erlang.«==/2»,
    ``Erlang.erlang.«/=/2», ``Erlang.erlang.«=:=/2», ``Erlang.erlang.«=/=/2», ``Erlang.erlang.«++/2_lists»,
    ``Erlang.erlang.«++/2_list_singleton»,
    ``Lynx.Term.equal_eq_decide, ``Lynx.Term.integer_compare_integer_eq, ``Lynx.Term.integer_compareExact_eq,
    ``Lynx.Term.integer.injEq, ``Int.ofNat_inj,
    ``Erlang.erlang.«+/2_integers», ``Erlang.erlang.«-/2_integers», ``Erlang.erlang.«*/2_integers»,
    ``Erlang.erlang.«-/1_integer», ``Erlang.erlang.«div/2_integers», ``Erlang.erlang.«rem/2_integers»,
    ``Erlang.erlang.«max/2_integers», ``Erlang.erlang.«min/2_integers»,
    ``Erlang.erlang.«length/1_list», ``Erlang.erlang.«length/1», ``Erlang.erlang.«is_list/1_list»,
    ``Erlang.erlang.«is_atom/1», ``Erlang.erlang.«is_integer/1», ``Erlang.erlang.«is_map/1»,
    ``Erlang.erlang.«is_tuple/1», ``Erlang.erlang.«is_pid/1», ``Erlang.erlang.«is_reference/1»,
    ``Erlang.erlang.«is_boolean/1», ``Erlang.erlang.«is_binary/1», ``Erlang.erlang.«is_number/1»,
    ``Erlang.erlang.«is_float/1», ``Erlang.erlang.«is_function/1», ``Erlang.erlang.«hd/1»,
    ``Erlang.erlang.«tl/1», ``Erlang.erlang.«map_size/1», ``Erlang.erlang.«tuple_size/1»,
    ``Erlang.erlang.«is_map_key/2», ``Erlang.erlang.«map_get/2», ``Erlang.erlang.«and/2»,
    ``Erlang.erlang.«or/2», ``Erlang.erlang.«not/1», ``Erlang.erlang.«xor/2»,
    ``Erlang.erlang.«abs/1», ``Erlang.erlang.«element/2», ``Erlang.erlang.«bit_size/1»,
    ``Erlang.erlang.«byte_size/1», ``Erlang.erlang.«size/1», ``Erlang.erlang.«is_bitstring/1»,
    ``Erlang.erlang.«is_function/2», ``Erlang.erlang.«is_port/1», ``Erlang.erlang.«is_record/3»,
    ``Erlang.erlang.«float/1», ``Erlang.erlang.«round/1», ``Erlang.erlang.«trunc/1», ``Erlang.erlang.«ceil/1»,
    ``Erlang.erlang.«floor/1», ``Erlang.erlang.«node/0», ``Erlang.erlang.«node/1», ``Erlang.erlang.«band/2»,
    ``Erlang.erlang.«bor/2», ``Erlang.erlang.«bxor/2», ``Erlang.erlang.«bnot/1», ``Erlang.erlang.«bsl/2»,
    ``Erlang.erlang.«bsr/2», ``Erlang.erlang.«binary_part/2», ``Erlang.erlang.«binary_part/3»]

/-- Erlang's process built-ins, by their definitions, down to the requests
they make, which the tactic then follows. Sends unfold to the cases of their
destination. -/
private meta def processes : List Name :=
  [``Erlang.erlang.«self/0», ``Erlang.erlang.«make_ref/0», `Erlang.erlang.«send/2».eq_def,
    `Lynx.Term.sendElsewhere.eq_def, ``Erlang.erlang.«send/3», ``Erlang.erlang.«spawn/1»,
    ``Erlang.erlang.«spawn_link/1», ``Erlang.erlang.«spawn_monitor/1», ``Erlang.erlang.«spawn_opt/2»,
    ``Erlang.erlang.«monitor/2», ``Erlang.erlang.«monitor/3», ``Erlang.erlang.«demonitor/1»,
    ``Erlang.erlang.«demonitor/2», ``Erlang.erlang.«send_after/3», ``Erlang.erlang.«send_after/4»,
    ``Erlang.erlang.«cancel_timer/1», ``Erlang.erlang.«cancel_timer/2», ``Erlang.erlang.«cancel_timer/1_marked»,
    ``Erlang.erlang.«cancel_timer/2_marked», ``Erlang.erlang.«link/1», ``Erlang.erlang.«unlink/1»,
    ``Erlang.erlang.«exit/2», ``Erlang.erlang.«exit_signal/2», ``Erlang.erlang.«process_flag/2»,
    ``Erlang.erlang.«is_process_alive/1», ``Erlang.erlang.«process_info/2», ``Erlang.erlang.«get/0»,
    ``Erlang.erlang.«get/1», ``Erlang.erlang.«get_keys/0», ``Erlang.erlang.«get_keys/1»,
    ``Erlang.erlang.«put/2», ``Erlang.erlang.«erase/0», ``Erlang.erlang.«erase/1»,
    ``Lynx.Term.timerAbsolute, ``Lynx.Term.sendAfter, ``Lynx.Term.properList?]

/-- The runtime of servers and clients: casts send, a choice of a client,
with `choose/1` or `choices`, waits for its value, and `update/1` records
the client's state. -/
private meta def runtime : List Name :=
  [``Elixir.GenServer.«cast/2», ``Lynx.Servers.GenServer.cast, ``Elixir.Lynx.Client.«__choices__/1»,
    ``Elixir.Lynx.Client.«choose/1», ``Elixir.Lynx.Client.«update/1», ``Lynx.Servers.Client.update,
    ``Lynx.Servers.Client.choices, ``Lynx.Servers.Client.choices.available, ``Lynx.Servers.Client.choose,
    ``Lynx.Servers.Client.domainOf, ``Lynx.Servers.Client.domainOf.elements,
    ``Lynx.Servers.Client.domainOf.integers]

private meta def lemmas : List Name :=
  stepping ++ mapPatterns ++ guards ++ processes ++ runtime

/-- What a case's equations of constructors simplify by, besides the
simplification procedures that tell constructors and literals apart. -/
private meta def learned : List Name :=
  [``List.cons.injEq, ``List.nil_eq, ``Lynx.Term.atom.injEq, ``Lynx.Term.tuple.injEq, ``Array.mk.injEq, ``and_true,
    ``true_and, ``ite_eq_left_iff, ``ite_eq_right_iff, ``imp_false, ``Classical.not_not, ``Option.some.injEq,
    ``Sum.inl.injEq, ``Sum.inr.injEq, ``Except.ok.injEq, ``Lynx.Term.cons.injEq, ``Option.getD_eq_iff,
    ``Option.bind_eq_some_iff, ``and_false, ``false_and, ``or_false, ``false_or]

/-- The hypotheses of a goal other than `before`. -/
private meta def added (goal : MVarId) (before : FVarIdSet) : MetaM (Array LocalDecl) := goal.withContext do
  return (← getLCtx).foldl (init := #[]) fun found decl =>
    if decl.isImplementationDetail || before.contains decl.fvarId then found else found.push decl

/-- Split the conjunctions and existentials among the hypotheses of a goal
other than `before`, as a map pattern matched gives its keys' lookups. -/
private meta partial def splitFacts (before : FVarIdSet) (goal : MVarId) : TacticM (List MVarId) := do
  for decl in ← added goal before do
    let type ← goal.withContext (instantiateMVars decl.type)
    if type.isAppOf ``And || type.isAppOf ``Exists then
      let cases ← goal.cases decl.fvarId
      return ← cases.toList.flatMapM fun found => splitFacts before found.mvarId
  return [goal]

/-- Simplify the hypotheses of a goal other than `before` by what a case's
equations simplify by (`learned`), and split their conjunctions and
existentials, again while splitting adds hypotheses, at most `rounds` times.
The hypotheses are simplified by their ids, as their names may be
inaccessible or shadowed. -/
private meta partial def settle (theorems : SimpTheorems) (before : FVarIdSet) (goal : MVarId) :
    Nat → TacticM (List MVarId)
  | 0 => return [goal]
  | rounds + 1 => do
    let fresh := (← added goal before).map (·.fvarId)
    let goal ← if fresh.isEmpty then pure (some goal) else goal.withContext do
      let context ← Simp.mkContext (simpTheorems := #[theorems]) (congrTheorems := ← getSimpCongrTheorems)
      try
        let (result, _) ← simpGoal goal context #[← Simp.getSimprocs] (simplifyTarget := false)
          (fvarIdsToSimp := fresh)
        pure (result.map (·.2))
      catch _ => pure (some goal)
    let some goal := goal | return []
    let goals ← splitFacts before goal
    if goals == [goal] then return goals
    goals.flatMapM fun goal => settle theorems before goal rounds

/-- Substitute the equations of variables among the hypotheses of a goal
other than `before`, one at a time, as each substitution renews the
hypotheses after it, and whether any was: a variable the case added, or one
of the context it splits in that the case equates with a constructor. -/
private meta def substAdded (before : FVarIdSet) (goal : MVarId) :
    TacticM (MVarId × FVarIdSet × Bool) := do
  let environment ← getEnv
  let constructed := fun (term : Expr) => term.isLit || match term.getAppFn with
    | .const name _ => environment.isConstructor name
    | _ => false
  let mut goal := goal
  let mut before := before
  let mut tried : FVarIdSet := before
  let mut any := false
  repeat
    let mut progressed := false
    for decl in ← added goal tried do
      tried := tried.insert decl.fvarId
      let some (_, left, right) := (← goal.withContext (instantiateMVars decl.type)).eq? | continue
      let substitutable := fun (side other : Expr) =>
        side.isFVar && (!before.contains side.fvarId! || constructed other)
      -- `substCore` substitutes the left side away, or the right one with `symm`.
      let symm ← if substitutable right left then pure true
        else if substitutable left right then pure false
        else continue
      try
        let (renamed, goal') ← goal.withContext (substCore goal decl.fvarId (symm := symm) (tryToSkip := true))
        -- The hypotheses it reintroduces keep whether the case added them.
        let rename := fun (ids : FVarIdSet) => ids.foldl (init := ({} : FVarIdSet)) fun ids id =>
          match renamed.get id with
          | .fvar id' => ids.insert id'
          | _ => ids
        before := rename before
        tried := rename tried
        goal := goal'
        progressed := true
        any := true
        break
      catch _ => pure ()
    if !progressed then break
  return (goal, before, any)

/-- What a split learns of a match, from the hypotheses of a goal other than
`before`: they are simplified and split (`settle`), and their equations of
variables substituted, again while substituting renews them, at most
`rounds` times. -/
private meta partial def learnRounds (theorems : SimpTheorems) (before : FVarIdSet) (goal : MVarId) :
    Nat → TacticM (List MVarId)
  | 0 => return [goal]
  | rounds + 1 => do
    let goals ← settle theorems before goal 3
    goals.flatMapM fun goal => do
      let (goal, before, substituted) ← substAdded before goal
      if substituted then learnRounds theorems before goal rounds else return [goal]

/-- The hypotheses of a goal. -/
private meta def context (goal : MVarId) : MetaM FVarIdSet := goal.withContext do
  return (← getLCtx).foldl (init := {}) fun found decl => found.insert decl.fvarId

/-- A condition of an `if` in a term, which does not depend on what the term binds. -/
private meta def condition? (term : Expr) : Option Expr :=
  let isIf := fun (sub : Expr) => sub.isAppOfArity ``ite 5 || sub.isAppOfArity ``dite 5
  -- An innermost one, whose condition has no `if` of its own.
  (term.find? fun sub => isIf sub && !(sub.getArg! 1).hasLooseBVars &&
    ((sub.getArg! 1).find? isIf).isNone).map (·.getArg! 1)

/-- Run a tactic on one goal, returning the goals it leaves, or `none` when it
fails or changes nothing. -/
private meta def tryOn (goal : MVarId) (tactic : TacticM Unit) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  setGoals [goal]
  try
    tactic
    let goals ← getGoals
    if goals == [goal] then
      saved.restore
      return none
    return some goals
  catch _ =>
    saved.restore
    return none

@[tactic tracedTactic] public meta def evalTraced : Tactic := fun stx => do
  let extra : Array Syntax := if stx[1].isNone then #[] else stx[1][1].getSepArgs
  let byLemmas : Array (TSyntax `term) := if stx[2].isNone then #[] else stx[2][2].getSepArgs.map (⟨·⟩)
  let base ← lemmas.toArray.mapM fun name => `(Lean.Parser.Tactic.simpLemma| $(mkIdent name):term)
  let simpLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := base ++ extra.map (⟨·⟩)
  -- What a split learns of a match: equations of constructors, which it
  -- substitutes, or tells apart.
  let theorems ← learned.foldlM (init := ({} : SimpTheorems)) fun theorems name => theorems.addConst name
  let learn (before : FVarIdSet) : TacticM Unit := do
    let done ← learnRounds theorems before (← getMainGoal) 3
    setGoals done
    evalTactic (← `(tactic| all_goals try contradiction))
  let simplify : TacticM Unit := do
    evalTactic (← `(tactic| simp only [$simpLemmas,*]))
  let mut pending := (← getGoals)
  let mut residual : Array MVarId := #[]
  -- Each step makes progress on a computation, so the bound only stops
  -- code that loops through simplification.
  let mut fuel := 10000
  let mut warned := false
  -- Goals simplification just produced, which it would leave as they are.
  let mut simplified : Std.HashSet MVarId := {}
  while !pending.isEmpty do
    let goal :: rest := pending | break
    pending := rest
    fuel := fuel - 1
    if fuel == 0 then
      if !warned then
        logWarning "lynx_traced ran out of steps: the goals left may be partly stepped through"
        warned := true
      residual := residual.push goal
      continue
    if ← goal.isAssigned then continue
    let some computation ← goal.withContext (judged? goal) | residual := residual.push goal; continue
    let computation ← goal.withContext (whnfR (← instantiateMVars computation))
    let step : Option (TacticM Unit) :=
      if computation.isAppOf `Lynx.Result.ok then
        some do evalTactic (← `(tactic| apply Lynx.Concurrent.Always.Returns.ok))
      else if computation.isAppOf `Lynx.Result.error then
        some do evalTactic (← `(tactic| apply Lynx.Concurrent.Always.Returns.error))
      else if computation.isAppOf `Lynx.Result.get then
        -- The current pid is the process's own, which stays as it is named.
        some do evalTactic (← `(tactic| refine Lynx.Concurrent.Always.Returns.get fun _ same _ => ?_ <;>
          ((try rw [same] at *) <;> try clear same)))
      else if computation.isAppOf `Lynx.Result.send then
        some do evalTactic (← `(tactic| refine Lynx.Concurrent.Always.Returns.send ?_ ?_ ?_))
      else if computation.isAppOf `Lynx.Result.set then
        some do evalTactic (← `(tactic| refine Lynx.Concurrent.Always.Returns.set ?_ ?_))
      else if computation.isAppOf `Lynx.Term.recordEvent then
        -- What a server would record as it sends is settled when the dispatcher
        -- keeps no histories or `ok` allows any state, and left otherwise.
        some do evalTactic (← `(tactic| refine Lynx.Concurrent.Always.recordEvent_returns _ _ ?_ ?_ <;>
          try lynx_unrecorded))
      else if computation.isAppOf `Lynx.Result.receive then
        -- A message received selects a clause, and a timeout goes on with none.
        some do evalTactic (← `(tactic| refine Lynx.Concurrent.Always.Returns.receive ?_
          (fun _ _ _ _ same _ $(mkIdent `lynx_selected):ident => ?_) ?_ ?_ <;>
          ((try rw [same] at *) <;> try clear same)))
      else if computation.isAppOf `Lynx.Result.request then
        -- The continuation goes on after the request's event, or from the
        -- history before it when the request may defer its reply, which a
        -- request answered at once does not. A choice goes on with each value
        -- of its domain.
        let replies := mkIdent `lynx_replies
        let chosen := mkIdent `lynx_chosen
        some do evalTactic (← `(tactic| refine Lynx.Concurrent.Always.Returns.request ?_ ?_ ?_ ?_
          fun _ $(mkIdent `lynx_history):ident $replies:ident same => ?_
          <;> (try ((rcases same with ⟨same, defers⟩ | same) <;> subst $(mkIdent `lynx_history):ident))
          <;> (try (simp only [Lynx.Request.defers, Bool.false_eq_true] at defers))
          <;> (try (simp only [Lynx.Request.replies, List.mem_cons, List.not_mem_nil, or_false] at $replies:ident))
          <;> (try (repeat' (obtain $chosen:ident | $replies:ident := $replies:ident)))
          -- Each value replaces the reply, never a variable of the domain.
          <;> (try (replace $chosen:ident := Eq.symm $chosen:ident; subst $chosen:ident))
          <;> (try (replace $replies:ident := Eq.symm $replies:ident; subst $replies:ident))))
      else none
    -- Pure steps first, then the effect or match at the head.
    if !simplified.contains goal then
      if let some goals ← tryOn goal simplify then
        simplified := goals.foldl (·.insert ·) simplified
        pending := goals ++ pending
        continue
    if let some step := step then
      if let some goals ← tryOn goal step then
        -- Which clause a message selects follows from the patterns it matched.
        let goals ← goals.flatMapM fun found => found.withContext do
          let some selected := (← getLCtx).findFromUserName? `lynx_selected | return [found]
          let before := (← context found).erase selected.fvarId
          let mut cases := [found]
          if let some simplified ← tryOn found (evalTactic (← `(tactic|
              simp only [$simpLemmas,*] at $(mkIdent `lynx_selected):ident))) then cases := simplified
          let mut done := []
          while !cases.isEmpty do
            let case :: rest := cases | break
            cases := rest
            if let some split ← tryOn case (evalTactic (← `(tactic| split at $(mkIdent `lynx_selected):ident))) then
              for found in split do
                if let some learned ← tryOn found (learn before) then cases := cases ++ learned
                else cases := cases ++ [found]
            else done := done ++ [case]
          return done
        -- The obligations of an effect stay, and its continuation goes on.
        for found in goals do
          if (← found.withContext (judged? found)).isSome then pending := pending ++ [found]
          else residual := residual.push found
        continue
    -- A computation it cannot step through is judged by a lemma about it:
    -- the proof's own, then those of calls and replies.
    let defaults : Array (TSyntax `term) := #[
      ← `(Lynx.Concurrent.Always.call_returns ?_ _ _ _ ?_ ?_ ?_),
      ← `(Lynx.Concurrent.Always.reply_returns _ _ _ ?_ ?_ ?_),
      ← `(Lynx.Concurrent.Always.respond_returns _ _ _ ?_ ?_)]
    let mut judged := false
    for lemma in byLemmas ++ defaults do
      let rule ← `(tactic| first
        | refine Lynx.Concurrent.Always.Returns.bind (Lynx.Concurrent.Always.Returns.weaken $lemma (fun _ _ found => found) ?_)
            fun _ _ $(mkIdent `lynx_returned):ident => ?_
        | refine Lynx.Concurrent.Always.Returns.weaken $lemma ?_ ?_)
      if let some goals ← tryOn goal (evalTactic rule) then
        for found in goals do
          if (← found.withContext (judged? found)).isSome then pending := pending ++ [found]
          else residual := residual.push found
        judged := true
        break
    if judged then continue
    -- A condition is split before the matches on what it decides.
    let before ← context goal
    if let some condition := condition? computation then
      if let some goals ← tryOn goal do
          let name ← mkFreshUserName `condition
          let cases ← goal.byCases condition name
          let mut found := []
          for case in [cases.1.mvarId, cases.2.mvarId] do
            setGoals [case]
            evalTactic (← `(tactic| simp only [$(mkIdent name):ident, ↓reduceIte, ↓reduceDIte]))
            found := found ++ (← getGoals)
          setGoals found then
        let mut kept := #[]
        for found in goals do
          if let some learned ← tryOn found (learn before) then kept := kept ++ learned.toArray
          else kept := kept.push found
        pending := kept.toList ++ pending
        continue
    if let some goals ← tryOn goal (evalTactic (← `(tactic| split))) then
      let mut kept := #[]
      for found in goals do
        -- A case whose equations contradict each other is closed.
        if let some learned ← tryOn found (learn before) then kept := kept ++ learned.toArray
        else kept := kept.push found
      pending := kept.toList ++ pending
      continue
    residual := residual.push goal
  -- What the code records or sends that every process may, and requests that
  -- record or send nothing, are settled here.
  let settled ← `(tactic| first
    | trivial
    | (intro _ found; cases found; done)
    | (intro _ _ found; cases found; done)
    | (intro _ _ _ found; cases found; done)
    | (intros; trivial)
    | (simp only [Lynx.Concurrent.Event.own, beq_self_eq_true, Request.isPersistentAwait, Bool.not_false,
        Bool.and_self, ite_true, Lynx.Concurrent.Always.Guarantee.Holds, and_true, Lynx.Concurrent.Always.ownAfter,
        List.reverse_singleton, List.singleton_append]; done))
  -- Obligations of requests are stated as what the guarantee says of their event.
  let normalize ← `(tactic| (intros; simp only [Lynx.Concurrent.Event.own, beq_self_eq_true,
    Request.isPersistentAwait, Bool.not_false, Bool.and_self, ite_true, Lynx.Concurrent.Always.Guarantee.Holds, and_true]))
  let mut left := #[]
  for goal in residual do
    if let some [] ← tryOn goal (evalTactic settled) then continue
    -- What a server would record as it sends (`lynx_unrecorded`).
    if ((← instantiateMVars (← goal.getType)).find? (·.isConstOf ``Lynx.Dispatcher.histories)).isSome then
      if let some [] ← tryOn goal (evalTactic (← `(tactic| lynx_unrecorded))) then continue
    let target ← instantiateMVars (← goal.getType)
    if target.isForall && (target.find? (·.isConstOf `Lynx.Concurrent.Always.Guarantee.Holds)).isSome then
      if let some goals ← tryOn goal (evalTactic normalize) then
        left := left ++ goals.toArray
        continue
    left := left.push goal
  setGoals left.toList

end Lynx.Concurrent
