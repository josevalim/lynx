module

public meta import Lean
public import Lynx.Servers.Traced
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.maps

/-! `lynx_traced`, which steps through code judged by `Lynx.Result.Returns`.

It depends on Lean's elaborator, so it lives with the runner rather than in
`Lynx`, as `lynx_check` does. Proofs import it themselves: the runner's
elaborators import it privately, so translated modules see none of what it
imports. -/

namespace Lynx.Concurrent

open Lean Meta Elab Tactic

/-- Step through code judged by `Lynx.Result.Returns`: evaluate its pure
steps by simplification, with the given lemmas, follow each effect by its
rule, and split on what it matches, until each goal is an obligation of a
step: what `ok` allows a process to receive or record, what the guarantee
says of an event, what the code returns or raises, or a computation the
tactic cannot step through, such as a call of a recursive function, which a
lemma about it handles with `Lynx.Result.Returns.bind`.

    lynx_traced [Elixir.MyServer.«helper/1», found]

Reading the environment binds the current pid to the process judged. After a
split, what the case learned simplifies every hypothesis, and equations of
variables are substituted, so hypotheses may change form. -/
syntax (name := tracedTactic) "lynx_traced" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- The computation a `Lynx.Result.Returns` goal judges, if it is one. -/
private meta def judged? (goal : MVarId) : MetaM (Option Expr) := do
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOf `Lynx.Result.Returns do return none
  return target.getAppArgs.back?

private meta def lemmas : List Name :=
  [``Lynx.Result.ok_bind, ``Lynx.Result.error_bind, ``Lynx.Result.get_bind, ``Lynx.Result.set_bind,
    ``Lynx.Result.send_bind, ``Lynx.Result.request_bind, ``Lynx.Result.receive_bind,
    ``Lynx.Result.schedule_bind, ``Lynx.Result.pure_eq_ok, ``Lynx.Result.ofExcept_ok,
    ``Lynx.Result.ofExcept_error, ``Lynx.Result.guard_eq, ``Lynx.Result.tryWith_ok,
    ``Lynx.Result.tryWith_error, ``Lynx.Term.true, ``Lynx.Term.false, ``Erlang.erlang.«self/0»,
    ``Erlang.erlang.«is_map/1», ``Erlang.erlang.«length/1_list», ``Erlang.erlang.«length/1»,
    ``Erlang.erlang.«==/2», ``Erlang.maps.«update/3»,
    ``Lynx.Term.getMapKeys_map, ``Lynx.Term.mapLookup_mapPut, ``List.mapM_cons, ``List.mapM_nil,
    ``Option.pure_def, ``Option.bind_eq_bind, ``Option.bind_some, ``Option.getD_some, ``Option.isSome_some,
    ``String.reduceEq, ``Lynx.Term.isMember, ``Lynx.Term.equalExact_eq_decide, ``Lynx.Term.compareExact_eq_atom,
    ``decide_eq_true_eq, ``Lynx.Term.atom.injEq, ``Lynx.Result.get_eq, ``Lynx.Result.receiveWith,
    ``Lynx.ReceiveTimeout.ofTerm, ``Lynx.Except.ok_bind, ``Lynx.Except.error_bind,
    ``Lynx.Except.pure_eq_ok, ``Lynx.Except.throw_eq_error, ``Lynx.Result.throw_eq,
    -- The history after a request.
    ``Lynx.Concurrent.ownAfter, ``Lynx.Concurrent.Event.own, ``beq_self_eq_true, ``Request.isPersistentAwait,
    ``Bool.not_false, ``Bool.and_self, ``ite_true, ``List.reverse_singleton, ``List.singleton_append,
    -- Sends unfold to the cases of their destination.
    `Erlang.erlang.«send/2».eq_def, `Lynx.Term.sendElsewhere.eq_def]

/-- Split the conjunctions among a goal's hypotheses. -/
private meta partial def splitAnds (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if (← instantiateMVars decl.type).isAppOf ``And then
      let cases ← goal.cases decl.fvarId
      return ← cases.toList.flatMapM fun found => splitAnds found.mvarId
  return [goal]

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
  let env ← getEnv
  -- `eq_def` equations are made on demand, from the definitions they unfold.
  let known := fun (name : Name) => env.contains name || name.isStr && name.getString! == "eq_def"
  let base ← (lemmas.filter known).toArray.mapM fun name => `(Lean.Parser.Tactic.simpLemma| $(mkIdent name):term)
  let simpLemmas : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := base ++ extra.map (⟨·⟩)
  -- What a split learns of a match: equations of constructors, which it
  -- substitutes, or tells apart.
  let learn : TacticM Unit := do
    evalTactic (← `(tactic| try simp only [List.cons.injEq, List.nil_eq, Term.atom.injEq, Term.tuple.injEq,
      Array.mk.injEq, and_true, true_and, reduceCtorEq, String.reduceEq, ite_eq_left_iff, ite_eq_right_iff,
      imp_false, Classical.not_not, Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq] at *))
    let goals ← (← getGoals).flatMapM splitAnds
    setGoals goals
    evalTactic (← `(tactic| try subst_vars))
    evalTactic (← `(tactic| all_goals try contradiction))
  let simplify : TacticM Unit := do
    evalTactic (← `(tactic| simp only [$simpLemmas,*]))
  let mut pending := (← getGoals)
  let mut residual : Array MVarId := #[]
  -- Each step makes progress on a computation, so the bound only stops
  -- code that loops through simplification.
  let mut fuel := 10000
  let mut warned := false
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
        some do evalTactic (← `(tactic| apply Lynx.Result.Returns.ok))
      else if computation.isAppOf `Lynx.Result.error then
        some do evalTactic (← `(tactic| apply Lynx.Result.Returns.error))
      else if computation.isAppOf `Lynx.Result.get then
        -- The current pid is the process's own, which stays as it is named.
        some do evalTactic (← `(tactic| refine Lynx.Result.Returns.get fun _ same _ => ?_ <;>
          ((try simp only [same] at *) <;> try clear same)))
      else if computation.isAppOf `Lynx.Result.send then
        some do evalTactic (← `(tactic| refine Lynx.Result.Returns.send ?_ ?_ ?_))
      else if computation.isAppOf `Lynx.Result.set then
        some do evalTactic (← `(tactic| refine Lynx.Result.Returns.set ?_ ?_))
      else if computation.isAppOf `Lynx.Result.receive then
        -- A message received selects a clause, and a timeout goes on with none.
        some do evalTactic (← `(tactic| refine Lynx.Result.Returns.receive ?_
          (fun _ _ _ _ same _ $(mkIdent `lynx_selected):ident => ?_) ?_ ?_ <;>
          ((try simp only [same] at *) <;> try clear same)))
      else if computation.isAppOf `Lynx.Result.request then
        -- The continuation goes on from the history before the request, or
        -- after its event.
        some do evalTactic (← `(tactic| refine Lynx.Result.Returns.request ?_ ?_ ?_ ?_
          fun _ $(mkIdent `lynx_history):ident same => ?_
          <;> try ((rcases same with same | same) <;> subst $(mkIdent `lynx_history):ident)))
      else none
    -- Pure steps first, then the effect or match at the head.
    if let some goals ← tryOn goal simplify then
      pending := goals ++ pending
      continue
    if let some step := step then
      if let some goals ← tryOn goal step then
        -- Which clause a message selects follows from the patterns it matched.
        let goals ← goals.flatMapM fun found => found.withContext do
          let some _ := (← getLCtx).findFromUserName? `lynx_selected | return [found]
          let mut cases := [found]
          if let some simplified ← tryOn found (evalTactic (← `(tactic|
              simp only [$simpLemmas,*] at $(mkIdent `lynx_selected):ident))) then cases := simplified
          let mut done := []
          while !cases.isEmpty do
            let case :: rest := cases | break
            cases := rest
            if let some split ← tryOn case (evalTactic (← `(tactic| split at $(mkIdent `lynx_selected):ident))) then
              for found in split do
                if let some learned ← tryOn found learn then cases := cases ++ learned
                else cases := cases ++ [found]
            else done := done ++ [case]
          return done
        -- The obligations of an effect stay, and its continuation goes on.
        for found in goals do
          if (← found.withContext (judged? found)).isSome then pending := pending ++ [found]
          else residual := residual.push found
        continue
    -- A condition is split before the matches on what it decides.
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
          if let some learned ← tryOn found learn then kept := kept ++ learned.toArray
          else kept := kept.push found
        pending := kept.toList ++ pending
        continue
    if let some goals ← tryOn goal (evalTactic (← `(tactic| split))) then
      let mut kept := #[]
      for found in goals do
        -- A case whose equations contradict each other is closed.
        if let some learned ← tryOn found learn then kept := kept ++ learned.toArray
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
        Bool.and_self, ite_true, Lynx.Concurrent.Guarantee.Holds, and_true, Lynx.Concurrent.ownAfter,
        List.reverse_singleton, List.singleton_append]; done))
  -- Obligations of requests are stated as what the guarantee says of their event.
  let normalize ← `(tactic| (intros; simp only [Lynx.Concurrent.Event.own, beq_self_eq_true,
    Request.isPersistentAwait, Bool.not_false, Bool.and_self, ite_true, Lynx.Concurrent.Guarantee.Holds, and_true]))
  let mut left := #[]
  for goal in residual do
    if let some [] ← tryOn goal (evalTactic settled) then continue
    let target ← instantiateMVars (← goal.getType)
    if target.isForall && (target.find? (·.isConstOf `Lynx.Concurrent.Guarantee.Holds)).isSome then
      if let some goals ← tryOn goal (evalTactic normalize) then
        left := left ++ goals.toArray
        continue
    left := left.push goal
  setGoals left.toList

end Lynx.Concurrent
