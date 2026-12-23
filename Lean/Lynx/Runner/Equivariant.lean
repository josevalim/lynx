module

public meta import Lean
public import Lynx.Concurrent.Equivariant

/-! `lynx_injected_equivariant` proves a translated function equivariant
(`Lynx.Concurrent.Equivariant`): run on renamed pids and references, it takes
the renamed steps. Lean cannot derive this from how the code was generated, so
each function gets a proof that follows its code.

The tactic walks the original computation, and never reduces the renamed side
on its own: it rebuilds it from the original by replacing each variable with its
renaming (`sigma`), which the kernel checks is the renamed side reduced the same
way. Binds, guards, handlers and the translation's fall-through combinator are
related by the combinator lemmas. A call is related by its callee's lemma,
`f.equivariant`, or by the hypothesis of a function proven in the same mutual
block. A match is related arm by arm: each arm once against its renamed arm,
then the compiled matcher is unfolded with the arms as variables, splitting the
original side's stuck majors, so no arm is walked once per failing branch.
Discriminants and majors that are computed, as by `Lynx.Term.getMapKeys`, are
related through their callee's lemma and generalized on both sides first.

Statements: a function `f` returning `Result` is equivariant when
`Rel ρ owner (f d x ...) (f d (x.rename ρ) ...)` for every dispatcher `d` that is
equivariant (`Lynx.Dispatcher.Equivariant`), one returning `Except` when
`XRel ρ (f x ...) (f (x.rename ρ) ...)`, and one returning terms when
`f (x.rename ρ) ... = (f x ...).rename ρ`. Lists of terms are renamed with
`Lynx.Term.renameList`, and arrays with `Lynx.Concurrent.Equivariant.renameArray`. -/

namespace Lynx.Equivariance

open Lean Meta Elab Tactic

section Walk

/-- The variables the renamed side has in place of the original side's, where
their type does not say how they are renamed: the fall-through continuations,
the arms of matches, and the numbers of pids and references. -/
structure Walk where
  pairs : IO.Ref (Array (FVarId × Expr))
  /-- Whether the function being proven recurses, so that its arms stay in place
  for its termination proof to see how recursive calls' arguments came from the
  match. -/
  recursive : Bool

abbrev WalkM := ReaderT Walk MetaM

private meta def isRel (e : Expr) : Bool := e.isAppOfArity ``Lynx.Concurrent.Equivariant.Rel 6

private meta def isTRel (e : Expr) : Bool := e.isAppOfArity ``Lynx.Concurrent.Equivariant.TRel 5

/-- The two sides of a goal `Rel ρ owner L R`, `XRel ρ L R` or `TRel ρ L R`. -/
private meta def relParts? (e : Expr) : Option (Expr × Expr) :=
  if isRel e then some (e.getArg! 4, e.getArg! 5)
  else if e.isAppOfArity ``Lynx.Concurrent.Equivariant.XRel 5 || isTRel e then some (e.getArg! 3, e.getArg! 4)
  else none

/-- The renaming of a goal. -/
private meta def rhoOf (e : Expr) : Expr := e.getArg! 2

/-- The process of an effectful goal. -/
private meta def ownerOf? (e : Expr) : Option Expr := if isRel e then some (e.getArg! 3) else none

private meta def setParts (e L R : Expr) : Expr :=
  if isRel e then mkAppN e.getAppFn (e.getAppArgs.set! 4 L |>.set! 5 R)
  else mkAppN e.getAppFn (e.getAppArgs.set! 3 L |>.set! 4 R)

private meta def isSparse (name : Name) : Bool := match name with
  | .str _ s => s.startsWith "_sparseCasesOn" | _ => false

private meta def isCast (name : Name) : Bool :=
  name == ``Eq.ndrec_symm || name == ``Eq.ndrec || name == ``Eq.mpr || name == ``Eq.mp || name == ``cast

/-- The major premise a recursor or `casesOn` application is stuck on. -/
private meta def majorOf? (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let .const name _ := e.getAppFn | return none
  let args := e.getAppArgs
  match (← getEnv).find? name with
  | some (.recInfo info) =>
    let idx := info.getMajorIdx
    return if h : idx < args.size then some (idx, args[idx]) else none
  | _ =>
    if isCasesOnRecursor (← getEnv) name then
      let .str indName _ := name | return none
      let ind ← getConstInfoInduct indName
      let idx := ind.numParams + 1 + ind.numIndices
      return if h : idx < args.size then some (idx, args[idx]) else none
    else return none

/-- The translation's fall-through combinator, `fun {α} body next => body next`,
applied. -/
private meta def isFallthrough (e : Expr) : Bool :=
  e.getAppNumArgs == 3 && match e.getAppFn with
    | .lam _ (.sort _) (.lam _ _ (.lam _ _ (.app (.bvar 1) (.bvar 0)) _) _) _ => true
    | _ => false

/-- Reduce the head by beta, zeta and iota steps, stopping at the fall-through
combinator, which `whnfCore` would reduce, copying the code it falls through to
into each failing arm. -/
private meta partial def headReduce (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .letE _ _ value body _ := e then return ← headReduce (body.instantiate1 value)
  if e.getAppFn.isLambda then
    if isFallthrough e then return e
    let .lam _ _ body _ := e.getAppFn | return e
    let args := e.getAppArgs
    return ← headReduce (mkAppN (body.instantiate1 args[0]!) args[1:])
  if let .proj .. := e.getAppFn then
    if let some e' ← reduceProj? e.getAppFn then return ← headReduce (mkAppN e' e.getAppArgs)
    return e
  if let some e' ← reduceRecMatcher? e then
    if e'.getAppFn.isConst || e'.getAppFn.isLambda || e'.isLet then return ← headReduce e'
  return e

/-- Reduce a match on the original side: unfold its matcher, `casesOn` and
casts, and reduce majors that became constructors. A match in an arm is left
for its own step, which relates its discriminants first. -/
private meta partial def reduceSide (e : Expr) (top := true) : MetaM Expr := do
  let e ← headReduce e
  let .const name levels := e.getAppFn | return e
  if (top && (← isMatcher name)) || isCasesOnRecursor (← getEnv) name || isSparse name || isCast name then
    if let some (.defnInfo info) := (← getEnv).find? name then
      let value ← instantiateValueLevelParams (.defnInfo info) levels
      return ← reduceSide (value.beta e.getAppArgs) false
  match ← majorOf? e with
  | some (idx, major) =>
    let major' ← whnfR major
    if major' == major then return e
    let e' := mkAppN e.getAppFn (e.getAppArgs.set! idx major')
    if major'.getAppFn.isConst && (← isConstructorApp major') then reduceSide e' false else return e'
  | none => return e

/-- The renaming of a value of a type, when the type says how. -/
private meta def renamerFor? (ρ type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  if type.isConstOf ``Lynx.Term then return some (← mkAppM ``Lynx.Term.rename #[ρ])
  if type.isConstOf ``Lynx.Exception then return some (← mkAppM ``Lynx.Concurrent.Kernel.Renaming.exception #[ρ])
  if type.isAppOfArity ``List 1 then
    let elem ← whnfR type.appArg!
    if elem.isConstOf ``Lynx.Term then return some (← mkAppM ``Lynx.Term.renameList #[ρ])
    if elem.isAppOfArity ``Prod 2 then
      if (← whnfR elem.appFn!.appArg!).isConstOf ``Lynx.Term && (← whnfR elem.appArg!).isConstOf ``Lynx.Term then
        return some (← mkAppM ``Lynx.Term.renameEntries #[ρ])
  if type.isAppOfArity ``Array 1 then
    if (← whnfR type.appArg!).isConstOf ``Lynx.Term then
      return some (← mkAppM ``Lynx.Concurrent.Equivariant.renameArray #[ρ])
  if type.isAppOfArity ``Option 1 then
    if (← whnfR type.appArg!).isConstOf ``Lynx.Term then
      return some (mkApp2 (mkConst ``Option.map [0, 0]) (mkConst ``Lynx.Term) (mkConst ``Lynx.Term) |>.app
        (← mkAppM ``Lynx.Term.rename #[ρ]))
  -- Other values renaming applies to, as pairs.
  if (← whnfR (← inferType type)).isSort then
    let cls := mkApp (mkConst ``Lynx.Concurrent.Equivariant.Renames) type
    if let some inst ← (synthInstance? cls : MetaM _) then
      return some (mkApp3 (mkConst ``Lynx.Concurrent.Equivariant.Renames.rename) type inst ρ)
  return none

/-- The renamed side of an original computation: each variable replaced by its
renaming, as recorded or by its type. -/
private meta def sigma (ρ : Expr) (e : Expr) (owner? : Option Expr := none) : WalkM Expr := do
  let fvars := (collectFVars {} e).fvarIds
  let pairs ← (← read).pairs.get
  let mut source := #[]
  let mut target := #[]
  for f in fvars do
    if let some (_, v) := pairs.find? (·.1 == f) then
      source := source.push (.fvar f); target := target.push v; continue
    if let some renamer ← renamerFor? ρ (← f.getType) then
      source := source.push (.fvar f); target := target.push (mkApp renamer (.fvar f))
    else if let some owner := owner? then
      if (← whnfR (← f.getType)).isConstOf ``Lynx.Environment then
        source := source.push (.fvar f)
        target := target.push (mkApp3 (mkConst ``Lynx.Concurrent.Kernel.Renaming.envOf) ρ owner (.fvar f))
  return e.replaceFVars source target

/-- Reduce the head by beta steps, stopping at the fall-through combinator, as
`headReduce` does. -/
private meta partial def norm (e : Expr) : Expr :=
  let e' := e.consumeMData
  let e' := if isFallthrough e' then e' else e'.headBeta
  if e' == e then e else norm e'

/-- The variables a constructor of `arity` fields takes first in an expression. -/
private meta partial def appsOf (ctor : Name) (arity : Nat) (e : Expr) : Array Expr :=
  let here := if e.isAppOfArity ctor arity && (e.getArg! 0).isFVar then #[e.getArg! 0] else #[]
  match e with
  | .app f a => here ++ appsOf ctor arity f ++ appsOf ctor arity a
  | .lam _ t b _ | .forallE _ t b _ => appsOf ctor arity t ++ appsOf ctor arity b
  | .letE _ t v b _ => appsOf ctor arity t ++ appsOf ctor arity v ++ appsOf ctor arity b
  | .mdata _ b => appsOf ctor arity b
  | .proj _ _ b => appsOf ctor arity b
  | _ => here

/-- The structure variable a field comes from, through projections. -/
private meta partial def structuralRoot? : Expr → Option FVarId
  | .fvar f => some f
  | .proj _ _ e => structuralRoot? e
  | .app (.app (.const ``Array.toList _) _) e => structuralRoot? e
  | .app (.const ``ByteArray.data _) e => structuralRoot? e
  | .app (.app (.app (.const ``Prod.fst _) _) _) e => structuralRoot? e
  | .app (.app (.app (.const ``Prod.snd _) _) _) e => structuralRoot? e
  | _ => none

/-- Record how the renamed side names a variable. -/
private meta def pair (f : FVarId) (renamed : Expr) : WalkM Unit := do
  (← read).pairs.modify (·.push (f, renamed))

/-- Pair the variables a split renews, as the recursive references whose types
mention the split variable, as their originals were. -/
private meta def renew (subst : FVarSubst) : WalkM Unit := do
  for (f, renamed) in ← (← read).pairs.get do
    let f' := subst.apply (.fvar f)
    if f'.isFVar && f'.fvarId! != f then pair f'.fvarId! (subst.apply renamed)

/-- Replace the goal by one relating a reduced original side to its renaming,
which the kernel checks is the renamed side reduced the same way. -/
private meta def advance (g : MVarId) (tgt L' : Expr) : WalkM MVarId := g.withContext do
  let R' ← sigma (rhoOf tgt) L' (ownerOf? tgt)
  g.replaceTargetDefEq (setParts tgt L' R')

/-- The original side of a lemma's conclusion: the computation of a relation,
or the renamed term of an equation `… = renamer (f …)`. -/
private meta def originalOf? (conclusion : Expr) : Option Expr :=
  if let some (L, _) := relParts? conclusion then some L
  else if let some (_, _, rhs) := conclusion.eq? then (if rhs.isApp then some rhs.appArg! else none)
  else none

/-- A callee's lemma: `f.equivariant`, or the hypothesis of a function of the
same mutual block. -/
private meta def lemmaFor? (name : Name) : MetaM (Option Expr) := do
  let lemma := name ++ `equivariant
  if (← getEnv).contains lemma then return some (← mkConstWithFreshMVarLevels lemma)
  -- A theorem of the mutual block being proven, as its recursive reference:
  -- a hypothesis about the same function.
  for decl in ← getLCtx do
    -- Recursive references are auxiliary declarations.
    unless decl.type.isForall do continue
    let about ← forallTelescopeReducing decl.type fun _ conclusion =>
      pure ((originalOf? conclusion).map (·.getAppFn.constName?))
    if about == some (some name) then return some decl.toExpr
  return none

/-- Helpers of Lean's library that translated code and built-ins use, unfolded
where they appear. -/
private meta def helpers : List Name :=
  [``Function.comp, ``id, ``Lynx.Result.receiveWith, ``Lynx.Except.orElse, ``Lynx.Except.andAlso, ``Lynx.Result.orElse,
    ``Lynx.Result.andAlso, `Lynx.Term.Bitstring.extract]

/-- The steps of computations in `Option`, each with its lemma relating it to
the step on renamed values. -/
private meta def optionCombinators : List (Name × Name) :=
  [(``Bind.bind, ``Lynx.Concurrent.Equivariant.t_option_bind),
    (``Option.bind, ``Lynx.Concurrent.Equivariant.t_option_bind'),
    (``Option.some, ``Lynx.Concurrent.Equivariant.t_some), (``Pure.pure, ``Lynx.Concurrent.Equivariant.t_option_pure)]

/-- What renaming keeps, by which the tactic rewrites renamed conditions,
lookups and constructors. -/
meta def lemmas : MetaM SimpTheorems := do
  let names := [``Lynx.Term.fuel_rename, ``Lynx.Term.equalExact_rename, ``Lynx.Term.equal_rename,
    ``Lynx.Term.nesting_rename, ``Lynx.Concurrent.Equivariant.hasPidOrRef_rename,
    ``Lynx.Concurrent.Equivariant.find?_renameEntries, ``Lynx.Concurrent.Equivariant.filter_renameEntries,
    ``Lynx.Concurrent.Equivariant.mapLookup_rename, ``Lynx.Concurrent.Equivariant.mapLookup_rename_atom,
    ``Lynx.Concurrent.Equivariant.request_choose, ``Lynx.Concurrent.Equivariant.envOf_currentPid,
    ``Lynx.Concurrent.Kernel.Renaming.name_pidEq, ``Lynx.Concurrent.Kernel.Renaming.ref_pidEq,
    ``Lynx.Concurrent.Equivariant.mapPut_rename,
    ``Lynx.Concurrent.Equivariant.mapPutAll_rename, ``Lynx.Concurrent.Equivariant.renameEntries_reverse,
    ``Lynx.Concurrent.Equivariant.getMapKeys_rename, ``Lynx.Concurrent.Equivariant.isMember_rename,
    ``Lynx.Concurrent.Equivariant.list_rename, ``Lynx.Concurrent.Equivariant.properList?_rename,
    ``Lynx.Term.rename_map, ``Lynx.Term.rename_tuple, ``Lynx.Term.rename_cons, ``Lynx.Term.rename_atom,
    ``Lynx.Term.rename_integer, ``Lynx.Term.rename_nil, ``Lynx.Term.rename_float, ``Lynx.Term.rename_bitstring,
    ``Lynx.Term.rename_function, ``Lynx.Term.renameList_cons, ``Lynx.Term.renameList_nil,
    ``Lynx.Term.renameEntries_cons, ``Lynx.Term.renameEntries_nil, ``Option.isSome_map, ``Option.map_map,
    ``Option.map_some, ``Option.map_none, ``Function.comp_def, ``eq_self, ``Option.bind_map,
    ``Lynx.Concurrent.Equivariant.demonitorOptions_rename, ``Lynx.Concurrent.Equivariant.sendOptions_rename,
    ``Lynx.Concurrent.Equivariant.cancelOptions_rename, ``Lynx.Concurrent.Equivariant.timerAbsolute_rename,
    ``Lynx.Concurrent.Equivariant.classTerm_rename, ``Lynx.Concurrent.Equivariant.reason_rename,
    ``Lynx.Concurrent.Equivariant.withReason_rename,
    ``Lynx.Concurrent.Equivariant.rename_term, ``Lynx.Concurrent.Equivariant.rename_exception,
    ``Lynx.Concurrent.Equivariant.rename_pair, ``Lynx.Term.rename_inj, ``Prod.mk.injEq, ``and_self,
    ``Lynx.Concurrent.Equivariant.rename_option, ``Lynx.Concurrent.Equivariant.renameArray_size,
    ``Lynx.Concurrent.Equivariant.rename_pair_fun, ``Lynx.Concurrent.Equivariant.rename_term_fun,
    ``Lynx.Concurrent.Equivariant.rename_terms_fun, ``Lynx.Concurrent.Equivariant.rename_entries,
    ``Lynx.Concurrent.Equivariant.rename_entries_fun,
    ``Lynx.Concurrent.Equivariant.rename_bool, ``Lynx.Concurrent.Equivariant.rename_bool_fun,
    ``Lynx.Concurrent.Equivariant.rename_nat, ``Lynx.Concurrent.Equivariant.rename_nat_fun,
    ``Lynx.Concurrent.Equivariant.rename_int, ``Lynx.Concurrent.Equivariant.rename_int_fun,
    ``Lynx.Concurrent.Equivariant.rename_uint8, ``Lynx.Concurrent.Equivariant.rename_uint8_fun,
    ``Lynx.Concurrent.Equivariant.rename_byteArray, ``Lynx.Concurrent.Equivariant.rename_byteArray_fun,
    ``Lynx.Concurrent.Equivariant.rename_bytes, ``Lynx.Concurrent.Equivariant.rename_bytes_fun,
    ``Lynx.Concurrent.Equivariant.rename_byteLists, ``Lynx.Concurrent.Equivariant.rename_byteLists_fun,
    ``Option.map_id_fun, ``Option.map_id', ``id_eq, ``Lynx.Concurrent.Equivariant.length_renameList,
    ``List.size_toArray, ``Lynx.Concurrent.Equivariant.renameList_replicate,
    ``Lynx.Concurrent.Equivariant.renameList_set, ``Array.toList_replicate, ``Array.toList_set,
    ``Sum.map_inl, ``Sum.map_inr, ``Lynx.Concurrent.Equivariant.toOption_rex,
    ``Lynx.Concurrent.Equivariant.rename_finiteFloat, ``Lynx.Concurrent.Equivariant.rename_finiteFloat_fun]
  let mut thms : SimpTheorems := {}
  for name in names do thms ← thms.addConst name
  return thms

/-- The lemmas `f renamed = renamer (f original)` of the functions an
expression calls, and the hypotheses of the same form recursive calls have, as
rewrite rules. -/
private meta def callLemmas (e : Expr) : MetaM SimpTheorems := do
  let mut thms : SimpTheorems := {}
  let ctx ← Simp.mkContext (simpTheorems := #[← lemmas]) (congrTheorems := ← getSimpCongrTheorems)
  /- A lemma as an equation, relations of pure computations (`XRel`) being
  ones, in simp normal form, as simp normalizes the calls it rewrites first.
  A call whose arguments renaming leaves alone does not mention the renaming,
  so its lemma rewrites the other way, the call's renaming to the call. -/
  let asEquation? (proof : Expr) : MetaM (Option (Expr × Bool)) := do
    forallTelescopeReducing (← inferType proof) fun xs conclusion => do
      let conclusion ← whnfR conclusion
      unless conclusion.isEq do return none
      let (result, _) ← simp conclusion ctx
      -- Simp closes a statement whose sides agree once normalized.
      let some (_, lhs, _) := result.expr.eq? | return none
      -- Applied to its arguments, so that a recursive call stays one.
      let applied := mkAppN proof xs
      let applied ← match result.proof? with
        | some eq => mkEqMP eq applied
        | none => mkExpectedTypeHint applied result.expr
      let renamings ← xs.filterM fun x => return (← whnfR (← inferType x)).isConstOf ``Lynx.Concurrent.Kernel.Renaming
      let inverted := !renamings.any fun ρ => lhs.containsFVar ρ.fvarId!
      return some (← mkLambdaFVars xs applied, inverted)
  for name in e.getUsedConstants do
    let lemma := name ++ `equivariant
    unless (← getEnv).contains lemma do continue
    let proof ← mkConstWithLevelParams lemma
    let some (proof, inv) ← asEquation? proof | continue
    thms ← thms.add (.decl lemma (inv := inv)) ((← getConstInfo lemma).levelParams.toArray) proof (inv := inv)
  for decl in ← getLCtx do
    if !decl.isAuxDecl || !decl.type.isForall then continue
    if let some (proof, inv) ← asEquation? decl.toExpr then
      thms ← thms.add (.fvar decl.fvarId) #[] proof (inv := inv)
  return thms

mutual

/-- Apply a lemma to a goal: its arguments by matching its conclusion's
original side, its dispatcher hypotheses and others that are not relations
from the context, and its other hypotheses by walking them. -/
private meta partial def applyLemma (g : MVarId) (lemma : Expr) (original : Expr) : WalkM Bool := g.withContext do
  let (mvars, _, conclusion) ← forallMetaTelescopeReducing (← inferType lemma)
  let some lemmaOriginal := originalOf? conclusion | return false
  unless ← isDefEq lemmaOriginal original do return false
  let tgt ← instantiateMVars (← g.getType)
  unless ← withTransparency .default (isDefEq conclusion tgt) do return false
  for m in mvars do
    let m := m.mvarId!
    if ← m.isAssigned then continue
    let type ← instantiateMVars (← m.getType)
    if type.isAppOf ``Lynx.Dispatcher.Equivariant then
      let mut found := false
      for decl in ← getLCtx do
        if ← isDefEq decl.type type then m.assign decl.toExpr; found := true; break
      -- The dispatcher one call depth down, from the one it came from.
      unless found do
        let inner := type.appArg!
        for decl in ← getLCtx do
          unless decl.type.isAppOf ``Lynx.Dispatcher.Equivariant do continue
          let candidate? ← (observing? (do
            let same ← mkEqRefl (← mkAppM ``Option.some #[inner])
            mkAppM ``Lynx.Dispatcher.Equivariant.inner_of #[decl.toExpr, same]) : MetaM _)
          if let some candidate := candidate? then
            if ← isDefEq (← inferType candidate) type then m.assign candidate; found := true; break
      unless found do throwError "lynx_injected_equivariant: no equivariant dispatcher for{indentExpr type}"
    else
      -- A hypothesis the context has, as that a library function's callbacks
      -- are equivariant, or one to prove by walking it.
      let mut found := false
      if !(relParts? type).isSome && !type.hasExprMVar then
        for decl in ← getLCtx do
          if decl.isImplementationDetail then continue
          if ← isDefEq decl.type type then m.assign decl.toExpr; found := true; break
      unless found do
        -- The callbacks of a server started in translated code.
        if type.isAppOf `Lynx.Servers.GenServer.Callbacks.Equivariant then
          callbacks m
        else walk m
  g.assign (mkAppN lemma mvars)
  return true

/-- Prove callbacks given as a record related to their renamings, each
conjunct `∀ f, field = some f → P f` through `Holds` of the field
(`Lynx.Concurrent.Equivariant.Holds`), which reduces to `True` when the record
does not give the callback, and otherwise to the callback's statement, which is
walked, and each conjunct `∀ f ∈ field, P f` through `HoldsAll` of the field
(`Lynx.Concurrent.Equivariant.HoldsAll`), which reduces to the statement of
each function the record gives. -/
private meta partial def callbacks (g : MVarId) : WalkM Unit := g.withContext do
  let type ← whnfD (← instantiateMVars (← g.getType))
  if type.isAppOfArity ``And 2 then
    for g in ← g.apply (mkConst ``And.intro) do callbacks g
  else if type.isConstOf ``True then
    g.assign (mkConst ``True.intro)
  else
    let cannot : WalkM Unit := throwError "lynx_injected_equivariant: cannot prove callbacks{indentExpr type}"
    let lemma ← mkConstWithFreshMVarLevels ``Lynx.Concurrent.Equivariant.forall_of_holds
    if let some gs ← (observing? (g.apply lemma) : MetaM _) then
      let some g := gs.head? | cannot
      let held ← whnfD (← instantiateMVars (← g.getType))
      if held.isConstOf ``True then
        g.assign (mkConst ``True.intro)
      else if held.isForall then
        walk (← g.change held)
      else
        throwError "lynx_injected_equivariant: callbacks that are not given as a record{indentExpr held}"
      return
    let lemma ← mkConstWithFreshMVarLevels ``Lynx.Concurrent.Equivariant.forall_mem_of_holdsAll
    let some gs ← (observing? (g.apply lemma) : MetaM _) | cannot
    let some g := gs.head? | cannot
    let rec each (g : MVarId) : WalkM Unit := do
      let held ← whnfD (← instantiateMVars (← g.getType))
      if held.isAppOfArity ``And 2 then
        for g in ← g.apply (mkConst ``And.intro) do each g
      else if held.isConstOf ``True then
        g.assign (mkConst ``True.intro)
      else if held.isForall then
        walk (← g.change held)
      else
        throwError "lynx_injected_equivariant: callbacks that are not given as a record{indentExpr held}"
    each g

/-- Close `a' = renamer a` by a pure call's lemma, or by unfolding. -/
private meta partial def relateEq (g : MVarId) : WalkM Unit := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := tgt.eq? | throwError "lynx_injected_equivariant: not an equation{indentExpr tgt}"
  if ← withTransparency .default (isDefEq lhs rhs) then
    g.assign (← mkEqRefl lhs); return
  -- A constructed term: its renaming is the constructor's on renamed fields.
  if rhs.isAppOfArity ``Lynx.Term.rename 2 && lhs.getAppFn.isConst && lhs.getAppFn == rhs.appArg!.getAppFn then
    let original := rhs.appArg!
    let ρ := rhs.getArg! 0
    let fieldRenamer? : Option Name := match original.getAppFn.constName? with
      | some ``Lynx.Term.map => some ``Lynx.Term.renameEntries
      | some ``Lynx.Term.cons => some ``Lynx.Term.rename
      | _ => none
    if let some renamer := fieldRenamer? then
      let fields := original.getAppArgs
      let fields' := lhs.getAppArgs
      let mut proofs := #[]
      for (f, f') in fields.zip fields' do
        let goal ← mkFreshExprMVar (← mkEq f' (mkApp2 (mkConst renamer) ρ f))
        relateEq goal.mvarId!
        proofs := proofs.push goal
      -- The kernel checks the constructor's renaming unfolds to it.
      let mut proof ← mkEqRefl lhs.getAppFn
      for p in proofs do proof ← mkCongr proof p
      g.assign proof
      return
  if rhs.isApp then
    let original := rhs.appArg!.headBeta
    if let .const name _ := original.getAppFn then
      if let some lemma ← lemmaFor? name then
        if ← applyLemma g lemma original then return
  -- Rewrite renamed lookups and constructors to their originals' renamings,
  -- and calls on renamed arguments by their lemmas.
  let ctx ← Simp.mkContext (simpTheorems := #[← lemmas, ← callLemmas tgt]) (congrTheorems := ← getSimpCongrTheorems)
  let (rest, _) ← simpTarget g ctx
  let some g := rest | return
  -- Library terms, as the lists a server builds, by their `@[simp]` renaming
  -- lemmas, and exceptions by their renaming.
  let thms ← (← getSimpTheorems).addDeclToUnfold ``Lynx.Concurrent.Kernel.Renaming.exception
  let thms ← thms.addDeclToUnfold ``Lynx.Concurrent.Kernel.Renaming.request
  let ctx ← Simp.mkContext (simpTheorems := #[thms, ← lemmas]) (congrTheorems := ← getSimpCongrTheorems)
  if let (none, _) ← simpTarget g ctx then return
  throwError "lynx_injected_equivariant: cannot relate{indentExpr tgt}"

/-- Relate a computation to its run on renamed arguments. -/
private meta partial def walk (g : MVarId) : WalkM Unit := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  -- The conditions of guards preprocessed for well-founded recursion, on
  -- related computations.
  if let some (type, lhs, _) := tgt.eq? then
    if type.isProp then
      let condition? : Option Name :=
        if lhs.isAppOfArity ``Eq 3 && (lhs.getArg! 1).isAppOfArity ``Lynx.Except.isExhausted 2 then
          some ``Lynx.Concurrent.Equivariant.isExhausted_xrel
        else if lhs.isAppOfArity ``Eq 3 && (lhs.getArg! 1).isAppOfArity ``Lynx.Except.guardPassed 1 then
          some ``Lynx.Concurrent.Equivariant.guardPassed_xrel
        else none
      if let some lemma := condition? then
        if let some gs ← (observing? (g.apply (← mkConstWithFreshMVarLevels lemma)) : MetaM _) then
          for g in gs do
            unless ← g.isAssigned do walk g
          return
  if let some (type, lhs, rhs) := tgt.eq? then
    -- A computed term that branches: relate it as a value.
    -- Terms renamed through the class, renamed directly.
    if (← whnfR type).isConstOf ``Lynx.Term && rhs.isAppOfArity ``Lynx.Concurrent.Equivariant.Renames.rename 4 then
      let rhs' := mkApp2 (mkConst ``Lynx.Term.rename) (rhs.getArg! 2) rhs.appArg!
      return ← walk (← g.replaceTargetDefEq (← mkEq lhs rhs'))
    -- Other values that branch, as a selector's choice, or that are computed
    -- in steps, as options by `do`, related as values.
    let renamed? : Option Expr :=
      if rhs.isAppOfArity ``Lynx.Concurrent.Equivariant.Renames.rename 4 then some (rhs.getArg! 2)
      -- Options of terms, renamed by `Option.map`.
      else if rhs.isAppOfArity ``Option.map 4 && (rhs.getArg! 2).isAppOfArity ``Lynx.Term.rename 1 then
        some (rhs.getArg! 2).appArg!
      else none
    if let some ρ := renamed? then
      let original ← headReduce rhs.appArg!
      if let .const name _ := original.getAppFn then
        let optionStep := optionCombinators.any (·.1 == name) && (← whnfR type).isAppOf ``Option
        if optionStep || (← isMatcher name) || name == ``ite || name == ``dite then
          let trel ← mkAppM ``Lynx.Concurrent.Equivariant.TRel #[ρ, original, ← headReduce lhs]
          return ← walk (← g.replaceTargetDefEq trel)
    if (← whnfR type).isConstOf ``Lynx.Term && rhs.isAppOfArity ``Lynx.Term.rename 2 then
      let original := rhs.appArg!
      let .const name _ := original.getAppFn | return ← relateEq g
      if (← isMatcher name) || name == ``ite || name == ``dite then
        let trel ← mkAppM ``Lynx.Concurrent.Equivariant.TRel #[rhs.appFn!.appArg!, original, lhs]
        return ← walk (← g.replaceTargetDefEq trel)
    return ← relateEq g
  if tgt.isForall then
    let (h, g) ← g.intro1
    -- A value matched against a literal: substitute it.
    let g ← g.withContext do
      let type ← whnfR (← h.getType)
      if let some (_, lhs, rhs) := type.eq? then
        if lhs.isFVar || rhs.isFVar then
          if let some g' ← (observing? (subst g h) : MetaM _) then return g'
      return g
    return ← walk g
  -- A side condition the context has, as the renamed environment fitting.
  if tgt.isAppOf ``Lynx.Concurrent.Kernel.Renaming.EnvFits then
    for decl in ← getLCtx do
      if ← isDefEq decl.type tgt then g.assign decl.toExpr; return
    throwError "lynx_injected_equivariant: no hypothesis for{indentExpr tgt}"
  let some (L, R) := relParts? tgt | throwError "lynx_injected_equivariant: not a relation{indentExpr tgt}"
  let L := norm L
  let R := norm R
  -- The fall-through combinator, kept apart so the code it falls through to
  -- is walked once.
  if isFallthrough L && isFallthrough R then
    let rel := isRel tgt
    let f ← mkConstWithFreshMVarLevels
      (if rel then ``Lynx.Concurrent.Equivariant.rel_fallthrough else ``Lynx.Concurrent.Equivariant.x_fallthrough)
    let type ← inferType f
    let names ← forallTelescopeReducing type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName
    let (mvars, _, conclusion) ← forallMetaTelescopeReducing type
    let index (n : Name) : Nat := (names.findIdx? (· == n)).get!
    for (n, v) in [(`body, L.getArg! 1), (`body', R.getArg! 1), (`next, L.getArg! 2), (`next', R.getArg! 2)] do
      mvars[index n]!.mvarId!.assign v
    unless ← isDefEq conclusion tgt do throwError "lynx_injected_equivariant: cannot relate the fall-through{indentExpr tgt}"
    g.assign (mkAppN f mvars)
    let (fvars, gb) ← mvars[index `bodies]!.mvarId!.introN 3
    pair fvars[0]! (.fvar fvars[1]!)
    walk gb
    walk mvars[index `nexts]!.mvarId!
    return
  -- Falling through, or a match arm: its hypothesis relates it.
  -- A value against its own renaming.
  if isTRel tgt && L.isFVar then
    if let some renamer ← renamerFor? (rhoOf tgt) (← inferType L) then
      if ← isDefEq R (mkApp renamer L) then
        g.assign (← mkEqRefl R); return
  if L.getAppFn.isFVar then
    let tgt := setParts tgt L R
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if ← isDefEq decl.type tgt then
        g.assign decl.toExpr; return
    let armL := L.getAppFn
    let some armR := (← (← read).pairs.get).find? (·.1 == armL.fvarId!) |>.map (·.2)
      | throwError "lynx_injected_equivariant: no hypothesis for{indentExpr tgt}"
    for decl in ← getLCtx do
      if decl.isImplementationDetail || !decl.type.isForall then continue
      let conclusion ← forallTelescopeReducing decl.type fun _ body => pure body
      let some (cL, cR) := relParts? conclusion | continue
      unless cL.getAppFn == armL && cR.getAppFn == armR do continue
      -- Pattern variables from the original leaf, proofs from the renamed one.
      let mut values := L.getAppArgs
      for x in R.getAppArgs do
        if ← isProp (← inferType x) then values := values.push x
      g.assign (mkAppN decl.toExpr values)
      return
    throwError "lynx_injected_equivariant: no hypothesis for{indentExpr tgt}"
  -- An unreachable branch.
  if L.isAppOfArity ``False.elim 2 then
    g.assign (← mkFalseElim tgt (L.getArg! 1)); return
  if L.isLet || L.isMData then
    return ← walk (← advance g tgt (← headReduce L))
  if isTRel tgt then
    let .const name _ := L.getAppFn | return ← relateEq (← g.replaceTargetDefEq (← mkEq R (← mkAppM ``Lynx.Concurrent.Equivariant.Renames.rename #[rhoOf tgt, L])))
    -- Options computed in steps, as by `do`, are walked step by step.
    let optionStep := optionCombinators.any (·.1 == name) && (← whnfR (← inferType L)).isAppOf ``Option
    unless optionStep || (← isMatcher name) || name == ``ite || name == ``dite || isSparse name || isCast name ||
        isCasesOnRecursor (← getEnv) name || (match (← getEnv).find? name with | some (.recInfo _) => true | _ => false) do
      return ← relateEq (← g.replaceTargetDefEq (← mkEq R (← mkAppM ``Lynx.Concurrent.Equivariant.Renames.rename #[rhoOf tgt, L])))
  let .const name _ := L.getAppFn | throwError "lynx_injected_equivariant: unexpected{indentExpr L}"
  -- A choice of functions, applied: its arguments pass into each branch.
  if (name == ``dite || name == ``ite) && L.getAppNumArgs > 5 && R.isAppOf name && R.getAppNumArgs == L.getAppNumArgs then
    let lemma := if name == ``dite then ``Lynx.Concurrent.Equivariant.dite_apply
      else ``Lynx.Concurrent.Equivariant.ite_apply
    let push (e : Expr) : MetaM (Expr × Expr) := do
      let mut e := e
      let mut proof ← mkEqRefl e
      while e.getAppNumArgs > 5 do
        let args := e.getAppArgs
        let step ← mkAppM lemma #[args[3]!, args[4]!, args[5]!]
        let pushed := (← inferType step).eq?.get!.2.2
        let pushed := mkAppN pushed (args.extract 6 args.size)
        let stepAll ← (args.extract 6 args.size).foldlM (fun p a => mkCongrFun p a) step
        proof ← mkEqTrans proof stepAll
        e := pushed
      return (e, proof)
    let (L', pL) ← push L
    let (R', pR) ← push R
    let partial_ := mkAppN tgt.getAppFn (tgt.getAppArgs.extract 0 (tgt.getAppNumArgs - 2))
    let eq ← mkCongr (← mkCongrArg partial_ pL) pR
    return ← walk (← g.replaceTargetEq (setParts tgt L' R') eq)
  let combinators : List (Name × Name) := if isRel tgt then
      [(``Bind.bind, ``Lynx.Concurrent.Equivariant.rel_bind), (``Lynx.Result.bind, ``Lynx.Concurrent.Equivariant.rel_bind'),
       (``Pure.pure, ``Lynx.Concurrent.Equivariant.rel_pure), (``Lynx.Result.ok, ``Lynx.Concurrent.Equivariant.rel_ok),
       (``Lynx.Result.error, ``Lynx.Concurrent.Equivariant.rel_error),
       (``Lynx.Result.ofExcept, ``Lynx.Concurrent.Equivariant.rel_ofExcept),
       (``Lynx.Result.guard, ``Lynx.Concurrent.Equivariant.rel_guard),
       (``Lynx.Result.tryWith, ``Lynx.Concurrent.Equivariant.rel_tryWith),
       (``dite, ``Lynx.Concurrent.Equivariant.rel_dite), (``ite, ``Lynx.Concurrent.Equivariant.rel_ite),
       (``Lynx.Result.send, ``Lynx.Concurrent.Equivariant.rel_send),
       (``Lynx.Result.request, ``Lynx.Concurrent.Equivariant.rel_request),
       (``Lynx.Result.get, ``Lynx.Concurrent.Equivariant.rel_get),
       (``Lynx.Result.schedule, ``Lynx.Concurrent.Equivariant.rel_schedule),
       (``Lynx.Result.receive, ``Lynx.Concurrent.Equivariant.rel_receive)]
    else if isTRel tgt then
      [(``dite, ``Lynx.Concurrent.Equivariant.t_dite), (``ite, ``Lynx.Concurrent.Equivariant.t_ite)] ++
        optionCombinators
    else
      [(``Bind.bind, ``Lynx.Concurrent.Equivariant.x_bind), (``Except.bind, ``Lynx.Concurrent.Equivariant.x_bind'),
       (``Pure.pure, ``Lynx.Concurrent.Equivariant.x_pure), (``Except.ok, ``Lynx.Concurrent.Equivariant.x_ok),
       (``Except.error, ``Lynx.Concurrent.Equivariant.x_error),
       (``MonadExcept.throw, ``Lynx.Concurrent.Equivariant.x_throw),
       (``MonadExceptOf.throw, ``Lynx.Concurrent.Equivariant.x_throw'),
       (``Lynx.Except.guard, ``Lynx.Concurrent.Equivariant.x_guard),
       (``Lynx.Except.bindWith, ``Lynx.Concurrent.Equivariant.x_bindWith),
       (``Lynx.Except.tryWith, ``Lynx.Concurrent.Equivariant.x_tryWith),
       (``dite, ``Lynx.Concurrent.Equivariant.x_dite), (``ite, ``Lynx.Concurrent.Equivariant.x_ite),
       (``Option.elim, ``Lynx.Concurrent.Equivariant.x_option_elim)]
  -- Reading the environment: the renamed process reads its renamed one.
  if isRel tgt && name == ``Bind.bind && (L.getArg! 4).isAppOf ``MonadState.get then
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``Lynx.Concurrent.Equivariant.rel_bind_get)
    for g in gs do
      unless ← g.isAssigned do walk g
    return
  if let some (_, lemma) := combinators.find? (·.1 == name) then
    let some gs ← (observing? (g.apply (← mkConstWithFreshMVarLevels lemma)) : MetaM _)
      | -- A step of values renaming does not apply to, as options of characters.
        if isTRel tgt then
          return ← relateEq (← g.replaceTargetDefEq (← mkEq R (← mkAppM ``Lynx.Concurrent.Equivariant.Renames.rename #[rhoOf tgt, L])))
        throwError "lynx_injected_equivariant: {lemma} does not apply to{indentExpr L}"
    for g in gs do
      unless ← g.isAssigned do
        -- A spawned child's PID is renamed as a name.
        if name == ``Lynx.Result.schedule && (← g.getType).isForall && some g == gs.getLast? then
          let (pid, g) ← g.intro1
          pair pid (mkApp2 (mkConst ``Lynx.Concurrent.Kernel.Renaming.name) (rhoOf tgt) (.fvar pid))
          walk g
        else walk g
    return
  if (← isMatcher name) || isSparse name || isCast name || isCasesOnRecursor (← getEnv) name ||
      (match (← getEnv).find? name with | some (.recInfo _) => true | _ => false) then
    return ← matchStep g tgt L R
  if let some lemma ← lemmaFor? name then
    if ← applyLemma g lemma L then return
    throwError "lynx_injected_equivariant: {name}.equivariant does not apply to{indentExpr L}"
  -- A built-in over any monad has a lemma for each monad translated code runs
  -- it in: `equivariantResult` in a process, `equivariantExcept` in pure code.
  let monadic := name ++ (if isRel tgt then `equivariantResult else `equivariantExcept)
  if (← getEnv).contains monadic then
    if ← applyLemma g (← mkConstWithFreshMVarLevels monadic) L then return
    throwError "lynx_injected_equivariant: {monadic} does not apply to{indentExpr L}"
  -- A helper of the language, as `Option.elim`: unfold it.
  if helpers.contains name then
    if let some (.defnInfo info) := (← getEnv).find? name then
      let .const _ levels := L.getAppFn | unreachable!
      let value ← instantiateValueLevelParams (.defnInfo info) levels
      return ← walk (← advance g tgt (value.beta L.getAppArgs))
  throwError "lynx_injected_equivariant: no lemma {name}.equivariant, for{indentExpr L}\n\n\
    Laws over any number of turns relate each function their programs run to its renamings of pids \
    and references. Prove `{name}.equivariant`. A built-in over any monad takes \
    `{name}.equivariantResult` and `{name}.equivariantExcept` instead."

/-- Relate two runs of the same match. Discriminants that are not variables are
first related and generalized on both sides, then each arm is related once to
its renamed arm, and the matcher is unfolded with the arms as variables. -/
private meta partial def matchStep (g : MVarId) (tgt L R : Expr) : WalkM Unit := g.withContext do
  if let some mL ← matchMatcherApp? L then
    if let some mR ← matchMatcherApp? R then
      for i in [0:mL.discrs.size] do
        let d := mL.discrs[i]!
        -- Variables, and constructors the matcher reduces on, need nothing.
        if d.isFVar || (← isConstructorApp d) then continue
        -- A field of a pair or structure: split the variable it comes from.
        if let some f := structuralRoot? d then
          if !(← isProp (← inferType d)) then
            for sg in ← g.cases f do
              renew sg.subst
              walk sg.mvarId
            return
        let type ← inferType d
        let some renamer ← renamerFor? (rhoOf tgt) type | do
          -- A value renaming leaves alone, as options parsed from terms.
          if mR.discrs[i]! == d then continue
          let eqGoal ← mkFreshExprMVar (← mkEq mR.discrs[i]! d)
          relateEq eqGoal.mvarId!
          let motive ← withLocalDeclD `z type fun z =>
            mkLambdaFVars #[z] (setParts tgt L { mR with discrs := mR.discrs.set! i z }.toExpr)
          let g' ← g.replaceTargetEq (setParts tgt L { mR with discrs := mR.discrs.set! i d }.toExpr)
            (← mkCongrArg motive eqGoal)
          let (fvars, g'') ← g'.generalize #[{ expr := d, xName? := `v }]
          pair fvars[0]! (.fvar fvars[0]!)
          return ← walk g''
        let renamed := mkApp renamer d
        let eqGoal ← mkFreshExprMVar (← mkEq mR.discrs[i]! renamed)
        -- A discriminant that branches itself, as a match, is walked.
        walk eqGoal.mvarId!
        -- Every occurrence, as in the proof `match h : d with` passes, so it
        -- stays about the discriminant.
        let Rabs ← kabstract R mR.discrs[i]!
        let motive ← withLocalDeclD `z type fun z =>
          mkLambdaFVars #[z] (setParts tgt L (Rabs.instantiate1 z))
        let g' ← g.replaceTargetEq (setParts tgt L (Rabs.instantiate1 renamed)) (← mkCongrArg motive eqGoal)
        let (_, g'') ← g'.generalize #[{ expr := d, xName? := `v }]
        return ← walk g''
      -- Arms binding the numbers of a pid or reference are left in place, as
      -- splitting the discriminant tells how the renamed side renames them.
      let bindsNames ← mL.alts.anyM fun alt => do
        lambdaTelescope alt fun xs _ => xs.anyM fun x => do
          let type ← whnfR (← inferType x)
          unless type.isAppOfArity ``List 1 do return false
          return (← whnfR type.appArg!).isConstOf ``Nat
      -- A recursive function keeps its arms in place, so its termination
      -- proof sees how each recursive call's arguments came from the match.
      let recursive := (← read).recursive
      -- So do matches on the dispatcher, whose hypothesis then follows the split.
      let onDispatcher ← mL.discrs.anyM fun d => do return (← whnfR (← inferType d)).isConstOf ``Lynx.Dispatcher
      unless mL.alts.all (·.isFVar) || bindsNames || recursive || onDispatcher do
        return ← abstractAlts g tgt mL mR
  let L' ← reduceSide L
  if L' != L then
    let g ← advance g tgt L'
    if L'.getAppFn.isConst then
      if (← majorOf? L').isSome then return ← splitMajor g L'
    return ← walk g
  splitMajor g L

/-- The statement relating an arm to its renamed arm: for all its pattern
variables, and proofs of the renamed side's hypotheses, the two are related.
The numbers of pids and references the patterns bind are renamed as names. -/
private meta partial def armStatement (tgt a a' : Expr) : WalkM Expr := do
  let ρ := rhoOf tgt
  let owner? := ownerOf? tgt
  forallTelescopeReducing (← inferType a) fun xs _ => do
    -- Numbers bound under `Term.pid` or `Term.reference` in the arm's hypotheses.
    let mut names : Array (FVarId × Expr) := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then
        for (ctor, arity, renamer) in [(``Lynx.Term.pid, 1, ``Lynx.Concurrent.Kernel.Renaming.name),
            (``Lynx.Term.reference, 2, ``Lynx.Concurrent.Kernel.Renaming.ref)] do
          for name in appsOf ctor arity ty do
            let f := name.fvarId!
            unless names.any (·.1 == f) do
              names := names.push (f, ← mkAppM renamer #[ρ, name])
    for (f, v) in names do pair f v
    let rec go (i : Nat) (args' : Array Expr) (extra : Array Expr) : WalkM Expr := do
      if h : i < xs.size then
        let x := xs[i]
        let ty ← inferType x
        if ← isProp ty then
          let earlier := (List.range i).filter fun j => extra.contains args'[j]!
          let ty' := (← sigma ρ ty owner?).replaceFVars (earlier.map (xs[·]!)).toArray (earlier.map (args'[·]!)).toArray
          withLocalDeclD `h' ty' fun h' => go (i + 1) (args'.push h') (extra.push h')
        else go (i + 1) (args'.push (← sigma ρ x owner?)) extra
      else
        mkForallFVars (xs ++ extra) (setParts tgt (mkAppN a xs) (mkAppN a' args'))
    go 0 #[] #[]

/-- Relate each arm once, then route through the match with the arms as
variables, each leaf closed by its arm's hypothesis. -/
private meta partial def abstractAlts (g : MVarId) (tgt : Expr) (mL mR : MatcherApp) : WalkM Unit := g.withContext do
  let n := mL.alts.size
  let altTypes ← mL.alts.mapM fun a => inferType a
  let altTypes' ← mR.alts.mapM fun a => inferType a
  let rec withAlts (i : Nat) (as as' hs : Array Expr) : WalkM Expr := do
    if i < n then
      withLocalDeclD `arm altTypes[i]! fun a => withLocalDeclD `arm' altTypes'[i]! fun a' => do
        withLocalDeclD `harm (← armStatement tgt a a') fun h => withAlts (i + 1) (as.push a) (as'.push a') (hs.push h)
    else
      mkForallFVars (as ++ as' ++ hs) (setParts tgt { mL with alts := as }.toExpr { mR with alts := as' }.toExpr)
  let general ← withAlts 0 #[] #[] #[]
  let gm ← mkFreshExprMVar general
  let mut proofs := #[]
  for i in [0:n] do
    let pm ← mkFreshExprMVar (← armStatement tgt mL.alts[i]! mR.alts[i]!)
    walk pm.mvarId!
    proofs := proofs.push pm
  let (fvars, g') ← gm.mvarId!.introN (3 * n)
  for i in [0:n] do
    pair fvars[i]! (.fvar fvars[n + i]!)
  walk g'
  -- Applied by its value: instantiating the metavariable applied would
  -- beta-reduce, copying each arm's proof into every leaf it closes.
  g.assign (mkAppN (← instantiateMVars gm) (mL.alts ++ mR.alts ++ proofs))

/-- Split the major the original side is stuck on. A computed major is first
related through its callee's lemma and generalized on both sides. -/
private meta partial def splitMajor (g : MVarId) (L : Expr) : WalkM Unit := g.withContext do
  let some (_, major) ← majorOf? L | throwError "lynx_injected_equivariant: stuck{indentExpr L}"
  -- Projections of constructors, as of a bitstring's bytes, reduce first.
  let isProjection ← match major.getAppFn with
    | .const name _ => pure (← getProjectionFnInfo? name).isSome
    | .proj .. => pure true
    | _ => pure false
  let major ← if isProjection then whnfD major else pure major
  let structural? : Option FVarId := if major.isFVar then none else structuralRoot? major
  let goal ← instantiateMVars (← g.getType)
  let ρ := rhoOf goal
  let owner? := ownerOf? goal
  let (fvar, g) ← if major.isFVar then pure (major.fvarId!, g)
    else if let some f := structural? then pure (f, g)
    else do
      let renamedMajor ← sigma ρ major owner?
      if renamedMajor == major then
        -- Left alone by renaming, as decisions on atoms' names.
        let (fvars, g') ← g.generalize #[{ expr := major }]
        pair fvars[0]! (.fvar fvars[0]!)
        pure (fvars[0]!, g')
      else
        let some renamer ← renamerFor? ρ (← inferType major)
          | throwError "lynx_injected_equivariant: cannot relate{indentExpr major}"
        let renamed := mkApp renamer major
        let eqGoal ← mkFreshExprMVar (← mkEq renamedMajor renamed)
        walk eqGoal.mvarId!
        let tgt ← instantiateMVars (← g.getType)
        let some (L, R) := relParts? tgt | throwError "lynx_injected_equivariant: not a relation{indentExpr tgt}"
        let Rabs ← kabstract R renamedMajor
        let motive ← withLocalDeclD `z (← inferType major) fun z =>
          mkLambdaFVars #[z] (setParts tgt L (Rabs.instantiate1 z))
        let g' ← g.replaceTargetEq (setParts tgt L (Rabs.instantiate1 renamed)) (← mkCongrArg motive eqGoal)
        let (fvars, g'') ← g'.generalize #[{ expr := major, xName? := `v }]
        pure (fvars[0]!, g'')
  let subgoals ← g.cases fvar
  for sg in subgoals do
    renew sg.subst
    -- The numbers of a pid or reference are renamed as names.
    if sg.ctorName == ``Lynx.Term.pid || sg.ctorName == ``Lynx.Term.reference then
      if let some (e : Expr) := sg.fields[0]? then
        if e.isFVar then
          let renamed ← sg.mvarId.withContext do
            mkAppM (if sg.ctorName == ``Lynx.Term.pid then ``Lynx.Concurrent.Kernel.Renaming.name
              else ``Lynx.Concurrent.Kernel.Renaming.ref) #[ρ, e]
          pair e.fvarId! renamed
    walk sg.mvarId

end

/-- Prove a pure function defined by `partial_fixpoint` equivariant, when the
goal relates one: both sides unfold to fixed points, `fix F … ys` and
`fix G … ys'`, which differ in the parameters the definition fixes, so they are
related by `Lynx.Order.fix_rel`, with the relation that each argument's renaming
gives the renamed result. Its step walks the body, relating the recursive
reference on one side to the other's. -/
private meta def proveFixpoint? (g : MVarId) : MetaM Bool := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``Lynx.Concurrent.Equivariant.XRel 5 do return false
  let some (L, R) := relParts? tgt | return false
  let .const name levels := L.getAppFn | return false
  let some (.defnInfo info) := (← getEnv).find? name | return false
  let unfoldFix (e : Expr) : MetaM (Option (Array Expr × Array Expr)) := do
    unless e.getAppFn == L.getAppFn do return none
    let value ← instantiateValueLevelParams (.defnInfo info) levels
    let body := value.beta e.getAppArgs
    -- Mutual definitions are fixed points of tuples, which this does not relate.
    unless body.isAppOf ``Lean.Order.fix && body.getAppNumArgs ≥ 4 do return none
    let args := body.getAppArgs
    return some (args[:4].toArray, args[4:].toArray)
  let some (fixL, ys) ← unfoldFix L | return false
  let some (fixR, ys') ← unfoldFix R | return false
  unless ys.size == ys'.size && ys.all (·.isFVar) && !ys.isEmpty do return false
  -- Each varying argument is renamed on its own.
  for i in [:ys.size] do
    for j in [:ys.size] do
      if i != j && ys'[i]!.containsFVar ys[j]!.fvarId! then return false
  let ρ := rhoOf tgt
  let xrel (l r : Expr) : Expr := mkAppN tgt.getAppFn (tgt.getAppArgs.set! 3 l |>.set! 4 r)
  let α := fixL[0]!
  let types ← ys.mapM inferType
  -- `Q k u v`: for the arguments from the `k`-th on, `XRel ρ (u zs) (v zs')`.
  let relation (k : Nat) (u v : Expr) : MetaM Expr := do
    let decls := (types.extract k types.size).mapIdx fun i type =>
      (Name.mkSimple s!"z{k + i}", fun _ => pure type)
    withLocalDeclsD decls fun zs => do
      let renamed := zs.mapIdx fun i z => ys'[k + i]!.replaceFVar ys[k + i]! z
      mkForallFVars zs (xrel (mkAppN u zs) (mkAppN v renamed))
  let typeAt (k : Nat) : MetaM Expr := do
    let mut type := α
    for _ in [:k] do
      let .forallE _ _ body _ ← whnfD type | throwError "lynx_injected_equivariant: not a function{indentExpr type}"
      type := body
    return type
  -- `admissible (fun q => Q k q.1 q.2)`, from the result back to the arguments.
  let mut adm ← mkAppOptM ``Lynx.Concurrent.Equivariant.admissible_xrel
    #[tgt.getArg! 0, tgt.getArg! 1, ρ]
  for k' in [:ys.size] do
    let k := ys.size - 1 - k'
    let β ← typeAt (k + 1)
    let r ← withLocalDeclD `z types[k]! fun z => mkLambdaFVars #[z] (ys'[k]!.replaceFVar ys[k]! z)
    let Q ← withLocalDeclD `u β fun u => withLocalDeclD `v β fun v => do
      mkLambdaFVars #[u, v] (← relation (k + 1) u v)
    adm ← mkAppOptM ``Lynx.Order.admissible_pair_pi #[types[k]!, β, none, r, Q, adm]
  let R ← withLocalDeclD `a α fun a => withLocalDeclD `b α fun b => do
    mkLambdaFVars #[a, b] (← relation 0 a b)
  -- The step: from related recursive references, related bodies.
  let step ← withLocalDeclD `a α fun a => withLocalDeclD `b α fun b => do
    withLocalDeclD `ih (← relation 0 a b) fun ih => do
      let zs ← types.mapIdxM fun k type => pure (`z ++ Name.mkSimple (toString k), type)
      withLocalDeclsDND zs fun zs => do
        let renamed := (List.range ys.size).toArray.map fun k =>
          (List.range ys.size).foldl (fun e i => e.replaceFVar ys[i]! zs[i]!) ys'[k]!
        let left := (mkAppN (mkApp fixL[2]! a) zs).headBeta
        let right := (mkAppN (mkApp fixR[2]! b) renamed).headBeta
        let goal ← mkFreshExprSyntheticOpaqueMVar (xrel left right)
        let ref ← IO.mkRef #[(a.fvarId!, b)]
        walk goal.mvarId! |>.run { pairs := ref, recursive := false }
        mkLambdaFVars (#[a, b, ih] ++ zs) (← instantiateMVars goal)
  let proof ← mkAppOptM ``Lynx.Order.fix_rel
    #[α, fixL[1]!, fixL[2]!, fixR[2]!, fixL[3]!, fixR[3]!, R, adm, step]
  g.assign (mkAppN proof ys)
  return true

/-- Reduce the projections of packed arguments, `PSigma.fst ⟨a, b⟩` to `a`. -/
private meta def reducePackedProjections (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if e.isAppOfArity ``PSigma.fst 3 || e.isAppOfArity ``PSigma.snd 3 then
      let reduced ← whnfR e
      if reduced != e then return .visit reduced
    return .continue)

/-- The fixed point a function defined by well-founded recursion unfolds to,
through its packing of several arguments (`f._unary`). -/
private meta def unfoldWellFounded (name : Name) : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, e => do
    if e.isAppOfArity ``WellFounded.fix 6 || e.isAppOfArity ``WellFounded.Nat.fix 5 then return some e
    let .const callee levels := e.getAppFn | return none
    unless callee == name || callee == name ++ `_unary do return none
    let some (.defnInfo info) := (← getEnv).find? callee | return none
    let value ← instantiateValueLevelParams (.defnInfo info) levels
    unfoldWellFounded name fuel (value.beta e.getAppArgs).headBeta

/-- The arguments packed into one, each with its projection out of `path`. -/
private meta partial def packedComponents (e path : Expr) : MetaM (Option (Array (Expr × Expr))) := do
  if e.isFVar then return some #[(e, path)]
  unless e.isAppOfArity ``PSigma.mk 4 do return none
  let some first ← packedComponents (e.getArg! 2) (← mkAppM ``PSigma.fst #[path]) | return none
  let some rest ← packedComponents (e.getArg! 3) (← mkAppM ``PSigma.snd #[path]) | return none
  return some (first ++ rest)

/-- Prove a pure function defined by well-founded recursion equivariant, when
the goal relates one: both sides unfold to fixed points, `WellFounded.fix … x`
or `WellFounded.Nat.fix … x`, of their arguments packed into one (`x`), which
are related by `Lynx.Order.wellFoundedFix_rel` or `Lynx.Order.natFix_rel`. The
original side's recursive calls carry their decreasing proofs, so the theorem
needs no termination proof of its own. Its step walks the body, relating each
recursive call by the induction hypothesis. -/
private meta def proveWellFounded? (g : MVarId) : MetaM Bool := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``Lynx.Concurrent.Equivariant.XRel 5 do return false
  let some (L, R) := relParts? tgt | return false
  let .const name _ := L.getAppFn | return false
  let some fixL ← unfoldWellFounded name 3 L | return false
  let some fixR ← unfoldWellFounded name 3 R | return false
  unless fixL.getAppFn == fixR.getAppFn do return false
  let nat := fixL.isAppOf ``WellFounded.Nat.fix
  let argsL := fixL.getAppArgs
  let argsR := fixR.getAppArgs
  let packed := argsL.back!
  let packed' := argsR.back!
  let α := argsL[0]!
  let rn? ← withLocalDeclD `x α fun x => do
    let some parts ← packedComponents packed x | return none
    let ys := parts.map (·.1)
    let body := packed'.replaceFVars ys (parts.map (·.2))
    if body.hasAnyFVar (ys.contains <| .fvar ·) then return none
    return some (← mkLambdaFVars #[x] body)
  let some rn := rn? | return false
  let xrel (l r : Expr) : Expr := mkAppN tgt.getAppFn (tgt.getAppArgs.set! 3 l |>.set! 4 r)
  let β ← inferType L
  let rel ← withLocalDeclD `a β fun a => withLocalDeclD `b β fun b => mkLambdaFVars #[a, b] (xrel a b)
  let (F, G) := if nat then (argsL[3]!, argsR[3]!) else (argsL[4]!, argsR[4]!)
  let recursiveType (functional x : Expr) : MetaM Expr := do
    let .forallE _ _ body _ ← whnfD (← inferType functional) | throwError "lynx_injected_equivariant: not a functional{indentExpr functional}"
    let .forallE _ domain _ _ := body.instantiate1 x | throwError "lynx_injected_equivariant: not a functional{indentExpr functional}"
    return domain
  -- The step: from related recursive calls, related bodies.
  let step ← withLocalDeclD `x α fun x => do
    withLocalDeclD `f (← recursiveType F x) fun f => do
    withLocalDeclD `g (← recursiveType G (rn.beta #[x]).headBeta) fun g => do
    let ihType ← withLocalDeclD `y α fun y => do
      let decreasingOf (reference argument : Expr) : MetaM Expr := do
        let .forallE _ _ body _ ← whnfD (← inferType reference)
          | throwError "lynx_injected_equivariant: not a recursive reference{indentExpr reference}"
        let .forallE _ decreasing _ _ := body.instantiate1 argument
          | throwError "lynx_injected_equivariant: not a recursive reference{indentExpr reference}"
        return decreasing
      let decreasing ← decreasingOf f y
      let decreasing' ← decreasingOf g (rn.beta #[y]).headBeta
      withLocalDeclD `decreasing decreasing fun d => withLocalDeclD `decreasing' decreasing' fun d' => do
        mkForallFVars #[y, d, d'] (xrel (mkApp2 f y d) (mkApp2 g (rn.beta #[y]).headBeta d'))
    withLocalDeclD `ih ihType fun ih => do
      let goalType := xrel (mkApp2 F x f).headBeta (mkApp2 G (rn.beta #[x]).headBeta g).headBeta
      let goal ← mkFreshExprSyntheticOpaqueMVar goalType
      -- Split the packed argument into the function's own.
      -- Each goal with its recursive references, which splitting renews.
      let mut goals := #[(goal.mvarId!, f, g)]
      let mut done := #[]
      while !goals.isEmpty do
        let (current, f, g) := goals.back!
        goals := goals.pop
        let some packedVar ← current.withContext do
            (← getLCtx).findDeclRevM? fun decl => do
              if decl.isImplementationDetail then return none
              let type ← whnfR decl.type
              return if type.isAppOf ``PSigma && (← current.getType).containsFVar decl.fvarId then
                some decl.fvarId else none
          | done := done.push (current, f, g); continue
        for sub in ← current.cases packedVar do
          goals := goals.push (sub.mvarId, sub.subst.apply f, sub.subst.apply g)
      for (current, f, g) in done do
        current.withContext do
          let tgt ← instantiateMVars (← current.getType)
          let some (l, r) := relParts? tgt | throwError "lynx_injected_equivariant: not a relation{indentExpr tgt}"
          let current ← current.replaceTargetDefEq
            (setParts tgt (← reducePackedProjections l).headBeta (← reducePackedProjections r).headBeta)
          -- Arms stay in place, so that each receives its side's recursive reference.
          let ref ← IO.mkRef #[(f.fvarId!, g)]
          walk current |>.run { pairs := ref, recursive := true }
      mkLambdaFVars #[x, f, g, ih] (← instantiateMVars goal)
  let lemma := if nat then
      mkAppOptM ``Lynx.Order.natFix_rel #[α, β, argsL[2]!, argsR[2]!, F, G, rn, rel, step]
    else
      mkAppOptM ``Lynx.Order.wellFoundedFix_rel
        #[α, β, argsL[2]!, argsR[2]!, argsL[3]!, argsR[3]!, F, G, rn, rel, step]
  g.assign (mkApp (← lemma) packed)
  return true

/-- Prove a goal relating a function's application to its application on
renamed arguments, unfolding the function once on both sides by its equation. -/
meta def prove (g : MVarId) : MetaM Unit := do
  if ← proveFixpoint? g then return
  if ← proveWellFounded? g then return
  -- A function's renamed value, `f renamed = renamer (f original)`, related as
  -- such (`TRel`), so that the function unfolds below.
  let g ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (_, renamed, rhs) := tgt.eq? | return g
    unless rhs.isApp do return g
    let original := rhs.appArg!
    unless original.getAppFn.isConst && original.getAppFn == renamed.getAppFn do return g
    -- The renaming of the statement, the first variable of its type.
    let some ρ ← (← getLCtx).findDeclM? fun decl => do
        return if (← whnfR decl.type).isConstOf ``Lynx.Concurrent.Kernel.Renaming then some decl.toExpr else none
      | return g
    let some trel ← observing? (mkAppM ``Lynx.Concurrent.Equivariant.TRel #[ρ, original, renamed]) | return g
    unless ← isDefEq trel tgt do return g
    g.replaceTargetDefEq trel
  let ref ← IO.mkRef #[]
  -- Variables the statement names differently on the renamed side than their
  -- type would, as continuations a library function goes on with, are paired
  -- as the statement pairs them.
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (L, R) := relParts? tgt | return
    unless L.getAppFn == R.getAppFn && L.getAppNumArgs == R.getAppNumArgs do return
    for (a, b) in L.getAppArgs.zip R.getAppArgs do
      unless a.isFVar && a != b do continue
      if let some renamer ← renamerFor? (rhoOf tgt) (← inferType a) then
        if b == mkApp renamer a || (← isDefEq b (mkApp renamer a)) then continue
      ref.modify (·.push (a.fvarId!, b))
  let recursive ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (L, _) := relParts? tgt | return false
    let some name := L.getAppFn.constName? | return false
    return (← getUnfoldEqnFor? name (nonRec := false)).isSome
  /- Rewrite an application by its function's unfolding equation, which for
  recursive functions holds only as a theorem. -/
  let unfold (e : Expr) : MetaM (Option (Expr × Expr)) := do
    let .const name _ := e.getAppFn | return none
    let some eqn ← getUnfoldEqnFor? name (nonRec := true) | return none
    let eqn ← mkConstWithFreshMVarLevels eqn
    let (mvars, _, eqnType) ← forallMetaTelescopeReducing (← inferType eqn)
    let some (_, lhs, rhs) := eqnType.eq? | return none
    unless ← isDefEq lhs e do return none
    return some (← instantiateMVars rhs, ← instantiateMVars (mkAppN eqn mvars))
  let rewriteAt (g : MVarId) (e : Expr) (rebuild : Expr → Expr) : MetaM MVarId := do
    let some (body, proof) ← unfold e | return g
    let motive ← withLocalDeclD `z (← inferType e) fun z => mkLambdaFVars #[z] (rebuild z)
    g.replaceTargetEq (rebuild body) (← mkCongrArg motive proof)
  let g ← g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if let some (L, R) := relParts? tgt then
      let g ← rewriteAt g L fun z => setParts tgt z R
      let tgt ← instantiateMVars (← g.getType)
      let some (L, R) := relParts? tgt | return g
      rewriteAt g R fun z => setParts tgt L z
    else pure g
  walk g |>.run { pairs := ref, recursive }

end Walk

/-- Prove a translated function equivariant (`Lynx.Concurrent.Equivariant`),
following its code. -/
syntax (name := equivariantTactic) "lynx_injected_equivariant" : tactic

@[tactic equivariantTactic] public meta def evalEquivariant : Tactic := fun _ => do
  let g ← getMainGoal
  let (_, g) ← g.intros
  -- Lemmas are proven by the dozen, so a failure names the one it was proving.
  try g.withContext do prove g
  catch error =>
    match ← Term.getDeclName? with
    | some name => throwError "{name}: {error.toMessageData}"
    | none => throw error
  replaceMainGoal []

/-- The equivariance statement of a function, by its type: each argument of a
type renaming applies to renamed on one side, dispatchers assumed equivariant,
and the result related as `Rel`, `XRel`, or renamed. -/
public meta def statement? (f : Expr) : MetaM (Option Expr) := do
  let fType ← inferType f
  withLocalDeclD `ρ (mkConst ``Lynx.Concurrent.Kernel.Renaming) fun ρ =>
  withLocalDeclD `owner (mkConst ``Lynx.PID) fun owner =>
  forallTelescopeReducing fType fun args result => do
    let result ← whnfR result
    let mut right := #[]
    let mut hypotheses := #[]
    for a in args do
      let type ← inferType a
      -- Values renaming leaves alone, as numbers, are left as they are.
      if let some renamer ← renamerFor? ρ type then
        let renamed := mkApp renamer a
        right := right.push (if ← isDefEq renamed a then a else renamed)
      else right := right.push a
      if (← whnfR type).isConstOf ``Lynx.Dispatcher then
        hypotheses := hypotheses.push (← mkAppM ``Lynx.Dispatcher.Equivariant #[ρ, a])
    let original := mkAppN f args
    let renamed := mkAppN f right
    let term := mkConst ``Lynx.Term
    let some (conclusion, effectful) ← (do
        if result.isAppOfArity ``Lynx.Result 1 then
          return some (← mkAppM ``Lynx.Concurrent.Equivariant.Rel #[ρ, owner, original, renamed], true)
        if ← isDefEq result (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``Lynx.Exception) term) then
          return some (← mkAppM ``Lynx.Concurrent.Equivariant.XRel #[ρ, original, renamed], false)
        if let some renamer ← renamerFor? ρ result then
          return some (← mkEq renamed (mkApp renamer original), false)
        return none : MetaM (Option (Expr × Bool))) | return none
    let rec bind (i : Nat) (hs : Array Expr) : MetaM Expr := do
      if h : i < hypotheses.size then
        withLocalDeclD `dispatcher hypotheses[i] fun hyp => bind (i + 1) (hs.push hyp)
      else
        mkForallFVars (#[ρ] ++ (if effectful then #[owner] else #[]) ++ args ++ hs) conclusion
    some <$> bind 0 #[]

/-- State and prove `f.equivariant` for each function, by `lynx_injected_equivariant`. -/
syntax (name := equivariantLemmas) "lynx_internal_equivariant_lemmas " ident+ : command

@[command_elab equivariantLemmas] public meta def elabEquivariantLemmas : Command.CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let name ← Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let statement ← Command.liftTermElabM do
      let some statement ← statement? (← mkConstWithLevelParams name)
        | throwError "lynx_internal_equivariant_lemmas: no statement for the type of {name}"
      withOptions (pp.fullNames.set · true) (PrettyPrinter.delab statement)
    let lemma := mkIdent (`_root_ ++ name ++ `equivariant)
    Command.elabCommand (← `(public theorem $lemma : $statement := by lynx_injected_equivariant))

/-- The helpers that build and match bitstrings, which the decoder
(`Lynx/Runner/Terms.lean`) emits in translated code. -/
private meta def bitstringHelpers : Array Name :=
  #[`Lynx.Term.Bitstring.append, `Lynx.Term.Bitstring.binarySegment, `Lynx.Term.Bitstring.extract,
    `Lynx.Term.Bitstring.floatSegment, `Lynx.Term.Bitstring.floatWidth, `Lynx.Term.Bitstring.integerSegment,
    `Lynx.Term.Bitstring.matchBinary, `Lynx.Term.Bitstring.matchEnd, `Lynx.Term.Bitstring.matchFloat,
    `Lynx.Term.Bitstring.matchInteger, `Lynx.Term.Bitstring.matchTail, `Lynx.Term.Bitstring.matchUtf16,
    `Lynx.Term.Bitstring.matchUtf32, `Lynx.Term.Bitstring.matchUtf8, `Lynx.Term.Bitstring.utf16Segment,
    `Lynx.Term.Bitstring.utf32Segment, `Lynx.Term.Bitstring.utf8Segment]

/-- Whether a type ends in `Except`, `Result` or any monad, after all its
parameters. -/
private meta def returnsComputation : Expr → Bool
  | .forallE _ _ body _ => returnsComputation body
  | type => type.isAppOf ``Except || type.isAppOf ``Lynx.Result || type.getAppFn.isBVar

/-- The functions translated code calls: each built-in, as `ExportModules.lean`
lists them in `modules.json`, by its marked variant when it has one, and the
helpers that build and match bitstrings. -/
private meta def builtins (env : Lean.Environment) : Array Name := Id.run do
  let mut names := bitstringHelpers.filter env.contains
  -- Built-ins are defined in Lynx's modules, which are a small part of the environment.
  let imported := (env.header.moduleNames.zip env.header.moduleData).toList.flatMap fun (module, data) =>
    if module.getRoot == `Lynx then data.constNames.toList else []
  let local_ := env.constants.map₂.toList.map (·.1)
  for name in imported ++ local_ do
    let some info := env.find? name | continue
    if info matches .thmInfo _ then continue
    let module := name.getPrefix
    unless module.getPrefix == `Erlang || module.getRoot == `Elixir do continue
    let .str _ function := name | continue
    unless ((function.splitOn "/").getLast!.toNat?).isSome do continue
    -- Definitions whose bodies are not exposed are imported as axioms, so
    -- built-ins are told apart by what they return.
    unless returnsComputation info.type do continue
    let marked := module.str (function ++ "_marked")
    names := names.push (if env.contains marked then marked else name)
  return names

/-- Whether a function has an equivariance lemma: `f.equivariant`, or
`f.equivariantResult` and `f.equivariantExcept` for a built-in over any monad. -/
private meta def hasEquivariance (env : Lean.Environment) (name : Name) : Bool :=
  -- Helpers the tactic unfolds where they appear need none.
  helpers.contains name || env.contains (name ++ `equivariant) ||
    (env.contains (name ++ `equivariantResult) && env.contains (name ++ `equivariantExcept))

/-- The helpers of built-ins (`Lynx.Binary`, `Lynx.Conversions`, `Lynx.Hashing`,
`Lynx.Sets`, `Lynx.Term.Bitstring`) that `names` call, directly or through each other, without an
equivariance lemma, which the automation proves before them. -/
private meta def helpersOf (env : Lean.Environment) (names : Array Name) : Array Name := Id.run do
  let helper (name : Name) : Bool := match name.components with
    | [`Lynx, space, _] => [`Binary, `Conversions, `Hashing, `Sets].contains space
    | [`Lynx, `Term, `Bitstring, _] => true
    | _ => false
  let mut found := #[]
  let mut seen : NameSet := {}
  let mut pending := names.toList
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name then continue
    seen := seen.insert name
    let some (.defnInfo info) := (env.setExporting false).find? name | continue
    for used in info.value.getUsedConstants do
      if name.isPrefixOf used then pending := used :: pending
      else if helper used && !hasEquivariance env used && !found.contains used &&
          (env.find? used matches some (.defnInfo _)) && !env.isProjectionFn used then
        found := found.push used
        pending := used :: pending
  return found

/-- Functions in an order where each comes after the others it calls. -/
private meta def callOrder (env : Lean.Environment) (names : Array Name) : Array Name := Id.run do
  let members := names.foldl (·.insert ·) ({} : NameSet)
  -- The functions a definition calls, through the auxiliary definitions its
  -- body is compiled into, as `f._f` for structural recursion.
  let calls (name : Name) : Array Name := Id.run do
    let mut found := #[]
    let mut visited : NameSet := {}
    let mut pending := #[name]
    while h : pending.size > 0 do
      let current := pending[pending.size - 1]
      pending := pending.pop
      if visited.contains current then continue
      visited := visited.insert current
      let some (.defnInfo info) := (env.setExporting false).find? current | continue
      for used in info.value.getUsedConstants do
        if used != name && members.contains used then found := found.push used
        else if name.isPrefixOf used then pending := pending.push used
    return found
  let mut order := #[]
  let mut seen : NameSet := {}
  for root in names do
    -- Depth first, each function after its callees.
    let mut stack : Array (Name × Bool) := #[(root, false)]
    while h : stack.size > 0 do
      let (name, expanded) := stack[stack.size - 1]
      stack := stack.pop
      if expanded then
        unless order.contains name do order := order.push name
      else if !seen.contains name then
        seen := seen.insert name
        stack := stack.push (name, true)
        for callee in calls name do
          unless seen.contains callee do stack := stack.push (callee, false)
  return order

/-- Arithmetic on naturals the kernel computes on literals itself, whatever
their definitions. -/
private meta def kernelNat : List Name :=
  [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble, ``Nat.land,
    ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow, ``Nat.log2]

/-- Definitions the kernel never needs to evaluate: the messages of panics,
which the kernel reduces to their default value, and the tactics of automatic
parameters. -/
private meta def unreached (name : Name) : Bool :=
  name == ``panicWithPosWithDecl || name == ``panicWithPos || name == ``mkPanicMessageWithDecl ||
    name == ``outOfBounds || name.components.any fun part => part.toString.startsWith "_auto"

/-- The definitions the functions translated code calls reach, and the
concurrency model's checks, that the kernel cannot unfold to evaluate them:
those whose bodies are hidden, as an importer sees them, Lean's included, and
those of Lynx defined by well-founded recursion, which the kernel does not
reduce. Proofs are hidden too, and never unfolded. -/
private meta def kernelGaps (roots : Array Name) : MetaM (NameSet × NameSet) := do
  let env := (← getEnv).setExporting true
  let ours (name : Name) := name.getRoot == `Lynx || name.getRoot == `Erlang || name.getRoot == `Elixir
  let mut seen : NameSet := {}
  let mut pending := roots.toList
  let mut hidden : NameSet := {}
  let mut wellFounded : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if seen.contains name || unreached name || kernelNat.contains name then continue
    seen := seen.insert name
    match env.find? name with
    | some (.defnInfo info) =>
      let used := info.value.getUsedConstants
      if ours name && used.any (· == ``WellFounded.fix) then wellFounded := wellFounded.insert name
      for callee in used do pending := callee :: pending
    | some (.axiomInfo info) | some (.opaqueInfo { toConstantVal := info, .. }) =>
      unless ← isProp info.type do hidden := hidden.insert name
    | _ => pure ()
  return (hidden, wellFounded)

/-- The checks the kernel evaluates for laws over every run. -/
private meta def kernelChecks : Array Name := #[`Lynx.Concurrent.Kernel.check, `Lynx.Concurrent.Kernel.checkGuidedTerm]

/-- State and prove `f.equivariant`, by `lynx_injected_equivariant`, for every
function translated code calls (`builtins`) that has no equivariance lemma
yet, and for the helpers in `Lynx.Binary`, `Lynx.Conversions`, `Lynx.Hashing`,
`Lynx.Sets` and `Lynx.Term.Bitstring` they call (`helpersOf`), each after
those it calls, but for those of the modules after `later`, which a later
module proves. It fails on a function it cannot prove: every function
translated code calls has a lemma once the last of these commands ran.

Given an array `unexposed`, as the last of these commands is, it also checks
that the kernel can evaluate those functions and the concurrency model's
checks (`kernelGaps`): it fails on a definition they reach whose body is
hidden, but for those `unexposed` names, on one of Lynx defined by
well-founded recursion, and on an `unexposed` entry it does not find hidden.
Opaque and partial definitions are never exposed, so they can only be listed. -/
syntax (name := equivariantRemaining)
  "lynx_internal_equivariant_remaining" (ppSpace &"unexposed" ident)?
    (ppSpace &"later" (ppSpace ident)+)? : command

@[command_elab equivariantRemaining] public meta def elabEquivariantRemaining : Command.CommandElab := fun stx => do
  let type := mkApp (mkConst ``Array [0]) (mkConst ``Name)
  let unexposed? ← if stx[1].isNone then pure none else
    some <$> Command.liftTermElabM (unsafe Term.evalTerm (Array Name) type stx[1][1])
  let later : Array Name := if stx[2].isNone then #[] else stx[2][1].getArgs.map (·.getId)
  let env ← getEnv
  let builtins := builtins env
  let remaining := builtins.filter fun name => !hasEquivariance env name && !later.any (·.isPrefixOf name)
  let helpers := helpersOf env remaining
  for name in callOrder env (helpers ++ remaining) do
    let statement? ← Command.liftTermElabM do
      let some statement ← statement? (← mkConstWithLevelParams name)
        | if helpers.contains name then return none
          throwError "lynx_internal_equivariant_remaining: no statement for the type of {name}. A built-in \
            over any monad needs `equivariantResult` and `equivariantExcept` lemmas proven by hand."
      some <$> withOptions (pp.fullNames.set · true) (PrettyPrinter.delab statement)
    -- A helper whose type renaming says nothing about is left to the functions calling it.
    let some statement := statement? | continue
    let lemma := mkIdent (`_root_ ++ name ++ `equivariant)
    Command.elabCommand (← `(public theorem $lemma : $statement := by lynx_injected_equivariant))
  if let some unexposed := unexposed? then
    let checks := kernelChecks.filter env.contains
    let (hidden, wellFounded) ← Command.liftTermElabM (kernelGaps (builtins ++ checks))
    let missing := hidden.toArray.filter (!unexposed.contains ·)
    unless missing.isEmpty do
      throwError "lynx_internal_equivariant_remaining: the kernel cannot unfold {missing.toList}, which the \
        functions translated code calls or the concurrency model's checks reach: expose them, or list them in \
        {stx[1][1]}"
    unless wellFounded.isEmpty do
      throwError "lynx_internal_equivariant_remaining: {wellFounded.toList} are defined by well-founded \
        recursion, which the kernel does not reduce, and the functions translated code calls or the \
        concurrency model's checks reach them"
    for name in unexposed do
      unless hidden.contains name do
        throwError "lynx_internal_equivariant_remaining: {name} is exposed or not reached: remove it from \
          {stx[1][1]}"

end Lynx.Equivariance
