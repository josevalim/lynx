module

public meta import Lean
public meta import Lynx.Runner.Native
public import Lynx.Term.Bitstring.Matching
public import Lynx.Term.Except
public import Lynx.Concurrent.Trace
public import Lynx.Servers.Counterexample
public import Lynx.Runner.Equivariant
import Lynx.Concurrent.Closure
import Lynx.Servers.Closed
import Lynx.Servers.Progress
-- Built with the runner, for the proofs that import it.
import Lynx.Runner.Traced

/-! Elaborators and simplification procedures for translated programs and their proofs.

They depend on Lean's elaborator, so they live here rather than in `Lynx`.
The runner imports this module alongside `Lynx` for translated code and laws,
which keeps the library itself free of Lean's elaborator, for example in
`lake check` exports.

## Simplification

Simp simplifies the arguments of an application before rewriting it, so the
continuations of a bind, guard, or handler are simplified before the computation
selects one of them. Matches on their unknown values are stuck, and simp tries
each overlapping case by discharging its hypotheses, which fails. Instead, these
procedures simplify the computation first and, when it returns, continue with
the selected branch only.

## Termination

Recursion over the bits left by an extraction, such as bitstring generators,
decreases `sizeOf` by the consumed bits. Bitstring extractions continue through
`extract`, whose well-founded preprocessing passes the extraction's
equation to its continuation. Lean's default `decreasing_tactic` tries
`decreasing_trivial`, which this extends. -/

namespace Lynx.Except

public section Simplification
open Lean Meta Simp

/-- Simplify the computation at argument `index` of `e`. When it returns a value,
rewrite `e` with `lemma`, applied to the value and the arguments after it. -/
private meta def onReturn (e : Expr) (index : Nat) (lemma : Name) : SimpM Step := do
  let args := e.getAppArgs
  let some computation := args[index]? | return .continue
  let result ← simp computation
  let_expr Except.ok _ _ value := result.expr | return .continue
  -- Leave applications the lemma does not describe, such as other instances, to simp.
  try
    let step ← mkAppM lemma (#[value] ++ args[(index + 1):])
    let some (_, _, rhs) := (← inferType step).eq? | return .continue
    let proof ← match result.proof? with
      | none => pure step
      | some proof =>
        let motive ← withLocalDeclD `computation (← inferType computation) fun replaced =>
          mkLambdaFVars #[replaced] (mkAppN e.getAppFn (args.set! index replaced))
        mkEqTrans (← mkCongrArg motive proof) step
    return .visit { expr := rhs.headBeta, proof? := some proof }
  catch _ => return .continue

/-- A bind whose computation returns continues with the value. -/
simproc ↓ bindReturned (@Bind.bind (Except Exception) _ _ _ _ _) := fun e => do
  unless e.getAppNumArgs == 6 do return .continue
  onReturn e 4 ``ok_bind

/-- A handled computation that returns continues with the value. -/
simproc ↓ tryWithReturned (tryWith _ _ _) := fun e => do
  unless e.getAppNumArgs == 5 do return .continue
  onReturn e 2 ``tryWith_ok

/-- A guard whose computation returns selects its branch from the value. -/
simproc ↓ guardReturned (guard _ _ _) := fun e => do
  unless e.getAppNumArgs == 4 do return .continue
  onReturn e 1 ``guard_ok

end Simplification

end Lynx.Except

namespace Lynx.Term.Bitstring

section Termination
open Lean Meta Elab Tactic

/-- Facts about the measure left by a successful extraction. -/
private meta def extractionFacts : Array Name := #[
  ``matchInteger_sizeOf_integer,
  ``matchInteger_sizeOf_le,
  ``matchBinary_sizeOf_integer,
  ``matchBinary_sizeOf_le,
  ``matchFloat_sizeOf,
  ``matchUtf8_sizeOf,
  ``matchUtf16_sizeOf,
  ``matchUtf32_sizeOf]

/-- Facts about extractions whose variable size was checked to be nonzero. -/
private meta def nonzeroFacts : Array Name := #[
  ``matchInteger_sizeOf_nonzero,
  ``matchBinary_sizeOf_nonzero,
  ``matchFloat_sizeOf_nonzero]

/-- Record the measure left by every extraction equation in context. Local
definitions are unfolded in the goal and the new facts, so `omega` relates
the extracted bits to the recursive arguments. -/
elab "lynx_injected_extraction_facts" : tactic => do
  liftMetaTactic fun goal => goal.withContext do
    let mut goal ← goal.change (← zetaReduce (← instantiateMVars (← goal.getType)))
    let declarations := (← getLCtx).foldl (init := #[]) fun acc declaration =>
      if declaration.isImplementationDetail then acc else acc.push declaration
    let assertFact (goal : MVarId) (proof : Expr) : MetaM MVarId := do
      let fact ← zetaReduce (← instantiateMVars (← inferType proof))
      let (_, next) ← (← goal.assert `consumed fact proof).intro1P
      return next
    for declaration in declarations do
      unless (← instantiateMVars declaration.type).isAppOfArity ``Eq 3 do continue
      for lemma in extractionFacts do
        try goal ← assertFact goal (← mkAppM lemma #[declaration.toExpr]) catch _ => pure ()
      for check in declarations do
        unless (← instantiateMVars check.type).isAppOfArity ``Not 1 do continue
        for lemma in nonzeroFacts do
          try goal ← assertFact goal (← mkAppM lemma #[check.toExpr, declaration.toExpr])
          catch _ => pure ()
    return [goal]

macro_rules | `(tactic| decreasing_trivial) => `(tactic| (lynx_injected_extraction_facts; omega))

end Termination

end Lynx.Term.Bitstring

namespace Lynx.Concurrent

section Evaluation
open Lean Meta

/-- Compile a closed value of type `type` and evaluate it in compiled code, in
a task of its own: Lean counts heartbeats by thread, so a long evaluation would
otherwise exhaust those of the declaration that states the law, failing it
later at an unrelated step.

The value is compiled and evaluated in the environment `Kernel.nativeEnvironments`
holds for the law, when it has every constant the value uses. Compiling and
evaluating read the module's compiled code, which waits for every declaration
elaborating before it, so in the law's own environment each law would wait
for the evaluations of the laws before it. -/
private meta unsafe def evaluateApart (α : Type) (tactic subject : String) (law? : Option Name) (auxName : Name)
    (type value : Expr) (levels : List Name := []) (safety := DefinitionSafety.safe) : MetaM α := do
  let module := (← getEnv).mainModule
  let environments ← Kernel.nativeEnvironments.get
  let base := law?.bind (fun law => environments[(module, law)]?) |>.filter fun base =>
    value.getUsedConstants.all base.contains
  withoutModifyingEnv do
    if let some base := base then setEnv base
    let name ← mkAuxDeclName auxName
    try
      -- Checking and compiling the declaration here rather than in the
      -- background, as `native_decide` does, so that their errors are caught
      -- below instead of failing `evalConst` or getting lost. And evaluating
      -- the value once the task runs, not as a closed term the compiler
      -- extracts and `evalConst` computes on this thread.
      withOptions (fun options => (Elab.async.set options false).setBool `compiler.extract_closed false) do
        addAndCompile (.defnDecl {
          name, levelParams := levels, type := ← mkArrow (mkConst ``Nat) type
          value := mkLambda `_ .default (mkConst ``Nat) value, hints := .abbrev, safety })
    catch error => throwError "{tactic} failed to compile the {subject}: {error.toMessageData}"
    let run ← try evalConst (Nat → α) name (checkMeta := false)
      catch error => throwError "{tactic} could not run the {subject}: {error.toMessageData}"
    -- An argument only the task knows keeps the call from running before it.
    let task ← IO.asTask (prio := .dedicated) (do return run (← IO.getNumHeartbeats))
    -- Waiting on the task without running it on this thread, until it
    -- finishes or the command is interrupted, as Lean's server waits.
    if let some token := (← readThe Core.Context).cancelTk? then
      let interrupted ← IO.Promise.new (α := Unit)
      token.onSet (interrupted.resolve ())
      let _ ← IO.waitAny [task.map (sync := true) fun _ => (),
        interrupted.result?.map (sync := true) fun _ => ()]
      Core.checkInterrupted
    match task.get with
    | .ok value => pure value
    | .error error => throwError "{tactic} could not run the {subject}: {error}"

end Evaluation

section Laws
open Lean Meta Elab Tactic

/-- Prove a goal `Lynx.Concurrent.Kernel.Config.reaches accept schedule config = true`
for a schedule left to find, as `Lynx.reachable_of_schedule` states it, for a
closed configuration. The search runs the program in compiled code, making
at most `budget` visits to configurations, and the kernel then follows the schedule it
finds, as `lynx_concurrent_kernel` does. Only the kernel's check is trusted.
`lynx_check` proves laws over some run with it. -/
syntax (name := reachesTactic) "lynx_concurrent_reaches" " (" &"budget" " := " num ")" : tactic

/-- Prove a closed goal `lhs = true` by evaluating `lhs` in compiled code, as
`native_decide` does, typically two orders of magnitude faster than `lynx_concurrent_kernel`.
The proof trusts Lean's compiler instead of its kernel: it depends on an axiom
`lynx_concurrent_native` adds stating `lhs = true`, as `native_decide` does, which a law only accepts when it
trusts native evaluation (`trust: :native`). The compiled code includes every `implemented_by` and
`extern` replacement the evaluation reaches, which the proof then trusts too.
The goal must not depend on any variable, such as a law's input. `lynx_check`
proves laws that trust native evaluation with it, checking their runs for one
elapsed time (`Lynx.Concurrent.Kernel.Checked.uncanceled`) and skipping the
configurations already checked (`Lynx.Concurrent.Kernel.checkMemo`). -/
syntax (name := nativeTactic) "lynx_concurrent_native" : tactic

/-- Whether the law being proven trusts native evaluation, as the runner tells
(`Lynx.Concurrent.Kernel.nativeTrusted`). Outside the runner, such as in a source it
wrote for debugging, no law does. -/
private meta def trustsNative : TacticM Bool := do
  let trusted ← Kernel.nativeTrusted.get
  let module := (← getEnv).mainModule
  return (← Term.getDeclName?).any fun law => trusted.contains (module, law)

/-- The call depth `lynx_check` proves laws at, unless given. -/
private meta def defaultDepth : Nat := 8

/-- How many configurations `lynx_check`'s searches visit before giving up,
unless given. -/
private meta def defaultBudget : Nat := 100000

/-- The steps along a run `lynx_check` checks laws over every run to. Checks
skip the configurations they checked before, so a larger bound costs nothing
when runs are shorter. -/
private meta def checkFuel : Nat := 100000

/-- The options a tactic was given, as `(depth := 16)`, each one of `allowed`. -/
private meta def checkOptions (tactic : String) (allowed : List String) (options : Array Syntax) :
    TacticM (Std.HashMap String Nat) :=
  options.foldlM (init := {}) fun given option => do
    let name := option[1].getId.toString
    unless allowed.contains name do
      throwErrorAt option "{tactic} takes {", ".intercalate (allowed.map (s!"({·} := n)"))}, not ({name} := n)"
    let some value := option[3].isNatLit? | throwErrorAt option "{tactic} expects a number for {name}"
    if given.contains name then throwErrorAt option "{tactic} takes ({name} := n) once"
    return given.insert name value

/-- The statement of a law `lynx_check` proves, as the runner states it
(`Lynx.Runner.Declarations`), with which it must be kept in step: `∃ depth, statement` for one
of `Lynx.concurrent`, `Lynx.reachable`, `Lynx.Servers.concurrent`,
`Lynx.Servers.reachable`, `Lynx.Servers.safely`, `Lynx.Servers.progressing` or
`Lynx.Servers.settling`, whose name it gives. -/
private meta def lawStatement? (type : Expr) : MetaM (Option Name) := do
  let_expr Exists _ body := type | return none
  let .lam _ _ statement _ := body | return none
  let some name := statement.getAppFn.constName? | return none
  return if [``Lynx.concurrent, ``Lynx.reachable, ``Lynx.Servers.concurrent, ``Lynx.Servers.reachable,
    ``Lynx.Servers.safely, ``Lynx.Servers.progressing, ``Lynx.Servers.settling].contains name then some name
    else none

/-- Whether a law is over any number of turns, which the closure search proves
in compiled code only. -/
private meta def overTurns (law : Name) : Bool :=
  law == ``Lynx.Servers.safely || law == ``Lynx.Servers.progressing || law == ``Lynx.Servers.settling

/-- Reduce a law's statement at a call depth, by the theorem for its statement,
to a check of every run (`Lynx.Concurrent.Kernel.Checked`) or a closure
(`Lynx.Concurrent.Kernel.Closure.closed`), or a progress check
(`Lynx.Concurrent.Kernel.Closure.progressChecked`), or prove it from the schedule of a run
`lynx_concurrent_reaches` finds. Laws over every run expect `true` (`Lynx.Outcome.isTrue`),
and runs reaching one take no time to elapse before timers are canceled. -/
private meta def introduceLaw (law : Name) (depth budget : Nat) : TacticM Unit := do
  let number (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩
  let depth := number depth
  let budget : TSyntax `num := Syntax.mkNumLit (toString budget)
  let fuel := number checkFuel
  evalTactic (← `(tactic| refine ⟨$depth, ?_⟩))
  if law == ``Lynx.concurrent then
    evalTactic (← `(tactic|
      refine Lynx.concurrent_of_check _ Lynx.Outcome.isTrue $fuel ?_ fun _ => Lynx.Outcome.eq_of_isTrue))
  else if law == ``Lynx.reachable then
    -- The search assigns the schedule as the proof elaborates.
    evalTactic (← `(tactic|
      refine Lynx.reachable_of_schedule _ Lynx.Outcome.isTrue (fun _ _ => 0)
        (by lynx_concurrent_reaches (budget := $budget)) fun _ => Lynx.Outcome.eq_of_isTrue))
  else if law == ``Lynx.Servers.concurrent then
    evalTactic (← `(tactic| refine Lynx.Servers.concurrent_of_check _ _ _ $fuel ?_))
  else if law == ``Lynx.Servers.reachable then
    evalTactic (← `(tactic|
      refine Lynx.Servers.reachable_of_schedule _ _ _ (fun _ _ => 0) (by lynx_concurrent_reaches (budget := $budget))))
  else if law == ``Lynx.Servers.safely then
    evalTactic (← `(tactic| refine Lynx.Servers.safely_of_closed (budget := $(⟨budget.raw⟩)) ?_))
  else if law == ``Lynx.Servers.progressing then
    evalTactic (← `(tactic| refine Lynx.Servers.progressing_of_closed (budget := $(⟨budget.raw⟩)) ?_))
  else
    evalTactic (← `(tactic| refine Lynx.Servers.settling_of_closed (budget := $(⟨budget.raw⟩)) ?_))

end Laws

section Counterexample
open Lean Meta Elab Tactic

/-- Whether the goal is `Lynx.Concurrent.Kernel.Checked accept depth computation`,
which each evaluation tactic proves its own way. -/
private meta def checkedGoal : TacticM Bool := do
  let type ← instantiateMVars (← getMainTarget)
  return type.isAppOf `Lynx.Concurrent.Kernel.Checked

/-- Fail with a run that `Lynx.Concurrent.Kernel.check` rejects, when there is one,
and otherwise leave the goal unchanged for a tactic such as `cbv` to prove. The
goal must be `Lynx.Concurrent.Kernel.check accept depth config = true`, or
`Lynx.Concurrent.Kernel.Checked accept depth computation`, searched as checked for
every elapsed time, for a program
returning a term, closed except for natural numbers, such as a law's call depth,
which the search takes to be zero, and the time elapsed when timers are canceled,
which it takes to be none and then enough for every canceled timer to have none left. The search runs the program in Lean's interpreter,
which finds a failing run much faster than the kernel evaluates `check`. It
is only a diagnostic: the kernel never relies on it.

The goal may also be a law's statement, as the runner states it and
`lynx_check` proves it, at the same call depth, 8 unless given as
`(depth := n)`. A law over every run, `∃ depth, Lynx.concurrent …` or
`∃ depth, Lynx.Servers.concurrent …`, is searched for a failing run. A law over
some run, or over any number of turns, is searched again as `lynx_check`
searches it, with the same budget, 100000 unless given as `(budget := n)`, and
fails with its error, so that `first | lynx_check | lynx_counterexample`
explains every failure, at the cost of a second search. A law that its
clients also progress, `∃ depth, Lynx.Servers.progressing …`, fails with a
client that may wait forever in a fair run, the steps to a loop in which it
does, and one of those loops (`Lynx.Servers.reportProgress`). One whose
servers' states also settle, or return to states their predicates accept,
`∃ depth, Lynx.Servers.settling …`, also fails with a server that may be,
again and again in a fair run, in a state its `eventually_always` rejects, or
never again in one its `infinitely_often` accepts, the steps to a loop in which
it is, and one of those loops, or with a run that ends with a server in a state
either rejects. When
the search succeeds, the goal is left as it is.

The goal may also be that of a law over any number of clients and turns,
`∀ depth turns instances, Lynx.Servers.invariably [invariant, ...] computation`,
with or without those variables introduced, as the runner states it. The
search then runs the law's root at small bounds, growing them for up to
`counterexampleFactor` times `maxHeartbeats`, and fails with the shortest
schedule at its bounds in which a server records a state its invariant rejects.
When it finds none, it delivers each message a server received to each state it
waited in, for up to as many heartbeats more, and fails with a message that
breaks an invariant from a state that satisfies it. Both were seen in runs of
the law, so no invariant proves it with
`Lynx.Concurrent.Invariably.root` or `Lynx.Concurrent.Invariably.of_receives`: the
law fails at larger bounds, or holds only because of the order clients send
in. Otherwise it fails with what it explored and what may remain to prove.
It needs the law's other arguments to be closed, so it searches laws without
arguments. -/
syntax (name := counterexampleTactic) "lynx_counterexample" (ppSpace "(" ident " := " num ")")* : tactic

private meta def searchCounterexample : TacticM Unit := do
  let goal ← instantiateMVars (← getMainTarget)
  let expected := "lynx_counterexample expects a goal `Lynx.Concurrent.Kernel.check accept depth config = true` or `Lynx.Concurrent.Kernel.Checked accept depth computation`"
  let some (_, check, _) := goal.eq? | throwError expected
  -- Laws hold from some call depth on, so the search runs at the smallest
  -- depth, taking every natural number in the check to be zero.
  let naturals ← (collectFVars {} check).fvarIds.filterM fun fvar =>
    return (← fvar.getType).isConstOf ``Nat
  let check := check.replaceFVars (naturals.map mkFVar) (naturals.map fun _ => mkNatLit 0)
  -- The time elapsed when timers are canceled can be any. The search tries
  -- none elapsed, and enough elapsed that every canceled timer has none left.
  let elapsedType ← mkArrow (mkConst ``Lynx.PID) (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let elapsed ← (collectFVars {} check).fvarIds.filterM fun fvar => do
    isDefEq (← fvar.getType) elapsedType
  let constant (milliseconds : Nat) : Expr :=
    mkLambda `_ .default (mkConst ``Lynx.PID) (mkLambda `_ .default (mkConst ``Nat)
      (mkNatLit milliseconds))
  let attempts := if elapsed.isEmpty then [0] else [0, 4294967295]
  for milliseconds in attempts do
    let check := check.replaceFVars (elapsed.map mkFVar)
      (elapsed.map fun _ => constant milliseconds)
    let_expr Lynx.Concurrent.Kernel.check result accept depth config := check | throwError expected
    unless ← isDefEq result (mkConst ``Lynx.Term) do
      throwError "lynx_counterexample expects a program returning a term, not {result}"
    let fvars := (collectFVars {} check).fvarIds
    unless fvars.isEmpty do
      let names ← fvars.mapM (·.getUserName)
      throwError "lynx_counterexample runs closed programs, but this one depends on {names.toList}"
    if check.hasMVar then
      throwError "lynx_counterexample runs closed programs, but this one has metavariables"
    let report := mkApp3 (mkConst ``Lynx.Concurrent.Kernel.reportWithReasons) accept depth config
    let found ← unsafe evaluateApart (Option String) "lynx_counterexample" "program" (← Term.getDeclName?)
      `_lynx_counterexample (← mkAppM ``Option #[mkConst ``String]) report (safety := .unsafe)
    if let some message := found then
      let mut names ← naturals.mapM fun fvar => return s!"{(← fvar.getUserName).eraseMacroScopes} = 0"
      names := names ++ (← elapsed.mapM fun fvar =>
        return s!"{(← fvar.getUserName).eraseMacroScopes} = fun _ _ => {milliseconds}")
      if names.isEmpty then throwError message
      throwError "{message}\nwhere {", ".intercalate names.toList}"

/-- The call depth the search of a law over any number of clients and turns
runs its servers and invariants at. -/
private meta def unboundedDepth : Nat := 16

/-- How many times `maxHeartbeats` the search of a law over any number of
clients and turns takes, over all its bounds. It runs in a task of its own
(`evaluateApart`), so it takes none of the law's heartbeats, and compiled code
allocates faster than elaboration. With the default `maxHeartbeats`, that
is 800 million heartbeats, about 30 seconds of compiled code, while the largest
search among the model checker examples takes 339 million to reach a million
configurations. -/
private meta def counterexampleFactor : Nat := 4

/-- The heartbeats the search of a law over any number of clients and turns
takes, from `maxHeartbeats`, or 0 when it has none. -/
private meta def counterexampleHeartbeats : CoreM Nat :=
  return (← readThe Core.Context).maxHeartbeats * counterexampleFactor

/-- The name of a law's server, from its invariant's helper
`«law:invariants:server/n»`, or `«law:invariants#i:server/n»` for the `i`-th of
several invariants the law gives the server. -/
private meta def invariantServer (helper : Expr) : Option String := do
  let .str _ name := helper.getAppFn.constName? |>.getD .anonymous | none
  let parts := name.splitOn ":invariants"
  guard (parts.length ≥ 2)
  -- What follows the kind, `:server/n` or `#i:server/n`, after its first `:`.
  let rest := ":invariants".intercalate parts.tail
  let server := ":".intercalate (rest.splitOn ":").tail
  let pieces := server.splitOn "/"
  guard (pieces.length ≥ 2)
  return "/".intercalate pieces.dropLast

/-- The checks of a conjunction of invariants of a server, given the variables
of the state, each with the server's name (`invariantChecks`). -/
private meta partial def conjunctChecks (invariant : Expr) (states : Array Expr) (holds : Expr) :
    MetaM (List (String × Expr)) := do
  let holds ← whnfR holds
  if holds.isConstOf ``True then return []
  if let some (first, second) := holds.and? then
    return (← conjunctChecks invariant states first) ++ (← conjunctChecks invariant states second)
  let unsupported : MetaM (List (String × Expr)) :=
    throwError "lynx_counterexample does not recognize the invariant{indentExpr invariant}"
  -- An invariant that may apply function values holds at some depth of its own.
  let holds ← match_expr holds with
    | Exists _ body => pure (body.beta #[mkNatLit unboundedDepth])
    | _ => pure holds
  let some (_, value, expected) := holds.eq? | unsupported
  let helper := if value.isAppOf ``Lynx.apply then value.getAppArgs[1]! else value
  let some name := invariantServer helper | unsupported
  let check := if expected.isAppOf ``Lynx.Result.ok then ``Lynx.Servers.holdsResult
    else ``Lynx.Servers.holdsExcept
  return [(name, ← mkLambdaFVars states (mkApp (mkConst check) value))]

/-- A law's invariant of a server, `fun state => ...` as the runner states it,
as checks of states, each with the server's name: one for each invariant a law
gives the server, which the runner states as their conjunction, and none for
a server without one. -/
private meta def invariantChecks (invariant : Expr) : MetaM (List (String × Expr)) :=
  lambdaTelescope invariant fun states holds => conjunctChecks invariant states holds

/-- `lynx_counterexample` for a law over any number of clients and turns,
`∀ depth turns instances, Lynx.Servers.invariably [invariant, ...] computation`:
search its runs at small bounds for a state a server records that breaks its
invariant. -/
private meta def searchUnbounded : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  forallTelescope type fun _ body => do
    let_expr Lynx.Servers.invariably invariants computation := body
      | throwError "lynx_counterexample expects a goal `Lynx.Servers.invariably invariants computation`"
    let arguments := computation.getAppArgs
    unless computation.isAppOf ``Lynx.apply && arguments.size ≥ 6 do
      throwError "lynx_counterexample expects the computation of a law's root{indentExpr computation}"
    let depth := arguments[3]!
    let turns := arguments[arguments.size - 2]!
    -- The root takes the instances of each role as `.integer instances`.
    let instances := match_expr arguments[arguments.size - 1]! with
      | Lynx.Term.integer count => count.cleanupAnnotations.getAppArgs.back?.getD count
      | _ => arguments[arguments.size - 1]!
    unless turns.isFVar && instances.isFVar do
      throwError "lynx_counterexample expects the law's turns and instances as variables, as the runner states them"
    let some (_, invariants) := invariants.listLit?.map fun (type, items) => (type, items.toArray)
      | throwError "lynx_counterexample expects a list of invariants{indentExpr invariants}"
    let mut checks := #[]
    for h : index in [:invariants.size] do
      -- A server the law gives several invariants has a check of each, named by position.
      let found ← invariantChecks invariants[index]
      for ((name, holds), position) in found.zipIdx do
        let invariant := if found.length == 1 then "invariant" else s!"invariant {position + 1} of {found.length}"
        checks := checks.push (← mkAppM ``Prod.mk #[mkNatLit index, ← mkAppM ``Prod.mk #[mkStrLit name,
          ← mkAppM ``Prod.mk #[mkStrLit invariant, holds]]])
    let law ← withLocalDeclD `turns (mkConst ``Nat) fun turns' => withLocalDeclD `instances (mkConst ``Nat)
        fun instances' => do
      let integer (count : Expr) := mkApp (mkConst ``Lynx.Term.integer) (mkApp (mkConst ``Int.ofNat) count)
      let counted := if (← inferType instances).isConstOf ``Nat then instances' else integer instances'
      let replaced := [(depth, mkNatLit unboundedDepth), (turns, integer turns'), (instances, counted)]
        |>.filter (·.1.isFVar)
      let body := computation.replaceFVars (replaced.map (·.1)).toArray (replaced.map (·.2)).toArray
      mkLambdaFVars #[turns', instances'] body
    let fvars := (collectFVars {} law).fvarIds
    unless fvars.isEmpty do
      let names ← fvars.mapM (·.getUserName)
      throwError "lynx_counterexample runs closed programs, but this law depends on {names.toList}"
    let search := mkApp4 (mkConst ``Lynx.Servers.findBrokenInvariant)
      (← mkListLit (← mkAppM ``Prod #[mkConst ``Nat, ← mkAppM ``Prod #[mkConst ``String,
        ← mkAppM ``Prod #[mkConst ``String, ← mkArrow (mkConst ``Lynx.Term) (← mkAppM ``Option #[mkConst ``Bool])]]])
        checks.toList) law
      (mkNatLit 1000) (mkNatLit (← counterexampleHeartbeats))
    let report ← unsafe evaluateApart String "lynx_counterexample" "search" (← Term.getDeclName?)
      `_lynx_counterexample (mkConst ``String) search (safety := .unsafe)
    throwError report

/-- `lynx_counterexample` for a law over any number of clients and turns that
states `always:`, `∀ depth turns instances, [invariably … ∧] Lynx.Servers.always
servers roles instances checks computation`: search its runs at small bounds for
a point where the checks do not hold of the states carried. -/
private meta def searchAlways : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  forallTelescope type fun binders body => do
    let body := if body.isAppOf ``And then body.getArg! 1 else body
    let_expr Lynx.Servers.always names roles instances checks computation := body
      | throwError "lynx_counterexample expects a goal `Lynx.Servers.always … computation`"
    let arguments := computation.getAppArgs
    unless computation.isAppOf ``Lynx.apply && arguments.size ≥ 6 do
      throwError "lynx_counterexample expects the computation of a law's root{indentExpr computation}"
    let some depth := binders[0]? | throwError "lynx_counterexample expects the law's depth, turns and instances"
    let turns := arguments[arguments.size - 2]!
    unless turns.isFVar && instances.isFVar do
      throwError "lynx_counterexample expects the law's turns and instances as variables, as the runner states them"
    let law ← withLocalDeclD `turns (mkConst ``Nat) fun turns' => withLocalDeclD `instances (mkConst ``Nat)
        fun instances' => do
      let integer (count : Expr) := mkApp (mkConst ``Lynx.Term.integer) (mkApp (mkConst ``Int.ofNat) count)
      let body := computation.replaceFVars #[depth, turns, instances]
        #[mkNatLit unboundedDepth, integer turns', instances']
      mkLambdaFVars #[turns', instances'] body
    let checks := checks.replaceFVars #[depth] #[mkNatLit unboundedDepth]
    let fvars := (collectFVars (collectFVars {} law) checks).fvarIds
    unless fvars.isEmpty do
      let names ← fvars.mapM (·.getUserName)
      throwError "lynx_counterexample runs closed programs, but this law depends on {names.toList}"
    let search := mkAppN (mkConst ``Lynx.Servers.findBrokenAlways)
      #[names, roles, checks, law, mkNatLit 1000, mkNatLit (← counterexampleHeartbeats)]
    let report ← unsafe evaluateApart String "lynx_counterexample" "search" (← Term.getDeclName?)
      `_lynx_counterexample (mkConst ``String) search (safety := .unsafe)
    throwError report

/-- `lynx_counterexample` for a law that its clients progress, and that its
servers' states settle, once `introduceLaw` reduced it to
`Lynx.Concurrent.Kernel.Closure.progressChecked … = true`: fail with why the check
does not find that they do (`Lynx.Servers.reportProgress`), or leave the goal
as it is. -/
private meta def searchStarving : TacticM Unit := do
  let goal ← instantiateMVars (← getMainTarget)
  let expected := "lynx_counterexample expects a goal `Lynx.Concurrent.Kernel.Closure.progressChecked … = true`"
  let some (_, check, _) := goal.eq? | throwError expected
  unless check.isAppOfArity ``Lynx.Concurrent.Kernel.Closure.progressChecked 9 do throwError expected
  let fvars := (collectFVars {} check).fvarIds
  unless fvars.isEmpty do
    let names ← fvars.mapM (·.getUserName)
    throwError "lynx_counterexample runs closed programs, but this one depends on {names.toList}"
  let report := mkAppN (mkConst ``Lynx.Servers.reportProgress) check.getAppArgs
  let found ← unsafe evaluateApart (Option String) "lynx_counterexample" "check" (← Term.getDeclName?)
    `_lynx_counterexample (← mkAppM ``Option #[mkConst ``String]) report (safety := .unsafe)
  if let some message := found then throwError message

@[tactic counterexampleTactic] public meta def evalCounterexample : Tactic := fun stx => do
  let options ← checkOptions "lynx_counterexample" ["depth", "budget"] stx[1].getArgs
  -- A law over any number of clients and turns is searched at small bounds.
  let target ← instantiateMVars (← getMainTarget)
  if ← forallTelescope target fun _ body => return body.isAppOf ``Lynx.Servers.always ||
      (body.isAppOf ``And && (body.getArg! 1).isAppOf ``Lynx.Servers.always) then
    unless options.isEmpty do
      throwError "lynx_counterexample chooses the bounds of a law over any number of clients and turns"
    return ← searchAlways
  if ← forallTelescope target fun _ body => return body.isAppOf ``Lynx.Servers.invariably then
    unless options.isEmpty do
      throwError "lynx_counterexample chooses the bounds of a law over any number of clients and turns"
    return ← searchUnbounded
  -- A law's statement is searched as `lynx_check` checks it, at the same call
  -- depth and budget, and left as it is.
  if let some law ← lawStatement? target then
    let everyRun := law == ``Lynx.concurrent || law == ``Lynx.Servers.concurrent
    if everyRun && options.contains "budget" then
      throwError "lynx_counterexample takes a budget for laws over some run or over any number of turns, \
        which search, not for laws over every run"
    -- As `lynx_check` fails for such a law, whatever the search finds.
    if overTurns law && !(← trustsNative) then
      throwError "lynx_check proves laws over any number of turns in compiled code only: give the law \
        `trust: :native`"
    let saved ← saveState
    try
      -- Errors of the searches throw, rather than being logged, so that they
      -- outlive restoring the state.
      Term.withoutErrToSorry <|
        introduceLaw law (options.getD "depth" defaultDepth) (options.getD "budget" defaultBudget)
      if everyRun then
        let elapsed := mkIdent `elapsed
        evalTactic (← `(tactic| refine Lynx.Concurrent.Kernel.Checked.everyElapsed fun $elapsed => ?_))
        (← getMainGoal).withContext searchCounterexample
      -- A law over some run fails with the search for it, which `introduceLaw`
      -- runs, one over any number of turns with the closure search, and one
      -- that its clients progress with a run in which one starves.
      else if law == ``Lynx.Servers.safely then
        evalTactic (← `(tactic| lynx_concurrent_native))
      else if law == ``Lynx.Servers.progressing || law == ``Lynx.Servers.settling then
        (← getMainGoal).withContext searchStarving
    finally saved.restore
    return
  if !options.isEmpty then
    throwError "lynx_counterexample takes a depth and a budget only for a law's statement"
  -- A `Checked` goal is searched as checked for every elapsed time, and left as it is.
  if ← checkedGoal then
    let saved ← saveState
    try
      let elapsed := mkIdent `elapsed
      evalTactic (← `(tactic| refine Lynx.Concurrent.Kernel.Checked.everyElapsed fun $elapsed => ?_))
      (← getMainGoal).withContext searchCounterexample
    finally saved.restore
  else (← getMainGoal).withContext searchCounterexample

end Counterexample

section Kernel
open Lean Meta Elab Tactic

/-- Prove a goal with a theorem the kernel alone checks, whose proof is `value`
and which takes the goal's locals, as arguments or, for those let-bound, as
`let`s. -/
private meta def closeByTheorem (goal : MVarId) (auxName : Name) (value : Expr) : MetaM Unit :=
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let locals ← (← getLCtx).foldlM (init := #[]) fun locals decl =>
      return if decl.isImplementationDetail then locals else locals.push decl
    -- Let-bound locals become `let`s of the theorem, so only the others are arguments.
    let arguments := (locals.filter fun decl => !decl.isLet).map (·.toExpr)
    let locals := locals.map (·.toExpr)
    let closedType ← mkForallFVars locals type
    let closedValue ← mkLambdaFVars locals value
    let levelParams := (collectLevelParams {} closedType).params.toList
    let name ← mkAuxDeclName auxName
    addDecl (.thmDecl { name, levelParams, type := closedType, value := closedValue })
    goal.assign (mkAppN (mkConst name (levelParams.map mkLevelParam)) arguments)

/-- A common reason a check is false, which the checks name as they fail. -/
private meta def depthHint : String :=
  "A run also fails when a loop runs out of the turns the call depth gives it. Increase the depth or use \
    `lynx_counterexample` to get a failing run."

/-- What the definitions `terms` use reach that only compiled code computes:
whether they reach map enumeration (`Lynx.Term.mapEnumeration`, opaque, or
`Lynx.Term.mapEntries`, which other modules see as an axiom), whose order the
kernel cannot evaluate, and the definitions `partial_fixpoint` defines, by
`Lean.Order.fix`, which the kernel cannot unfold. Those are named as written,
rather than the definition `Lean.Order.fix` defines for a mutual block or a
function whose fixed parameters do not come first. The search gives up after
`limit` definitions. -/
private meta def compiledOnly (terms : Array Expr) (limit : Nat := 200000) : MetaM (Bool × Array Name) := do
  let env ← getEnv
  let mut seen : NameHashSet := {}
  let mut pending := terms.toList.flatMap fun term => term.getUsedConstants.toList
  let mut visited := 0
  let mut enumerates := false
  let mut fixpoints := #[]
  while visited < limit do
    let name :: rest := pending | break
    pending := rest
    if name == ``Lynx.Term.mapEnumeration || name == ``Lynx.Term.mapEntries then enumerates := true
    if seen.contains name then continue
    seen := seen.insert name
    visited := visited + 1
    if let some (.defnInfo definition) := env.find? name then
      let used := definition.value.getUsedConstants
      if (Elab.PartialFixpoint.eqnInfoExt.find? env name).isSome ||
          used.contains ``Lean.Order.fix && !(name matches .str _ "mutual") then
        fixpoints := fixpoints.push name
      pending := used.toList ++ pending
  return (enumerates, fixpoints)

/-- What only compiled code computes among the definitions `terms` use, as the
clause that follows "may" in a message, and the sentence saying what to do if
so. Checking the law in compiled code is one remedy when `native`. -/
private meta def compiledOnlyCause (terms : Array Expr) (native : Bool) : MetaM (Option (String × String)) := do
  let (enumerates, fixpoints) ← compiledOnly terms
  if !enumerates && fixpoints.isEmpty then return none
  let names := fixpoints.toList.map fun name => s!"`{privateToUserName name}`"
  let named := match names.reverse with
    | [] => ""
    | [one] => one
    | last :: rest => s!"{", ".intercalate rest.reverse} and {last}"
  let causes := (if enumerates then ["enumerate a map, as `maps:keys/1`, `maps:to_list/1` or `maps:fold/3` \
      do, whose order only compiled code computes"] else []) ++
    (if fixpoints.isEmpty then [] else
      [s!"call {named} which {if fixpoints.size == 1 then "is" else "are"} defined by `partial_fixpoint`"])
  let target := if enumerates then named else if fixpoints.size == 1 then "it" else "them"
  let remedies := (if native then ["check the law in compiled code with `trust: :native`"] else []) ++
    (if fixpoints.isEmpty then [] else [s!"give {target} a `termination_suffix` with structural recursion"])
  let remedy := if remedies.isEmpty then "" else s!" If so, {", or ".intercalate remedies}."
  return some (", or ".intercalate causes, remedy)

/-- Prove a goal `lhs = true` by kernel evaluation, as `lynx_concurrent_kernel`
and `lynx_concurrent_reaches` do. Failures name `lynx_check`, which users call.
When compiled code finds the check true for every time elapsed (`checked`), or
followed the schedule already (`schedule`), the kernel failed because it could
not evaluate something, rather than because the check is false. -/
private meta def closeByKernel (goal : MVarId) (tactic : String := "lynx_concurrent_kernel")
    (checked : Option (MetaM Bool) := none) (schedule : Bool := false) :
    MetaM Unit :=
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let expected := s!"{tactic} expects a goal `lhs = true`"
    let some (_, _, rhs) := type.eq? | throwError expected
    unless rhs.isConstOf ``Bool.true do throwError expected
    if type.hasMVar then throwError "{tactic} expects a goal without metavariables"
    try
      -- Checked here rather than in the background, so that a failure fails
      -- the tactic, as `first` needs to try another.
      withOptions (Elab.async.set · false) do
        closeByTheorem goal `_lynx_concurrent_kernel (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    catch error =>
      -- The kernel's evaluation ended without `true`, rather than running out
      -- of time or memory.
      unless (← error.toMessageData.toString).startsWith "(kernel) declaration type mismatch" do throw error
      let some (_, lhs, _) := type.eq? | throw error
      -- The program and what the check accepts, or the schedule it follows.
      let lhs ← zetaReduce lhs
      let arguments := lhs.getAppArgs
      let info ← getFunInfoNArgs lhs.getAppFn arguments.size
      let explicit := (arguments.zip info.paramInfo).filterMap fun (argument, param) =>
        if param.isInstImplicit then none else some argument
      let cause ← compiledOnlyCause explicit (native := !schedule)
      let compiledOnly := "as the program calls a function only compiled code computes"
      if schedule then
        match cause with
        | some (causes, remedy) =>
          throwError "lynx_check: the kernel cannot follow the schedule compiled code found, {compiledOnly}. \
            It may {causes}.{remedy}"
        | none =>
          throwError "lynx_check: the kernel cannot follow the schedule compiled code found, as when it calls a \
            function only compiled code runs."
      if ← checked.getD (pure false) then
        match cause with
        | some (causes, remedy) =>
          throwError "lynx_check: compiled code finds the check true, but the kernel did not evaluate it, \
            {compiledOnly}. It may {causes}.{remedy}"
        | none =>
          throwError "lynx_check: compiled code finds the check true, but the kernel did not evaluate it, \
            {compiledOnly}, such as one replaced by `implemented_by` or `extern`. If so, check the law in \
            compiled code with `trust: :native`."
      let unproven := s!"It is false, or the kernel cannot evaluate it, as when it needs the value of a \
        variable, such as a law's input or the time elapsed when a timer yet to fire is canceled, or calls a \
        function only compiled code runs. {depthHint}"
      match cause with
      | some (causes, remedy) =>
        throwError "lynx_check: the kernel did not evaluate the check to `true`. Its program may {causes}.\
          {remedy} Otherwise, {unproven.decapitalize}"
      | none => throwError "lynx_check: the kernel did not evaluate the check to `true`. {unproven}"

/-- Close a closed goal `lhs = true` as `native_decide` does, evaluating `lhs`
in compiled code (`evaluateApart`) and asserting the result with an axiom, or
fail with `explanation` when it is false. -/
private meta def closeByNative (goal : MVarId) (law? : Option Name) (explanation : String) : MetaM Unit :=
    goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let some (_, lhs, _) := type.eq? | throwError "lynx_concurrent_native expects a goal `lhs = true`"
  let levels := (collectLevelParams {} type).params.toList
  let isTrue ← unsafe evaluateApart Bool "lynx_concurrent_native" "check" law? `_native.lynx_concurrent_native.decl
    (mkConst ``Bool) lhs levels
  unless isTrue do
    throwError "lynx_concurrent_native evaluated that the check{indentExpr lhs}\nis false\n{explanation}"
  let axiomName ← mkAuxDeclName `_native.lynx_concurrent_native.ax
  addDecl (.axiomDecl { name := axiomName, levelParams := levels, type, isUnsafe := false })
  goal.assign (mkConst axiomName (levels.map mkLevelParam))

/-- Hints as a list term. -/
private meta def hintList (items : Array Expr) : Expr :=
  let hintType := mkConst ``Lynx.Concurrent.Kernel.MemoHint
  items.foldr (fun item rest => mkApp3 (mkConst ``List.cons [0]) hintType item rest)
    (mkApp (mkConst ``List.nil [0]) hintType)

/-- The hint at `index` of hints as numbers, in preorder
(`Lynx.Concurrent.Kernel.MemoHint.codes`), as a term, and the index after it. -/
private meta partial def decodeHints (codes : Array Nat) (index : Nat) : Expr × Nat :=
  let children (count start : Nat) : Array Expr × Nat := Id.run do
    let mut index := start
    let mut items := #[]
    for _ in [0:count] do
      let (item, next) := decodeHints codes index
      items := items.push item
      index := next
    return (items, index)
  match codes[index]? with
  | some 0 =>
    let (items, next) := children (codes.getD (index + 1) 0) (index + 2)
    (mkApp (mkConst ``Lynx.Concurrent.Kernel.MemoHint.explore) (hintList items), next)
  | some 1 =>
    let (items, next) := children (codes.getD (index + 2) 0) (index + 3)
    (mkApp2 (mkConst ``Lynx.Concurrent.Kernel.MemoHint.save) (mkNatLit (codes.getD (index + 1) 0)) (hintList items), next)
  | some 2 => (mkApp (mkConst ``Lynx.Concurrent.Kernel.MemoHint.hit) (mkNatLit (codes.getD (index + 1) 0)), index + 2)
  | _ => (mkApp (mkConst ``Lynx.Concurrent.Kernel.MemoHint.explore) (hintList #[]), index)

/-- An expression with no time elapsed when timers are canceled, in place of
the locals that say how long they ran, and whether it had such locals. -/
private meta def withoutElapsed (expr : Expr) : MetaM (Expr × Bool) := do
  let elapsedType ← mkArrow (mkConst ``Lynx.PID) (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let elapsed ← (collectFVars {} expr).fvarIds.filterM fun fvar => do
    isDefEq (← fvar.getType) elapsedType
  let none := mkLambda `_ .default (mkConst ``Lynx.PID) (mkLambda `_ .default (mkConst ``Nat) (mkNatLit 0))
  return (expr.replaceFVars (elapsed.map mkFVar) (elapsed.map fun _ => none), !elapsed.isEmpty)

/-- Whether compiled code finds every run of a check, with no time elapsed,
accepted and canceling no timer yet to fire, the only step that reads the time
elapsed, so that it finds the check true for every time elapsed. -/
private meta def acceptsUncanceled (law? : Option Name) (accept depth config : Expr) : MetaM Bool := do
  try
    let configType := mkApp (mkConst ``Lynx.Concurrent.Kernel.Config) (mkConst ``Lynx.Term)
    let uncanceled := mkLambda `last .default configType (mkApp2 (mkConst ``and) (mkApp accept (.bvar 0))
      (mkApp2 (mkConst ``Lynx.Concurrent.Kernel.Config.uncanceled) (mkConst ``Lynx.Term) (.bvar 0)))
    let (closed, _) ← withoutElapsed
      (← zetaReduce (mkApp3 (mkConst ``Lynx.Concurrent.Kernel.checkMemoTerm) uncanceled depth config))
    if closed.hasFVar || closed.hasMVar then return false
    unsafe evaluateApart Bool "lynx_concurrent_kernel" "check" law? `_lynx_concurrent_kernel_uncanceled
      (mkConst ``Bool) closed (safety := .unsafe)
  catch _ => return false

/-- Hints for the kernel to skip the configurations of a check it already
checked, as `Lynx.Concurrent.Kernel.checkMemo` skips them, and whether the check
accepts: computed in compiled code (`Lynx.Concurrent.Kernel.memoHintCodesTerm`) for
the goal's check, with no time elapsed, or none when the goal has other
variables, such as a law's input or a natural number. Configurations the kernel compares to skip one must not
hold them, as it cannot evaluate them: compiled code does not hint a skip once
a timer yet to fire is canceled, whose reply holds the time elapsed, and
cannot tell which values come from other variables. Hints never make the check
accept what `check` rejects (`check_of_checkGuidedTerm`). -/
private meta def kernelHints (accept depth config : Expr) : TacticM (Expr × Option (Bool × Bool)) := do
  let fallback := (mkApp (mkConst ``Lynx.Concurrent.Kernel.MemoHint.explore) (hintList #[]), none)
  try
    -- Let-bound locals are what they are bound to.
    let (closed, timed) ← withoutElapsed
      (← zetaReduce (mkApp3 (mkConst ``Lynx.Concurrent.Kernel.memoHintCodesTerm) accept depth config))
    if closed.hasFVar || closed.hasMVar then return fallback
    let (checked, codes) ← unsafe evaluateApart (Bool × List Nat) "lynx_concurrent_kernel" "hints" (← Term.getDeclName?)
      `_lynx_concurrent_kernel_hints (← mkAppM ``Prod #[mkConst ``Bool, ← mkAppM ``List #[mkConst ``Nat]]) closed
      (safety := .unsafe)
    return ((decodeHints codes.toArray 0).1, some (checked, timed))
  catch error =>
    logWarning m!"lynx_check checks every configuration, as it could not compute which to skip: \
      {error.toMessageData}"
    return fallback

/-- Check a goal `Lynx.Concurrent.Kernel.check accept depth (.start env computation elapsed turns) = true`
for programs returning terms as `checkGuidedTerm` checks it, with hints, which
the kernel evaluates, failing at once when compiled code finds the check false.
Other goals are left as they are. Returns, when compiled code finds the check
true, whether it holds for every time elapsed, which `closeByKernel` asks only
when the kernel fails. -/
private meta def guideCheck : TacticM (Option (MetaM Bool)) := withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, check, _) := type.eq? | return none
  let_expr Lynx.Concurrent.Kernel.check result accept depth config := check | return none
  unless ← isDefEq result (mkConst ``Lynx.Term) do return none
  let_expr Lynx.Concurrent.Kernel.Config.start _ env computation elapsed turns := config | return none
  let (hints, checked) ← kernelHints accept depth config
  -- The kernel evaluates as compiled code does, so it would reject the check
  -- too, after evaluating it for longer.
  if let some (false, timed) := checked then
    let elapsed := if timed then ", with no time elapsed when timers are canceled" else ""
    throwError "lynx_check: compiled code finds the check{indentExpr check}\nfalse{elapsed}, so the \
      kernel cannot prove it. {depthHint}"
  -- Whether compiled code finds the check true for every time elapsed, which
  -- only runs canceling a timer yet to fire read, asked only when the kernel fails.
  let law ← Term.getDeclName?
  let verdict : Option (MetaM Bool) := match checked with
    | some (true, false) => some (pure true)
    | some (true, true) => some (acceptsUncanceled law accept depth config)
    | _ => none
  let guided := mkApp4 (mkConst ``Lynx.Concurrent.Kernel.checkGuidedTerm) accept depth hints config
  let checked ← mkFreshExprSyntheticOpaqueMVar (← mkEq guided (mkConst ``Bool.true))
  goal.assign (mkAppN (mkConst ``Lynx.Concurrent.Kernel.check_of_checkGuidedTerm)
    #[accept, depth, hints, env, computation, elapsed, turns, checked])
  replaceMainGoal [checked.mvarId!]
  return verdict

/-- Prove a goal `lhs = true` by kernel evaluation, such as
`Lynx.Concurrent.Kernel.check accept depth config = true`. The goal's locals are
abstracted into an auxiliary theorem whose proof is `Eq.refl true`, so the
kernel evaluates `lhs` with them free, as it can the time elapsed when timers
are canceled, when evaluation does not need its value. The elaborator does not
evaluate it, and no axiom is added. A check of a program returning a term is
checked as `Lynx.Concurrent.Kernel.checkGuidedTerm` checks it, skipping the
configurations compiled code found it checked already, when the goal is closed
but for the time elapsed, and fails without the kernel evaluating it when
compiled code finds it false. `lynx_check` proves laws with it, unless they
trust native evaluation. -/
syntax (name := kernelTactic) "lynx_concurrent_kernel" : tactic

@[tactic kernelTactic] public meta def evalKernel : Tactic := fun _ => do
  let checked ← guideCheck
  closeByKernel (← getMainGoal) (checked := checked)
  replaceMainGoal []

/-- Prove what the closure search assumes of a law's ghosts
(`Lynx.Concurrent.Kernel.Closure.GhostsAlike`) by evaluating both sides of it in the
kernel, which finds them alike much faster than the elaborator unifies them. -/
@[tactic Lynx.Servers.ghostsAlikeTactic] public meta def evalGhostsAlike : Tactic := fun _ => do
  let goal ← getMainGoal
  goal.withContext do
    let type := (← instantiateMVars (← goal.getType)).cleanupAnnotations
    let expected := "lynx_injected_ghosts_alike expects a goal `Lynx.Concurrent.Kernel.Closure.GhostsAlike computation time groups`"
    unless type.isAppOf ``Lynx.Concurrent.Kernel.Closure.GhostsAlike do throwError expected
    if type.hasMVar then throwError "lynx_injected_ghosts_alike expects a goal without metavariables"
    let some (sides, lhs, rhs) := (← whnf type).eq? | throwError expected
    try
      -- Checked here rather than in the background, so that a failure is
      -- caught below.
      withOptions (Elab.async.set · false) do
        closeByTheorem goal `_lynx_injected_ghosts_alike (mkApp2 (mkConst ``Eq.refl [← getLevel sides]) sides lhs)
    catch error =>
      -- Only sides the kernel finds apart, not its running out of time or
      -- memory, show the ghosts are not alike.
      unless Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs matches .ok false do throw error
      throwError "lynx_injected_ghosts_alike: evaluation finds that the root goes on differently with the pid of a \
        client it spawns, or that two instances of a role start differently"
  replaceMainGoal []

@[tactic nativeTactic] public meta def evalNative : Tactic := fun _ => do
  let goal ← getMainGoal
  let closure ← goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let expected := "lynx_concurrent_native expects a goal `lhs = true`"
    let some (_, lhs, rhs) := type.eq? | throwError expected
    unless rhs.isConstOf ``Bool.true do throwError expected
    if type.hasMVar then throwError "lynx_concurrent_native expects a goal without metavariables"
    let fvars := (collectFVars {} type).fvarIds
    unless fvars.isEmpty do
      let names ← fvars.mapM (·.getUserName)
      throwError "lynx_concurrent_native evaluates closed goals, but this one depends on {names.toList}"
    return if lhs.getAppFn.isConstOf ``Lynx.Concurrent.Kernel.Closure.closed then some true
      else if lhs.getAppFn.isConstOf ``Lynx.Concurrent.Kernel.Closure.progressChecked then some false else none
  let explanation := if closure == some false then "The progress check fails when the closure search \
        fails, as it does for `Lynx.Servers.safely_of_closed`, when a client may wait forever in a fair run, \
        or, for `Lynx.Servers.settling_of_closed`, when a server may be, again and again in a fair run, in a \
        state its law's `eventually_always` rejects, or never again in one its `infinitely_often` accepts. \
        `lynx_counterexample` reports which."
    else if closure == some true then "The closure search fails when a configuration it reaches is not \
        accepted. For `Lynx.Servers.safely_of_closed`, that is when the root ends, a server stops, even \
        normally, a server's invariant does not hold, a client fails, a process started in another's \
        turn takes the last turn the call depth \
        gives it, a process reads the time a timer yet to fire had left, or nothing can go on before every server and client started, every client ended, and every \
        process left but the root is a server waiting in its loop, with a state its law's \
        `eventually_always` and `infinitely_often`, if any, accept. \
        It also fails when a process does not return, \
        as when it runs out of call depth or orders, hashes or enumerates pids or references, when a \
        configuration has no key it trusts, or when it finds more keys than its budget, \
        as when a state grows without bound, or when the root's history as it spawns an instance of \
        a role names a pid or reference renamings may change, or the root does not spawn every \
        instance before waiting for another process."
    else s!"A check of runs for one elapsed time fails when a run cancels a timer yet to fire, whose reply \
      reads the time elapsed: check it in the kernel instead, without `trust: :native`. {depthHint}"
  closeByNative (← getMainGoal) (← Term.getDeclName?) explanation


@[tactic reachesTactic] public meta def evalReaches : Tactic := fun stx => do
  let budget := stx[4].isNatLit?.getD 0
  let goal ← getMainGoal
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let expected := "lynx_concurrent_reaches expects a goal `Lynx.Concurrent.Kernel.Config.reaches accept schedule config = true`"
    let some (_, reaches, _) := type.eq? | throwError expected
    let_expr Lynx.Concurrent.Kernel.Config.reaches result accept schedule config := reaches
      | throwError expected
    unless schedule.isMVar do throwError "lynx_concurrent_reaches expects a schedule left to find"
    let config ← zetaReduce config
    let search ← instantiateMVars <| ← if ← isDefEq result (mkConst ``Lynx.Term) then
        pure (mkApp3 (mkConst ``Lynx.Concurrent.Kernel.witnessTerm) accept (mkNatLit budget) config)
      else try mkAppM ``Lynx.Concurrent.Kernel.witness #[accept, mkNatLit budget, config]
        catch _ => throwError "lynx_check compares results of type {result}, which needs \
          `DecidableEq` and `Hashable` instances"
    let fvars := (collectFVars {} search).fvarIds
    unless fvars.isEmpty do
      let names ← fvars.mapM (·.getUserName)
      throwError "lynx_concurrent_reaches runs closed programs, but this one depends on {names.toList}"
    if search.hasMVar then
      throwError "lynx_concurrent_reaches runs closed programs, but this one has metavariables"
    let searched ← unsafe evaluateApart (Except String (Option (List Nat) × Nat)) "lynx_concurrent_reaches" "program"
      (← Term.getDeclName?) `_lynx_concurrent_reaches
      (← mkAppM ``Except #[mkConst ``String,
        ← mkAppM ``Prod #[← mkAppM ``Option #[← mkAppM ``List #[mkConst ``Nat]], mkConst ``Nat]]) search
    let (found, left) ← match searched with
      | .ok searched => pure searched
      | .error message => throwError "lynx_check failed, which is a bug in Lynx: {message}"
    let some found := found
      | if left == 0 then
          throwError "lynx_check found no run ending in an accepted outcome within {budget} \
            visits to configurations: give it a larger budget"
        else throwError "lynx_check found that no run ends in an accepted outcome"
    unless ← isDefEq schedule (toExpr found) do
      throwError "lynx_check could not assign the schedule"
    closeByKernel goal "lynx_concurrent_reaches" (schedule := true)
  replaceMainGoal []

/-- Prove a check of every run (`Lynx.Concurrent.Kernel.Checked`) in compiled code
for one elapsed time, skipping the configurations already checked, or in the
kernel for every elapsed time. -/
private meta def proveChecked (native : Bool) : TacticM Unit := do
  if native then
    evalTactic (← `(tactic| refine Lynx.Concurrent.Kernel.Checked.uncanceled ?_))
    -- Skip configurations already checked (`Lynx.Concurrent.Kernel.checkMemo`), when
    -- results can be compared and hashed, and otherwise check every run.
    evalTactic (← `(tactic|
      first | refine Lynx.Concurrent.Kernel.check_of_checkMemoTerm ?_ | refine Lynx.Concurrent.Kernel.check_of_checkMemo ?_ | skip))
    evalTactic (← `(tactic| lynx_concurrent_native))
  else
    evalTactic (← `(tactic| refine Lynx.Concurrent.Kernel.Checked.everyElapsed fun _ => ?_))
    evalTactic (← `(tactic| lynx_concurrent_kernel))

/-- Prove a law over concurrent code as the runner states it, checking it as it trusts: in
compiled code (`lynx_concurrent_native`) when it trusts native evaluation
(`trust: :native`), and otherwise in the kernel (`lynx_concurrent_kernel`).

* `∃ depth, Lynx.concurrent computation (.ok true)` and
  `∃ depth, Lynx.Servers.concurrent servers clients accept computation`, over
  every run, are checked up to 100000 steps along each run
  (`Lynx.concurrent_of_check`, `Lynx.Servers.concurrent_of_check`).
* `∃ depth, Lynx.reachable computation (.ok true)` and
  `∃ depth, Lynx.Servers.reachable servers clients accept computation`, over
  some run, are proven from a run that takes no time to elapse before timers
  are canceled, which compiled code finds (`lynx_concurrent_reaches`).
* `∃ depth, Lynx.Servers.safely servers roles computation`, over any number of
  turns, is proven by the closure search (`Lynx.Servers.safely_of_closed`), in
  compiled code, so the law must trust it.
* `∃ depth, Lynx.Servers.progressing servers roles computation`, over any
  number of turns, is proven by the progress check
  (`Lynx.Servers.progressing_of_closed`), in compiled code too, and so is
  `∃ depth, Lynx.Servers.settling servers roles settle recur computation`
  (`Lynx.Servers.settling_of_closed`).

The call depth is 8 unless given as `(depth := n)`, and the searches give up
after 100000 visits to configurations, unless given as `(budget := n)`. A law's
arguments stay unknown, which only the kernel can check, unless the proof
makes them concrete first, as by cases. It also proves
`Lynx.Concurrent.Kernel.Checked accept depth computation`, and `lhs = true`, as the
law trusts. -/
syntax (name := checkTactic) "lynx_check" (ppSpace "(" ident " := " num ")")* : tactic

@[tactic checkTactic] public meta def evalCheck : Tactic := fun stx => do
  let options ← checkOptions "lynx_check" ["depth", "budget"] stx[1].getArgs
  let budget := options.getD "budget" defaultBudget
  let native ← trustsNative
  let target ← instantiateMVars (← getMainTarget)
  if let some law ← lawStatement? target then
    let everyRun := law == ``Lynx.concurrent || law == ``Lynx.Servers.concurrent
    if everyRun && options.contains "budget" then
      throwError "lynx_check takes a budget for laws over some run or over any number of turns, which \
        search, not for laws over every run"
    -- The closure search keeps what it found in a hash map, which the kernel
    -- cannot evaluate.
    if overTurns law && !native then
      throwError "lynx_check proves laws over any number of turns in compiled code only: give the law \
        `trust: :native`"
    introduceLaw law (options.getD "depth" defaultDepth) budget
    if everyRun then proveChecked native
    else if law == ``Lynx.reachable || law == ``Lynx.Servers.reachable then pure ()
    else if native then evalTactic (← `(tactic| lynx_concurrent_native))
    else evalTactic (← `(tactic| lynx_concurrent_kernel))
  else if !options.isEmpty then
    throwError "lynx_check takes a depth and a budget only for a law's statement"
  else if ← checkedGoal then proveChecked native
  else if (← whnfR target).isAppOfArity ``Eq 3 then
    if native then evalTactic (← `(tactic| lynx_concurrent_native))
    else evalTactic (← `(tactic| lynx_concurrent_kernel))
  else
    throwError "lynx_check proves laws over concurrent code, whose statements the runner gives as \
      `Lynx.concurrent`, `Lynx.reachable` or `Lynx.Servers.…`, and this goal is not one. Prove laws over \
      pure, apply and sequential code as other Lean theorems: unfold the translated functions they call \
      and argue by cases or induction on the law's variables. For an `∃ bound, ∀ depth` statement, \
      start with `refine ⟨bound, fun depth le => ?_⟩`, choosing a bound on the call depth the law \
      needs. See \"Writing proofs\" in the docs of `Lynx`"

end Kernel

end Lynx.Concurrent
