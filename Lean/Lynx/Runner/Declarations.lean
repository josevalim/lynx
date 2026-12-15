module

import Lynx
import Lynx.Runner.Elab
import Lean
import all Lynx.Runner.Terms

/-! Decoding the runner's JSON declarations and laws into Lean commands, for
`Lynx.Runner.Command`. A module of its own so that its compiled code builds
alongside the rest of the runner. -/

namespace Lynx.Runner
open Lean
open Lean.Parser.Term (doSeqItem)

/-- The name of a definition. One of another module, as cut off functions
are, keeps the namespace of that module. -/
private def definitionName (j : Json) (arity : Nat) : DecodeM (TSyntax `ident) := do
  let name := functionName (← str j "name") arity
  match field j "module" with
  | .error _ => pure name
  | .ok module => do
    let namespaceId ← identifier (← module.getStr?)
    pure (mkIdent (`_root_ ++ namespaceId.getId ++ name.getId))

private partial def command (map : FileMap) (j : Json) (parent : Span := {}) :
    DecodeM (TSyntax `command) := do
  let info ← span map j parent
  let kind ← str j "kind"
  let result ← match kind with
  | "fun_table" => do
    fields j ["kind", "name", "entries", "span"]
    let name ← identifier (← str j "name")
    unless name.getId.getPrefix == .anonymous do throw "table name must be unqualified"
    let funDef := mkIdent ``Lynx.Term.FunDef.mk
    let entries ← (← tableEntries j).mapM fun json => do
      let exported := (← (field json "exported").toOption.mapM (·.getBool?)) == some true
      let flag := mkIdent (if exported then ``Bool.true else ``Bool.false)
      let define (module name arity entry : TSyntax `term) : TSyntax `term :=
        Unhygienic.run `($funDef $module $name $arity $entry $flag)
      -- Exports the program does not translate have no body, and do not return.
      if (field json "body").isOk then
        let entry ← tableEntry map info json
        let ctor := mkIdent (match entry.level with
          | "pure" => ``Lynx.Term.FunEntry.pure
          | "apply" => ``Lynx.Term.FunEntry.apply
          | _ => ``Lynx.Term.FunEntry.effectful)
        let module := Syntax.mkStrLit entry.module
        let name := Syntax.mkStrLit entry.name
        let arity := Syntax.mkNumLit (toString entry.arguments.size)
        pure (define module name arity (Unhygienic.run `($ctor $(entry.adapter))))
      else
        fields json ["module", "name", "arity", "exported"]
        let module := Syntax.mkStrLit (← str json "module")
        let name := Syntax.mkStrLit (← str json "name")
        let arity := Syntax.mkNumLit (toString (← (← field json "arity").getNat?))
        let pureCtor := mkIdent ``Lynx.Term.FunEntry.pure
        let exhaustedBy := mkIdent ``Lynx.Exception.exhaustedBy
        let reason := Syntax.mkStrLit
          s!"{← str json "module"}:{← str json "name"}/{arity.getNat}, which the program does not translate, was called"
        pure (define module name arity
          (Unhygienic.run `($pureCtor fun _ _ => Except.error ($exhaustedBy $reason))))
    let body := Unhygienic.run `([$entries,*])
    let tableType := mkIdent ``Lynx.Term.FunTable
    pure (Unhygienic.run `(def $name : $tableType := $body))
  | "mutual" => do
    fields j ["kind", "defs", "purity", "dispatches", "span"]
    let defs ← arr j "defs"
    if defs.isEmpty then throw "mutual requires at least one definition"
    let decls ← defs.mapM fun decl => do
      unless (← str decl "kind") == "def" do throw "mutual requires def declarations"
      unless (← level decl "purity" "dispatches") == (← level j "purity" "dispatches") do
        throw "mutual definitions must agree with the group purity"
      command map decl info
    pure (Unhygienic.run `(mutual $decls:command* end))
  | "theorem" => do
    fields j ["kind", "name", "params", "requires", "ensures", "reaches", "proof", "span",
      "table", "servers", "clients", "accept", "trust", "unbounded", "unlimited"]
    let params ← (← arr j "params").mapM fun p => do
      pure (mkIdent (Name.mkSimple (← p.getStr?)))
    let arity := params.size
    let args := params.map fun p => (⟨p.raw⟩ : TSyntax `term)
    let name := functionName (← str j "name") arity
    let termType := mkIdent ``Lynx.Term
    let binders := params.map fun p => Unhygienic.run `(bracketedBinder| ($p : $termType))
    let table ← match field j "table" with
      | .error _ => pure (Unhygienic.run `([]))
      | .ok value => pure (⟨(← identifier (← value.getStr?)).raw⟩ : TSyntax `term)
    -- Helpers that are not pure call function values through the program table,
    -- up to a depth bound the statement quantifies. Its names avoid the parameters.
    let fresh (base : String) : Ident := Id.run do
      let mut name := base
      while params.any (·.getId == Name.mkSimple name) do name := name ++ "'"
      return mkIdent (Name.mkSimple name)
    let depth := fresh "depth"
    let bound := fresh "bound"
    let apply := mkIdent ``Lynx.apply
    let helper (callee : Ident) (level : String) (recording := false) : TSyntax `term :=
      let apply := if recording then mkIdent ``Lynx.applyRecording else apply
      if level == "pure" then Unhygienic.run `($callee $args*)
      else Unhygienic.run `($apply $callee $table $depth $args*)
    -- Each helper is `{name, purity, dispatches}`, and the run of a law's
    -- servers also says whether they keep their histories (`histories`).
    let helperOf (value : Json) : DecodeM (TSyntax `term × String) := do
      fields value ["name", "purity", "dispatches", "histories"]
      let level ← level value "purity" "dispatches"
      let recording := (field value "histories").isOk
      pure (helper (functionName (← str value "name") arity) level recording, level)
    let requirement ← match field j "requires" with
      | .error _ => pure none
      | .ok value => some <$> helperOf value
    -- The postcondition, which every run meets, or with `reaches` the property some run meets.
    -- A law over any number of clients and turns states its servers'
    -- invariants instead (`unbounded`).
    let unbounded := (field j "unbounded").isOk || (field j "unlimited").isOk
    let reaches ← match field j "ensures", field j "reaches" with
      | .ok _, .error _ => pure false
      | .error _, .ok _ => pure true
      | .error _, .error _ =>
        if unbounded then pure false else throw "theorems take exactly one of ensures and reaches"
      | .ok _, .ok _ => throw "theorems take exactly one of ensures and reaches"
    let (ensures, ensuresPurity) ← if unbounded then pure (Unhygienic.run `(True), "pure")
      else helperOf (← field j (if reaches then "reaches" else "ensures"))
    if reaches && ensuresPurity != "concurrent" then
      throw "reaches requires a concurrent property"
    let (proof, proofInfo) ← leanProof map info name.getId (← field j "proof")
    let source ← str (← field j "proof") "source"
    modify fun s => { s with
      theorems := s.theorems.push (name.getId, proofInfo)
      proofSources := s.proofSources.push (name.getId, source) }
    match field j "trust" with
    | .ok value => match ← value.getStr? with
      | "native" => modify fun s => { s with nativeTheorems := s.nativeTheorems.push name.getId }
      | "kernel" => pure ()
      | other => throw s!"unsupported trust '{other}'"
    | .error _ => pure ()
    let ok := mkIdent ``Lynx.Outcome.ok
    let run := mkIdent ``Lynx.sequential
    let everyRun := mkIdent ``Lynx.concurrent
    let someRun := mkIdent ``Lynx.reachable
    let trueTerm := mkIdent ``Lynx.Term.true
    let hypothesis := mkIdent `requires
    -- Each helper is stated as strongly as its purity allows: directly when it
    -- returns `Except`, through `Lynx.sequential` when it needs an environment,
    -- and through `Lynx.concurrent`, over every run, when it is concurrent.
    let exceptOk := mkIdent ``Except.ok
    let natType := mkIdent ``Nat
    -- Helpers that are not pure return `true` from some depth on, so a law holds
    -- for every input however deep its calls go. Each helper has its own bound.
    let eventually (level : String) (statement : TSyntax `term) : TSyntax `term :=
      if level == "pure" then statement
      else Unhygienic.run `(∃ $bound:ident : $natType, ∀ $depth:ident : $natType,
        $bound ≤ $depth → $statement)
    -- A concurrent `ensures` or `reaches` property holds at some depth: a run
    -- that needs more ends `exhausted`, which no law accepts, so depth only
    -- bounds how far runs go.
    let someDepth (statement : TSyntax `term) : TSyntax `term :=
      Unhygienic.run `(∃ $depth:ident : $natType, $statement)
    let direct (computation : TSyntax `term) : TSyntax `term :=
      Unhygienic.run `($computation = $exceptOk $trueTerm)
    let runs (computation : TSyntax `term) : TSyntax `term :=
      Unhygienic.run `($run $computation = $ok $trueTerm)
    let everyRunEnds (computation : TSyntax `term) : TSyntax `term :=
      Unhygienic.run `($everyRun $computation ($ok $trueTerm))
    -- Each input is canonical (`Lynx.Term.Canonical`), which covers every
    -- value, so exactly equal inputs are equal. These hypotheses follow the
    -- inputs and precede the law's own precondition, so that a law applied to
    -- its inputs and their proofs states that `requires` implies `ensures`.
    let canonicalType := mkIdent ``Lynx.Term.Canonical
    let binders := binders ++ params.map fun (p : Ident) =>
      let canonical := fresh ("canonical_" ++ p.getId.toString (escape := false))
      Unhygienic.run `(bracketedBinder| ($canonical : $canonicalType $p))
    -- A precondition is assumed directly only when it makes no runtime requests:
    -- it then returns `Except`, so the statement is equivalent to running it.
    let binders := match requirement with
      | none => binders
      | some (requires, level) =>
        let statement := match level with
          | "concurrent" => eventually level (everyRunEnds requires)
          | "sequential" => eventually level (runs requires)
          | _ => eventually level (direct requires)
        binders.push (Unhygienic.run `(bracketedBinder| ($hypothesis : $statement)))
    -- A direct postcondition implies it holds when run, in every run. A
    -- property that some run reaches is stated through `Lynx.reachable`.
    -- A law over servers states that its runs settle (`Lynx.Servers.concurrent`).
    -- A law whose clients take any number of turns states that every
    -- configuration of every run is safe (`Lynx.Servers.safely`), at some call
    -- depth, given its servers and the instances of each of its roles, and,
    -- with `progress`, also that its clients progress in every fair run
    -- (`Lynx.Servers.progressing`), and, with `settles` or `recurs`, also
    -- that its servers' states settle, or return to states their predicates
    -- accept (`Lynx.Servers.settling`).
    let unlimitedGoal ← match field j "unlimited" with
      | .ok unlimited => do
        fields unlimited ["server", "servers", "roles", "histories", "progress", "settles", "recurs"]
        let server := functionName (← str unlimited "server") arity
        -- Servers that keep their histories record replies through the dispatcher.
        let apply := if (field unlimited "histories").isOk then mkIdent ``Lynx.applyRecording else apply
        let servers := Syntax.mkNumLit (toString (← (← field unlimited "servers").getNat?))
        let roles ← (← arr unlimited "roles").mapM fun role => do
          pure (Syntax.mkNumLit (toString (← role.getNat?)) : TSyntax `term)
        let root : TSyntax `term := Unhygienic.run `($apply $server $table $depth $args*)
        let settles := (field unlimited "settles").isOk
        let recurs := (field unlimited "recurs").isOk
        let flag (on : Bool) : TSyntax `term := mkIdent (if on then `Bool.true else `Bool.false)
        if settles || recurs then
          pure (some (someDepth (Unhygienic.run
            `($(mkIdent `Lynx.Servers.settling) $servers [$roles,*] $(flag settles) $(flag recurs) $root))))
        else
          let stated := if (field unlimited "progress").isOk then `Lynx.Servers.progressing else `Lynx.Servers.safely
          pure (some (someDepth (Unhygienic.run
            `($(mkIdent stated) $servers [$roles,*] $root))))
      | .error _ => pure none
    let goal ← if let some goal := unlimitedGoal then pure goal else
      match field j "unbounded", field j "servers" with
      | .ok unbounded, _ => do
        -- A law over any number of clients and turns states that every run,
        -- for every call depth, keeps each server's states within its
        -- invariant, a pure helper given the law's variables and the state.
        -- `lynx_counterexample` reads these invariants as they are stated here
        -- (`invariantChecks` in `Lynx/Runner/Elab.lean`), and it reads the
        -- statement of `:always` as stated here (`searchAlways`): keep them in step.
        fields unbounded ["server", "invariants", "always", "servers", "roles"]
        let state := fresh "state"
        let turns := fresh "turns"
        let instances := fresh "instances"
        -- A law that gives a server several invariants states their conjunction.
        let holdsOf (invariant : Json) : DecodeM (TSyntax `term) := do
          fields invariant ["name", "purity", "dispatches"]
          let level ← level invariant "purity" "dispatches"
          -- Its servers keep no history, so the invariant reads an empty one.
          let callee := functionName (← str invariant "name") (arity + 2)
          let nil := mkIdent ``Lynx.Term.nil
          if level == "pure" then
            return Unhygienic.run `($callee $args* $state $nil = $exceptOk $trueTerm)
          -- An invariant applying function values holds of a state when it returns
          -- `true` at some call depth of its own, whatever depth the servers run
          -- at, as applying a function value that dispatches further takes one
          -- level. As with the checks of bounded laws, it returns `Result` only
          -- when it may apply a function value of the program that needs a
          -- process, and then holds when it returns `true` at once.
          let invariantDepth := fresh "invariantDepth"
          let holds := mkIdent (if returnsExcept level then ``Except.ok else ``Lynx.Result.ok)
          pure (Unhygienic.run `(∃ $invariantDepth:ident : $natType,
            $apply $callee $table $invariantDepth $args* $state $nil = $holds $trueTerm))
        let invariants ← (← arr unbounded "invariants").mapM fun invariants => do
          let parts ← (← invariants.getArr?).mapM holdsOf
          let some first := parts[0]? | return Unhygienic.run `(fun _ => True)
          let body := parts[1:].foldl (init := first) fun body part => Unhygienic.run `(($body) ∧ ($part))
          pure (Unhygienic.run `(fun $state:ident => $body))
        let server := functionName (← str unbounded "server") (arity + 2)
        -- Its servers and clients read the instances of each role, any count.
        let root : TSyntax `term := Unhygienic.run
          `($apply $server $table $depth $args* $turns ($(mkIdent ``Lynx.Term.integer) $instances))
        let invariably := mkIdent `Lynx.Servers.invariably
        let invariantsStated := ((← arr unbounded "invariants").any fun invariants =>
          match invariants.getArr? with
          | .ok parts => !parts.isEmpty
          | .error _ => false)
        -- What the law states at every point of every run, over the states
        -- the servers and clients last carried (`Lynx.Servers.always`), read
        -- as the checks of a bounded law read the states at the end.
        let always ← match field unbounded "always" with
          | .ok always => do
            fields always ["name", "purity", "dispatches"]
            let level ← level always "purity" "dispatches"
            let callee := functionName (← str always "name") (arity + 2)
            let serverStates := mkIdent `servers
            let clientStates := mkIdent `clients
            let call : TSyntax `term :=
              if level == "pure" then Unhygienic.run `($callee $args* $serverStates $clientStates)
              else Unhygienic.run `($apply $callee $table $depth $args* $serverStates $clientStates)
            let call : TSyntax `term := if returnsExcept level then call
              else Unhygienic.run `(Except.ok ($(mkIdent `Lynx.Servers.verdict) $call))
            let names (key : String) : DecodeM (TSyntax `term) := do
              let names ← (← arr unbounded key).mapM (term map info false)
              pure (Unhygienic.run `([$names,*]))
            pure (some (Unhygienic.run `($(mkIdent `Lynx.Servers.always) $(← names "servers")
              $(← names "roles") $instances
              [fun $serverStates:ident $clientStates:ident => $call] $root)))
          | .error _ => pure none
        let stated : TSyntax `term ← match always with
          | some always =>
            if invariantsStated then
              pure (Unhygienic.run `($invariably [$invariants,*] $root ∧ $always))
            else pure always
          | none => pure (Unhygienic.run `($invariably [$invariants,*] $root))
        pure (Unhygienic.run `(∀ $depth:ident : $natType, ∀ $turns:ident : $termType,
          ∀ $instances:ident : $natType, $stated))
      | _, .ok count => do
        let servers := Syntax.mkNumLit (toString (← count.getNat?))
        let clients := Syntax.mkNumLit (toString (← (← field j "clients").getNat?))
        let statement := if reaches then mkIdent `Lynx.Servers.reachable else mkIdent `Lynx.Servers.concurrent
        -- The law's checks of the final states of a run.
        let accept ← field j "accept"
        fields accept ["servers", "roles", "instances", "publishes", "checks"]
        let names (key : String) : DecodeM (TSyntax `term) := do
          let names ← (← arr accept key).mapM (term map info false)
          pure (Unhygienic.run `([$names,*]))
        let serverStates := mkIdent `servers
        let clientStates := mkIdent `clients
        let checks ← (← arr accept "checks").mapM fun check => do
          fields check ["name", "purity", "dispatches"]
          let level ← level check "purity" "dispatches"
          let callee := functionName (← str check "name") (arity + 2)
          let call : TSyntax `term :=
            if level == "pure" then Unhygienic.run `($callee $args* $serverStates $clientStates)
            else Unhygienic.run `($apply $callee $table $depth $args* $serverStates $clientStates)
          -- The translator rejects checks that need a process themselves, so a check
          -- returns `Result` only when it may apply a function value of the program
          -- that does. Such a check holds when it returns `true` at once
          -- (`Lynx.Servers.verdict`).
          let call : TSyntax `term := if returnsExcept level then call
            else Unhygienic.run `(Except.ok ($(mkIdent `Lynx.Servers.verdict) $call))
          pure (Unhygienic.run `(fun $serverStates:ident $clientStates:ident => $call))
        let instances := Syntax.mkNumLit (toString (← (← field accept "instances").getNat?))
        let publishes := mkIdent (if ← (← field accept "publishes").getBool? then ``true else ``false)
        let accept : TSyntax `term := Unhygienic.run
          `($(mkIdent `Lynx.Servers.meets) $(← names "servers") $(← names "roles") $instances
            $publishes [$checks,*])
        pure (someDepth (Unhygienic.run `($statement $servers $clients $accept $ensures)))
      | _, .error _ => pure <| match ensuresPurity with
        | "pure" | "apply" => eventually ensuresPurity (direct ensures)
        | "concurrent" =>
          if reaches then someDepth (Unhygienic.run `($someRun $ensures ($ok $trueTerm)))
          else someDepth (everyRunEnds ensures)
        | _ => eventually ensuresPurity (runs ensures)
    pure (Unhygienic.run `(theorem $name $binders:bracketedBinder* : $goal := $proof))
  | "def" => do
    fields j ["kind", "name", "params", "body", "purity", "dispatches", "span",
      "termination_suffix", "measure", "module", "result"]
    let params ← (← arr j "params").mapM (param map info)
    let name ← definitionName j params.size
    let termType := mkIdent ``Lynx.Term
    let level ← level j "purity" "dispatches"
    -- The callbacks of a law's server or client role are records, not terms.
    let resultType : TSyntax `term ← match (field j "result").toOption.bind (·.getStr?.toOption) with
      | some "server" => pure (mkIdent ``Lynx.Servers.GenServer.Callbacks)
      | some "gen_statem_server" => pure (mkIdent ``Lynx.Servers.GenStatem.Callbacks)
      | some "client" => pure (mkIdent ``Lynx.Servers.Client.Callbacks)
      | some other => throw s!"unknown definition result {other}"
      | none => withPurity level (resultTypeOf termType)
    let binders := params.map fun p => Unhygienic.run `(bracketedBinder| ($p : $termType))
    -- The dispatcher comes first, so recursion treats it as a fixed parameter.
    let dispatcherType := mkIdent ``Lynx.Dispatcher
    let binders := if level == "pure" then binders
      else #[Unhygienic.run `(bracketedBinder| ($dispatcherId : $dispatcherType))] ++ binders
    let chunkClauses ← match field j "termination_suffix" with
      | .ok annotation => match field annotation "chunk_clauses" with
        | .ok size => do
          let size ← size.getNat?
          if size < 2 then throw "chunk_clauses must be at least 2"
          pure (some size)
        | .error _ => pure none
      | .error _ => pure none
    modify fun s => { s with chunkClauses }
    let body ← withPurity level <| term map info false (← field j "body")
    modify fun s => { s with chunkClauses := none }
    -- A function bounded by the depth runs one level down, as receives do, so its
    -- recursive calls receive a smaller dispatcher.
    let depth := match field j "termination_suffix" with
      | .ok annotation => match field annotation "depth" with
        | .ok (.bool true) => true
        | _ => false
      | .error _ => false
    let body ← if !depth then pure body else do
      if level == "pure" then throw "only functions that receive a dispatcher can be bounded by the depth"
      let dispatcherMk := mkIdent ``Lynx.Dispatcher.mk
      let someId := mkIdent ``Option.some
      let error := mkIdent (if returnsExcept level then ``Except.error else ``Lynx.Result.error)
      let exhausted : TSyntax `term := Unhygienic.run
        `($(mkIdent ``Lynx.Exception.exhaustedBy) $(Syntax.mkStrLit depthReason))
      pure (Unhygienic.run `(match $dispatcherId:ident with
        | $dispatcherMk _ _ _ ($someId $dispatcherId:ident) .. => $body
        | _ => $error $exhausted))
    -- Callbacks records unfold where proofs and the equivariance automation
    -- read their fields.
    let declaration := if (field j "result").isOk then
        Unhygienic.run `(@[reducible] def $name $binders:bracketedBinder* : $resultType := $body)
      else Unhygienic.run `(def $name $binders:bracketedBinder* : $resultType := $body)
    -- A simple definition has a declValSimple containing :=, body, suffix, and where.
    let attach (suffix : Syntax) : TSyntax `command :=
      let definition := declaration.raw[1]
      let value := definition[3].setArg 2 suffix
      ⟨declaration.raw.setArg 1 (definition.setArg 3 value)⟩
    match field j "termination_suffix", field j "measure" with
    | .ok _, _ => if depth then pure declaration else
      pure (attach (← leanSuffix map info name.getId (← field j "termination_suffix")))
    | .error _, .ok coordinates =>
      -- Lexicographic coordinates are constants or a parameter's size plus an offset.
      let coordinates ← (← coordinates.getArr?).mapM fun coordinate => do
        if let .ok value := field coordinate "const" then
          fields coordinate ["const"]
          pure (⟨Syntax.mkNumLit (toString (← value.getNat?))⟩ : TSyntax `term)
        else
          fields coordinate ["param", "offset"]
          let index ← (← field coordinate "param").getNat?
          let offset ← (← field coordinate "offset").getNat?
          let some p := params[index]? | throw "measure parameter is out of range"
          let size := Unhygienic.run `(sizeOf $p)
          if offset == 0 then pure size
          else pure (Unhygienic.run `($(Syntax.mkNumLit (toString offset)) + $size))
      if coordinates.isEmpty then throw "measure must have at least one coordinate"
      let measure ← product coordinates
      pure (attach (Unhygienic.run `(Parser.Termination.suffix| termination_by $measure)))
    | .error _, .error _ => pure declaration
  | _ => throw s!"unsupported command kind '{kind}'"
  return withSpan info.info result

/-- A server law runs its servers and client roles: the run is a definition
named after the law, `name:server`, whose runs the theorem states settle,
meeting the law's `ensures` or `reaches` property at the end. -/
private def serverLaw (j : Json) : Except String (Option (Array Json × Json)) := do
  let .ok server := field j "server" | return none
  fields server ["servers", "roles", "turns", "instances", "module", "dispatches", "publishes", "histories",
    "collector", "fairness"]
  let name ← str j "name"
  let var (name : Json) : Json := Json.mkObj [("kind", "var"), ("name", name), ("span", Json.arr #[])]
  let params := (← arr j "params").map var
  -- Law variables are never named `state`, which binds the state an invariant
  -- reads.
  let kind := if (field j "reaches").isOk then "reaches"
    else if (field j "ensures").isOk then "ensures" else "none"
  -- A call of a helper, `{name, purity, dispatches}`, of the law's module.
  let module ← field server "module"
  let callOf (helper : Json) (args : Array Json) : Except String Json := do
    fields helper ["name", "purity", "dispatches"]
    let call := Json.mkObj [("kind", "remote_call"), ("module", module),
      ("name", ← field helper "name"), ("args", Json.arr args),
      ("purity", ← field helper "purity"), ("span", Json.arr #[])]
    pure <| match field helper "dispatches" with
      | .ok dispatches => call.setObjVal! "dispatches" dispatches
      | .error _ => call
  let servers ← arr server "servers"
  -- A law over any number of clients and turns takes them as two more
  -- variables, which the statement quantifies. Its servers record each state
  -- they hold, and the statement says each satisfies the server's invariant,
  -- which the servers then do not check as they run.
  let infinite (key : String) : Bool :=
    (field server key).toOption.bind (·.getStr?.toOption) == some "infinity"
  let unbounded := infinite "turns" && infinite "instances"
  -- A law over a fixed number of clients, each taking any number of turns,
  -- is proven by the closure search, which checks that every point of every
  -- run is safe, so it states no property of its own.
  let unlimited := infinite "turns" && !infinite "instances"
  if infinite "instances" && !infinite "turns" then
    throw "a law's instances can be infinity only when its turns are"
  if unlimited && kind != "none" then
    throw "a law whose clients take any number of turns states no ensures or reaches property"
  if !unlimited && !unbounded && kind == "none" then
    throw "a law over servers states an ensures or reaches property"
  -- Whether the servers keep their histories, for a law with `:history`,
  -- which a law over any number of clients and turns does not accept yet, and
  -- one whose clients take any number of turns only with a collector, as a
  -- list of events grows with every turn.
  let histories ← match field server "histories" with
    | .ok histories => histories.getBool?
    | .error _ => pure false
  if histories && unbounded then
    throw "a law over any number of clients and turns accepts no :history yet"
  if histories && unlimited && !(field server "collector").isOk then
    throw "a law whose clients take any number of turns keeps histories only with a collector"
  -- Whether a law whose clients take any number of turns also states that
  -- they progress in every fair run, which it does unless it gives
  -- `fairness: false`.
  let progress ← match field server "fairness" with
    | .ok fairness => do
      unless unlimited do
        throw "only a law whose clients take any number of turns assumes fairness"
      fairness.getBool?
    | .error _ => pure unlimited
  let invariants := servers.map fun target => (field target "invariants").toOption
  -- Whether a law states what its servers' states settle into, or return to
  -- again and again, which only one whose clients take any number of turns,
  -- and progress, does.
  let settles := servers.any fun target => (field target "eventually_always").isOk
  let recurs := servers.any fun target => (field target "infinitely_often").isOk
  if settles && !(unlimited && progress) then
    throw "only a law whose clients take any number of turns, and that assumes fairness, states \
      :eventually_always"
  if recurs && !(unlimited && progress) then
    throw "only a law whose clients take any number of turns, and that assumes fairness, states \
      :infinitely_often"
  let lawParams := params
  let params := if unbounded then params ++ #[var (toJson "lynx_turns"), var (toJson "lynx_instances")]
    else params
  -- A server's invariant is checked by its loop, called with the law's
  -- variables and the server's state.
  let servers ← servers.mapM fun target => do
    -- What a law states a server's states settle into, or return to, is
    -- returned by its loop, called as its invariant is. A law gives a server
    -- a list of predicates of each kind, each a call with the same variables,
    -- `{var, history, bodies}`.
    let state := var (toJson "state")
    let history := var (toJson "history")
    let predicates (predicates : Json) : Except String Json := do
      let args := (lawParams.push state).push history
      let calls ← (← predicates.getArr?).mapM (callOf · args)
      pure (Json.mkObj [("var", state), ("history", history), ("bodies", Json.arr calls)])
    let target ← ["eventually_always", "infinitely_often"].foldlM (init := target) fun target key =>
      match field target key with
      | .ok found => do pure (target.setObjVal! key (← predicates found))
      | .error _ => pure target
    let .ok invariants := field target "invariants" | pure target
    if unbounded then return match target with
      | .obj entries => .obj (entries.erase "invariants")
      | other => other
    pure (target.setObjVal! "invariants" (← predicates invariants))
  let publishes ← match field server "publishes" with
    | .ok publishes => publishes.getBool?
    | .error _ => pure false
  let publishes := publishes || unbounded
  -- The callbacks of each server and client role are definitions of their
  -- own, `name:server:tm` or `name:client:rms`, which the run calls, so that
  -- proofs can name them.
  let callbacksOf (kind : String) (entry : Json) : Except String (Json × Json) := do
    let entryName ← str (← field entry "name") "value"
    let callbacksName := s!"{name}:{kind}:{entryName}"
    -- A server's callbacks say whether it publishes, as the root sets, so that
    -- they are the ones its process runs.
    let given := if kind == "server" then entry.setObjVal! "publishes" (toJson publishes) else entry
    let result :=
      if kind == "server" &&
          (field entry "behaviour").toOption.bind (·.getStr?.toOption) == some "gen_statem"
      then "gen_statem_server"
      else kind
    let body := Json.mkObj [("kind", toJson s!"{kind}_callbacks"), ("entry", given), ("span", Json.arr #[])]
    let definition := Json.mkObj [("kind", "def"), ("name", toJson callbacksName), ("params", Json.arr lawParams),
      ("body", body), ("purity", "concurrent"), ("result", toJson result), ("span", Json.arr #[])]
    let reference := Json.mkObj [("kind", "callbacks_ref"), ("name", toJson callbacksName),
      ("args", Json.arr lawParams), ("span", Json.arr #[])]
    pure (definition, entry.setObjVal! "callbacks_ref" reference)
  let servers ← servers.mapM (callbacksOf "server")
  let roles ← (← arr server "roles").mapM (callbacksOf "client")
  let callbacks := servers.map (·.1) ++ roles.map (·.1)
  let servers := servers.map (·.2)
  let roles := roles.map (·.2)
  let count (key : String) : Except String Json := do
    if unbounded then return var (toJson s!"lynx_{key}")
    if unlimited && key == "turns" then return toJson "depth"
    pure (toJson (← (← field server key).getNat?))
  let instances ← count "instances"
  let body := Json.mkObj [("kind", "servers_root"), ("servers", Json.arr servers),
    ("roles", Json.arr roles), ("turns", ← count "turns"),
    ("instances", instances), ("publishes", toJson publishes), ("span", Json.arr #[])]
  let body := if unlimited then body.setObjVal! "unlimited" (toJson true) else body
  let body := if histories then body.setObjVal! "histories" (toJson true) else body
  let body := match field server "collector" with
    | .ok collector => body.setObjVal! "collector" collector
    | .error _ => body
  let definition := Json.mkObj [("kind", "def"), ("name", toJson s!"{name}:server"),
    ("params", Json.arr params), ("body", body), ("purity", "concurrent"), ("span", Json.arr #[])]
  let definition := match field server "dispatches" with
    | .ok dispatches => definition.setObjVal! "dispatches" dispatches
    | .error _ => definition
  -- The theorem states that every run, or with `reaches` some run, of the
  -- servers settles, meeting the law's checks of the final states: its
  -- `ensures` or `reaches` property.
  let statement := match j with
    | .obj fields => Json.obj (fields.erase "server" |>.erase kind)
    | other => other
  let stated := if kind == "reaches" then "reaches" else "ensures"
  let names (entries : Array Json) : Except String (Array Json) :=
    entries.mapM (field · "name")
  let always := (field j "always").toOption
  if always.isSome && !unbounded then
    throw "only a law over any number of clients and turns states :always"
  if unbounded then
    -- The statement names the server's run, each server's invariant, and
    -- what holds at every point of every run, with the names of the servers
    -- and roles its states are read by.
    let invariants := invariants.map fun invariants => invariants.getD (Json.arr #[])
    let unboundedJson := Json.mkObj [("server", toJson s!"{name}:server"),
      ("invariants", Json.arr invariants)]
    let unboundedJson ← match always with
      | some always => do
        pure (((unboundedJson.setObjVal! "always" always).setObjVal! "servers"
          (Json.arr (← names servers))).setObjVal! "roles" (Json.arr (← names roles)))
      | none => pure unboundedJson
    let statement := match statement with
      | .obj fields => Json.obj (fields.erase "always")
      | other => other
    let statement := statement.setObjVal! "unbounded" unboundedJson
    return some (callbacks.push definition, statement)
  let instances ← (← field server "instances").getNat?
  if unlimited then
    let unlimitedJson := Json.mkObj [("server", toJson s!"{name}:server"),
      ("servers", toJson servers.size), ("roles", toJson (roles.map fun _ => instances))]
    let unlimitedJson := if histories then unlimitedJson.setObjVal! "histories" (toJson true) else unlimitedJson
    let unlimitedJson := if progress then unlimitedJson.setObjVal! "progress" (toJson true) else unlimitedJson
    let unlimitedJson := if settles then unlimitedJson.setObjVal! "settles" (toJson true) else unlimitedJson
    let unlimitedJson := if recurs then unlimitedJson.setObjVal! "recurs" (toJson true) else unlimitedJson
    let statement := statement.setObjVal! "unlimited" unlimitedJson
    return some (callbacks.push definition, statement)
  let accept := Json.mkObj [("servers", Json.arr (← names servers)),
    ("roles", Json.arr (← names roles)), ("instances", toJson instances),
    ("publishes", toJson publishes), ("checks", Json.arr #[← field j kind])]
  let run := Json.mkObj [("name", toJson s!"{name}:server"), ("purity", "concurrent")]
  let run := if histories then run.setObjVal! "histories" (toJson true) else run
  let statement := (((statement.setObjVal! stated run).setObjVal! "servers" (toJson servers.size)).setObjVal!
    "clients" (toJson (roles.size * instances))).setObjVal! "accept" accept
  return some (callbacks.push definition, statement)

/-- The termination suffix of a definition the decoder built. -/
private def suffixOf (declaration : Syntax) : Syntax :=
  declaration[1][3][2]

/-- That a definition, or each of a mutual group, is equivariant
(`Lynx.Concurrent.Equivariant`), proven by `lynx_injected_equivariant` with the
definition's own termination, so recursive calls use the theorem itself. -/
private def equivariantCommand (map : FileMap) (j : Json) (declaration : TSyntax `command) (withSuffix := true) :
    DecodeM (Option (TSyntax `command)) := do
  let info ← span map j
  let (defs, suffixes) ← match (← str j "kind") with
    | "def" => pure (#[j], #[suffixOf declaration.raw])
    | "mutual" => do
      let decls := declaration.raw[1].getArgs
      pure (← arr j "defs", decls.map suffixOf)
    | _ => return none
  let rho := mkIdent `ρ
  let owner := mkIdent `owner
  let renamingType := mkIdent ``Lynx.Concurrent.Kernel.Renaming
  let pidType := mkIdent ``Lynx.PID
  let termType := mkIdent ``Lynx.Term
  let dispatcherType := mkIdent ``Lynx.Dispatcher
  let rename := mkIdent ``Lynx.Term.rename
  let equivariantDispatcher := mkIdent ``Lynx.Dispatcher.Equivariant
  let dispatcherEquivariant := mkIdent `lynxEquivariant
  let mut theorems := #[]
  for (definition, suffix) in defs.zip suffixes do
    let params ← (← arr definition "params").mapM (param map info)
    let name ← definitionName definition params.size
    let level ← level definition "purity" "dispatches"
    let effectful := !returnsExcept level
    let pure := level == "pure"
    let mut binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) :=
      #[Unhygienic.run `(bracketedBinder| ($rho : $renamingType))]
    if effectful then binders := binders.push (Unhygienic.run `(bracketedBinder| ($owner : $pidType)))
    if !pure then binders := binders.push (Unhygienic.run `(bracketedBinder| ($dispatcherId : $dispatcherType)))
    binders := binders ++ params.map fun p => Unhygienic.run `(bracketedBinder| ($p : $termType))
    if !pure then
      binders := binders.push (Unhygienic.run
        `(bracketedBinder| ($dispatcherEquivariant : $equivariantDispatcher $rho $dispatcherId)))
    let renamed := params.map fun p => (Unhygienic.run `(($rename $rho $p)) : TSyntax `term)
    let leading : Array (TSyntax `term) := if pure then #[] else #[dispatcherId]
    let original : TSyntax `term := Unhygienic.run `($name $(leading ++ params.map (⟨·.raw⟩))*)
    let other : TSyntax `term := Unhygienic.run `($name $(leading ++ renamed)*)
    let goal : TSyntax `term := if effectful then
        Unhygienic.run `($(mkIdent ``Lynx.Concurrent.Equivariant.Rel) $rho $owner $original $other)
      else Unhygienic.run `($(mkIdent ``Lynx.Concurrent.Equivariant.XRel) $rho $original $other)
    let lemma := mkIdent (name.getId ++ `equivariant)
    let theorem_ : TSyntax `command := Unhygienic.run
      `(theorem $lemma $binders:bracketedBinder* : $goal := by lynx_injected_equivariant)
    -- The same termination as the definition's, unless it fell back to the
    -- call depth, by which the theorem then recurses structurally too. A
    -- pure definition by a partial or well-founded fixed point is related by
    -- induction on it instead, so only structural recursion carries over.
    let definition := theorem_.raw[1]
    let partialFixpoint := (suffix.find? (·.isOfKind ``Lean.Parser.Termination.partialFixpoint)).isSome
    let structural := (suffix.find? fun s => s.isAtom && s.getAtomVal.trimAscii.toString == "structural").isSome
    let copy := withSuffix && !partialFixpoint && (defs.size > 1 || structural || effectful)
    let value := if copy then definition[3].setArg 2 suffix else definition[3]
    theorems := theorems.push (⟨theorem_.raw.setArg 1 (definition.setArg 3 value)⟩ : TSyntax `command)
  let result : TSyntax `command := if theorems.size == 1 then theorems[0]!
    else Unhygienic.run `(mutual $theorems:command* end)
  return some ⟨withSpan info.info result⟩

/-- Table metadata also gives kernel-checked application equations for every
entry, so proofs can simplify dynamic calls through the program's dispatcher
without inspecting the table or duplicating callback implementations. Pure
entries preserve the call depth; others run with one level less. -/
private def declarationCommands (map : FileMap) (j : Json) : DecodeM (Array (TSyntax `command)) := do
  let errors := (← get).diagnostics.size
  let declaration ← command map j
  if (← get).diagnostics.size != errors then return #[]
  let literals := (← get).pendingLiterals
  modify fun s => { s with pendingLiterals := #[] }
  if (← str j "kind") != "fun_table" then return literals.push declaration
  let info ← span map j
  let table ← identifier (← str j "name")
  let entries ← tableEntries j
  let mut result := literals.push declaration
  let termType := mkIdent ``Lynx.Term
  let natType := mkIdent ``Nat
  let boolType := mkIdent ``Bool
  let ofTable := mkIdent ``Lynx.Dispatcher.ofTable
  let find := mkIdent ``Lynx.Dispatcher.find
  let pureCall := mkIdent ``Lynx.Dispatcher.pure
  let effectfulCall := mkIdent ``Lynx.Dispatcher.call
  let function := mkIdent ``Lynx.Term.function
  let ofExcept := mkIdent ``Lynx.Result.ofExcept
  let depth := mkIdent `depth
  -- Implicit arguments are named, so the lookup proofs elaborate against them.
  let tableArg := mkIdent `table
  let externalArg := mkIdent `external
  let moduleArg := mkIdent `module
  let nameArg := mkIdent `name
  let arityArg := mkIdent `arity
  let capturesArg := mkIdent `captures
  let argumentsArg := mkIdent `arguments
  -- The kernel checks the table's order once, and each lookup then follows from
  -- its entry's index, without comparing its key with the entries before it.
  let sorted := mkIdent (table.getId.str "sorted")
  let sortedTable := mkIdent ``Lynx.Dispatcher.sorted
  let findOfSorted := mkIdent ``Lynx.Dispatcher.find_of_sorted
  result := result.push (withSpan info.info (Unhygienic.run `(private theorem $sorted :
    $sortedTable $table = true := by decide +kernel)))
  for index in [:entries.size] do
    -- Exports the program does not translate have no equations.
    unless (field entries[index]! "body").isOk do continue
    let level ← level entries[index]! "purity" "dispatches"
    -- Entries that dispatch further run with the dispatcher one level down.
    let outer : TSyntax `term := if level == "pure" then ⟨depth.raw⟩
      else Unhygienic.run `($depth:ident + 1)
    let entry ← tableEntry map info entries[index]! (Unhygienic.run `($ofTable $table $depth:ident))
    let binders := (entry.captures ++ entry.arguments).map fun id =>
      Unhygienic.run `(bracketedBinder| ($id : $termType))
    let captures := entry.captures.map fun id => (⟨id.raw⟩ : TSyntax `term)
    let arguments := entry.arguments.map fun id => (⟨id.raw⟩ : TSyntax `term)
    let module := Syntax.mkStrLit entry.module
    let functionName := Syntax.mkStrLit entry.name
    let arity : TSyntax `term := ⟨Syntax.mkNumLit (toString arguments.size)⟩
    let body := entry.body
    -- Table entries do not depend on whether the function value is external.
    let callee : TSyntax `term :=
      Unhygienic.run `($function $externalArg:ident $module $functionName $arity #[$captures,*])
    let dispatcher : TSyntax `term := Unhygienic.run `(($ofTable $table $outer))
    let functionId := s!"{entry.module}:{entry.name}/{arguments.size}"
    -- The entry is looked up once and shared by its equations.
    let lookup := mkIdent (.str (.mkSimple functionId) "entry")
    let ctor := mkIdent (match level with
      | "pure" => ``Lynx.Term.FunEntry.pure
      | "apply" => ``Lynx.Term.FunEntry.apply
      | _ => ``Lynx.Term.FunEntry.effectful)
    let adapter := (← tableEntry map info entries[index]!).adapter
    result := result.push (withSpan info.info (Unhygienic.run `(private theorem $lookup :
      $find $table $module $functionName $arity = some ($ctor $adapter) :=
        $findOfSorted (index := $(Syntax.mkNumLit (toString index))) $sorted rfl)))
    let lemma (suffix : String) (call : Ident) (rhs : TSyntax `term) (reduce : Name) :=
      -- Equations are named after the function, such as `«maps:get/2».pure`.
      let name := mkIdent (.str (.mkSimple functionId) suffix)
      let reduce := mkIdent reduce
      withSpan info.info (Unhygienic.run `(@[simp] theorem $name ($depth:ident : $natType)
        {$externalArg:ident : $boolType} $binders:bracketedBinder* :
        $call $dispatcher $callee #[$arguments,*] = $rhs :=
        $reduce ($tableArg := $table) ($externalArg := $externalArg) ($depth:ident := $depth:ident)
          ($moduleArg := $module)
          ($nameArg := $functionName)
          ($arityArg := $arity) ($capturesArg := #[$captures,*])
          ($argumentsArg := #[$arguments,*]) $lookup (by rfl)))
    match level with
    | "pure" =>
      result := result.push (lemma "pure" pureCall body ``Lynx.Dispatcher.pure_pure)
      result := result.push (lemma "call" effectfulCall (Unhygienic.run `($ofExcept $body))
        ``Lynx.Dispatcher.call_pure)
    | "apply" =>
      result := result.push (lemma "pure" pureCall body ``Lynx.Dispatcher.pure_apply)
      result := result.push (lemma "call" effectfulCall (Unhygienic.run `($ofExcept $body))
        ``Lynx.Dispatcher.call_apply)
    | _ =>
      result := result.push (lemma "call" effectfulCall body ``Lynx.Dispatcher.call_effectful)
  return result

/-- A definition, or a group of mutually recursive ones, that receives the
dispatcher and has no termination suffix, bounded by the call depth: each runs
one level down, as receives do, so recursion through them terminates. The runner
elaborates it when Lean cannot show that the definition terminates. -/
private def boundedCommand (map : FileMap) (j : Json) : DecodeM (Option (TSyntax `command)) := do
  let defs ← match (← str j "kind") with
    | "def" => pure #[j]
    | "mutual" => arr j "defs"
    | _ => return none
  -- A group's definitions share the purity the group states.
  if (← level j "purity" "dispatches") == "pure" then return none
  let mut bounded := #[]
  for definition in defs do
    if (field definition "termination_suffix").isOk then return none
    bounded := bounded.push (definition.setObjVal! "termination_suffix"
      (Json.mkObj [("depth", true)]))
  let errors := (← get).diagnostics.size
  let literals := (← get).pendingLiterals
  let command ← command map (if (← str j "kind") == "def" then bounded[0]!
    else j.setObjVal! "defs" (toJson bounded))
  -- Its literals and diagnostics are those of the definition it bounds.
  modify fun s => { s with pendingLiterals := literals, diagnostics := s.diagnostics.extract 0 errors }
  return some command

private def commands (map : FileMap) (j : Json) : DecodeM (Array (TSyntax `command)) := do
  -- The run of a server law is a definition of its module's own file, which
  -- postludes import, and its law, in the laws file, calls it.
  let (law, run?) ← if (← str j "kind") == "server_run" then do
      fields j ["kind", "law", "span"]
      pure (← field j "law", true)
    else pure (j, false)
  let some (definitions, statement) ← serverLaw law | declarationCommands map j
  let some definition := definitions.back? | throw "a server law has a run"
  let key := s!"{← str definition "name"}/{(← arr definition "params").size}"
  modify fun s => { s with purities := s.purities.insert key "concurrent" }
  if run? then return (← definitions.mapM (declarationCommands map)).flatten
  declarationCommands map statement

end Lynx.Runner
