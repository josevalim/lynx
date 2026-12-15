module

import Lynx
import Lynx.Runner.Elab
import Lean

/-! Decoding the runner's JSON terms, patterns, guards, embedded proofs and
function table entries into Lean syntax, for `Lynx.Runner.Declarations` and
`Lynx.Runner.Command`. A module of its own so that its compiled code builds
alongside the rest of the runner. -/

namespace Lynx.Runner
open Lean
open Lean.Parser.Term (doSeqItem)

private def fields (j : Json) (allowed : List String) : Except String Unit := do
  let obj ← j.getObj?
  for (key, _) in obj.toArray do
    unless key ∈ allowed do throw s!"unsupported field '{key}'"

private def field (j : Json) (key : String) : Except String Json := j.getObjVal? key
private def str (j : Json) (key : String) : Except String String := do
  (← field j key).getStr?
private def arr (j : Json) (key : String) : Except String (Array Json) := do
  (← field j key).getArr?

/-- Nonnegative literal float segment sizes are resolved to their width, keeping
generated proofs free of runtime size computations. Other sizes are computed at runtime. -/
private def literalFloatWidth (segment : Json) (unit : Nat) : Except String (Option Nat) := do
  let size ← field segment "size"
  if (← str size "kind") == "integer" then
    let size ← (← field size "value").getInt?
    pure (if 0 ≤ size then some (size.toNat * unit) else none)
  else pure none

private inductive Location where
  | unknown
  | line (line : Nat)
  | column (position : Position)

private instance : Inhabited Location := ⟨.unknown⟩

private structure Span where
  info : SourceInfo := .synthetic 0 0 true
  location : Location := .unknown
  fileName : Option String := none

private instance : Inhabited Span := ⟨{}⟩

private structure ProofDiagnostic where
  declarationName : Name
  message : String
  location : Location
  fileName : Option String := none

private structure PatternExtraction where
  lookup : TSyntax `term
  pattern : TSyntax `term
  catchAll : Bool := false
  /-- The binder for the remaining bits of a bitstring extraction. The pattern
  then matches the extracted value only. -/
  rest : Option (TSyntax `term) := none

private structure DecodeState where
  spans : Array Span := #[]
  diagnostics : Array ProofDiagnostic := #[]
  theorems : Array (Name × Span) := #[]
  /-- Theorems that trust compiled evaluation (`trust: native`). -/
  nativeTheorems : Array Name := #[]
  /-- The source of each theorem's proof, rendered verbatim. -/
  proofSources : Array (Name × String) := #[]
  patternExtractions : Array PatternExtraction := #[]
  nextBitstringPattern : Nat := 0
  /-- Names of the pooled literals already defined in this module. -/
  literals : Std.HashSet String := {}
  /-- Definitions of pooled literals, emitted before the command using them. -/
  pendingLiterals : Array (TSyntax `command) := #[]
  /-- Whether the computation being decoded returns `Except`: it is pure, or pure
  apart from calling function values. -/
  pureContext : Bool := false
  /-- The dispatcher available to the computation being decoded, which every
  computation that is not pure receives as its first parameter. -/
  dispatcher : Option (TSyntax `term) := none
  /-- The purity of each definition in this file, by `name/arity`. -/
  purities : Std.HashMap String String := {}
  /-- The purity of calls to function values in this program, if the file makes any. -/
  dispatcherPurity : Option String := none
  /-- The most alternatives a `match` of the definition being decoded may have,
  from its termination suffix's `chunk_clauses`. -/
  chunkClauses : Option Nat := none
  /-- Whether to prove each definition equivariant (`lynx_injected_equivariant`), as
  translations for laws over any number of turns do. -/
  equivariant : Bool := false

private abbrev DecodeM := ReaderT Lean.Environment (StateT DecodeState (Except String))

/-- Replaces the identifiers of a substitution. -/
private partial def substitute (substitution : Array (Name × Syntax)) : Syntax → Syntax
  | stx@(.ident ..) => ((substitution.find? (·.1 == stx.getId)).map (·.2)).getD stx
  | .node info kind args => .node info kind (args.map (substitute substitution))
  | stx => stx

/-- Whether syntax mentions an identifier. -/
private partial def mentions (name : Name) : Syntax → Bool
  | stx@(.ident ..) => stx.getId == name
  | .node _ _ args => args.any (mentions name)
  | _ => false

/-- Whether syntax binds an identifier again: in a match alternative, a `fun`, or a `let`, `have`
or `do` declaration, the binding forms the decoder emits. -/
private partial def rebinds (name : Name) : Syntax → Bool
  | .node _ kind args =>
    let here := if kind == ``Lean.Parser.Term.matchAlt then mentions name (args[1]?.getD .missing)
      else if kind == ``Lean.Parser.Term.basicFun || kind == ``Lean.Parser.Term.letIdDecl ||
        kind == ``Lean.Parser.Term.letPatDecl ||
        kind == ``Lean.Parser.Term.doIdDecl || kind == ``Lean.Parser.Term.doPatDecl then
        mentions name (args[0]?.getD .missing)
      else false
    here || args.any (rebinds name)
  | _ => false

/-- A match whose single alternative only binds variables to variables, as
`match _0 with | vX => body`, generalized by hand: the body refers to `vX` in place of `_0`, and
the match does not generalize. Lean's `partial_fixpoint` cannot prove monotone a later match on a
binding Lean generalized against a constructor (`Dependent elimination failed: Failed to solve
equation vX = ...`). Core refers to both names in a clause, as its guards do to the parameter, so
replacing `_0` keeps facts about it about `vX` for termination proofs, as generalizing would, and
keeps the Erlang names proofs refer to. A body that binds `vX` again keeps the ordinary match. -/
private def renaming? (exprs pats : Array (TSyntax `term)) (body : TSyntax `term) :
    Option (TSyntax `term) := do
  if exprs.isEmpty || pats.size != exprs.size then none
  let mut substitution : Array (Name × Syntax) := #[]
  for pat in pats, expr in exprs do
    if pat.raw.isOfKind ``Lean.Parser.Term.hole then continue
    unless pat.raw.isIdent && pat.raw.getId.isAtomic && expr.raw.isIdent && expr.raw.getId.isAtomic do none
    if rebinds pat.raw.getId body.raw then none
    substitution := substitution.push (expr.raw.getId, mkIdent pat.raw.getId)
  let body : TSyntax `term := ⟨substitute substitution body.raw⟩
  some (Unhygienic.run `(match (generalizing := false) $[$exprs:term],* with | $[$pats:term],* => $body))

/-- A `match` of the alternatives, split into a chain of matches of at most
`chunkClauses` alternatives, each ending with one that matches the rest. Lean's
`partial_fixpoint` proves monotonicity by splitting matches, which large flat
ones make too costly. The chained alternatives rebind variable discriminants
to their own names, as `wildcards` give them. -/
private def chunkedMatch (exprs wildcards : Array (TSyntax `term))
    (cases : Array (TSyntax ``Lean.Parser.Term.matchAlt)) : DecodeM (TSyntax `term) := do
  if h : cases.size = 1 then
    if let `(Lean.Parser.Term.matchAltExpr| | $pats,* => $body) := cases[0] then
      if let some renamed := renaming? exprs pats.getElems body then return renamed
  let size := (← get).chunkClauses.getD cases.size
  let mut stop := cases.size
  let mut start := if stop > size then stop - size else 0
  let mut result := Unhygienic.run `(match $[$exprs:term],* with $(cases.extract start stop):matchAlt*)
  while start > 0 do
    stop := start
    start := if stop > size - 1 then stop - (size - 1) else 0
    let group := (cases.extract start stop).push
      (Unhygienic.run `(Lean.Parser.Term.matchAltExpr| | $wildcards,* => $result))
    result := Unhygienic.run `(match $[$exprs:term],* with $group:matchAlt*)
  return result

/-- Pure computations return `Except`, and the others `Result`. -/
private def contextual (pureName resultName : Name) : DecodeM Ident := do
  return mkIdent (if (← get).pureContext then pureName else resultName)

/-- The result type of the computation being decoded, for values of a type. -/
private def resultTypeOf (value : TSyntax `term) : DecodeM (TSyntax `term) := do
  if (← get).pureContext then
    let except := mkIdent ``Except
    let exception := mkIdent ``Lynx.Exception
    return Unhygienic.run `($except $exception $value)
  let result := mkIdent ``Lynx.Result
  return Unhygienic.run `($result $value)

/-- Embed a pure computation in the computation being decoded. -/
private def embedPure (computation : TSyntax `term) : DecodeM (TSyntax `term) := do
  if (← get).pureContext then return computation
  let ofExcept := mkIdent ``Lynx.Result.ofExcept
  return Unhygienic.run `($ofExcept $computation)

private def purityRank : String → Nat
  | "pure" => 0
  | "apply" => 1
  | "sequential" => 2
  | _ => 3

/-- The level a node runs at: its own purity, raised to the program's dispatcher
purity when the node calls function values, as `dispatchesKey` records. -/
private def resolveLevel (dispatcherPurity : Option String) (j : Json)
    (key dispatchesKey : String) :
    Except String String := do
  let level ← str j key
  unless ["pure", "sequential", "concurrent"].contains level do
    throw s!"{key} must be pure, sequential, or concurrent"
  match field j dispatchesKey with
  | .error _ => return level
  | .ok value =>
    unless (← value.getBool?) do throw s!"{dispatchesKey} must be true when present"
    let some dispatcherPurity := dispatcherPurity
      | throw s!"{dispatchesKey} requires the file's dispatcher_purity"
    return if purityRank dispatcherPurity > purityRank level then dispatcherPurity else level

private def level (j : Json) (key dispatchesKey : String) : DecodeM String := do
  resolveLevel (← get).dispatcherPurity j key dispatchesKey

/-- Pure computations and those that only call function values return `Except`. -/
private def returnsExcept (level : String) : Bool := level == "pure" || level == "apply"

/-- Why receives and definitions bounded by the depth do not return without it. -/
private def depthReason : String :=
  "the depth ran out, as each receive and each call of a function value takes one level; " ++
    "prove the law at a larger depth"

/-- The parameter through which definitions receive their dispatcher. -/
private def dispatcherId : Ident := mkIdent `lynxDispatch

/-- Decode in a context of the given purity, restoring the enclosing one. Contexts
that are not pure receive their dispatcher as `dispatcher`. -/
private def withPurity (level : String) (action : DecodeM α)
    (dispatcher : TSyntax `term := ⟨dispatcherId.raw⟩) : DecodeM α := do
  let previous := (← get)
  modify fun s => { s with
    pureContext := returnsExcept level
    dispatcher := if level == "pure" then none else some dispatcher }
  let result ← action
  modify fun s => { s with pureContext := previous.pureContext, dispatcher := previous.dispatcher }
  return result

/-- The dispatcher of the computation being decoded, which `use` requires. -/
private def requireDispatcher (use : String) : DecodeM (TSyntax `term) := do
  match (← get).dispatcher with
  | some dispatcher => pure dispatcher
  | none => throw s!"pure computations cannot {use}"

private def span (map : FileMap) (j : Json) (parent : Span := {}) : DecodeM Span := do
  let xs ← arr j "span"
  if xs.isEmpty then
    modify fun s => { s with spans := s.spans.push parent }
    return parent
  unless xs.size ≤ 2 do throw "span must be [], [line], or [line, column]"
  let line ← xs[0]!.getNat?
  let column ← if xs.size == 2 then xs[1]!.getNat? else pure 1
  unless line > 0 && column > 0 && line ≤ map.getLastLine do
    throw "span position is out of range"
  let pos := map.ofPosition ⟨line, column - 1⟩
  unless map.toPosition pos == ⟨line, column - 1⟩ do
    throw "span position is out of range"
  -- A line-only location is a zero-width anchor, not a claimed first column.
  let stop := if xs.size == 1 || pos.atEnd map.source then pos else pos.next map.source
  let result : Span := ⟨.synthetic pos stop true,
    if xs.size == 1 then .line line else .column ⟨line, column - 1⟩, none⟩
  modify fun s => { s with spans := s.spans.push result }
  return result

private def identifier (value : String) : DecodeM (TSyntax `ident) := do
  let stx ← Parser.runParserCategory (← read) `term value
  unless stx.isIdent do throw s!"invalid identifier '{value}'"
  return mkIdent stx.getId

/-- Fill quotation scaffolding only; preserve source information on spliced nodes. -/
private partial def located (info : SourceInfo) (stx : Syntax) : Syntax :=
  match stx with
  | .node old kind args => .node (if old == .none then info else old) kind (args.map (located info))
  | .atom old value => .atom (if old == .none then info else old) value
  | .ident old raw name pre => .ident (if old == .none then info else old) raw name pre
  | .missing => .missing

private def withSpan (info : SourceInfo) (stx : TSyntax k) : TSyntax k :=
  ⟨(located info stx.raw).setInfo info⟩

private def functionName (name : String) (arity : Nat) : TSyntax `ident :=
  mkIdent (Name.mkSimple s!"{name}/{arity}")

private def variableName (j : Json) : DecodeM (TSyntax `ident) := do
  let value ← field j "name"
  let name ← match value.getNat? with
    | .ok index => pure s!"_{index}"
    | .error _ => do
      match value.getStr? with
      | .ok name => pure (if name.startsWith "_" then "_v" ++ name else "v" ++ name)
      | .error _ => do
        -- Generated binders occupy a namespace that Core variable names cannot reach.
        if (field value "group").isOk then
          fields value ["group", "index"]
          pure s!"lynxMapGroup{← (← field value "group").getNat?}_{← (← field value "index").getNat?}"
        else if (field value "bitstring").isOk then
          fields value ["bitstring"]
          pure s!"lynxBits{← (← field value "bitstring").getNat?}"
        else if (field value "pattern").isOk then
          fields value ["pattern"]
          pure s!"lynxMap{← (← field value "pattern").getNat?}"
        else
          fields value ["generated"]
          let index ← (← field value "generated").getNat?
          pure s!"lynxGenerated{index}"
  return mkIdent (Name.mkSimple name)

private def param (map : FileMap) (info : Span) (j : Json) : DecodeM (TSyntax `ident) := do
  fields j ["kind", "name", "span"]
  unless (← str j "kind") == "var" do throw "parameter must be a variable"
  return withSpan (← span map j info).info (← variableName j)

private def product (values : Array (TSyntax `term)) : DecodeM (TSyntax `term) := do
  if values.isEmpty then return Unhygienic.run `(())
  let mut result := values.back!
  for value in values.toList.dropLast.reverse do
    result := Unhygienic.run `(($value, $result))
  return result

/-- Give shared continuations the enclosing computation's result type before
elaborating matches that capture them. Keep the result polymorphic for Core's
zero and multiple return values, and use applied lambdas for recursive proofs. -/
private def withContinuation (name : TSyntax `ident) (body next : TSyntax `term) :
    DecodeM (TSyntax `term) := do
  let valueType := mkIdent `lynxValue
  let bodyName := mkIdent `lynxBody
  let nextName := mkIdent `lynxNext
  let unitType := mkIdent ``Unit
  let resultType ← resultTypeOf valueType
  return Unhygienic.run `(
    (fun {$valueType : Type}
        ($bodyName : ($unitType → $resultType) → $resultType)
        ($nextName : $unitType → $resultType) => $bodyName $nextName)
      (fun $name => $body) (fun (_ : $unitType) => $next))

/-- The callbacks a server or client module defines, as an instance of the
callbacks structure `callbacksType`. Each callback fills the field named after
it, when the model uses it; the others are missing. Processes call them
directly, with the caller's dispatcher. -/
private def behaviourCallbacks (map : FileMap) (info : Span) (callbacksType : Name)
    (callbacks : Array Json) (decode : Json → DecodeM (TSyntax `term))
    (extra : Array (TSyntax `Lean.Parser.Term.structInstField) := #[]) :
    DecodeM (TSyntax `term) := do
  let modeled := getStructureFields (← read) callbacksType
  let callbacks ← callbacks.filterMapM fun callback => do
    fields callback ["name", "arity", "vars", "call"]
    let name := Name.mkSimple s!"{← str callback "name"}/{← (← field callback "arity").getNat?}"
    unless modeled.contains name do return none
    let name := mkIdent name
    let vars ← (← arr callback "vars").mapM (param map info)
    let call ← decode (← field callback "call")
    let value : TSyntax `term := if vars.isEmpty then
      Unhygienic.run `($(mkIdent ``Option.some) ($call))
    else
      Unhygienic.run `($(mkIdent ``Option.some) (fun $vars* => $call))
    pure (some (Unhygienic.run `(Lean.Parser.Term.structInstField| $name:ident := $value)))
  let callbacks := callbacks ++ extra
  pure (Unhygienic.run `({ $[$callbacks:structInstField],* }))

private partial def catchAllPattern (j : Json) : Except String Bool := do
  match ← str j "kind" with
  | "var" | "wildcard" => return true
  | "map" => return !(← arr j "entries").isEmpty
  | "bitstring_pattern" => return true
  | "alias" => catchAllPattern (← field j "pattern")
  | _ => return false

/-- Collect extraction checks during ordinary recursive pattern decoding. -/
private def withExtractions (decode : DecodeM α) : DecodeM (α × Array PatternExtraction) := do
  let saved := (← get).patternExtractions
  modify fun s => { s with patternExtractions := #[] }
  let result ← decode
  let patterns := (← get).patternExtractions
  modify fun s => { s with patternExtractions := saved }
  return (result, patterns)

/-- Queue a decoded pattern before the checks that depend on its bindings. -/
private def addExtraction (lookup pattern : TSyntax `term) (catchAll : Bool := false)
    (nested : Array PatternExtraction := #[]) (rest : Option (TSyntax `term) := none) : DecodeM Unit :=
  modify fun s => { s with
    patternExtractions := (s.patternExtractions.push ⟨lookup, pattern, catchAll, rest⟩) ++ nested }

/-- Match extracted values with the clause's fallthrough continuation. -/
private def patternMatches (patterns : Array PatternExtraction)
    (body fallback : TSyntax `term) : TSyntax `term := Id.run do
  let mut branch := body
  let extracted := mkIdent `lynxExtracted
  let extract := mkIdent ``Lynx.Term.Bitstring.extract
  for extraction in patterns.reverse do
    let lookup := extraction.lookup
    let pat := extraction.pattern
    branch := if extraction.catchAll then
      Unhygienic.run `(match ($lookup) with | $pat => $branch)
    else if let some rest := extraction.rest then
      let found := if pat.raw.isIdent then Unhygienic.run `(fun $pat $rest => $branch)
        else Unhygienic.run `(fun $extracted:ident $rest => match $extracted:ident with
          | $pat => $branch | _ => $fallback)
      Unhygienic.run `($extract ($lookup) $found (fun _ => $fallback))
    else
      Unhygienic.run `(match ($lookup) with | $pat => $branch | _ => $fallback)
  return branch

/-- Source locations, and whether a literal is pooled, do not affect
literal-key identity. -/
private partial def withoutSpans : Json → Json
  | .arr values => .arr (values.map withoutSpans)
  | .obj fields => Json.mkObj (fields.toArray.toList.filterMap fun (key, value) =>
      if key == "span" || key == "pooled" then none else some (key, withoutSpans value))
  | value => value

/-- Whether a ground term is written alike exactly when it is equal to
another: atoms, integers, floats, literal bitstrings (whole bytes and the bits
of the last), `[]`, and tuples and lists of them. Maps may be written with
their entries in any order. -/
private partial def canonicalKey (key : Json) : Bool :=
  match key.getObjValAs? String "kind" with
  | .ok "atom" | .ok "integer" | .ok "float" | .ok "nil" | .ok "bitstring" => true
  | .ok "tuple" =>
    match key.getObjValAs? (Array Json) "elements" with
    | .ok elements => elements.all canonicalKey
    | .error _ => false
  | .ok "cons" =>
    match key.getObjVal? "head", key.getObjVal? "tail" with
    | .ok head, .ok tail => canonicalKey head && canonicalKey tail
    | _, _ => false
  | _ => false

private def literalMapKeys? (pattern : Json) : Except String (Option (Array Json)) := do
  unless (← str pattern "kind") == "map" do return none
  fields pattern ["kind", "entries", "span"]
  let entries ← arr pattern "entries"
  if entries.isEmpty then return none
  let mut keys := #[]
  for entry in entries do
    fields entry ["key", "value", "span"]
    let key ← field entry "key"
    unless (← str key "kind") ∈ ["atom", "integer", "float", "binary", "bitstring", "nil"] do
      return none
    keys := keys.push (withoutSpans key)
  return some (keys.qsort fun a b => a.compress < b.compress)

/-- Share literal-key extraction across consecutive clauses. Move their value
patterns and guards into an ordinary inner match; a label shares fallthrough. -/
private def groupMapCases (j : Json) : DecodeM (Option Json) := do
  let clauses ← arr j "cases"
  let expressions ← arr j "expressions"
  let nodeSpan ← field j "span"
  for start in [:clauses.size] do
    let patterns ← arr clauses[start]! "patterns"
    let signatures ← patterns.mapM fun pat => do return ← literalMapKeys? pat
    unless signatures.any (·.isSome) do continue
    unless patterns.size == expressions.size do throw "match case must have one pattern per expression"
    let mut stop := start + 1
    while stop < clauses.size do
      let next ← arr clauses[stop]! "patterns"
      if next.size != patterns.size then break
      let mut same := true
      for i in [:patterns.size] do
        if let some keys := signatures[i]! then
          if (← literalMapKeys? next[i]!) != some keys then same := false
      unless same do break
      stop := stop + 1
    if stop == start + 1 then continue
    let group := (← get).spans.size
    let binder (index : Nat) := Json.mkObj [("kind", toJson "var"),
      ("name", Json.mkObj [("group", toJson group), ("index", toJson index)]), ("span", nodeSpan)]
    let mut values := #[]
    let mut outerPatterns := #[]
    for i in [:patterns.size] do
      let pat := patterns[i]!
      if signatures[i]!.isSome then
        let mut entries := #[]
        for entry in ← arr pat "entries" do
          let value := binder values.size
          values := values.push value
          entries := entries.push (entry.setObjVal! "value" value)
        outerPatterns := outerPatterns.push (pat.setObjVal! "entries" (toJson entries))
      else
        let value := binder values.size
        values := values.push value
        outerPatterns := outerPatterns.push value
    let mut innerCases := #[]
    for clause in clauses.extract start stop do
      let pats ← arr clause "patterns"
      let mut innerPatterns := #[]
      for i in [:patterns.size] do
        if signatures[i]!.isSome then
          let mut entries ← arr pats[i]! "entries"
          for entry in ← arr patterns[i]! "entries" do
            let key := withoutSpans (← field entry "key")
            let some index := entries.findIdx? (fun e => withoutSpans (e.getObjValD "key") == key)
              | throw "inconsistent grouped map keys"
            innerPatterns := innerPatterns.push (← field entries[index]! "value")
            entries := entries.eraseIdxIfInBounds index
        else innerPatterns := innerPatterns.push pats[i]!
      innerCases := innerCases.push (clause.setObjVal! "patterns" (toJson innerPatterns))
    let label := toJson s!"map_group_{group}"
    let jump := Json.mkObj [("kind", toJson "jump"), ("label", label), ("span", nodeSpan)]
    let wildcard := Json.mkObj [("kind", toJson "wildcard"), ("span", nodeSpan)]
    let fallback (pats : Array Json) := Json.mkObj [("patterns", toJson pats),
      ("body", jump), ("span", nodeSpan)]
    innerCases := innerCases.push (fallback (values.map fun _ => wildcard))
    let inner := Json.mkObj [("kind", toJson "match"), ("expressions", toJson values),
      ("cases", toJson innerCases), ("span", nodeSpan)]
    let grouped := Json.mkObj [("patterns", toJson outerPatterns),
      ("body", inner), ("span", ← field clauses[start]! "span")]
    let body := j.setObjVal! "cases" (toJson (clauses.extract 0 start ++
      #[grouped, fallback (expressions.map fun _ => wildcard)]))
    let continuation ← if stop < clauses.size then
      pure (j.setObjVal! "cases" (toJson (clauses.extract stop clauses.size)))
      else do
        let tuple (elements : Array Json) := Json.mkObj [("kind", toJson "tuple"),
          ("elements", toJson elements), ("span", nodeSpan)]
        let value := if expressions.size == 1 then expressions[0]! else tuple expressions
        let atom := Json.mkObj [("kind", toJson "atom"), ("value", toJson "case_clause"), ("span", nodeSpan)]
        pure (Json.mkObj [("kind", toJson "raise"), ("class", toJson "error"),
          ("reason", tuple #[atom, value]), ("span", nodeSpan)])
    return some (Json.mkObj [("kind", toJson "label"), ("label", label),
      ("continuation", continuation), ("body", body), ("span", nodeSpan)])
  return none

/-- Helpers for collecting type tests from the positive, conjunctive part of a guard. -/
private def guardKind (j : Json) : String := (str j "kind").toOption.getD ""

private def atomIs (j : Json) (value : String) : Bool :=
  guardKind j == "atom" && (str j "value").toOption == some value

private def returned? (j : Json) : Option Json := do
  guard (guardKind j == "return")
  let values ← (arr j "values").toOption
  guard (values.size == 1)
  return values[0]!

private def returnsBool (j : Json) (value : String) : Bool :=
  (returned? j).any (atomIs · value)

/-- Core lowers short-circuit operators to matches. Leave those guards intact,
along with any guard containing a disjunction. -/
private partial def guardHasBranching (j : Json) : Bool :=
  guardKind j == "match" ||
  (guardKind j == "remote_call" && (str j "module").toOption == some "Erlang.erlang" &&
    ((str j "name").toOption.getD "") ∈ ["or", "orelse"]) ||
  match j with
  | .arr xs => xs.any guardHasBranching
  | .obj xs => xs.toArray.any fun (_, v) => guardHasBranching v
  | _ => false

private abbrev GuardBindings := Array (Json × Json)

private def guardLookup (bindings : GuardBindings) (name : Json) : Option Json :=
  (bindings.findSome? fun (key, value) => if key == name then some value else none)

/-- Standalone binders, including those in values extracted from map patterns.
An alias on an existing structural pattern already constrains its own type. -/
private partial def guardBinders (j : Json) : Array Json :=
  match guardKind j with
  | "var" => #[(j.getObjValD "name")]
  | "cons" => guardBinders (j.getObjValD "head") ++ guardBinders (j.getObjValD "tail")
  | "tuple" => ((arr j "elements").toOption.getD #[]).flatMap guardBinders
  | "map" => ((arr j "entries").toOption.getD #[]).flatMap fun e => guardBinders (e.getObjValD "value")
  | "alias" => guardBinders (j.getObjValD "pattern")
  | _ => #[]

private def typePattern? (j : Json) : Option Json := do
  guard (guardKind j == "remote_call" && (str j "module").toOption == some "Erlang.erlang")
  let args ← (arr j "args").toOption
  guard (args.size == 1 && guardKind args[0]! == "var")
  let constructor ← match (str j "name").toOption.getD "" with
    | "is_integer" => some "integer"
    | "is_float" => some "float"
    | "is_atom" => some "atom"
    | "is_tuple" => some "tuple"
    | "is_map" => some "map"
    | "is_pid" => some "pid"
    | "is_reference" => some "reference"
    | "is_function" => some "function"
    | "is_bitstring" => some "bitstring"
    | "is_binary" => some "binary"
    | _ => none
  return Json.mkObj [("kind", toJson "$type"), ("constructor", toJson constructor),
    ("span", j.getObjValD "span")]

/-- Follow the values that must be true, rather than every call evaluated by Core.
Only follow conjunctions and Core bind scaffolding; leave other operators intact. -/
private partial def positiveGuardCalls (j : Json) (bindings : GuardBindings := #[]) : Array Json := Id.run do
  match guardKind j with
  | "var" =>
    let some value := guardLookup bindings (j.getObjValD "name") | return #[]
    return positiveGuardCalls value (bindings.filter fun (key, _) => key != (j.getObjValD "name"))
  | "return" => return (returned? j).map (positiveGuardCalls · bindings) |>.getD #[]
  | "bind" | "try" =>
    if guardKind j == "try" && !returnsBool (j.getObjValD "handler") "false" then return #[]
    let vars := (arr j "vars").toOption.getD #[]
    if vars.size != 1 || guardKind vars[0]! != "var" then return #[]
    let name := (vars[0]!.getObjValD "name")
    return positiveGuardCalls (j.getObjValD "body")
      (#[ (name, (j.getObjValD "computation")) ] ++ bindings.filter fun (key, _) => key != name)
  | "remote_call" =>
    if (typePattern? j).isSome then return #[j]
    if (str j "module").toOption != some "Erlang.erlang" then return #[]
    let args := (arr j "args").toOption.getD #[]
    if args.size != 2 then return #[]
    if (str j "name").toOption == some "and" then
      return args.flatMap (positiveGuardCalls · bindings)
    return #[]
  | _ => return #[]

private def guardReturn (j value : Json) : Json := Json.mkObj
  [("kind", toJson "return"), ("values", toJson #[value]), ("span", (j.getObjValD "span"))]

private def guardTrue (j : Json) : Json := guardReturn j (Json.mkObj
  [("kind", toJson "atom"), ("value", toJson "true"), ("span", (j.getObjValD "span"))])

/-- Replace selected tests once, propagate Boolean constants through Core binds,
and shrink conjunctions without dropping computations that can still fail. -/
private partial def shrinkGuard (j : Json) (selected : Array Json)
    (values : GuardBindings := #[]) : Json × Array Json := Id.run do
  if let some i := selected.findIdx? (· == j) then
    return (guardTrue j, selected.eraseIdxIfInBounds i)
  if guardKind j == "var" then return (guardLookup values (j.getObjValD "name") |>.getD j, selected)
  if guardKind j ∈ ["bind", "try"] then
    let (computation, remaining) := shrinkGuard (j.getObjValD "computation") selected values
    let vars := (arr j "vars").toOption.getD #[]
    let names := vars.map (·.getObjValD "name")
    let values := values.filter fun (name, _) => !names.contains name
    if vars.size == 1 then
      if let some value := returned? computation then
        if atomIs value "true" || atomIs value "false" || guardKind value == "var" then
          return shrinkGuard (j.getObjValD "body") remaining (values.push (names[0]!, value))
    let (body, remaining) := shrinkGuard (j.getObjValD "body") remaining values
    if guardKind j == "bind" && vars.size == 1 then
      if let some value := returned? body then
        if guardKind value == "var" && value.getObjValD "name" == names[0]! then
          return (computation, remaining)
    return (j.setObjVal! "computation" computation |>.setObjVal! "body" body, remaining)
  let mut remaining := selected
  let mut result := j
  match j with
  | .arr xs =>
    let mut ys := #[]
    for x in xs do
      let (y, rest) := shrinkGuard x remaining values
      ys := ys.push y
      remaining := rest
    result := toJson ys
  | .obj xs =>
    for (key, value) in xs.toArray do
      if key ∈ ["span", "patterns", "name"] then continue
      let (value, rest) := shrinkGuard value remaining values
      result := result.setObjVal! key value
      remaining := rest
  | _ => pure ()
  if guardKind result == "remote_call" && (str result "module").toOption == some "Erlang.erlang" &&
      (str result "name").toOption == some "and" then
    let args := (arr result "args").toOption.getD #[]
    if args.size == 2 && args.all (atomIs · "true") then return (guardTrue result, remaining)
  return (result, remaining)

private partial def refineGuardPattern (j : Json) (name pattern : Json) : Json := Id.run do
  if guardKind j == "var" && (j.getObjValD "name") == name then
    return Json.mkObj [("kind", toJson "alias"), ("var", j),
      ("pattern", pattern), ("span", (j.getObjValD "span"))]
  match guardKind j with
  | "cons" => return j.setObjVal! "head" (refineGuardPattern (j.getObjValD "head") name pattern)
      |>.setObjVal! "tail" (refineGuardPattern (j.getObjValD "tail") name pattern)
  | "tuple" => return j.setObjVal! "elements" (toJson
      (((arr j "elements").toOption.getD #[]).map (refineGuardPattern · name pattern)))
  | "map" => return j.setObjVal! "entries" (toJson
      (((arr j "entries").toOption.getD #[]).map fun e =>
        e.setObjVal! "value" (refineGuardPattern (e.getObjValD "value") name pattern)))
  | "alias" => return j.setObjVal! "pattern" (refineGuardPattern (j.getObjValD "pattern") name pattern)
  | _ => return j

/-- Terms such as `match`, `if`, and `do` parse as `do` elements when written in a
`do` block. Parenthesize them so rendered source parses back to the same terms. -/
private def doTerm (term : TSyntax `term) : TSyntax `term :=
  let kinds := [``Parser.Term.do, ``Parser.Term.match, ``termIfThenElse, ``termDepIfThenElse,
    ``termIfLet, ``Parser.Term.let, ``Parser.Term.have]
  if kinds.any term.raw.isOfKind then Unhygienic.run `(($term)) else term

/-- Refine only locally bound variables. Core sometimes tests a scrutinee variable
instead of the fresh whole-value binder; map that name to the pattern binder. -/
private def refineGuardClause (c : Json) (expressions : Array Json) (receiveClause := false) : DecodeM Json := do
  let .ok guard := field c "guard" | return c
  if guardHasBranching guard then return c
  let patterns ← if receiveClause then pure #[← field c "pattern"] else arr c "patterns"
  let binders := patterns.flatMap guardBinders
  let mut aliases : GuardBindings := #[]
  for i in [:min patterns.size expressions.size] do
    if guardKind patterns[i]! == "var" && guardKind expressions[i]! == "var" then
      aliases := aliases.push (expressions[i]!.getObjValD "name", patterns[i]!.getObjValD "name")
  let mut refinements : GuardBindings := #[]
  let mut selected := #[]
  for call in positiveGuardCalls guard do
    let some pattern := typePattern? call | continue
    let args ← arr call "args"
    let source := (args[0]!.getObjValD "name")
    let name := if binders.contains source then source else (guardLookup aliases source).getD source
    unless binders.contains name do continue
    if refinements.any (fun (key, _) => key == name) then continue
    refinements := refinements.push (name, pattern)
    selected := selected.push call
  if refinements.isEmpty then return c
  let (guard, _) := shrinkGuard guard selected
  let mut c := c.setObjVal! "guard" guard
  if !receiveClause && returnsBool guard "true" then
    c := Json.mkObj ((← c.getObj?).toArray.toList.filter fun (key, _) => key != "guard")
  let mut patterns := patterns
  for (name, pattern) in refinements do
    patterns := patterns.map (refineGuardPattern · name pattern)
  return if receiveClause then c.setObjVal! "pattern" patterns[0]!
    else c.setObjVal! "patterns" (toJson patterns)

mutual

private partial def term (map : FileMap) (parent : Span) (pattern : Bool)
    (j : Json) : DecodeM (TSyntax `term) := do
  -- Named literals are pooled: defined once per module, before the command
  -- using them, and referred to by name. Patterns need their constructors.
  if let .ok name := str j "pooled" then
    let unnamed := Json.mkObj ((← j.getObj?).toArray.toList.filter (·.1 != "pooled"))
    if pattern then return ← term map parent pattern unnamed
    let id := mkIdent (Name.mkSimple name)
    unless (← get).literals.contains name do
      let decoded ← term map parent false unnamed
      let termType := mkIdent ``Lynx.Term
      let definition := Unhygienic.run `(def $id : $termType := $decoded)
      modify fun s => { s with literals := s.literals.insert name,
                               pendingLiterals := s.pendingLiterals.push definition }
    return id
  let info ← span map j parent
  let kind ← str j "kind"
  if pattern && kind ∈ ["local_call", "remote_call", "fun_call", "gen_server", "gen_statem", "servers_root", "bind", "return", "raise", "raise_dynamic", "reraise", "nonzero_width", "orelse", "andalso", "in", "match", "receive", "try", "stacktrace", "label", "jump"] then
    throw s!"{kind} is not valid in patterns"
  let result ← match kind with
  | "$type" => do
    unless pattern do throw "type refinement is only valid in patterns"
    fields j ["kind", "constructor", "span"]
    let name ← str j "constructor"
    let ctor := mkIdent (``Lynx.Term ++ Name.mkSimple (if name == "binary" then "bitstring" else name))
    match name with
    | "integer" | "float" | "atom" | "tuple" | "map" | "pid" | "reference" =>
      pure (Unhygienic.run `($ctor _))
    | "bitstring" => pure (Unhygienic.run `($ctor _ _ _))
    | "binary" => pure (Unhygienic.run `($ctor _ 0 _))
    | "function" => pure (Unhygienic.run `($ctor _ _ _ _ _))
    | _ => throw "unsupported type refinement"
  | "wildcard" => do
    fields j ["kind", "span"]
    unless pattern do throw "wildcard is only valid in patterns"
    pure (Unhygienic.run `(_))
  | "var" => do
    fields j ["kind", "name", "span"]
    pure ⟨(← variableName j).raw⟩
  | "alias" => do
    fields j ["kind", "var", "pattern", "span"]
    unless pattern do throw "alias is only valid in patterns"
    let var ← param map info (← field j "var")
    let pat ← term map info true (← field j "pattern")
    pure (Unhygienic.run `($var:ident@$pat))
  | "integer" => do
    fields j ["kind", "value", "span"]
    let value ← (← field j "value").getInt?
    let literal : TSyntax `term := ⟨← Parser.runParserCategory (← read) `term (toString value)⟩
    let ctor := mkIdent ``Lynx.Term.integer
    pure (Unhygienic.run `($ctor $literal))
  | "float" => do
    fields j ["kind", "negative", "exponent", "fraction", "span"]
    let negative ← (← field j "negative").getBool?
    let exponent ← (← field j "exponent").getNat?
    let fraction ← (← field j "fraction").getNat?
    unless exponent < 2047 do throw "float exponent must be less than 2047"
    unless fraction < 2 ^ 52 do throw "float fraction must be less than 2^52"
    let sign := mkIdent (if negative then ``Bool.true else ``Bool.false)
    let exponent : TSyntax `term := ⟨Syntax.mkNumLit (toString exponent)⟩
    let fraction : TSyntax `term := ⟨Syntax.mkNumLit (toString fraction)⟩
    let ctor := mkIdent ``Lynx.Term.float
    pure (Unhygienic.run `($ctor ⟨$sign, $exponent, $fraction⟩))
  | "cutoff" => do
    fields j ["kind", "span", "function"]
    unless !pattern do throw "translation cutoff is only valid in computations"
    -- The function cut off, as reports name it.
    let function := (str j "function").toOption.getD "a function"
    embedPure (Unhygienic.run `($(mkIdent ``Lynx.Except.cutoff) $(Syntax.mkStrLit function)))
  | "atom" => do
    fields j ["kind", "value", "span"]
    let literal : TSyntax `term := ⟨Syntax.mkStrLit (← str j "value")⟩
    let ctor := mkIdent ``Lynx.Term.atom
    pure (Unhygienic.run `($ctor $literal))
  | "bitstring_pattern" => return ← termBitstringPattern map pattern info j
  | "bitstring" => do
    fields j ["kind", "bytes", "last_bits", "span"]
    let bytes ← (← arr j "bytes").mapM fun byte => do
      let value ← byte.getNat?
      unless value < 256 do throw "bitstring bytes must be less than 256"
      pure (⟨Syntax.mkNumLit (toString value)⟩ : TSyntax `term)
    let lastBits ← (← field j "last_bits").getNat?
    unless lastBits < 8 do throw "bitstring last_bits must be less than 8"
    unless !bytes.isEmpty || lastBits == 0 do throw "empty bitstrings must have last_bits zero"
    let ctor := mkIdent ``Lynx.Term.bitstring
    let last : TSyntax `term := ⟨Syntax.mkNumLit (toString lastBits)⟩
    unless lastBits == 0 do
      let padding := 8 - lastBits
      let value ← (← arr j "bytes").back!.getNat?
      unless value % (2 ^ padding) == 0 do throw "bitstring padding must be zero"
    if pattern then
      if lastBits == 0 then pure (Unhygienic.run `($ctor ⟨⟨[$bytes,*]⟩⟩ 0 _))
      else pure (Unhygienic.run `($ctor ⟨⟨[$bytes,*]⟩⟩ ⟨$last, _⟩ _))
    -- Deciding validity in the elaborator walks the whole array and exceeds its
    -- recursion depth on long literals: whole bytes are valid by a lemma, and
    -- the kernel decides the others.
    else if lastBits == 0 then
      let valid := mkIdent ``Lynx.Term.Bitstring.valid_aligned
      pure (Unhygienic.run `($ctor ⟨#[$bytes,*]⟩ 0 ($valid _)))
    else
      pure (Unhygienic.run `($ctor ⟨#[$bytes,*]⟩ $last (by decide +kernel)))
  | "bitstring_constructor" => return ← termBitstringConstructor map pattern info j
  | "nil" => do
    fields j ["kind", "span"]
    pure ⟨(mkIdent ``Lynx.Term.nil).raw⟩
  | "cons" => do
    fields j ["kind", "head", "tail", "span"]
    -- Proper lists build their conses through `Lynx.Term.list`, except in
    -- patterns, which need constructors.
    if !pattern then
      let pooled (node : Json) := (node.getObjVal? "pooled").toOption.isSome
      let mut heads := #[]
      let mut rest := j
      while guardKind rest == "cons" && !pooled rest do
        heads := heads.push (← field rest "head")
        rest ← field rest "tail"
      if guardKind rest == "nil" && !pooled rest then
        let elements ← heads.mapM (term map info false)
        let list := mkIdent ``Lynx.Term.list
        return withSpan info.info (Unhygienic.run `($list [$elements,*]))
    let head ← term map info pattern (← field j "head")
    let tail ← term map info pattern (← field j "tail")
    let ctor := mkIdent ``Lynx.Term.cons
    pure (Unhygienic.run `($ctor $head $tail))
  | "function" => do
    fields j ["kind", "external", "module", "name", "arity", "captures", "span"]
    let external := mkIdent (if ← (← field j "external").getBool? then ``Bool.true else ``Bool.false)
    let module := Syntax.mkStrLit (← str j "module")
    let name := Syntax.mkStrLit (← str j "name")
    let arity : TSyntax `term := ⟨Syntax.mkNumLit (toString (← (← field j "arity").getNat?))⟩
    let captures ← (← arr j "captures").mapM (term map info pattern)
    let ctor := mkIdent ``Lynx.Term.function
    pure (Unhygienic.run `($ctor $external $module $name $arity #[$captures,*]))
  | "tuple" => do
    fields j ["kind", "elements", "span"]
    let elements ← (← arr j "elements").mapM (term map info pattern)
    let ctor := mkIdent ``Lynx.Term.tuple
    -- Use Array's ordinary constructor in patterns, avoiding the array-literal
    -- match elaborator's auxiliary arity checks and equality proofs.
    if pattern then pure (Unhygienic.run `($ctor ⟨[$elements,*]⟩))
    else pure (Unhygienic.run `($ctor #[$elements,*]))
  | "map" => return ← termMap map pattern info j
  | "local_call" | "remote_call" => do
    fields j (if kind == "local_call" then ["kind", "name", "args", "span"]
      else ["kind", "module", "name", "args", "purity", "dispatches", "marked", "span"])
    let args ← (← arr j "args").mapM (term map info false)
    -- Marked calls, in code reached by laws over any number of turns, call
    -- the built-in's `_marked` variant (`Lynx.Term.Marked`).
    let marked := (field j "marked").toOption == some (.bool true)
    let name := functionName (← str j "name") args.size
    let name := if marked then mkIdent (name.getId.appendAfter "_marked") else name
    let fn ← if kind == "local_call" then pure name else do
      let namespaceId ← identifier (← str j "module")
      pure (mkIdent (namespaceId.getId ++ name.getId))
    -- Callees returning `Except` are embedded by other computations. Callees
    -- that are not pure receive the caller's dispatcher first.
    let level ← if kind == "local_call" then
        let key := s!"{← str j "name"}/{args.size}"
        match (← get).purities[key]? with
        | some level => pure level
        | none => throw s!"unknown local function {key}"
      else level j "purity" "dispatches"
    if (← get).pureContext && !returnsExcept level then
      throw s!"computations returning Except cannot call {level} functions"
    let args ← if level == "pure" then pure args
      else pure (#[← requireDispatcher s!"call {level} functions"] ++ args)
    let call := if args.isEmpty then ⟨fn.raw⟩ else Unhygienic.run `($fn $args*)
    if returnsExcept level then embedPure call else pure call
  | "fun_call" => do
    fields j ["kind", "function", "args", "span"]
    let fn ← term map info false (← field j "function")
    let args ← (← arr j "args").mapM (term map info false)
    let dispatcher ← requireDispatcher "call function values"
    let apply := mkIdent (if (← get).pureContext then ``Lynx.Dispatcher.pure else ``Lynx.Dispatcher.call)
    pure (Unhygienic.run `($apply $dispatcher $fn #[$args,*]))
  | "gen_server" => do
    fields j ["kind", "module", "callbacks", "argument", "span"]
    let dispatcher ← requireDispatcher "start servers"
    if (← get).pureContext then throw "computations returning Except cannot start servers"
    let module ← term map info false (← field j "module")
    let callbacks ← behaviourCallbacks map info `Lynx.Servers.GenServer.Callbacks
      (← arr j "callbacks") (term map info false)
    let argument ← term map info false (← field j "argument")
    let start := mkIdent `Lynx.Servers.GenServer.start
    pure (Unhygienic.run `($start $dispatcher $module $callbacks $argument))
  | "gen_statem" => do
    fields j ["kind", "module", "callbacks", "argument", "has_format_status", "options", "span"]
    let dispatcher ← requireDispatcher "start servers"
    if (← get).pureContext then throw "computations returning Except cannot start servers"
    let module ← term map info false (← field j "module")
    let hasFormatStatus ← match field j "has_format_status" with
      | .ok value => value.getBool?
      | .error _ => pure false
    let flag := mkIdent (if hasFormatStatus then ``Bool.true else ``Bool.false)
    let extra := #[Unhygienic.run `(Lean.Parser.Term.structInstField|
      hasFormatStatus := $(mkIdent ``Option.some) $flag)]
    let callbacks ← behaviourCallbacks map info `Lynx.Servers.GenStatem.Callbacks
      (← arr j "callbacks") (term map info false) extra
    let argument ← term map info false (← field j "argument")
    match field j "options" with
    | .ok options => do
      let options ← term map info false options
      let start := mkIdent `Lynx.Servers.GenStatem.startWithOptions
      pure (Unhygienic.run `($start $dispatcher $module $callbacks $argument $options))
    | .error _ =>
      let start := mkIdent `Lynx.Servers.GenStatem.start
      pure (Unhygienic.run `($start $dispatcher $module $callbacks $argument))
  | "servers_root" => return ← termServersRoot map info j
  -- The callbacks of a law's server or client role, and a call of the
  -- definition that holds them.
  | "server_callbacks" => do
    fields j ["kind", "entry", "span"]
    return ← serverCallbacks map info (← field j "entry")
  | "client_callbacks" => do
    fields j ["kind", "entry", "span"]
    return ← behaviourCallbacks map info `Lynx.Servers.Client.Callbacks
      (← arr (← field j "entry") "callbacks") (term map info false)
  | "callbacks_ref" => do
    fields j ["kind", "name", "args", "span"]
    let dispatcher ← requireDispatcher "run servers"
    let args ← (← arr j "args").mapM (term map info false)
    let callee := functionName (← str j "name") args.size
    return Unhygienic.run `($callee $dispatcher $args*)
  | "label" => do
    fields j ["kind", "label", "continuation", "body", "span"]
    let label := mkIdent (Name.mkSimple s!"lynxLabel_{← str j "label"}")
    let continuation ← term map info false (← field j "continuation")
    let body ← term map info false (← field j "body")
    -- Use the same applied-lambda form as match fallthrough continuations.
    withContinuation label body continuation
  | "jump" => do
    fields j ["kind", "label", "span"]
    let label := mkIdent (Name.mkSimple s!"lynxLabel_{← str j "label"}")
    pure (Unhygienic.run `($label ()))
  | "bind" => do
    fields j ["kind", "vars", "computation", "body", "span"]
    let vars ← (← arr j "vars").mapM fun binder => do
      if (← str binder "kind") == "wildcard" then term map info true binder
      else pure (⟨(← param map info binder).raw⟩ : TSyntax `term)
    let var ← product vars
    let computation := doTerm (← term map info false (← field j "computation"))
    let body ← term map info false (← field j "body")
    -- Identifier binds retain the return witnesses introduced by wf preprocessing.
    let item ← if var.raw.isIdent then do
      let id : TSyntax `ident := ⟨var.raw⟩
      pure (withSpan info.info (Unhygienic.run `(doSeqItem| let $id:ident ← $computation:term)))
    else pure (withSpan info.info (Unhygienic.run `(doSeqItem| let $var:term ← $computation:term)))
    -- Consecutive Core binds share one block; preserve locations on each statement.
    match body with
    | `(do $items:doSeqItem*) => pure (Unhygienic.run `(do $item:doSeqItem $items:doSeqItem*))
    | _ =>
      let last := Unhygienic.run `(doSeqItem| $(doTerm body):term)
      pure (Unhygienic.run `(do $item:doSeqItem $last:doSeqItem))
  | "return" => do
    fields j ["kind", "values", "span"]
    let values ← (← arr j "values").mapM (term map info false)
    let value ← product values
    -- `pure` remains local to this computation, including inside a bind's RHS.
    let pureId := mkIdent `pure
    pure (Unhygienic.run `($pureId $value))
  | "raise" => do
    fields j ["kind", "class", "reason", "span"]
    let ctor ← match ← str j "class" with
      | "error" => pure (mkIdent ``Lynx.Exception.error)
      | "throw" => pure (mkIdent ``Lynx.Exception.throw)
      | "exit" => pure (mkIdent ``Lynx.Exception.exit)
      | other => throw s!"unsupported exception class '{other}'"
    let reason ← term map info false (← field j "reason")
    let error ← contextual ``Except.error ``Lynx.Result.error
    pure (Unhygienic.run `($error ($ctor $reason)))
  | "in" => do
    fields j ["kind", "value", "elements", "span"]
    let value ← term map info false (← field j "value")
    let elements ← (← arr j "elements").mapM (term map info false)
    let member := mkIdent ``Lynx.Term.isMember
    let ok ← contextual ``Except.ok ``Lynx.Result.ok
    pure (Unhygienic.run `($ok ($member $value [$elements,*])))
  | "orelse" | "andalso" => do
    fields j ["kind", "left", "right", "badbool", "span"]
    let left ← term map info false (← field j "left")
    let right ← term map info false (← field j "right")
    let combinator ← if kind == "orelse" then contextual ``Lynx.Except.orElse ``Lynx.Result.orElse
      else contextual ``Lynx.Except.andAlso ``Lynx.Result.andAlso
    -- Elixir's strict operators raise badbool instead of badarg.
    match (j.getObjValAs? Bool "badbool").toOption with
    | some true => pure (Unhygienic.run `($combinator $left $right true))
    | _ => pure (Unhygienic.run `($combinator $left $right))
  | "nonzero_width" => do
    fields j ["kind", "size", "body", "span"]
    let size ← term map info false (← field j "size")
    let body ← term map info false (← field j "body")
    let zero := mkIdent ``Lynx.Term.Bitstring.zeroWidth
    -- The named check lets termination proofs use the nonzero width.
    let nonzero := mkIdent `lynxNonzero
    let error ← contextual ``Except.error ``Lynx.Result.error
    pure (Unhygienic.run `(if $nonzero:ident : $zero $size = Bool.true then
      $error (Lynx.Exception.error (Lynx.Term.atom "badarg")) else $body))
  | "try" => do
    fields j ["kind", "computation", "vars", "body", "exception_vars", "handler", "span"]
    let vars ← (← arr j "vars").mapM (param map info)
    let binder ← product (vars.map fun v => ⟨v.raw⟩)
    let evars ← (← arr j "exception_vars").mapM (param map info)
    unless evars.size == 2 || evars.size == 3 do
      throw "try requires class/reason and an optional raw exception variable"
    let computation ← term map info false (← field j "computation")
    let body ← term map info false (← field j "body")
    let handler ← term map info false (← field j "handler")
    let exception := if evars.size == 3 then evars[2]! else mkIdent `lynxException
    let classVar := evars[0]!
    let reasonVar := evars[1]!
    let exceptionClass := mkIdent ``Lynx.Exception.classTerm
    let reason := mkIdent ``Lynx.Exception.reason
    let tryWith ← contextual ``Lynx.Except.tryWith ``Lynx.Result.tryWith
    -- `have` keeps the class and reason out of the local context as `let`
    -- values, so `partial_fixpoint` can split handler matches on them.
    pure (Unhygienic.run `($tryWith $computation (fun $binder:term => $body)
      (fun $exception:ident =>
        have $classVar := $exceptionClass $exception:ident
        have $reasonVar := $reason $exception:ident
        $handler)))
  | "stacktrace" => do
    fields j ["kind", "exception", "span"]
    let exception ← term map info false (← field j "exception")
    let stacktrace := mkIdent ``Lynx.Exception.stacktrace
    let ok ← contextual ``Except.ok ``Lynx.Result.ok
    pure (Unhygienic.run `($ok ($stacktrace $exception)))
  | "reraise" => do
    fields j ["kind", "exception", "reason", "span"]
    let exception ← term map info false (← field j "exception")
    let reason ← term map info false (← field j "reason")
    let withReason := mkIdent ``Lynx.Exception.withReason
    let error ← contextual ``Except.error ``Lynx.Result.error
    pure (Unhygienic.run `($error ($withReason $exception $reason)))
  | "raise_dynamic" => do
    fields j ["kind", "class", "reason", "exception", "span"]
    let exceptionClass ← term map info false (← field j "class")
    let reason ← term map info false (← field j "reason")
    let exception ← term map info false (← field j "exception")
    let classJson ← field j "class"
    if (← str classJson "kind") == "atom" then
      let ctor? := match ← str classJson "value" with
        | "error" => some (mkIdent ``Lynx.Exception.error)
        | "throw" => some (mkIdent ``Lynx.Exception.throw)
        | "exit" => some (mkIdent ``Lynx.Exception.exit)
        | _ => none
      if let some ctor := ctor? then
        let error ← contextual ``Except.error ``Lynx.Result.error
        return withSpan info.info (Unhygienic.run `($error ($ctor $reason)))
    let error ← contextual ``Except.error ``Lynx.Result.error
    let ok ← contextual ``Except.ok ``Lynx.Result.ok
    let atom := mkIdent ``Lynx.Term.atom
    let errorClass := mkIdent ``Lynx.Exception.error
    let throwClass := mkIdent ``Lynx.Exception.throw
    let exitClass := mkIdent ``Lynx.Exception.exit
    pure (Unhygienic.run `(
      let _ := $exception;
      match ($exceptionClass) with
      | $atom "error" => $error ($errorClass $reason)
      | $atom "throw" => $error ($throwClass $reason)
      | $atom "exit" => $error ($exitClass $reason)
      | _ => $ok ($atom "badarg")))
  | "receive" => return ← termReceive map info j
  | "match" => return ← termMatch map info j
  | _ => throw s!"unsupported {if pattern then "pattern" else "term"} kind '{kind}'"
  return withSpan info.info result

/-- Decodes a `bitstring_pattern` term, as `term` does. -/
private partial def termBitstringPattern (map : FileMap) (pattern : Bool) (info : Span)
    (j : Json) : DecodeM (TSyntax `term) := do
  let result ← do
      fields j ["kind", "segments", "span", "input"]
      unless pattern do throw "bitstring pattern is only valid in patterns"
      let nodeSpan ← field j "span"
      let fresh : DecodeM Json := do
        let index := (← get).nextBitstringPattern
        modify fun s => { s with nextBitstringPattern := index + 1 }
        pure (Json.mkObj [("kind", toJson "var"), ("span", nodeSpan),
          ("name", Json.mkObj [("bitstring", toJson index)])])
      -- A matched variable is extracted from directly, without rebinding it.
      let binder ← match field j "input" with
        | .ok input => pure input
        | .error _ => fresh
      let input ← term map info true binder
      let mut remaining := input
      let accepted := Unhygienic.run `(Bool.true)
      let segments ← arr j "segments"
      let mut trailing := false
      for i in [:segments.size] do
        let segment := segments[i]!
        let segmentType ← str segment "type"
        let si ← span map segment info
        let value ← field segment "value"
        if segmentType == "binary" && i + 1 == segments.size then do
          fields segment ["type", "value", "size", "unit", "span"]
          let unit ← (← field segment "unit").getNat?
          unless 1 ≤ unit && unit ≤ 256 do throw "bitstring segment unit must be in 1..256"
          let unit : TSyntax `term := ⟨Syntax.mkNumLit (toString unit)⟩
          let size ← term map si false (← field segment "size")
          let extract := mkIdent ``Lynx.Term.Bitstring.matchTail
          trailing := true
          let lookup := Unhygienic.run `($extract $remaining $size $unit)
          addExtraction lookup accepted
          let (pat, nested) ← withExtractions (term map si true value)
          addExtraction remaining pat (← catchAllPattern value) nested
        else do
          let little ← if segmentType == "binary" then pure (mkIdent ``Bool.false) else
            match ← str segment "endian" with
            | "big" => pure (mkIdent ``Bool.false)
            | "little" => pure (mkIdent ``Bool.true)
            | other => throw s!"unsupported bitstring endianness '{other}'"
          let next ← fresh
          let rest ← term map si false next
          let extract ← if segmentType == "binary" then do
            fields segment ["type", "value", "size", "unit", "span"]
            let size ← term map si false (← field segment "size")
            let unit ← (← field segment "unit").getNat?
            unless 1 ≤ unit && unit ≤ 256 do throw "bitstring segment unit must be in 1..256"
            let unit : TSyntax `term := ⟨Syntax.mkNumLit (toString unit)⟩
            let extract := mkIdent ``Lynx.Term.Bitstring.matchBinary
            pure (Unhygienic.run `($extract $remaining $size $unit))
          else if segmentType == "integer" then do
            fields segment ["type", "value", "size", "unit", "signed", "endian", "span"]
            let size ← term map si false (← field segment "size")
            let unit ← (← field segment "unit").getNat?
            unless 1 ≤ unit && unit ≤ 256 do throw "integer segment unit must be in 1..256"
            let unit : TSyntax `term := ⟨Syntax.mkNumLit (toString unit)⟩
            let signed ← if ← (← field segment "signed").getBool? then pure (mkIdent ``Bool.true)
              else pure (mkIdent ``Bool.false)
            let extract := mkIdent ``Lynx.Term.Bitstring.matchInteger
            pure (Unhygienic.run `($extract $remaining $size $unit $signed $little))
          else if segmentType == "float" then do
            fields segment ["type", "value", "size", "unit", "endian", "span"]
            let unit ← (← field segment "unit").getNat?
            unless 1 ≤ unit && unit ≤ 256 do throw "float segment unit must be in 1..256"
            let width ← match ← literalFloatWidth segment unit with
              | some width => pure ⟨Syntax.mkNumLit (toString width)⟩
              | none => do
                let size ← term map si false (← field segment "size")
                let unit : TSyntax `term := ⟨Syntax.mkNumLit (toString unit)⟩
                let floatWidth := mkIdent ``Lynx.Term.Bitstring.floatWidth
                pure (Unhygienic.run `($floatWidth $size $unit))
            let extract := mkIdent ``Lynx.Term.Bitstring.matchFloat
            pure (Unhygienic.run `($extract $remaining $width $little))
          else if segmentType == "utf8" || segmentType == "utf16" || segmentType == "utf32" then do
            fields segment ["type", "value", "endian", "span"]
            if segmentType == "utf8" then do
              let extract := mkIdent ``Lynx.Term.Bitstring.matchUtf8
              pure (Unhygienic.run `($extract $remaining))
            else do
              let extract := mkIdent (if segmentType == "utf16" then
                ``Lynx.Term.Bitstring.matchUtf16 else ``Lynx.Term.Bitstring.matchUtf32)
              pure (Unhygienic.run `($extract $remaining $little))
          else throw s!"unsupported bitstring pattern segment '{segmentType}'"
          remaining := rest
          let (pat, nested) ← withExtractions (term map si true value)
          addExtraction extract pat false nested (rest := some rest)
      unless trailing do
        let finish := mkIdent ``Lynx.Term.Bitstring.matchEnd
        let lookup := Unhygienic.run `($finish $remaining)
        addExtraction lookup accepted
      pure input
  return withSpan info.info result

/-- Decodes a `bitstring_constructor` term, as `term` does. -/
private partial def termBitstringConstructor (map : FileMap) (pattern : Bool) (info : Span)
    (j : Json) : DecodeM (TSyntax `term) := do
  let result ← do
      fields j ["kind", "segments", "span"]
      if pattern then throw "bitstring construction is not a pattern"
      let segments ← (← arr j "segments").mapM fun segment => do
        let segmentType ← str segment "type"
        match segmentType with
        | "integer" => fields segment ["type", "value", "size", "unit", "signed", "endian", "span"]
        | "float" => fields segment ["type", "value", "size", "unit", "endian", "span"]
        | "binary" => fields segment ["type", "value", "size", "unit", "span"]
        | "utf8" | "utf16" | "utf32" => fields segment ["type", "value", "endian", "span"]
        | other => throw s!"unsupported bitstring segment type '{other}'"
        let si ← span map segment info
        let value ← term map si false (← field segment "value")
        let body ← if segmentType == "binary" then do
          let size ← term map si false (← field segment "size")
          let unit ← (← field segment "unit").getNat?
          unless 1 ≤ unit && unit ≤ 256 do throw "binary segment unit must be in 1..256"
          let unit : TSyntax `term := ⟨Syntax.mkNumLit (toString unit)⟩
          let build := mkIdent ``Lynx.Term.Bitstring.binarySegment
          pure (Unhygienic.run `($build $value $size $unit))
        else do
          let little ← match ← str segment "endian" with
            | "big" => pure (mkIdent ``Bool.false)
            | "little" => pure (mkIdent ``Bool.true)
            | other => throw s!"unsupported bitstring segment endianness '{other}'"
          if segmentType == "utf8" then do
            let build := mkIdent ``Lynx.Term.Bitstring.utf8Segment
            pure (Unhygienic.run `($build $value))
          else if segmentType == "utf16" || segmentType == "utf32" then do
            let build := mkIdent (if segmentType == "utf16" then
              ``Lynx.Term.Bitstring.utf16Segment else ``Lynx.Term.Bitstring.utf32Segment)
            pure (Unhygienic.run `($build $value $little))
          else if segmentType == "float" then do
            let unit ← (← field segment "unit").getNat?
            unless 1 ≤ unit && unit ≤ 256 do throw "float segment unit must be in 1..256"
            let width ← match ← literalFloatWidth segment unit with
              | some width => pure ⟨Syntax.mkNumLit (toString width)⟩
              | none => do
                let size ← term map si false (← field segment "size")
                let unit : TSyntax `term := ⟨Syntax.mkNumLit (toString unit)⟩
                let floatWidth := mkIdent ``Lynx.Term.Bitstring.floatWidth
                pure (Unhygienic.run `($floatWidth $size $unit))
            let build := mkIdent ``Lynx.Term.Bitstring.floatSegment
            pure (Unhygienic.run `($build $value $width $little))
          else do
            let size ← term map si false (← field segment "size")
            let unit ← (← field segment "unit").getNat?
            unless 1 ≤ unit && unit ≤ 256 do throw "integer segment unit must be in 1..256"
            let _ ← (← field segment "signed").getBool?
            let unit : TSyntax `term := ⟨Syntax.mkNumLit (toString unit)⟩
            let build := mkIdent ``Lynx.Term.Bitstring.integerSegment
            pure (Unhygienic.run `($build $value $size $unit $little))
        pure (withSpan si.info body)
      let empty := Unhygienic.run
        `(Lynx.Term.bitstring ⟨#[]⟩ 0 ($(mkIdent ``Lynx.Term.Bitstring.valid_aligned) _))
      let ok := mkIdent ``Except.ok
      let append := mkIdent ``Lynx.Term.Bitstring.append
      let bind := mkIdent ``Except.bind
      let mut body := segments.back?.getD (Unhygienic.run `($ok $empty))
      -- All segment operands are Core values: preserve segment validation order.
      -- Construction is pure, so other computations embed it.
      for segment in segments.toList.dropLast.reverse do
        body := Unhygienic.run `($bind $segment (fun lynxBinarySegment =>
          $bind $body (fun lynxBinaryTail => $append lynxBinarySegment lynxBinaryTail)))
      embedPure body
  return withSpan info.info result

/-- Decodes a `map` term, as `term` does. -/
private partial def termMap (map : FileMap) (pattern : Bool) (info : Span)
    (j : Json) : DecodeM (TSyntax `term) := do
  let result ← do
      fields j ["kind", "entries", "span"]
      if pattern then
        let entries ← arr j "entries"
        if entries.isEmpty then
          let ctor := mkIdent ``Lynx.Term.map
          return withSpan info.info (Unhygienic.run `($ctor _))
        let nodeSpan ← field j "span"
        let binder := Json.mkObj [("kind", toJson "var"),
          ("name", Json.mkObj [("pattern", toJson (← get).spans.size)]), ("span", nodeSpan)]
        let keys ← entries.mapM fun entry => do
          fields entry ["key", "value", "span"]
          let ei ← span map entry info
          term map ei false (← field entry "key")
        let values ← entries.mapM fun entry => field entry "value"
        let input ← term map info true binder
        let getMapKeys := mkIdent ``Lynx.Term.getMapKeys
        let lookup := withSpan info.info (Unhygienic.run `($getMapKeys [$keys,*] $input))
        let (values, nested) ← withExtractions (values.mapM (term map info true))
        addExtraction lookup (Unhygienic.run `([$values,*])) false nested
        return input
      let jsonEntries ← arr j "entries"
      let entries ← jsonEntries.mapM fun entry => do
        fields entry ["key", "value", "span"]
        let ei ← span map entry info
        let key ← term map ei false (← field entry "key")
        let value ← term map ei false (← field entry "value")
        pure (withSpan ei.info (Unhygienic.run `(($key, $value))))
      -- Maps bind each key once, in the order keys were first bound, as
      -- `maps:put/3` builds them. Core entries are in construction order, so
      -- distinct ground keys, whose terms are equal exactly when they are
      -- written alike, are kept in that order; other keys are put in turn,
      -- later entries taking precedence.
      let keys ← jsonEntries.mapM fun entry => return withoutSpans (← field entry "key")
      let simple := keys.all canonicalKey
      let written := (keys.map (·.compress)).qsort (· < ·)
      let distinct := (List.range (written.size - 1)).all fun i => written[i]! != written[i + 1]!
      let ctor := mkIdent ``Lynx.Term.map
      if simple && distinct then pure (Unhygienic.run `($ctor [$entries,*]))
      else
        let putAll := mkIdent ``Lynx.Term.mapPutAll
        pure (Unhygienic.run `($ctor ($putAll [] [$entries,*])))
  return withSpan info.info result

/-- The callbacks of a server of a law, with the law's invariant of its state,
which its loop checks, and what the law states its states settle into and
return to, which its loop returns at the start of each turn, each predicate
it returns to apart. -/
private partial def serverCallbacks (map : FileMap) (info : Span) (server : Json) :
    DecodeM (TSyntax `term) := do
  -- The predicates of this server's state and history, given as
  -- `{var, history, bodies}`, each a function of the state and the history.
  let predicates (key : String) : DecodeM (Array (TSyntax `term)) := do
    match field server key with
    | .ok predicate => do
      fields predicate ["var", "history", "bodies"]
      let var ← param map info (← field predicate "var")
      let history ← param map info (← field predicate "history")
      let bodies ← (← arr predicate "bodies").mapM (term map info false)
      pure (bodies.map fun body => Unhygienic.run `(fun $var:ident $history:ident => $body))
    | .error _ => pure #[]
  -- Several predicates of a kind that every state must satisfy hold
  -- together (`Lynx.Servers.GenServer.conjoin`).
  let conjoined (key : String) : DecodeM (Option (TSyntax `term)) := do
    let found ← predicates key
    let some last := found.back? | return none
    let conjoin := mkIdent ``Lynx.Servers.GenServer.conjoin
    let body := found.pop.foldr (init := last) fun first rest =>
      Unhygienic.run `(fun state history => $conjoin ($first state history) ($rest state history))
    pure (some (Unhygienic.run `($(mkIdent ``Option.some) $body)))
  -- The law's invariant of this server's state, which its loop checks,
  -- and what it states the server's states settle into and return to,
  -- which its loop returns at the start of each turn, each predicate it
  -- returns to apart.
  let invariant := match ← conjoined "invariants" with
    | some value => #[Unhygienic.run `(Lean.Parser.Term.structInstField| invariant := $value)]
    | none => #[]
  let settles := match ← conjoined "eventually_always" with
    | some value => #[Unhygienic.run `(Lean.Parser.Term.structInstField| settles := $value)]
    | none => #[]
  let recurs := match ← predicates "infinitely_often" with
    | #[] => #[]
    | found => #[Unhygienic.run `(Lean.Parser.Term.structInstField| recurs := [$found,*])]
  let publishes := match field server "publishes" with
    | .ok (.bool true) => #[Unhygienic.run `(Lean.Parser.Term.structInstField| publishes := $(mkIdent ``true))]
    | _ => #[]
  let behaviour ← match field server "behaviour" with
    | .ok value => do
      match ← value.getStr? with
      | "gen_statem" => pure "gen_statem"
      | "gen_server" => pure "gen_server"
      | other => throw s!"unsupported server behaviour '{other}'"
    | .error _ => pure "gen_server"
  if behaviour == "gen_statem" then
    let hasFormatStatus ← match field server "has_format_status" with
      | .ok value => value.getBool?
      | .error _ => pure false
    let flag := mkIdent (if hasFormatStatus then ``Bool.true else ``Bool.false)
    let extra := invariant ++ settles ++ recurs ++ publishes ++
      #[Unhygienic.run `(Lean.Parser.Term.structInstField|
        hasFormatStatus := $(mkIdent ``Option.some) $flag)]
    behaviourCallbacks map info `Lynx.Servers.GenStatem.Callbacks
      (← arr server "callbacks") (term map info false) extra
  else
    behaviourCallbacks map info `Lynx.Servers.GenServer.Callbacks
      (← arr server "callbacks") (term map info false) (invariant ++ settles ++ recurs ++ publishes)

/-- Decodes a `servers_root` term, as `term` does. -/
private partial def termServersRoot (map : FileMap) (info : Span)
    (j : Json) : DecodeM (TSyntax `term) := do
  let result ← do
      fields j ["kind", "servers", "roles", "turns", "instances", "publishes", "unlimited", "histories", "collector",
        "span"]
      let dispatcher ← requireDispatcher "run servers"
      if (← get).pureContext then throw "computations returning Except cannot run servers"
      let serversJson ← arr j "servers"
      let serversWithBehaviour ← serversJson.mapM fun server => do
        let behaviour ← match field server "behaviour" with
          | .ok value => do
            match ← value.getStr? with
            | "gen_statem" => pure "gen_statem"
            | "gen_server" => pure "gen_server"
            | other => throw s!"unsupported server behaviour '{other}'"
          | .error _ => pure "gen_server"
        pure (server, behaviour)
      let hasGenStatem := serversWithBehaviour.any fun (_, behaviour) => behaviour == "gen_statem"
      let servers ← serversWithBehaviour.mapM fun (server, behaviour) => do
        if behaviour == "gen_statem" then
          fields server ["name", "module", "callbacks", "argument", "invariants", "eventually_always",
            "infinitely_often", "callbacks_ref", "behaviour", "has_format_status"]
        else
          fields server ["name", "module", "callbacks", "argument", "invariants", "eventually_always",
            "infinitely_often", "callbacks_ref", "behaviour"]
        let name ← term map info false (← field server "name")
        let module ← term map info false (← field server "module")
        let callbacks ← match field server "callbacks_ref" with
          | .ok reference => term map info false reference
          | .error _ => serverCallbacks map info server
        let argument ← term map info false (← field server "argument")
        if behaviour == "gen_statem" then
          let spec := mkIdent `Lynx.Servers.GenStatem.Spec.mk
          let member := mkIdent `Lynx.Servers.Member.genStatem
          pure (Unhygienic.run `($member ($spec $name $module $callbacks $argument)))
        else
          let serverMk := mkIdent `Lynx.Servers.Server.mk
          let entry := Unhygienic.run `($serverMk $name $module $callbacks $argument)
          if hasGenStatem then
            let member := mkIdent `Lynx.Servers.Member.genServer
            pure (Unhygienic.run `($member ($entry)))
          else
            pure entry
      let roles ← (← arr j "roles").mapM fun role => do
        fields role ["name", "callbacks", "argument", "callbacks_ref"]
        let name ← term map info false (← field role "name")
        let callbacks ← match field role "callbacks_ref" with
          | .ok reference => term map info false reference
          | .error _ => do
            behaviourCallbacks map info `Lynx.Servers.Client.Callbacks (← arr role "callbacks")
              (term map info false)
        let argument ← term map info false (← field role "argument")
        let role := mkIdent `Lynx.Servers.Role.mk
        pure (Unhygienic.run `($role $name $callbacks $argument))
      -- A law over any number of turns and instances takes them as variables.
      let count (key : String) : DecodeM (TSyntax `term) := do
        let value ← field j key
        -- Clients taking any number of turns take as many as the call depth.
        if value.getStr?.toOption == some "depth" then
          return Unhygienic.run `($(mkIdent ``Lynx.Servers.GenServer.depth) $dispatcher)
        match value.getNat? with
        | .ok count => pure ⟨Syntax.mkNumLit (toString count)⟩
        | .error _ => do
          unless (← str value "kind") == "var" do throw s!"servers_root {key} must be a count or a variable"
          let counted ← term map info false value
          pure (Unhygienic.run `($(mkIdent `Lynx.Servers.count) $counted))
      let turns ← count "turns"
      let instances ← count "instances"
      -- Whether the servers record their states for the law's checks.
      let publishes := mkIdent (if ← (← field j "publishes").getBool? then ``true else ``false)
      let root := mkIdent (if hasGenStatem then `Lynx.Servers.rootOf else `Lynx.Servers.root)
      let unlimited := mkIdent (if (field j "unlimited").isOk then ``true else ``false)
      -- Whether the servers keep their histories, for a law with `history:`,
      -- with the law's collector, if it gives one.
      if (field j "histories").isOk then
        let collector ← match field j "collector" with
          | .ok collector => do
            fields collector ["callbacks", "argument"]
            let argument ← term map info false (← field collector "argument")
            let callbacks ← behaviourCallbacks map info `Lynx.Servers.GenServer.Collector
              (← arr collector "callbacks") (term map info false)
              #[Unhygienic.run `(Lean.Parser.Term.structInstField| argument := $argument)]
            let collectorType := mkIdent ``Lynx.Servers.GenServer.Collector
            pure (Unhygienic.run `($(mkIdent ``Option.some) ($callbacks : $collectorType)))
          | .error _ => pure (mkIdent ``Option.none)
        return Unhygienic.run `($root $dispatcher [$servers,*] [$roles,*] $turns $instances
          $publishes $unlimited $(mkIdent ``true) $collector)
      if (field j "unlimited").isOk then
        return Unhygienic.run `($root $dispatcher [$servers,*] [$roles,*] $turns $instances
          $publishes $unlimited)
      pure (Unhygienic.run `($root $dispatcher [$servers,*] [$roles,*] $turns $instances $publishes))
  return withSpan info.info result

/-- Decodes a `receive` term, as `term` does. -/
private partial def termReceive (map : FileMap) (info : Span)
    (j : Json) : DecodeM (TSyntax `term) := do
  let result ← do
      fields j ["kind", "message", "cases", "timeout", "after", "span"]
      -- Receives run one call depth down, so recursion through them terminates.
      let outer ← requireDispatcher "receive messages"
      modify fun s => { s with dispatcher := some ⟨dispatcherId.raw⟩ }
      let message ← param map info (← field j "message")
      let clauses ← (← arr j "cases").mapM (fun c => refineGuardClause c #[] true)
      let termType : TSyntax `term := ⟨(mkIdent ``Lynx.Term).raw⟩
      let unitType : TSyntax `term := ⟨(mkIdent ``Unit).raw⟩
      let unit : TSyntax `term := Unhygienic.run `(())
      let option := mkIdent ``Option
      let someId := mkIdent ``Option.some
      let noneId := mkIdent ``Option.none
      let exceptOk := mkIdent ``Except.ok
      let atomId := mkIdent ``Lynx.Term.atom
      let mut payloadTypes : Array (TSyntax `term) := #[]
      let mut payloads : Array (TSyntax `term) := #[]
      let mut patterns : Array (TSyntax `term) := #[]
      let mut lookups : Array (Array PatternExtraction) := #[]
      let mut guards : Array (TSyntax `term) := #[]
      let mut bodies : Array (TSyntax `term) := #[]
      for clause in clauses do
        fields clause ["span", "pattern", "vars", "guard", "body"]
        let ci ← span map clause info
        let vars ← (← arr clause "vars").mapM (param map ci)
        let mut payload := unit
        let mut payloadType := unitType
        for v in vars.reverse do
          let value : TSyntax `term := ⟨v.raw⟩
          if payloadType.raw == unitType.raw then
            payload := value
            payloadType := termType
          else
            payload := Unhygienic.run `(($value, $payload))
            payloadType := Unhygienic.run `($termType × $payloadType)
        payloadTypes := payloadTypes.push payloadType
        payloads := payloads.push payload
        let (pat, maps) ← withExtractions (term map ci true (← field clause "pattern"))
        patterns := patterns.push pat
        lookups := lookups.push maps
        guards := guards.push (← term map ci false (← field clause "guard"))
        bodies := bodies.push (← term map ci false (← field clause "body"))
      let sum := mkIdent ``Sum
      let inl := mkIdent ``Sum.inl
      let inr := mkIdent ``Sum.inr
      let emptyType : TSyntax `term := ⟨(mkIdent ``Empty).raw⟩
      let mut bindingType := if clauses.isEmpty then emptyType else payloadTypes.back!
      for t in payloadTypes.toList.dropLast.reverse do
        bindingType := Unhygienic.run `($sum $t $bindingType)
      let mut select : TSyntax `term := Unhygienic.run `($noneId)
      let mut alternatives : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      let toExcept := mkIdent ``Lynx.Result.toExceptRead
      let env := mkIdent `_lynxReceiveEnv
      let envType : TSyntax `term := ⟨(mkIdent ``Lynx.Environment).raw⟩
      let purity : TSyntax `term := ⟨← Parser.runParserCategory (← read) `term
        "by simp (config := { maxDischargeDepth := 64 })"⟩
      for i in [:clauses.size] do
        let mut payload := payloads[i]!
        if i + 1 < clauses.size then payload := Unhygienic.run `($inl $payload)
        for _ in [:i] do payload := Unhygienic.run `($inr $payload)
        let body := bodies[i]!
        alternatives := alternatives.push (Unhygienic.run `(Lean.Parser.Term.matchAltExpr| | $payload => $body))
      let fallback := mkIdent `lynxReceiveNext
      for i in (List.range clauses.size).reverse do
        let mut payload := payloads[i]!
        if i + 1 < clauses.size then payload := Unhygienic.run `($inl $payload)
        for _ in [:i] do payload := Unhygienic.run `($inr $payload)
        let pat := patterns[i]!
        let guard := guards[i]!
        let accepted : TSyntax `term := Unhygienic.run `($someId $payload)
        let guardJson ← field clauses[i]! "guard"
        let unconditional := (← str guardJson "kind") == "return" &&
          (match (arr guardJson "values" >>= fun values => do
              unless values.size == 1 do throw "guard must return one value"
              str values[0]! "value") with
            | .ok "true" => true
            | _ => false)
        let branch ← if unconditional then pure accepted else pure (Unhygienic.run `(
          match ($toExcept $guard $env:ident $purity) with
          | $exceptOk ($atomId "true") => $accepted
          | _ => $fallback ()))
        let branch := patternMatches lookups[i]! branch (Unhygienic.run `($fallback ()))
        let rest := select
        let catchAll ← catchAllPattern (← field clauses[i]! "pattern")
        let matched := if catchAll then Unhygienic.run `(match $message:ident with | $pat => $branch)
          else Unhygienic.run `(match $message:ident with | $pat => $branch | _ => $fallback ())
        select := if catchAll && unconditional && lookups[i]!.isEmpty then matched else Unhygienic.run `(
          let $fallback := fun (_ : $unitType) => ($rest : $option $bindingType)
          $matched)
      let selector := if clauses.isEmpty then Unhygienic.run `(fun (_ : $envType) (_ : $termType) => ($noneId : $option $bindingType))
        else Unhygienic.run `(fun ($env:ident : $envType) ($message:ident : $termType) => ($select : $option $bindingType))
      let selected := mkIdent `lynxReceived
      let continuation ← if clauses.isEmpty then pure (Unhygienic.run `(nomatch $selected:ident))
        else pure (Unhygienic.run `(match $selected:ident with $alternatives:matchAlt*))
      let timeout ← term map info false (← field j "timeout")
      let afterBody ← term map info false (← field j "after")
      let receive := mkIdent ``Lynx.Result.receiveWith
      let computation := Unhygienic.run `($receive $timeout $selector (fun
        | $someId $selected:ident => $continuation
        | $noneId => $afterBody))
      modify fun s => { s with dispatcher := some outer }
      let dispatcherMk := mkIdent ``Lynx.Dispatcher.mk
      let error := mkIdent ``Lynx.Result.error
      let exhausted : TSyntax `term := Unhygienic.run
        `($(mkIdent ``Lynx.Exception.exhaustedBy) $(Syntax.mkStrLit depthReason))
      pure (Unhygienic.run `(match $outer:term with
        | $dispatcherMk _ _ _ ($someId $dispatcherId:ident) .. => $computation
        | _ => $error $exhausted))
  return withSpan info.info result

/-- Decodes a `match` term, as `term` does. -/
private partial def termMatch (map : FileMap) (info : Span)
    (j : Json) : DecodeM (TSyntax `term) := do
  let result ← do
      fields j ["kind", "expressions", "cases", "span"]
      if let some grouped ← groupMapCases j then return ← term map info false grouped
      let exprJson ← arr j "expressions"
      let exprs ← exprJson.mapM (term map info false)
      let unit : TSyntax `term := ⟨(mkIdent ``Unit.unit).raw⟩
      let clauses ← (← arr j "cases").mapM (fun c => refineGuardClause c exprJson)
      -- Bitstring patterns on variables extract from them directly. Their positions
      -- are dropped from the match: Lean cannot derive functional induction when
      -- a match only rebinds several of a recursive function's parameters.
      let direct (pattern : Json) (i : Nat) : Bool :=
        (str pattern "kind").toOption == some "bitstring_pattern" &&
          (exprJson[i]? >>= fun e => (str e "kind").toOption) == some "var"
      let clauses ← clauses.mapM fun c => do
        let patterns ← arr c "patterns"
        pure (c.setObjVal! "patterns" (toJson (patterns.mapIdx fun i pattern =>
          if direct pattern i then pattern.setObjVal! "input" exprJson[i]! else pattern)))
      let mut nests : Array Bool := #[]
      let mut lookups : Array (Array PatternExtraction) := #[]
      let mut cases : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      for c in clauses do
        fields c (if (field c "guard").isOk then ["patterns", "guard", "body", "span"]
          else ["patterns", "body", "span"])
        let ci ← span map c info
        let (pats, maps) ← withExtractions ((← arr c "patterns").mapM (term map ci true))
        lookups := lookups.push maps
        unless pats.size == exprs.size do throw "match case must have one pattern per expression"
        let pats := if pats.isEmpty then #[unit] else pats
        let body ← term map ci false (← field c "body")
        nests := nests.push ((field c "guard").isOk || !maps.isEmpty)
        cases := cases.push (withSpan ci.info
          (Unhygienic.run `(Lean.Parser.Term.matchAltExpr| | $pats,* => $body)))
      if cases.isEmpty then throw "match requires at least one case"
      -- Core can omit the fallback when it knows an operation returns a Boolean.
      -- Term's type includes other values, so Lean still needs an exhaustive match.
      let catchAll ← clauses.anyM fun c => do
        if (field c "guard").isOk then return false
        (← arr c "patterns").allM fun p => do
          pure ((← str p "kind") ∈ ["var", "wildcard"])
      unless catchAll do
        -- Source variables always start with `v` or `_`, keeping these binders distinct.
        let unmatched : Array (TSyntax `term) := exprs.mapIdx fun i _ =>
          ⟨(mkIdent (Name.mkSimple s!"lynxUnmatched{i}")).raw⟩
        let tuple := mkIdent ``Lynx.Term.tuple
        let value ← if unmatched.size == 1 then pure unmatched[0]!
          else pure (Unhygienic.run `($tuple #[$unmatched,*]))
        let error ← contextual ``Except.error ``Lynx.Result.error
        let exception := mkIdent ``Lynx.Exception.error
        let atom := mkIdent ``Lynx.Term.atom
        let body := Unhygienic.run `($error ($exception ($tuple #[$atom "case_clause", $value])))
        cases := cases.push (Unhygienic.run `(Lean.Parser.Term.matchAltExpr| | $unmatched,* => $body))
      let exprs := if exprs.isEmpty then #[unit] else exprs
      -- Fallthrough alternatives rebind variable discriminants to their own names.
      -- Lean generalizes a matched parameter, and the remaining clauses refer to
      -- it again; with a wildcard, termination goals would lose that they are equal.
      -- A variable matched more than once is rebound only at its first position.
      let varName (i : Nat) : Option Json := do
        let e ← exprJson[i]?
        if (str e "kind").toOption == some "var" then (field e "name").toOption else none
      let wildcards : Array (TSyntax `term) := exprs.mapIdx fun i expr =>
        match varName i with
        | some name =>
          if (List.range i).any (varName · == some name) then Unhygienic.run `(_) else expr
        | none => Unhygienic.run `(_)
      if nests.contains true then
        let fallback := mkIdent `lynxMatchNext
        let guardCall ← contextual ``Lynx.Except.guard ``Lynx.Result.guard
        let error ← contextual ``Except.error ``Lynx.Result.error
        let mut result := Unhygienic.run `($error
          (Lynx.Exception.error (Lynx.Term.atom "function_clause")))
        let mut stop := cases.size
        while stop > 0 do
          let i := stop - 1
          if nests[i]?.getD false then
            let c := clauses[i]!
            let ci ← span map c info
            match cases[i]! with
            | `(Lean.Parser.Term.matchAltExpr| | $pats,* => $body) =>
              let branch ← if (field c "guard").isOk then do
                let guard ← term map ci false (← field c "guard")
                pure (Unhygienic.run `($guardCall $guard (fun _ => $body) $fallback))
                else pure body
              let branch := patternMatches lookups[i]! branch (Unhygienic.run `($fallback ()))
              let patterns ← arr c "patterns"
              let keep := (List.range pats.getElems.size).toArray.filter fun k =>
                !(patterns[k]?.map (direct · k)).getD false
              let kept := keep.map (pats.getElems[·]!)
              let keptExprs := keep.map (exprs[·]!)
              let keptWildcards := keep.map (wildcards[·]!)
              let catchAll ← keep.allM fun k => do
                match patterns[k]? with
                | some pattern => catchAllPattern pattern
                | none => pure true
              let matched := if keep.isEmpty then branch
                else if catchAll then (renaming? keptExprs kept branch).getD (Unhygienic.run `(
                  match $[$keptExprs:term],* with | $[$kept:term],* => $branch))
                else Unhygienic.run `(match $[$keptExprs:term],* with
                  | $[$kept:term],* => $branch | $[$keptWildcards:term],* => $fallback ())
              -- An applied lambda shares the continuation without leaving a recursive
              -- let-bound thunk in Lean's generated induction principle.
              result ← withContinuation fallback matched result
            | _ => throw "invalid match alternative"
            stop := i
          else
            -- Keep consecutive unconditional clauses in one ordinary match, including
            -- recursive suffixes. Guards and map patterns introduce fallback thunks.
            let mut start := i
            while start > 0 && !(nests[start - 1]?.getD false) do
              start := start - 1
            let mut group := cases.extract start stop
            let catchAll ← (clauses.extract start (min stop clauses.size)).anyM fun c => do
              (← arr c "patterns").allM fun p => do
                pure ((← str p "kind") ∈ ["var", "wildcard"])
            unless catchAll || stop > clauses.size do
              group := group.push (Unhygienic.run `(Lean.Parser.Term.matchAltExpr|
                | $wildcards,* => $result))
            result ← chunkedMatch exprs wildcards group
            stop := start
        return withSpan info.info result
      chunkedMatch exprs wildcards cases
  return withSpan info.info result

end

private def proofPosition (proofMap : FileMap) (start : Position) (indentation : Nat)
    (pos : String.Pos.Raw) : Position :=
  let p := proofMap.toPosition pos
  if p.line < 2 then start
  else ⟨start.line + p.line - 2, p.column + if p.line == 2 then start.column else indentation⟩

/-- Parsed proof nodes retain their individual ranges in the original file map,
including Unicode columns, relative to the supplied proof origin. -/
private partial def locateProof (map proofMap : FileMap) (start : Position)
    (indentation : Nat) (anchor : Span) (stx : Syntax) : DecodeM Syntax := do
  let pos? := stx.getPos?
  let stop? := stx.getTailPos?
  let mut stx := stx
  if let .node info kind args := stx then
    stx := .node info kind (← args.mapM (locateProof map proofMap start indentation anchor))
  let some pos := pos? | return stx
  let stop := stop?.getD pos
  let location := match anchor.location with
    | .unknown => Location.unknown
    | .line _ => .line (proofPosition proofMap start indentation pos).line
    | .column _ => .column (proofPosition proofMap start indentation pos)
  let info := SourceInfo.synthetic
    (map.ofPosition (proofPosition proofMap start indentation pos))
    (map.ofPosition (proofPosition proofMap start indentation stop)) true
  modify fun s => { s with spans := s.spans.push ⟨info, location, anchor.fileName⟩ }
  return stx.setInfo info

private def leanProof (map : FileMap) (parent : Span) (name : Name) (j : Json) : DecodeM (TSyntax `term × Span) := do
  fields j ["source", "file", "indentation", "span"]
  -- Proofs given apart from their module name the file they were written in.
  let info ← span map j parent
  let info ← match field j "file" with
    | .ok _ => pure { info with fileName := some (← str j "file") }
    | .error _ => pure info
  let indentation ← (← field j "indentation").getNat?
  let input := "by\n" ++ (← str j "source")
  let ctx := Parser.mkInputContext input "<proof>" (normalizeLineEndings := false)
  let parser := Parser.andthenFn Parser.whitespace (Parser.categoryParserFnImpl `term)
  let env ← read
  let parsed := parser.run ctx { env, options := {} } (Parser.getTokenTable env) (Parser.mkParserState input)
  let parsed := if parsed.allErrors.isEmpty && !ctx.atEnd parsed.pos then
    parsed.mkError "end of input" else parsed
  let start := match info.location with
    | .column p => p
    | .line line => ⟨line, 0⟩
    | .unknown => ⟨1, 0⟩
  for (pos, _, error) in parsed.allErrors do
    let p := proofPosition ctx.fileMap start indentation pos
    let location := match info.location with
      | .unknown => Location.unknown
      | .line _ => .line p.line
      | .column _ => .column p
    modify fun s => { s with diagnostics := s.diagnostics.push ⟨name, toString error, location, info.fileName⟩ }
  if !parsed.allErrors.isEmpty then return (⟨.missing⟩, info)
  return (⟨← locateProof map ctx.fileMap start indentation info parsed.stxStack.back⟩, info)

/-- Parse a termination suffix and retain the source location of every syntax node. -/
private def leanSuffix (map : FileMap) (parent : Span) (name : Name) (j : Json) : DecodeM Syntax := do
  fields j ["source", "file", "indentation", "span", "chunk_clauses"]
  let info := { (← span map j parent) with fileName := some (← str j "file") }
  let indentation ← (← field j "indentation").getNat?
  let source ← str j "source"
  if source.trimAscii.toString.isEmpty then throw "termination suffix cannot be empty"
  let input := "\n" ++ source
  let ctx := Parser.mkInputContext input "<termination suffix>" (normalizeLineEndings := false)
  let parser := Parser.andthenFn Parser.whitespace Parser.Termination.suffix.fn
  let env ← read
  let parsed := parser.run ctx { env, options := {} } (Parser.getTokenTable env) (Parser.mkParserState input)
  let parsed := if parsed.allErrors.isEmpty && !ctx.atEnd parsed.pos then
    parsed.mkError "end of input" else parsed
  let start := match info.location with
    | .column p => p
    | .line line => ⟨line, 0⟩
    | .unknown => ⟨1, 0⟩
  for (pos, _, error) in parsed.allErrors do
    let p := proofPosition ctx.fileMap start indentation pos
    let location := match info.location with
      | .unknown => Location.unknown
      | .line _ => .line p.line
      | .column _ => .column p
    modify fun s => { s with diagnostics := s.diagnostics.push ⟨name, toString error, location, info.fileName⟩ }
  if !parsed.allErrors.isEmpty then return .missing
  return ← locateProof map ctx.fileMap start indentation info parsed.stxStack.back

private structure TableEntry where
  captures : Array (TSyntax `ident)
  arguments : Array (TSyntax `ident)
  body : TSyntax `term
  adapter : TSyntax `term
  level : String
  /-- The module and name the compiler gave the function. -/
  module : String
  name : String

/-- Decode a table entry. Entries that are not pure receive their dispatcher as
the adapter's first parameter; `dispatcher` instead substitutes a given one into
the body, for stating its application equations. -/
private def tableEntry (map : FileMap) (info : Span) (entry : Json)
    (dispatcher : TSyntax `term := ⟨dispatcherId.raw⟩) : DecodeM TableEntry := do
  fields entry ["module", "name", "body", "captures", "args", "purity", "dispatches", "span",
    "exported"]
  let entryInfo ← span map entry info
  let captureIds ← (← arr entry "captures").mapM (param map entryInfo)
  let argumentIds ← (← arr entry "args").mapM (param map entryInfo)
  let captures := captureIds.map fun id => (⟨id.raw⟩ : TSyntax `term)
  let arguments := argumentIds.map fun id => (⟨id.raw⟩ : TSyntax `term)
  let level ← level entry "purity" "dispatches"
  let body ← withPurity level (dispatcher := dispatcher) <|
    term map entryInfo false (← field entry "body")
  let error := mkIdent (if returnsExcept level then ``Except.error else ``Lynx.Result.error)
  let exceptionError := mkIdent ``Lynx.Exception.error
  let atom := mkIdent ``Lynx.Term.atom
  let capturesId := mkIdent `captures
  let argsId := mkIdent `args
  -- List patterns, unlike array literal patterns, give matches equation lemmas
  -- that evaluation and simp can use.
  let adapter := Unhygienic.run `(fun $capturesId:ident $argsId:ident =>
      match ($capturesId:ident).toList, ($argsId:ident).toList with
      | [$captures,*], [$arguments,*] => $body
      | _, _ => $error ($exceptionError ($atom "badarg")))
  let adapter := if level == "pure" then adapter
    else Unhygienic.run `(fun $dispatcherId:ident => $adapter)
  return { captures := captureIds, arguments := argumentIds, body
           adapter := withSpan entryInfo.info adapter, level,
           module := ← str entry "module", name := ← str entry "name" }

/-- The entries of a function table, in the order `Lynx.Dispatcher.sorted` checks:
by arity, then name, then module. -/
private def tableEntries (j : Json) : DecodeM (Array Json) := do
  let keyed ← (← arr j "entries").mapM fun entry => do
    let arity ← match field entry "arity" with
      | .ok arity => arity.getNat?
      | .error _ => pure (← arr entry "args").size
    return (arity, ← str entry "name", ← str entry "module", entry)
  let sorted := keyed.qsort fun (arity, name, module, _) (arity', name', module', _) =>
    ((compare arity arity').then ((compare name name').then (compare module module'))).isLT
  return sorted.map (·.2.2.2)

end Lynx.Runner
