module

import Lynx
import Lynx.Runner.Elab
import Lynx.Runner.Native
import Lean
import Std.Sync.Semaphore
import all Lynx.Runner.Terms
import all Lynx.Runner.Declarations

/-! JSON runner for verification and Lean source rendering. Positions are one-based Unicode character positions.
Every syntax node requires `span`: `[]`, `[line]`, or `[line, column]`.
Nodes without a location inherit the enclosing location, if any. Line-only spans
never imply a diagnostic column. Function and variable names retain their Erlang spelling; the decoder
constructs and escapes their Lean identifiers.

Each verified file emits `{"status": "ok" | "error" | "skipped", "file": ..., "module": ...,
"time_ms": ..., "import_ms": ..., "theorems": [...], "diagnostics": [...]}`. Time includes rendering,
imports, elaboration, auditing, and artifact writing. Starting a worker and loading the
runtime are excluded. Import time is the part spent importing.
Theorems report `name` (including `/arity`) and `time_ms` for each law, from its command
until its proof is checked, while other laws elaborate alongside it.
Cached and skipped files have no theorem timings because no elaboration occurs.
Files blocked by an unsuccessful input import are skipped without elaboration.
A `{"status": "done"}` message terminates each completed request.
Each newline-delimited request includes `"command": "verify"`.
Files verify in parallel once the files they import have, and updates are flushed in
the order of the files. As Lake builds modules, each file not found in the cache verifies
in a worker process of its own, the runner's executable run as `Lynx.Runner --worker`,
which imports the compiled modules it needs from disk and exits once the file is done, so
memory stays bounded by the largest import closure instead of growing with every file's.
`LYNX_JOBS` bounds the workers running at once, by default the number of hardware threads.
The runner exits when stdin closes, abandoning any request in progress, as nobody reads
its result; its workers exit with it.
Invalid input and runner failures return `{"status": "failure", "message": "..."}`, once
every file has stopped verifying.
Each verification diagnostic has `file`, `module`, nullable `declaration`, `severity`
(error/warning/information), and `message`, with `line` and `column` included only when known.
Requests may include `options`, an object of Lean options set at the top of every
translated module. Workers also finalize their imports with them, so they apply to what
Lean realizes on demand from imported modules. Values are natural numbers, Booleans, or
strings.
Requests with a `cache_dir` cache verified files there; without one, every file verifies
from scratch. The runner keys each file by its entry, including the source of prelude and
postlude files, and the keys of the request's modules it imports, so changing a file
verifies again only the files that import it, directly or not. Input files must not
carry keys. Cached artifacts are kept separately for each set of options.
Requests may include `debug_dir`, a directory where the rendered source of every module
is written by module path, such as `Erlang/json.lean`, when a file does not verify.
With `debug` set to `"lean"` or `"olean"`, they are written even when every file verifies.
With `"olean"`, the compiled files of every verified module are also written next to its
source, such as `Erlang/json.olean`, so the directory can be added to `LEAN_PATH`.
Requests may include `check_source: true` to parse each rendered source and report
an error where it differs from the elaborated commands.
Requests may include `export`, a path where the declarations of the request's modules
and their dependencies are written in Lean's export format, for checking with
`lake check --from-export`. It is written only when every file verifies.
Verified artifacts are cached below `cache_dir/lean-VERSION-HASH`, using Lake’s compiled artifact hashes.
Only successful elaboration and axiom audits are cached; updates include a `cached` Boolean.
Input files are an ordered array of {file, module, imports, contents} objects.
Requests may include `prelude_dirs` and `postlude_dirs`, arrays of directories of Lean
modules: each `.lean` file below one is a module named by its path below it, such as
`Bdd.Core` for `Bdd/Core.lean`, elaborated as written after its header's imports, which it
declares as `import` or `public import` as usual. The modules of every directory of a kind
are ordered together, so they may import each other. Path components must be Lean
identifiers; hidden entries are skipped and links to directories rejected. Preludes verify
first, then the input files without laws, then postludes, then laws, each module after the
modules it imports. Input files import every prelude before their embedded proofs and termination
suffixes are parsed, and laws also import every postlude; no declarations leak through
request order. Requests fail when these modules import each other in a cycle, when a
prelude imports an input file or postlude, when a postlude imports laws, or when a module
is named like another, an input file or a runtime module. A module whose header imports a module
that cannot be loaded fails alone, and the files importing it are skipped.
Theorem nodes contain name, named params, an optional requires helper, an ensures or a
reaches helper, and a proof object, with an optional file where its source was written, which defaults to
the module's. Helpers are ordinary translated computations called with the theorem's
parameters. Each helper carries its level, which selects how it is stated to return true.
Helpers returning `Except` are stated directly as `= .ok true`. Other helpers are stated
through `Lynx.sequential`, except concurrent ones, which are stated through
`Lynx.concurrent`: every run of the helper ends with `ok true`. A theorem with
a reaches helper states instead that some run of it, which is concurrent,
ends with `ok true` (`Lynx.reachable`). A theorem with a `server` object
states instead that every run, or with a reaches helper some run, of its
servers and clients settles (`Lynx.Servers.concurrent`, or
`Lynx.Servers.reachable`) and meets its checks, given in an `accept` object
with the names of its servers and roles, its instances, whether it publishes,
and its `checks`, the `ensures` or `reaches` helper, called with the
final states (`Lynx.Servers.meets`). The run is a definition,
`name:server`. A server of a law may also have `invariants`, a list of
`{"name"}` objects naming helpers of the law's variables, its state and its
history, which its loop checks together (`GenServer.Callbacks.invariant`),
and likewise `eventually_always` and `infinitely_often`. Its statement is unchanged. A theorem with
`trust: "native"` may prove `lhs = true` goals by compiled evaluation
(`lynx_concurrent_native`), whose axioms its audit then accepts, and cannot be
exported. `"kernel"`, the default, accepts only the kernel's. An absent
requires helper means no assumption. Helpers that are not pure
are called through `Lynx.apply helper table depth`, which passes them the dispatcher of the
program's function table up to a call depth; an optional table names it, and it defaults
to empty. Their statements hold from some depth on: `∃ bound, ∀ depth, bound ≤ depth → …`,
except concurrent `ensures` and `reaches` properties, which hold at some depth:
`∃ depth, …`. A run that needs more depth ends `exhausted`, which handlers do not
catch and no accepted outcome is.
Proofs are elaborated against these statements as given.
Levels are `pure`, `apply`, `sequential`, and `concurrent`. Definitions, mutual groups,
table entries, remote calls, and theorem helpers state their purity (`pure`, `sequential`, or
`concurrent`) apart from calls to function values, and a `dispatches` flag, which is `true`
when present, if they make such calls. Their level is then also at least the file's
`dispatcher_purity`: the purity of calls to function values in the program, which is `apply`
when every entry of its table returns `Except`. Theorems give each helper as an object with
its `name`, `purity`, and `dispatches` flag.
Pure definitions return `Except Lynx.Exception Lynx.Term`, including those that may not
return: translation cutoffs and partial fixed points raise `Lynx.Exception.exhausted`.
Definitions at the `apply` level also return `Except`, but call function values through a
`Lynx.Dispatcher`, which every definition that is not pure receives as its first parameter.
Calls carry their callee's purity, other computations embed callees returning `Except` with
`Result.ofExcept`, and callees that are not pure receive the caller's dispatcher.
A proof object contains tactic source, nonnegative indentation, and a span locating
the first character of that source. The producer handles host delimiters and line offsets. Proof syntax keeps
its own source ranges, mapped to the supplied host locations using a synthetic file map.
Original source files are not read.
Definitions may carry a `module`, whose namespace they are declared in instead of their
file's. The producer defines cut off functions this way, in a file for each module.
Definitions may carry a termination_suffix object with Lean source, file, indentation,
and span. It is parsed as the declaration's termination clause before elaboration;
suffix diagnostics retain the supplied origin, even when it differs from the module file.
Its optional `chunk_clauses`, at least 2, splits each match of the definition with more
alternatives into a chain of matches of at most that many, each ending with one that
matches the rest, as `partial_fixpoint` proves monotonicity by splitting matches.
A termination_suffix of `{"depth": true}` instead runs a definition that receives the
dispatcher one level down, as receives do, so its recursive calls terminate. The runner
also elaborates definitions that receive the dispatcher and have no termination_suffix
this way when Lean cannot show that they terminate, reports them as information, and
records their indices as `bounded` in the cache's `result.json`, to render them.
Function values carry the module, name, and arity the compiler gave their function.
Function tables carry entry metadata: module, name, body, captures, args, purity, and span,
and `exported` when the program lists its module's exports. Exports the program does not
translate have only module, name, arity, and `exported`, and do not return when called.
The decoder builds typed callables, which receive the dispatcher unless they are pure.
Each entry also generates checked application equations through
`Lynx.Dispatcher.ofTable`. Pure entries preserve the call depth; other entries run
with the dispatcher one level down. Receives also run one level down, from the
dispatcher's `inner` level, and do not return once the depth is exhausted.
Files are elaborated in the supplied dependency order against their declared imports.
Verified files are exported to temporary modules for importing by later files.
Each file's definitions live in its module namespace, unless they name another module.
Module names arrive qualified by the producer, such as `Erlang.foo` or `Elixir.Foo`;
functions acquire `/arity` here.
Imports name other input modules or compiled Lean modules loaded from disk.
Erlang and Elixir imports without a distinct input file resolve to Lynx.Modules.Erlang.* and
Lynx.Modules.Elixir.* runtime modules.
Runtime module identities differ from their Erlang.* and Elixir.* declaration namespaces.
Verification elaborates decoded syntax directly. Rendering pretty-prints that syntax as Lean source. -/
namespace Lynx.Runner
open Lean
open Lean.Parser.Term (doSeqItem)

private def diagnostic (file moduleName severity message : String)
    (location : Location := .unknown) (declarationName : Option Name := none) : Json :=
  Json.mkObj <| [("file", toJson file), ("module", toJson moduleName),
    ("declaration", toJson (declarationName.map Name.getString!)),
    ("severity", toJson severity), ("message", toJson message)] ++
    match location with
    | .unknown => []
    | .line line => [("line", toJson line)]
    | .column pos => [("line", toJson pos.line), ("column", toJson (pos.column + 1))]

/-- Match original offsets, retaining the precision the producer actually supplied.
If ranges coincide (e.g. a column at EOF and a line-only anchor), conservatively
report the less precise location rather than inventing a column. -/
private def messageLocation (map : FileMap) (spans : Array Span) (msg : Message) :
    Option String × Location := Id.run do
  let mut result := (none, Location.unknown)
  for span in spans do
    if let .synthetic start stop _ := span.info then
      if map.toPosition start == msg.pos && some (map.toPosition stop) == msg.endPos then
        match span.location with
        | .unknown => return (span.fileName, .unknown)
        | .line line => return (span.fileName, .line line)
        | .column pos => result := (span.fileName, .column pos)
  return result

/-- Read declaration identifiers from generated syntax.
A command containing several declarations has no single declaration name. -/
private partial def declarationNames (stx : Syntax) : Array Name :=
  if stx.isOfKind ``Lean.Parser.Command.declaration then
    let id := stx[1][1]
    let id := if id.isIdent then id else id[0]
    if id.isIdent then #[id.getId] else #[]
  else
    stx.getArgs.foldl (fun names child => names ++ declarationNames child) #[]

/-- Reveal the outer computation constructor and terminal payloads without
running process effects or traversing their continuations. -/
private def normalizeComputation (computation : Expr) : MetaM Expr := do
  let computation ← Meta.withTransparency .all <| Meta.whnf computation
  if computation.isAppOfArity ``Lynx.Result.ok 2 ||
      computation.isAppOfArity ``Lynx.Result.error 2 then
    let args := computation.getAppArgs
    let payload ← Meta.withTransparency .all <| Meta.whnf args[1]!
    return mkAppN computation.getAppFn (args.set! 1 payload)
  return computation

/-- Show both sides of the original law, independently of its incomplete proof
and of simplification that may have reduced the proof goal to `False`. -/
private def comparisonDescription (type : Expr) : MetaM (Option String) := do
  -- Show the outcome a law expects with its term reduced.
  let reduceOutcome (outcome : Expr) : MetaM Expr := do
    if outcome.isAppOfArity ``Lynx.Outcome.ok 2 then
      let args := outcome.getAppArgs
      pure (mkAppN outcome.getAppFn
        (args.set! 1 (← Meta.withTransparency .all <| Meta.whnf args[1]!)))
    else pure outcome
  -- Laws state their helpers through `Lynx.sequential` or `Lynx.concurrent`; show the
  -- computation they run.
  let (actual, expected) ← if type.isAppOfArity ``Lynx.concurrent 3 then
      let args := type.getAppArgs
      pure (← normalizeComputation args[1]!, ← reduceOutcome args[2]!)
    else
      unless type.isAppOfArity ``Eq 3 do return none
      let args := type.getAppArgs
      if args[1]!.isAppOfArity ``Lynx.sequential 2 then
        pure (← normalizeComputation args[1]!.getAppArgs[1]!, ← reduceOutcome args[2]!)
      else
        let resultType ← Meta.whnf args[0]!
        unless resultType.isAppOfArity ``Lynx.Result 1 do return none
        pure (← normalizeComputation args[1]!, ← normalizeComputation args[2]!)
  -- Continuations can contain the rest of the program. Bound their rendering;
  -- the constructor and leading arguments remain visible.
  withOptions (fun opts => opts.set `pp.maxSteps (80 : Nat)) do
    return some s!"  expected: {← Meta.ppExpr expected}\n  got:      {← Meta.ppExpr actual}"

/-- Describe the comparison inside a law's quantifiers: every depth from some
bound on, or some depth. -/
private partial def lawComparison (type : Expr) : MetaM (Option String) := do
  if type.isAppOfArity ``Exists 2 then
    Meta.lambdaTelescope type.appArg! fun _ body => lawComparison body
  else if type.isForall then
    Meta.forallTelescope type fun _ body => lawComparison body
  else comparisonDescription type

/-- Explain a failing law, given its full name. -/
private def lawFailureDetails (name : Name) : Elab.Command.CommandElabM (Option String) := do
  try
    let some (.thmInfo info) := (← getEnv).find? name | return none
    Elab.Command.liftTermElabM do
      Meta.forallTelescopeReducing info.type fun binders type => do
        let some ensures ← lawComparison type | return none
        let mut details := s!"Ensures (definitionally reduced):\n{ensures}"
        for binder in binders do
          let declaration ← binder.fvarId!.getDecl
          if declaration.userName == `requires then
            if let some requirement ← lawComparison declaration.type then
              details := details ++ s!"\n\nRequires (definitionally reduced):\n{requirement}"
        return some details
  catch _ => return none

/-- Elaborate proofs and check declarations in parallel, as `lean` does, keeping only the
snapshot data a command-line run needs. `LEAN_NUM_THREADS` bounds the threads, and
`set_option Elab.async false` elaborates one command at a time. -/
private def elabOptions : Options :=
  (Options.empty.setBool `Elab.async true).setBool `internal.cmdlineSnapshots true

/-- When a snapshot tree finishes: its children elaborate in the background, such as
proofs and kernel checks. -/
private partial def finishedAt (tree : Language.SnapshotTree) : BaseIO (Task Nat) := do
  let children ← tree.children.mapM fun child =>
    BaseIO.bindTask child.task finishedAt (sync := true)
  BaseIO.mapTasks (fun _ => IO.monoMsNow) children.toList (sync := true)

/-- Whether a message reports that Lean could not show a definition terminates. -/
private def terminationFailure (message : Message) : IO Bool := do
  if message.severity != .error then return false
  let text ← message.data.toString
  return text.startsWith "fail to show termination" ||
    text.startsWith "Could not find a decreasing measure"

/-- Elaborate the commands of a file. A law's time spans from its command until its proof and
kernel check finish, while other proofs elaborate alongside it.

Laws are elaborated after the declarations that follow them, up to a command that is not a
declaration, such as `end`, so that `lynx_concurrent_native` compiles and evaluates their checks in the
environment before them (`Lynx.Concurrent.Kernel.nativeEnvironments`), where no law is still
elaborating, and the laws of a file check in parallel. -/
private def elaborateFile (env : Lean.Environment) (file : String) (map : FileMap)
    (commands : Array (TSyntax `command)) (theoremNames : Array Name)
    (alternatives : Array (Option (TSyntax `command)) := #[]) (nativeTheorems : Array Name := #[])
    : IO (Elab.Command.State × Array (Message × Option Name) × Array Json × Array Nat) := do
  let action : Elab.Command.CommandElabM
      (Array (Message × Option Name) × Array Json × Array Nat) := do
    let mut pending := #[]
    let mut bounded := #[]
    let lawName? := fun (cmd : TSyntax `command) =>
      let names := declarationNames cmd.raw
      (if names.size == 1 then names[0]? else none).filter theoremNames.contains
    -- Laws wait for the declarations after them, up to a command that is not one, such as `end`.
    let (order, deferred) := commands.zipIdx.foldl (init := (#[], #[])) fun (order, deferred) (cmd, index) =>
      if (lawName? cmd).isSome then (order, deferred.push index)
      else if cmd.raw.getKind == ``Lean.Parser.Command.declaration then (order.push index, deferred)
      else (order ++ deferred |>.push index, #[])
    let module := (← getEnv).mainModule
    -- The environment before the laws elaborating, once one is.
    let mut before := none
    for index in order ++ deferred do
      let some cmd := commands[index]? | continue
      if (lawName? cmd).isNone then before := none
      else if before.isNone then before := some (← getEnv)
      let names := declarationNames cmd.raw
      let declarationName := if names.size == 1 then names[0]? else none
      let law := declarationName.filter theoremNames.contains
      let qualified := law.map ((← getCurrNamespace) ++ ·)
      if let (some name, some env) := (qualified, before) then
        Lynx.Concurrent.Kernel.nativeEnvironments.modify (·.insert (module, name) env)
      if let (some law, some name) := (law, qualified) then
        if nativeTheorems.contains law then
          Lynx.Concurrent.Kernel.nativeTrusted.modify (·.insert (module, name))
      let started ← IO.monoMsNow
      let saved ← get
      Elab.Command.elabCommandTopLevel cmd
      -- Definitions Lean cannot show to terminate are bounded by the call depth instead.
      if let some (some alternative) := alternatives[index]? then
        -- Each command starts with its own messages.
        let added := (← get).messages.toList

        if ← added.anyM fun message => (terminationFailure message : IO Bool) then
          set saved
          Elab.Command.elabCommandTopLevel alternative
          let listed := names.toList.map (·.toString)
          let subject := match listed.reverse with
            | [] => "these definitions terminate"
            | [one] => s!"{one} terminates"
            | last :: rest => s!"{", ".intercalate rest.reverse} and {last} terminate"
          logInfoAt cmd m!"Lean cannot show that {subject}, so each call takes one level \
            of the call depth, as receives do"
          bounded := bounded.push index
      -- Proofs and kernel checks elaborating in the background report through snapshot tasks.
      -- Take them out of the state, which later commands would otherwise wait on and report again.
      let tasks := (← get).snapshotTasks
      modify fun state => { state with snapshotTasks := #[] }
      let finished ← match law with
        | some _ => do
            let trees ← tasks.mapM fun task =>
              BaseIO.bindTask task.task finishedAt (sync := true)
            pure (some (← BaseIO.mapTasks (fun _ => IO.monoMsNow) trees.toList (sync := true)))
        | none => pure none
      pending := pending.push (index, (← get).messages.toList, tasks, declarationName, law, qualified,
        started, finished)
    -- Report in the order of the commands.
    let mut messages := #[]
    let mut theorems := #[]
    for (_, commandMessages, tasks, declarationName, law, qualified, started, finished) in
        pending.qsort (·.1 < ·.1) do
      let mut commandMessages := commandMessages
      for task in tasks do
        for snapshot in task.get.getAll do
          commandMessages := commandMessages ++ snapshot.diagnostics.msgLog.toList
      if let (some name, some finished) := (law, finished) then
        theorems := theorems.push (Json.mkObj [
          ("name", toJson name.getString!), ("time_ms", toJson (finished.get - started))])
      let mut hint ← match qualified with
        | some name =>
            if commandMessages.any (·.severity == .error) then lawFailureDetails name
            else pure none
        | none => pure none
      for msg in commandMessages do
        let msg ← match msg.severity, hint with
          | .error, some explanation => do
              hint := none
              pure { msg with data := m!"{explanation}\n\n{msg.data}" }
          | _, _ => pure msg
        messages := messages.push (msg, declarationName)
    return (messages, theorems, bounded.qsort (· < ·))
  let ((messages, theorems, bounded), state) ← try
      (action.run { fileName := file, fileMap := map, snap? := none, cancelTk? := none }).run
        (Elab.Command.mkState env {} elabOptions) |>.toIO
          (fun _ => IO.userError "runner elaboration failed")
    finally
      -- Every proof has finished, or failed.
      Lynx.Concurrent.Kernel.nativeEnvironments.modify (·.filter fun (module, _) _ => module != env.mainModule)
      Lynx.Concurrent.Kernel.nativeTrusted.modify (·.filter fun (module, _) => module != env.mainModule)
  return (state, messages, theorems, bounded)

/-- One input file, decoded directly to Lean commands without elaboration. -/
structure DecodedFile where
  fileName : String
  moduleName : String
  imports : Array String
  fileMap : FileMap
  commands : Array (TSyntax `command)
  /-- For each command, the definition bounded by the call depth to use when Lean
  cannot show that it terminates. -/
  private alternatives : Array (Option (TSyntax `command))
  /-- The indices of the commands elaborated bounded by the call depth. -/
  private bounded : Array Nat
  private cacheKey : Option String
  private spans : Array Span
  private proofDiagnostics : Array ProofDiagnostic
  private theorems : Array (Name × Span)
  private nativeTheorems : Array Name
  private proofSources : Array (Name × String)
  /-- The source of a prelude or postlude file, which is elaborated as written. -/
  private source? : Option String

/-- The commands as elaborated, with definitions Lean cannot show to terminate
bounded by the call depth. -/
private def DecodedFile.elaborated (file : DecodedFile) : Array (TSyntax `command) :=
  file.bounded.foldl (init := file.commands) fun commands index =>
    match file.alternatives[index]? with
    | some (some alternative) => commands.set! index alternative
    | _ => commands

/-- Immutable runtime imports, reused without retaining translated declarations. -/
private structure Runtime where
  env : Lean.Environment
  imports : ImportState
  /-- The options the imports are finalized with. -/
  options : Options

private def runtimeImports : Array Import :=
  #[{ module := `Lynx, isExported := true }, { module := `Lynx.Runner.Elab, isExported := true }]

/-- Import the runtime. Lean realizes some constants of imported modules on demand, such
as a function's `induct` principle and its equations, under the options the imports were
finalized with. No `set_option` in a file changes those. -/
private def importRuntime (options : Options) : IO Runtime := do
  unsafe enableInitializersExecution
  withImporting do
    let (_, state) ← (importModulesCore runtimeImports (globalLevel := .exported)).run
    let env ← finalizeImport state runtimeImports options 0 false true (level := .exported)
    pure { env, imports := state, options }

/-- The runtime of the runner, which elaborates no file, imported once. -/
private def getRuntime (cache : IO.Ref (Option Runtime)) : IO Runtime := do
  if let some runtime ← cache.get then return runtime
  let runtime ← importRuntime {}
  cache.set (some runtime)
  return runtime

/-- Import a file's imports, with the runtime's options. -/
private def importFile (runtime : Runtime) (imports : Array Import)
    (artifacts : NameMap ImportArtifacts) : IO Lean.Environment := do
  if imports == runtimeImports then return runtime.env
  unsafe enableInitializersExecution
  withImporting do
    -- Each file extends the runtime's import state, never a preceding file's state.
    let (_, state) ← (importModulesCore imports (globalLevel := .exported) (arts := artifacts)).run runtime.imports
    finalizeImport state imports runtime.options 0 false true (level := .exported)

/-- Reserve synthetic offsets for supplied spans and embedded proof locations. -/
private partial def sourceExtent (j : Json) : Nat × Nat := Id.run do
  let mut lines := 1
  let mut columns := 1
  if let .ok xs := arr j "span" then
    if let some line := xs[0]? then
      lines := max lines (line.getNat?.toOption.getD 1)
    if let some column := xs[1]? then
      columns := max columns (column.getNat?.toOption.getD 1)
  if let .ok source := str j "source" then
    let sourceLines := source.splitOn "\n"
    lines := lines + sourceLines.length + 1
    -- Later lines start after the indentation, so the longest line bounds every column.
    let longest := sourceLines.foldl (fun longest line => max longest line.length) 0
    columns := columns + longest + (field j "indentation" >>= Json.getNat?).toOption.getD 0
  let children : Array Json := match j with
    | .arr xs => xs
    | .obj xs => xs.toArray.map (·.2)
    | _ => #[]
  for child in children do
    let (l, c) := sourceExtent child
    lines := max lines l
    columns := max columns c
  return (lines, columns)

private def sourceMap (entry : Json) : FileMap :=
  let (lines, columns) := sourceExtent entry
  let line := String.ofList (List.replicate columns ' ')
  FileMap.ofString (String.intercalate "\n" (List.replicate lines line))

/-- Resolve runtime modules consistently before decoding and importing a file. -/
private def inputImports (files : Array Json) (entry : Json) (env : Lean.Environment) :
    Except String (Array String) := do
  let moduleName ← str entry "module"
  let imports ← (← arr entry "imports").mapM fun j => do
    let name ← j.getStr?
    let name := if (name.startsWith "Erlang." || name.startsWith "Elixir.") &&
        (name == moduleName || !files.any (fun file => (str file "module").toOption == some name)) then
      "Lynx.Modules." ++ name
      else name
    let id ← (identifier name).run env |>.run' {}
    return id.getId.toString
  -- Proofs of equivariance use the built-ins' lemmas.
  if (field entry "equivariant").toOption == some (.bool true) then
    return (imports.push "Lynx.Equivariant.Builtins").push "Lynx.Equivariant.Servers"
  -- Laws whose clients take any number of turns are proven from them too.
  let contents := ((field entry "contents").toOption.bind (·.getArr?.toOption)).getD #[]
  if contents.any (fun content => (field content "unlimited").isOk) then
    return (imports.push "Lynx.Equivariant.Builtins").push "Lynx.Equivariant.Servers"
  return imports

/-- The request's Lean options: natural numbers, Booleans, or strings. -/
private def requestOptions (j : Json) : Except String (Array (Name × DataValue)) := do
  let .ok (.obj options) := j.getObjVal? "options" | return #[]
  options.toArray.mapM fun (name, value) => do
    match value with
    | .num number =>
      unless number.exponent == 0 && number.mantissa ≥ 0 do
        throw s!"option {name} must be a natural number"
      pure (name.toName, .ofNat number.mantissa.toNat)
    | .bool flag => pure (name.toName, .ofBool flag)
    | .str string => pure (name.toName, .ofString string)
    | _ => throw s!"option {name} must be a number, Boolean, or string"

/-- Lean options set at the top of every translated module. -/
private def optionCommands (j : Json) : Except String (Array (TSyntax `command)) := do
  (← requestOptions j).mapM fun (name, value) => do
    let id := mkIdent name
    match value with
    | .ofNat number => pure (Unhygienic.run `(set_option $id:ident $(Syntax.mkNumLit (toString number)):num))
    | .ofBool true => pure (Unhygienic.run `(set_option $id:ident true))
    | .ofBool false => pure (Unhygienic.run `(set_option $id:ident false))
    | .ofString string => pure (Unhygienic.run `(set_option $id:ident $(Syntax.mkStrLit string):str))
    | _ => throw s!"option {name} must be a number, Boolean, or string"

/-- The request's options as Lean `Options`, which workers import with. -/
private def importOptions (j : Json) : Except String Options := do
  return (← requestOptions j).foldl (init := {}) fun options (name, value) => options.insert name value

/-- `Unhygienic.run` gives every quoted identifier the same macro scope, which source
rendering would print as `name✝`. Erasing it elaborates the same program as rendered. -/
private partial def eraseScopes : Syntax → Syntax
  | .ident info raw name preresolved => .ident info raw name.eraseMacroScopes preresolved
  | .node info kind args => .node info kind (args.map eraseScopes)
  | stx => stx

/-- Decode input files after the selected command requests them. -/
private def decodeFile (files : Array Json) (entry : Json) (env : Lean.Environment)
    (options : Array (TSyntax `command)) : IO DecodedFile := do
  let file ← IO.ofExcept (str entry "file")
  try
    let moduleName ← IO.ofExcept (str entry "module")
    let key ← (entry.getObjVal? "cache_key").toOption.mapM fun value => do
      let key ← IO.ofExcept value.getStr?
      unless [32, 64, 128].contains key.length && key.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
        throw (IO.userError "cache_key must be a 32, 64, or 128 character lowercase hex digest")
      pure key
    let source? := (str entry "source").toOption
    -- Prelude and postlude files are elaborated from their own source.
    let map := if source?.isSome then FileMap.ofString "" else sourceMap entry
    let (moduleName, imports, commands, state, alternatives) ← IO.ofExcept do
      fields entry ["file", "module", "imports", "contents", "cache_key", "source",
        "dispatcher_purity", "equivariant"]
      let equivariant := (field entry "equivariant").toOption == some (.bool true)
      let dispatcherPurity ← match field entry "dispatcher_purity" with
        | .error _ => pure none
        | .ok value => do
          let level ← value.getStr?
          unless ["apply", "sequential", "concurrent"].contains level do
            throw "dispatcher_purity must be apply, sequential, or concurrent"
          pure (some level)
      let namespaceId ← (identifier moduleName).run env |>.run' {}
      let imports ← inputImports files entry env
      let contents ← arr entry "contents"
      -- Calls embed pure callees in other computations, so collect every purity first.
      let mut purities : Std.HashMap String String := {}
      for content in contents do
        let definitions ← match (← str content "kind") with
          | "def" => pure #[content]
          | "mutual" => arr content "defs"
          | _ => pure #[]
        for definition in definitions do
          let key := s!"{← str definition "name"}/{(← arr definition "params").size}"
          let level ← resolveLevel dispatcherPurity definition "purity" "dispatches"
          purities := purities.insert key level
      let decode : DecodeM (Array (Array (TSyntax `command)) × Array (Option (TSyntax `command)) ×
          Array (Option (TSyntax `command × TSyntax `command))) := do
        let decoded ← contents.mapM (commands map)
        let bounded ← contents.mapM (boundedCommand map)
        -- Each definition proven equivariant, after it, for laws over any number
        -- of turns, with an alternative for definitions bounded by the depth.
        let proofs ← (contents.zip decoded).mapM fun (content, commands) => do
          unless equivariant do return none
          let some declaration := commands.back? | return none
          let some proof ← equivariantCommand map content declaration | return none
          let some unbounded ← equivariantCommand map content declaration (withSuffix := false) | return none
          return some (proof, unbounded)
        pure (decoded, bounded, proofs)
      let ((commands, bounded, proofs), state) ← decode |>.run env |>.run
        { purities, dispatcherPurity, equivariant }
      -- Generated Core may contain unused match alternatives. Scope the
      -- option to generated declarations, restoring diagnostics for laws.
      let ignoreUnused := mkIdent `match.ignoreUnusedAlts
      let mut sectionCommands : Array (TSyntax `command) := #[]
      let mut alternatives : Array (Option (TSyntax `command)) := #[]
      let mut generatedSection := false
      for i in [:contents.size] do
        let generated := (← str contents[i]! "kind") != "theorem"
        if generated != generatedSection then
          if generated then
            sectionCommands := sectionCommands.push (Unhygienic.run `(section))
            sectionCommands := sectionCommands.push (Unhygienic.run `(set_option $ignoreUnused:ident true))
          else
            sectionCommands := sectionCommands.push (Unhygienic.run `(end))
          generatedSection := generated
        alternatives := alternatives ++ Array.replicate (sectionCommands.size - alternatives.size) none
        -- A definition's own command comes last, after the literals it hoists.
        alternatives := alternatives ++ Array.replicate (commands[i]!.size - 1) none
        if !commands[i]!.isEmpty then alternatives := alternatives.push bounded[i]!
        sectionCommands := sectionCommands ++ commands[i]!
        if let some (proof, unbounded) := proofs[i]! then
          sectionCommands := sectionCommands.push proof
          alternatives := alternatives.push (if bounded[i]!.isSome then some unbounded else none)
      if generatedSection then sectionCommands := sectionCommands.push (Unhygienic.run `(end))
      let visibility := Unhygienic.run `(@[expose] public section)
      let start := Unhygienic.run `(namespace $namespaceId)
      let stop := Unhygienic.run `(end $namespaceId)
      let prefixSize := 1 + options.size + 1
      pure (namespaceId.getId.toString, imports,
        #[visibility] ++ options ++ #[start] ++ sectionCommands ++ #[stop], state,
        Array.replicate prefixSize none ++ alternatives ++
          Array.replicate (sectionCommands.size - alternatives.size + 1) none)
    let commands := commands.map fun command => ⟨eraseScopes command.raw⟩
    let alternatives := alternatives.map (·.map fun command => ⟨eraseScopes command.raw⟩)
    return ⟨file, moduleName, imports, map, commands, alternatives, #[], key,
      state.spans, state.diagnostics, state.theorems, state.nativeTheorems, state.proofSources,
      source?⟩
  catch err => throw (IO.userError s!"{file}: {err}")

private def parsingDiagnostics (file : DecodedFile) : Array Json :=
  file.proofDiagnostics.map fun error =>
    diagnostic (error.fileName.getD file.fileName) file.moduleName "error"
      error.message error.location (some error.declarationName)

/-- The placeholder standing for a theorem's proof while rendering. -/
private def proofPlaceholder : String := "lynxProofSource"

/-- Replace the proof of a theorem with recorded source by a placeholder.
Formatting would reflow the proof's tactics, which are sensitive to layout. -/
private def withProofPlaceholder (file : DecodedFile) (cmd : TSyntax `command) :
    Option (Nat × TSyntax `command) := do
  let decl := cmd.raw[1]
  guard (cmd.raw.isOfKind ``Parser.Command.declaration && decl.isOfKind ``Parser.Command.theorem)
  let index ← file.proofSources.findIdx? (·.1 == decl[1][0].getId)
  let value := decl[3]
  guard (value.isOfKind ``Parser.Command.declValSimple)
  let value := value.setArg 1 (mkIdent (Name.mkSimple proofPlaceholder))
  pure (index, ⟨cmd.raw.setArg 1 (decl.setArg 3 value)⟩)

/-- Insert proof source as a tactic block where the placeholder was rendered.
Theorems are top-level commands, so their tactics are indented by two spaces. -/
private def insertProofSource (source rendered : String) : String := Id.run do
  let [before, after] := rendered.splitOn proofPlaceholder | return rendered
  let before := before.trimAsciiEnd.toString
  let lines := (source.trimAsciiEnd.toString.splitOn "\n").map fun (line : String) =>
    if line.trimAscii.isEmpty then "" else "  " ++ line
  return before ++ " by\n" ++ "\n".intercalate lines ++ after

/-- The runtime modules every rendered file imports, so it elaborates as the runner does. -/
private def renderedRuntime : List (String × String) :=
  [("public import ", "Lynx"), ("import ", "Lynx.Runner.Elab")]

/-- A prelude or postlude file renders as written, with the runtime the runner adds to
its imports declared after its own. -/
private def renderSource (file : DecodedFile) (source : String) : IO String := do
  let input := Parser.mkInputContext source file.fileName (normalizeLineEndings := false)
  let (header, _, _) ← Parser.parseHeader input
  let header : Elab.HeaderSyntax := header
  let declared := (header.imports (includeInit := false)).map fun (declared : Import) => declared.module.toString
  let added := renderedRuntime ++ file.imports.toList.map ("public import ", ·)
  let imports := added.filter (!declared.contains ·.2) |>.map fun (keyword, name) => keyword ++ name
  let stop := header.raw.getTailPos?.getD 0
  return String.Pos.Raw.extract source 0 stop ++ String.join (imports.map ("\n" ++ ·)) ++
    String.Pos.Raw.extract source stop source.rawEndPos

private def renderFile (file : DecodedFile) (env : Lean.Environment) : IO String := do
  if let some source := file.source? then return ← renderSource file source
  let action : CoreM String := do
    let commands ← file.elaborated.mapM fun cmd => do
      let some (index, cmd) := withProofPlaceholder file cmd
        | return (← PrettyPrinter.ppCommand cmd).pretty 100
      return insertProofSource (file.proofSources[index]!.2)
        ((← PrettyPrinter.ppCommand cmd).pretty 100)
    -- Exposed definitions and public law types mention imported operations,
    -- as do the laws of a module without definitions, in its `_laws` file.
    let imports := file.imports.toList.map ("public import " ++ ·)
    -- Laws also import their dependencies for evaluation, see `lawImports`.
    let imports := if file.theorems.isEmpty then imports else
      imports ++ file.imports.toList.map ("meta import " ++ ·)
    -- The runner elaborates every file with its elaborators and simplification procedures.
    let runtime := renderedRuntime.map fun (keyword, name) => keyword ++ name
    return "module\n\n" ++ String.intercalate "\n" (runtime ++ imports) ++
      "\n\n" ++ String.intercalate "\n\n" commands.toList ++ "\n"
  (action.run' { fileName := file.fileName, fileMap := file.fileMap }
    { env := env }).toIO (fun _ => IO.userError s!"{file.fileName}: Lean source rendering failed")

/-- Remove parentheses, which rendering adds where precedence requires them, and
other differences that rendering cannot represent. -/
private partial def unparen (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Term.paren then unparen stx[1]
  -- Applications without arguments render as their function.
  else if stx.isOfKind ``Parser.Term.app && stx[1].getNumArgs == 0 then unparen stx[0]
  else stx

/-- The first subterms where two syntax trees differ, ignoring source information
and parentheses. -/
private partial def syntaxDifference (expected actual : Syntax) : Option (Syntax × Syntax) :=
  -- Tactic sequences may end with an empty separator when the source ends with a newline.
  let trim (args : Array Syntax) : Array Syntax :=
    if args.back?.any (fun arg => arg.isOfKind nullKind && arg.getNumArgs == 0) then args.pop
    else args
  match unparen expected, unparen actual with
  | .node _ kind args, .node _ kind' args' =>
    let (args, args') := if kind == nullKind then (trim args, trim args') else (args, args')
    if kind != kind' || args.size != args'.size then some (unparen expected, unparen actual)
    else (args.zip args').findSome? fun (a, b) => syntaxDifference a b
  | .atom _ value, .atom _ value' =>
    if value == value' then none else some (unparen expected, unparen actual)
  | .ident _ _ name _, .ident _ _ name' _ =>
    if name == name' then none else some (unparen expected, unparen actual)
  | .missing, .missing => none
  | expected, actual => some (expected, actual)

/-- Parse rendered source and report where it differs from the elaborated commands. -/
private def checkRendered (file : DecodedFile) (source : String) (env : Lean.Environment) :
    IO (Option String) := do
  let input := Parser.mkInputContext source file.fileName
  let (_, state, messages) ← Parser.parseHeader input
  let mut state := state
  let mut messages := messages
  let mut parsed := #[]
  repeat
    let (command, state', messages') :=
      Parser.parseCommand input { env, options := {} } state messages
    state := state'
    messages := messages'
    if Parser.isTerminalCommand command then break
    parsed := parsed.push command
  if let some error := messages.toList.find? (·.severity == .error) then
    let position := s!"{error.pos.line}:{error.pos.column + 1}"
    return some s!"rendered source does not parse at {position}: {← error.data.toString}"
  if parsed.size != file.elaborated.size then
    return some s!"rendered source has {parsed.size} commands, expected {file.elaborated.size}"
  for (expected, actual) in file.elaborated.zip parsed do
    if let some (expected, actual) := syntaxDifference expected.raw actual then
      return some s!"rendered source parses differently: expected\n{expected}\nbut got\n{actual}"
  return none

/-- Whether an input file states laws. -/
private def hasLaws (entry : Json) : Except String Bool := do
  let contents ← arr entry "contents"
  contents.anyM fun content => return (← str content "kind") == "theorem"

/-- Laws also import their translated dependencies for evaluation, which loads
their compiled code, so `lynx_counterexample` can run the program in the
interpreter. The runtime is compiled into the runner. -/
private def lawImports (imports : Array Import) : Array Import :=
  imports.filterMap fun imported =>
    if runtimeImports.any (·.module == imported.module) then none
    else some { module := imported.module, isExported := false, isMeta := true }

private def cachedArtifacts (directory : System.FilePath) : ImportArtifacts :=
  let path := directory / "module.olean"
  .ofArrays #[#[path, path.withExtension "olean.server", path.withExtension "olean.private"],
    #[path.withExtension "ir.sig", path.withExtension "ir"]]

/-- The compiled files of modules, given the directories they were written to. -/
private def importArtifacts (directories : NameMap System.FilePath) : NameMap ImportArtifacts :=
  directories.foldl (init := {}) fun artifacts module directory =>
    artifacts.insert module (cachedArtifacts directory)

/-- The indices of the commands a cached file elaborated bounded by the call depth. -/
private def cachedBounded (directory : System.FilePath) : IO (Array Nat) := do
  try
    let metadata ← IO.ofExcept <| Json.parse (← IO.FS.readFile (directory / "result.json"))
    match field metadata "bounded" with
    | .ok bounded => IO.ofExcept (fromJson? bounded)
    | .error _ => return #[]
  catch _ => return #[]

private def cachedDiagnostics (directory : System.FilePath) : IO (Option (Array Json)) := do
  try
    let metadata ← IO.ofExcept <| Json.parse (← IO.FS.readFile (directory / "result.json"))
    unless (← IO.ofExcept (str metadata "version")) == "1" do return none
    return some (← IO.ofExcept (arr metadata "diagnostics"))
  catch _ => return none

/-- Lake's artifact hashes identify the compiled runner and runtime, including local changes. -/
private def runtimeFingerprint : IO UInt64 := do
  let runner ← findOLean `Lynx.Runner
  let directory := runner.parent.get!
  let root := directory.parent.get!
  -- Include Lynx's root-module hashes beside the Lynx/ directory.
  let rootHashes := (← root.readDir).filter (·.fileName.startsWith "Lynx.")
  let paths := (← directory.walkDir) ++ rootHashes.map (·.path)
  let paths := paths.filter (·.toString.endsWith ".hash")
    |>.qsort (fun a b => a.toString < b.toString)
  let mut result := hash ("lynx-cache-1" : String)
  for path in paths do
    result := mixHash result (hash (path.toString.drop (root.toString.length + 1) |>.toString,
      ← IO.FS.readFile path))
  return result

/-- Publish complete, successfully audited entries atomically on the cache filesystem. -/
private def writeCached (directory : System.FilePath) (env : Lean.Environment)
    (diagnostics : Array Json) (bounded : Array Nat) : IO Unit := do
  let parent := directory.parent.getD directory
  IO.FS.createDirAll parent
  let temporary := parent / s!".tmp-{hash (← IO.getRandomBytes 16)}"
  IO.FS.createDir temporary
  try
    writeModule env (temporary / "module.olean")
    IO.FS.writeFile (temporary / "result.json")
      (Json.mkObj [("version", toJson ("1" : String)), ("diagnostics", .arr diagnostics),
        ("bounded", toJson bounded)]).compress
    if (← cachedDiagnostics directory).isSome then return
    if ← directory.pathExists then
      if (← cachedDiagnostics directory).isSome then return
      IO.FS.removeDirAll directory
    IO.FS.rename temporary directory
  catch error =>
    -- Another verifier may have published the same entry concurrently.
    unless (← cachedDiagnostics directory).isSome do throw error
  finally
    if ← temporary.pathExists then IO.FS.removeDirAll temporary

/-- The module header a prelude or postlude file begins with, parsed by Lean. -/
private def sourceHeader (fileName source : String) :
    IO (Parser.InputContext × Elab.HeaderSyntax × Parser.ModuleParserState × MessageLog) := do
  let input := Parser.mkInputContext source fileName (normalizeLineEndings := false)
  let (header, state, messages) ← Parser.parseHeader input
  return (input, header, state, messages)

/-- The imports a prelude or postlude file declares in its header. -/
private def sourceImports (entry : Json) : IO (Array Import) := do
  let .ok source := str entry "source" | return #[]
  let (_, header, _, _) ← sourceHeader (← IO.ofExcept (str entry "file")) source
  return header.imports (includeInit := false)

/-- Elaborate a file's commands without waiting for the proofs elaborating in the background:
the final command state, whose environment may still be checking proofs, and the snapshot tree
that reports their diagnostics. -/
private partial def processSource (input : Parser.InputContext) (parserState : Parser.ModuleParserState)
    (state : Elab.Command.State) : IO (Elab.Command.State × Language.SnapshotTree) := do
  let initial := (← Language.Lean.processCommands input parserState state).get
  let rec last (snap : Language.Lean.CommandParsedSnapshot) : Language.Lean.CommandParsedSnapshot :=
    match snap.nextCmdSnap? with
    | some next => last next.task.get
    | none => snap
  let final := last initial
  return (final.elabSnap.resultSnap.get.cmdState, Language.toSnapshotTree initial)

/-- Elaborate a prelude or postlude file as written, after its header, whose imports are
already loaded. Its proofs elaborate in parallel; their diagnostics are reported once
they finish. -/
private def elaborateSource (env : Lean.Environment) (file : DecodedFile) (source : String) :
    IO (Elab.Command.State × Array (Message × Option Name) × Array Json) := do
  let (initial, _, _, _) ← elaborateFile env file.fileName file.fileMap #[] #[]
  let mut messages : Array (Message × Option Name) := #[]
  let (input, header, parserState, headerMessages) ← sourceHeader file.fileName source
  for message in headerMessages.toList do
    messages := messages.push (message, none)
  unless header.isModule do
    let message : Message := {
      fileName := input.fileName, pos := ⟨1, 0⟩, severity := .error,
      data := "a prelude or postlude file must begin with a module header" }
    messages := messages.push (message, none)
  let (state, tree) ← processSource input parserState { initial with messages := {} }
  for snapshot in tree.getAll do
    for message in snapshot.diagnostics.msgLog.toList do
      messages := messages.push (message, none)
  return ({ state with messages := {} }, messages, #[])

/-- Copy compiled modules into `root` by module path, such as `Erlang/json.olean`, so
tools that load modules by name through `LEAN_PATH` can use them. -/
private def layoutArtifacts (root : System.FilePath) (modules : Array Name)
    (artifacts : NameMap ImportArtifacts) : IO Unit := do
  for module in modules do
    let some paths := artifacts.find? module | continue
    for file in paths.toArrays.flatten do
      -- Artifacts are named `module.<extension>`, such as `module.olean.private`.
      let some name := file.fileName | continue
      unless ← file.pathExists do continue
      let target := modToFilePath root module (name.drop "module.".length).toString
      IO.FS.createDirAll (target.parent.getD root)
      IO.FS.writeBinFile target (← IO.FS.readBinFile file)

/-- Export the declarations of the given modules, with everything they depend on, using
the toolchain's `leanexport`. Modules are imported with their private data so the
export includes proofs. Unsafe and partial declarations, such as compiled
`_unsafe_rec` helpers, cannot be used by safe ones, and meta declarations do not
contribute to proofs, so they are skipped. -/
private def exportModules (path : System.FilePath) (modules : Array Name)
    (artifacts : NameMap ImportArtifacts) (temporary : System.FilePath) : IO Unit := do
  unsafe enableInitializersExecution
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true) (arts := artifacts)
  let constants := env.constants.toList.filterMap fun (name, info) => do
    let index ← env.getModuleIdxFor? name
    guard (modules.contains env.header.moduleNames[index.toNat]!)
    guard !(info.isUnsafe || info.isPartial || isMarkedMeta env name)
    pure name
  -- `leanexport` finds modules by name, so lay out the artifacts as a search path.
  let root := temporary / "export"
  layoutArtifacts root modules artifacts
  let searchPath := (← IO.getEnv "LEAN_PATH").map (System.SearchPath.separator.toString ++ ·)
  let output ← IO.Process.output {
    cmd := ((← findSysroot) / "bin" / "leanexport").toString
    args := (modules.map toString) ++ #["--"] ++ constants.toArray.map toString
    env := #[("LEAN_PATH", some (root.toString ++ searchPath.getD ""))]
  }
  unless output.exitCode == 0 do
    throw (IO.userError s!"leanexport failed: {output.stderr}")
  IO.FS.writeFile path output.stdout

/-- What debugging writes. Sources are always written; `olean` adds compiled modules. -/
private inductive DebugMode where
  | lean
  | olean

/-- Where and when to write the rendered sources of a request. -/
private structure Debug where
  dir : System.FilePath
  /-- Write even when every file verifies. -/
  always : Bool
  mode : DebugMode

/-- Write rendered sources by module path, as Lean lays out modules. -/
private def writeSources (dir : System.FilePath) (sources : Array (Name × String)) : IO Unit := do
  for (module, source) in sources do
    let path := modToFilePath dir module "lean"
    IO.FS.createDirAll (path.parent.getD dir)
    IO.FS.writeFile path source

/-- What verifying a file gives the files that import it. -/
private structure Verified where
  report : Json
  /-- The rendered source by module, unless decoding the file failed. -/
  source? : Option (Name × String)
  /-- The module, when it verified. -/
  module? : Option Name
  /-- The directories of the compiled artifacts of the module, when it verified, and of
  every module it imports. -/
  artifacts : NameMap System.FilePath
  /-- The imports of a file found in the cache, which was neither imported nor decoded,
  to render its source only if it is needed. -/
  cachedImports? : Option (Array Import) := none

/-- Workers send what they verified to the runner as JSON. -/
private def Verified.encode (verified : Verified) : Json :=
  Json.mkObj [("report", verified.report), ("source", toJson verified.source?),
    ("module", toJson verified.module?),
    ("artifacts", toJson (verified.artifacts.foldl (init := #[]) fun pairs module directory =>
      pairs.push (module, directory.toString))),
    ("cached_imports", toJson verified.cachedImports?)]

private def Verified.decode (j : Json) : Except String Verified := do
  let artifacts : Array (Name × String) ← j.getObjValAs? _ "artifacts"
  return { report := ← field j "report", source? := ← j.getObjValAs? _ "source"
           module? := ← j.getObjValAs? _ "module"
           artifacts := artifacts.foldl (init := {}) fun directories (module, directory) =>
             directories.insert module directory
           cachedImports? := ← j.getObjValAs? _ "cached_imports" }

/-- A file whose imports cannot be loaded, such as a header naming a module that does not
exist, fails alone, so the files that do not import it still verify. -/
private def unimportable (entry : Json) (error : IO.Error) : Verified :=
  let file := (str entry "file").toOption.getD ""
  let module := (str entry "module").toOption.getD ""
  { report := Json.mkObj [
      ("status", toJson "error"), ("file", toJson file), ("module", toJson module),
      ("time_ms", toJson 0), ("import_ms", toJson 0), ("cached", toJson false),
      ("theorems", .arr #[]), ("diagnostics", .arr #[diagnostic file module "error" error.toString])]
    source? := none, module? := none, artifacts := {} }

/-- A module a prelude or postlude file imports that is neither a module of the request nor
on the search path, such as a module of a directory the request does not list. Only looked
up once importing the file failed. -/
private def unlistedImport (files : Array Json) (entry : Json) (runtime : Runtime) :
    IO (Option Name) := do
  let searchPath ← searchPathRef.get
  -- Names that do not parse fail their own files, so they are skipped here.
  let modules := files.filterMap fun file => do
    let name ← (str file "module").toOption
    return (← ((identifier name).run runtime.env |>.run' {}).toOption).getId
  for declared in ← sourceImports entry do
    unless modules.contains declared.module ||
        (← searchPath.findModuleWithExt "olean" declared.module).isSome do
      return some declared.module
  return none

/-- Whether an axiom is one `native_decide` or `lynx_concurrent_native` adds for the
closed `lhs = true` it evaluated in compiled code, which a law that trusts
native evaluation accepts. -/
private def nativeAxiom (name : Name) : CoreM Bool := do
  let components := name.components.map (·.toString)
  let some index := components.idxOf? "_native" | return false
  unless components[index + 1]? == some "native_decide" || components[index + 1]? == some "lynx_concurrent_native" do
    return false
  let some (.axiomInfo info) := (← getEnv).find? name | return false
  let some (_, _, rhs) := info.type.eq? | return false
  return rhs.isConstOf ``Bool.true && ((← getEnv).getModuleIdxFor? name).isNone

/-- What verifying a file needs before importing anything: the modules to import, the
directories of their compiled artifacts, and whether an input file it imports did not
verify, with a diagnostic for each. -/
private structure Prepared where
  started : Nat
  moduleString : String
  origin : String
  artifacts : NameMap System.FilePath
  imports : Array Import
  missingImport : Bool
  diagnostics : Array Json

/-- Resolve a file's imports against the results of the files it imports. -/
private def prepareFile (files : Array Json) (entry : Json) (runtime : Runtime)
    (imported : Array (String × Verified)) : IO Prepared := do
  let started ← IO.monoMsNow
  let moduleString ← IO.ofExcept (str entry "module")
  let origin ← IO.ofExcept (str entry "file")
  let names ← IO.ofExcept (inputImports files entry runtime.env)
  let artifacts : NameMap System.FilePath := imported.foldl (init := {}) fun artifacts (_, verified) =>
    verified.artifacts.foldl (init := artifacts) fun artifacts name paths => artifacts.insert name paths
  let mut imports := runtimeImports
  -- Prelude and postlude files declare their imports in their headers, as written.
  for declared in ← sourceImports entry do
    unless imports.any (·.module == declared.module) do
      imports := imports.push declared
  let mut missingImport := false
  let mut diagnostics := #[]
  for name in names do
    let moduleName ← IO.ofExcept <| (identifier name).run runtime.env |>.run' {}
    let moduleName := moduleName.getId
    if files.any (fun other => (str other "module").toOption == some name) &&
        !imported.any (fun (module, verified) => module == name && verified.module?.isSome) then
      missingImport := true
      diagnostics := diagnostics.push (diagnostic origin moduleString "error"
        s!"import '{name}' must precede this file and verify successfully")
    unless imports.any (·.module == moduleName) do
      -- Exposed definitions and public law types mention imported operations,
      -- as do the laws of a module without definitions, in its `_laws` file.
      imports := imports.push { module := moduleName, isExported := true }
  if ← IO.ofExcept (hasLaws entry) then
    imports := imports ++ lawImports imports
  return { started, moduleString, origin, artifacts, imports, missingImport, diagnostics }

/-- A file found in the cache needs neither importing nor decoding: its key covers its
entry and the keys of the files it imports. -/
private def cachedFile (entry : Json) (runtime : Runtime) (cacheDirectory : System.FilePath)
    (checkSource exporting : Bool) (prepared : Prepared) : IO (Option Verified) := do
  if prepared.missingImport || checkSource || exporting then return none
  let some key := (str entry "cache_key").toOption | return none
  let some saved ← cachedDiagnostics (cacheDirectory / key) | return none
  let namespaceId ← IO.ofExcept <| (identifier prepared.moduleString).run runtime.env |>.run' {}
  let moduleName := namespaceId.getId.toString
  let mainModule := (← IO.ofExcept <| (identifier moduleName).run runtime.env |>.run' {}).getId
  return some {
    report := Json.mkObj [
      ("status", toJson "ok"), ("file", toJson prepared.origin), ("module", toJson moduleName),
      ("time_ms", toJson ((← IO.monoMsNow) - prepared.started)), ("import_ms", toJson 0),
      ("cached", toJson true), ("theorems", .arr #[]), ("diagnostics", .arr saved)]
    source? := none, module? := some mainModule
    artifacts := prepared.artifacts.insert mainModule (cacheDirectory / key)
    cachedImports? := some prepared.imports }

/-- Verify a file against the results of the files it imports, reusing only successfully
audited module artifacts. Workers verify one file each, so its imports are the only ones
of the process. -/
private def verifyFile (files : Array Json) (entry : Json) (options : Array (TSyntax `command))
    (runtime : Runtime) (cacheDirectory temporary : System.FilePath) (checkSource exporting : Bool)
    (imported : Array (String × Verified)) : IO Verified := do
  let prepared ← prepareFile files entry runtime imported
  if let some verified ← cachedFile entry runtime cacheDirectory checkSource exporting prepared then
    return verified
  let started := prepared.started
  let imports := prepared.imports
  let missingImport := prepared.missingImport
  let mut artifacts := prepared.artifacts
  let mut diagnostics := prepared.diagnostics
  let mut cacheHit := false
  let mut theorems := #[]
  -- Syntax extensions are available only after importing this file's declared
  -- dependencies. Never decode all proofs against the bare runtime up front.
  let mut env := runtime.env
  let importStarted ← IO.monoMsNow
  unless missingImport do
    try env ← importFile runtime imports (importArtifacts artifacts)
    catch error =>
      -- Lean reports a missing module against its search path, which never holds the
      -- request's directories, so the runner names the import that is in neither.
      let some module ← unlistedImport files entry runtime | return unimportable entry error
      return unimportable entry (IO.userError
        s!"import '{module}' is not a module of the listed prelude and postlude directories, nor of Lynx or Lean")
  let importElapsed := (← IO.monoMsNow) - importStarted
  let mut file ← decodeFile files entry env options
  let mut source ← renderFile file env
  let sourceModule ← IO.ofExcept <| (identifier file.moduleName).run runtime.env |>.run' {}
  let mut fileFailed := !file.proofDiagnostics.isEmpty
  let mut module? := none
  diagnostics := diagnostics ++ parsingDiagnostics file
  -- An export is checked by other checkers, which cannot run compiled code.
  if exporting then
    for (name, info) in file.theorems do
      if file.nativeTheorems.contains name then
        fileFailed := true
        diagnostics := diagnostics.push (diagnostic file.fileName file.moduleName "error"
          "laws that trust native evaluation cannot be exported, as only Lean's compiler checks it"
          info.location (some name))
  if checkSource && file.source?.isNone then
    if let some message ← checkRendered file source env then
      fileFailed := true
      diagnostics := diagnostics.push (diagnostic file.fileName file.moduleName "error" message)
  unless missingImport do
    let moduleName ← IO.ofExcept <| (identifier file.moduleName).run runtime.env |>.run' {}
    let mainModule := moduleName.getId
    let key := file.cacheKey
    let directory := key.map (cacheDirectory / ·) |>.getD (temporary / toString (hash mainModule))
    if let some saved ← if fileFailed || key.isNone then pure none else cachedDiagnostics directory then
      diagnostics := saved
      cacheHit := true
      file := { file with bounded := ← cachedBounded directory }
    else
      let main := env.setMainModule mainModule
      let (state, messages, timings, bounded) ← match file.source? with
        | none =>
          elaborateFile main file.fileName file.fileMap file.commands (file.theorems.map Prod.fst)
            file.alternatives file.nativeTheorems
        | some written => do
          let (state, messages, timings) ← elaborateSource main file written
          pure (state, messages, timings, #[])
      theorems := timings
      file := { file with bounded }
      for (msg, declarationName) in messages do
        if msg.severity == .error then fileFailed := true
        let (origin, location) := if file.source?.isNone then
          messageLocation file.fileMap file.spans msg
          else (some msg.fileName, .column msg.pos)
        diagnostics := diagnostics.push (diagnostic (origin.getD file.fileName) file.moduleName
          msg.severity.toString
          (← msg.data.toString) location declarationName)
      -- Audit local laws and the precomputed axiom dependencies of imported declarations.
      unless fileFailed do
        let audit : CoreM (Array Json) := do
          let mut errors := #[]
          let namespaceId ← IO.ofExcept <| (identifier file.moduleName).run (← getEnv) |>.run' {}
          for (name, info) in file.theorems do
            let native := file.nativeTheorems.contains name
            for axiomName in ← collectAxioms (namespaceId.getId ++ name) do
              unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName ||
                  native && (← nativeAxiom axiomName) do
                let hint := if !native && (← nativeAxiom axiomName) then
                    "; accept compiled evaluation in the law with `trust: :native`" else ""
                errors := errors.push (diagnostic file.fileName file.moduleName "error"
                  s!"unexpected axiom: {axiomName}{hint}" info.location (some name))
          return errors
        let errors ← (audit.run' { fileName := file.fileName, fileMap := file.fileMap }
          { env := state.env }).toIO (fun _ => IO.userError "law axiom audit failed")
        if !errors.isEmpty then fileFailed := true
        diagnostics := diagnostics ++ errors
      unless fileFailed do
        if key.isSome then
          writeCached directory state.env diagnostics file.bounded
        else
          IO.FS.createDirAll directory
          writeModule state.env (directory / "module.olean")
    unless fileFailed do
      artifacts := artifacts.insert mainModule directory
      module? := some mainModule
  -- Sources show the definitions as elaborated, bounded by the call depth where Lean
  -- could not show that they terminate.
  unless file.bounded.isEmpty do
    source ← renderFile file env
    if checkSource && file.source?.isNone then
      if let some message ← checkRendered file source env then
        fileFailed := true
        diagnostics := diagnostics.push (diagnostic file.fileName file.moduleName "error" message)
  let elapsed := (← IO.monoMsNow) - started
  let status := if missingImport then "skipped" else if fileFailed then "error" else "ok"
  return {
    report := Json.mkObj [
      ("status", toJson status),
      ("file", toJson file.fileName), ("module", toJson file.moduleName),
      ("time_ms", toJson elapsed), ("import_ms", toJson importElapsed),
      ("cached", toJson cacheHit), ("theorems", .arr theorems),
      ("diagnostics", .arr diagnostics)]
    source? := some (sourceModule.getId, source), module?, artifacts }

/-- Render a file found in the cache, importing what it imports, unless its artifacts
were since removed. -/
private def renderCached (files : Array Json) (entry : Json) (options : Array (TSyntax `command))
    (runtime : Runtime) (cacheDirectory : System.FilePath) (imports : Array Import)
    (artifacts : NameMap System.FilePath) : IO (Option (Name × String)) := do
  try
    let env ← importFile runtime imports (importArtifacts artifacts)
    let file ← decodeFile files entry env options
    let bounded ← match file.cacheKey with
      | some key => cachedBounded (cacheDirectory / key)
      | none => pure #[]
    let source ← renderFile { file with bounded } env
    let module ← IO.ofExcept <| (identifier file.moduleName).run runtime.env |>.run' {}
    return some (module.getId, source)
  catch _ => return none

/-- Carry out a worker's request: verify or render its `entry`, given the modules of every
file of the request, which decide what its imports name, and what the runner shares with
every worker. -/
private def work (request : Json) : IO Json := do
  let runtime ← importRuntime (← IO.ofExcept (importOptions request))
  let entry ← IO.ofExcept (field request "entry")
  let modules : Array String ← IO.ofExcept (request.getObjValAs? _ "modules")
  let files := modules.map fun module => Json.mkObj [("module", toJson module)]
  let options ← IO.ofExcept (optionCommands request)
  let cacheDirectory := System.FilePath.mk (← IO.ofExcept (str request "cache_dir"))
  match ← IO.ofExcept (str request "command") with
  | "verify" =>
    let temporary := System.FilePath.mk (← IO.ofExcept (str request "temporary"))
    let checkSource ← IO.ofExcept (request.getObjValAs? Bool "check_source")
    let exporting ← IO.ofExcept (request.getObjValAs? Bool "export")
    let imported ← IO.ofExcept do
      let imported : Array (String × Json) ← request.getObjValAs? _ "imported"
      imported.mapM fun (module, verified) => return (module, ← Verified.decode verified)
    let verified ← verifyFile files entry options runtime cacheDirectory temporary checkSource
      exporting imported
    return verified.encode
  | "render" =>
    let imports : Array Import ← IO.ofExcept (request.getObjValAs? _ "imports")
    let artifacts : Array (Name × String) ← IO.ofExcept (request.getObjValAs? _ "artifacts")
    let artifacts := artifacts.foldl (init := {}) fun artifacts (module, directory) =>
      artifacts.insert module (System.FilePath.mk directory)
    return toJson (← renderCached files entry options runtime cacheDirectory imports artifacts)
  | command => throw (IO.userError s!"unsupported worker command '{command}'")

/-- Serve one request as a worker: read it from stdin, write the result to stdout, and
exit, which returns every imported module's memory at once. The runner keeps stdin open
while it waits, so stdin closes only when the runner exits, and the worker with it.
It exits with `forceExit`, as `exit` flushes stdio and, since glibc 2.39, waits for the
lock on stdin that the task reading it holds (#85). -/
private def serveWorker : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let stdin ← IO.getStdin
  let request ← stdin.getLine
  let _ ← IO.asTask (prio := .dedicated) do
    let _ ← stdin.getLine
    (IO.Process.forceExit 1 : IO Unit)
  let response ← try
      let result ← work (← IO.ofExcept (Json.parse request))
      pure (Json.mkObj [("status", toJson "ok"), ("result", result)])
    catch err =>
      pure (Json.mkObj [("status", toJson "failure"), ("message", toJson err.toString)])
  -- The result is the last line, after anything evaluation may have printed.
  let stdout ← IO.getStdout
  stdout.putStrLn ("\n" ++ response.compress)
  stdout.flush
  IO.Process.forceExit 0

/-- How many workers run at once: `LYNX_JOBS`, or the number of hardware threads. -/
private def workerJobs : IO Nat := do
  if let some jobs := (← IO.getEnv "LYNX_JOBS").bind (·.toNat?) then
    if jobs > 0 then return jobs
  return max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat

/-- Run a request in a worker process, once one of the runner's workers is free. -/
private def runWorker (workers : Std.Semaphore) (file : String) (request : Json) : IO Json := do
  let _ ← IO.wait (← workers.acquire).result?
  try
    let child ← IO.Process.spawn {
      cmd := (← IO.appPath).toString, args := #["--worker"],
      stdin := .piped, stdout := .piped, stderr := .inherit }
    child.stdin.putStrLn request.compress
    child.stdin.flush
    let output ← child.stdout.readToEnd
    let status ← child.wait
    let response := (output.splitOn "\n").reverse.find? (!·.isEmpty) |>.map Json.parse
    match response with
    | some (.ok response) =>
      match str response "status" with
      | .ok "ok" => IO.ofExcept (field response "result")
      | _ => throw (IO.userError ((str response "message").toOption.getD s!"{file}: worker failed"))
    | _ => throw (IO.userError s!"{file}: worker exited with status {status} without a result")
  finally
    workers.release

/-- Verify files in order of their imports. Each file starts once the files it imports are
verified, in a worker process of its own unless it is found in the cache, so files that do
not import each other verify in parallel, and reports are emitted in the order of the
files. -/
private def verify (files : Array Json) (options : Json) (runtime : Runtime)
    (cacheDirectory : System.FilePath) (export? : Option System.FilePath)
    (debug? : Option Debug) (checkSource : Bool) (emit : Json → IO Unit) : IO Unit := do
  IO.FS.withTempDir fun temporary => do
    let workers ← Std.Semaphore.new (← workerJobs)
    -- What every worker is given, besides its file.
    let shared := Json.mkObj [
      ("modules", toJson (files.filterMap fun entry => (str entry "module").toOption)),
      ("options", options), ("cache_dir", toJson cacheDirectory.toString),
      ("temporary", toJson temporary.toString), ("check_source", toJson checkSource),
      ("export", toJson export?.isSome)]
    let request (command : String) (entry : Json) (extra : List (String × Json)) : Json :=
      extra.foldl (fun request (key, value) => request.setObjVal! key value)
        ((shared.setObjVal! "command" (toJson command)).setObjVal! "entry" entry)
    let mut tasks : Array (String × Task (Except IO.Error Verified)) := #[]
    for entry in files do
      let names ← IO.ofExcept (inputImports files entry runtime.env)
      let dependencies := tasks.filter fun (module, _) => names.contains module
      let task ← IO.mapTasks (prio := .dedicated) (tasks := dependencies.toList.map (·.2))
        fun results => do
          let imported ← (dependencies.zip results.toArray).mapM fun ((module, _), result) =>
            return (module, ← IO.ofExcept result)
          let prepared ← prepareFile files entry runtime imported
          if let some verified ← cachedFile entry runtime cacheDirectory checkSource export?.isSome prepared then
            return verified
          -- Workers need only what the files it imports give the files importing them.
          let imported := imported.map fun (module, verified) =>
            (module, { verified with report := .null, source? := none, cachedImports? := none }.encode)
          let result ← runWorker workers prepared.origin
            (request "verify" entry [("imported", toJson imported)])
          IO.ofExcept (Verified.decode result)
      tasks := tasks.push (← IO.ofExcept (str entry "module"), task)
    -- Invalid input fails the request, once every file has stopped verifying.
    let mut results := #[]
    let mut failure : Option IO.Error := none
    for (_, task) in tasks do
      match ← IO.wait task with
      | .ok verified =>
        if failure.isNone then
          emit verified.report
          results := results.push verified
      | .error error => if failure.isNone then failure := some error
    if let some error := failure then throw error
    let exported := results.filterMap (·.module?)
    let directories : NameMap System.FilePath := results.foldl (init := {}) fun artifacts verified =>
      verified.artifacts.foldl (init := artifacts) fun artifacts name paths => artifacts.insert name paths
    let artifacts := importArtifacts directories
    if let some path := export? then
      if exported.size == files.size then
        exportModules path exported artifacts temporary
    if let some debug := debug? then
      if debug.always || exported.size != files.size then
        -- Files found in the cache are rendered only now that their sources are needed,
        -- each by a worker, as rendering imports what the file imports.
        let pairs := directories.foldl (init := #[]) fun pairs module directory =>
          pairs.push (module, directory.toString)
        let rendering ← (files.zip results).mapM fun (entry, verified) =>
          match verified.source?, verified.cachedImports? with
          | some source, _ => pure (Task.pure (.ok (some source)))
          | none, some imports => IO.asTask (prio := .dedicated) do
            let file := (str entry "file").toOption.getD ""
            let result ← runWorker workers file
              (request "render" entry [("imports", toJson imports), ("artifacts", toJson pairs)])
            IO.ofExcept (fromJson? result : Except String (Option (Name × String)))
          | none, none => pure (Task.pure (.ok none))
        let mut sources := #[]
        for task in rendering do
          if let some source ← IO.ofExcept (← IO.wait task) then sources := sources.push source
        writeSources debug.dir sources
      if debug.mode matches .olean then
        layoutArtifacts debug.dir exported artifacts

/-- A Lean file of a prelude or postlude directory: its module, named by its path below
the directory, such as `Bdd.Core` for `Bdd/Core.lean`, its source, and the modules its
header imports. -/
private structure SourceModule where
  name : Name
  path : System.FilePath
  source : String
  imports : Array Name

/-- The Lean files below a directory, with their path components below it. Hidden
entries, such as editor lock files, are skipped. -/
private partial def leanFiles (dir : System.FilePath) (relative : Array String := #[]) :
    IO (Array (Array String × System.FilePath)) := do
  let mut files := #[]
  for entry in ← dir.readDir do
    if entry.fileName.startsWith "." then continue
    let components := relative.push entry.fileName
    match (← entry.path.metadata).type with
    | .dir => files := files ++ (← leanFiles entry.path components)
    | .symlink =>
      -- Module names follow the path below the directory, which a link would leave.
      if ← entry.path.isDir then
        throw (IO.userError s!"{entry.path}: links to directories are not supported")
      if entry.path.extension == some "lean" then files := files.push (components, entry.path)
    | _ => if entry.path.extension == some "lean" then files := files.push (components, entry.path)
  return files

/-- Whether a path component names a module component that a header can import as written. -/
private def plainIdentifier (component : String) : Bool :=
  match component.toList with
  | first :: rest => isIdFirst first && rest.all isIdRest
  | [] => false

private def directoryModules (dir : String) : IO (Array SourceModule) := do
  let dir := System.FilePath.mk dir
  unless ← dir.isDir do throw (IO.userError s!"{dir} is not a directory")
  let files ← leanFiles dir
  files.qsort (·.2.toString < ·.2.toString) |>.mapM fun (components, path) => do
    let components := components.modify (components.size - 1) (·.dropEnd ".lean".length |>.toString)
    unless components.all plainIdentifier do
      throw (IO.userError s!"{path}: module paths must be Lean identifiers separated by directories")
    let source ← IO.FS.readFile path
    let (_, header, _, _) ← sourceHeader path.toString source
    return { name := components.foldl Name.mkStr .anonymous, path, source,
             imports := (header.imports (includeInit := false)).map (·.module) }

/-- Order modules after the modules they import, keeping path order among the rest. -/
private def sortModules (modules : Array SourceModule) : IO (Array SourceModule) := do
  let mut sorted := #[]
  let mut done : NameSet := {}
  let mut pending := modules
  while !pending.isEmpty do
    let ready := pending.filter fun module => module.imports.all fun imported =>
      done.contains imported || !modules.any (·.name == imported)
    if ready.isEmpty then
      let names := pending.map (·.name.toString)
      throw (IO.userError s!"modules import each other in a cycle: {", ".intercalate names.toList}")
    sorted := sorted ++ ready
    done := ready.foldl (fun done module => done.insert module.name) done
    pending := pending.filter (!done.contains ·.name)
  return sorted

/-- The request's files and the modules of its prelude and postlude directories, in the
order they verify: preludes, translated files, postludes, then laws, each module after
those it imports. Translated files import every prelude and laws every postlude. -/
private def requestFiles (j : Json) (env : Lean.Environment)
    (preludes postludes : Array SourceModule) : IO (Array Json) := do
  let files ← IO.ofExcept (arr j "files")
  let moduleId (name : String) : IO Name := do
    return (← IO.ofExcept <| (identifier name).run env |>.run' {}).getId
  let mut known : NameSet := {}
  for file in files do
    if (field file "cache_key").isOk then
      throw (IO.userError "cache keys are computed by the runner")
    known := known.insert (← moduleId (← IO.ofExcept (str file "module")))
  let translated := known
  for module in preludes ++ postludes do
    if known.contains module.name || (env.getModuleIdx? module.name).isSome ||
        module.name.getRoot == `Erlang || module.name.getRoot == `Elixir then
      throw (IO.userError s!"{module.path}: module {module.name} is already defined")
    known := known.insert module.name
  let mut lawModules : NameSet := {}
  for file in files do
    if ← IO.ofExcept (hasLaws file) then
      lawModules := lawModules.insert (← moduleId (← IO.ofExcept (str file "module")))
  for module in preludes do
    for imported in module.imports do
      if translated.contains imported || postludes.any (·.name == imported) then
        throw (IO.userError s!"{module.path}: preludes verify first, so they cannot import {imported}")
  for module in postludes do
    for imported in module.imports do
      if lawModules.contains imported then
        throw (IO.userError s!"{module.path}: laws verify last, so postludes cannot import {imported}")
  let entries (modules : Array SourceModule) : Array Json :=
    modules.map fun module => Json.mkObj [
      ("file", toJson module.path.toString), ("module", toJson module.name.toString),
      ("imports", toJson ((module.imports.filter known.contains).map (·.toString))),
      ("contents", Json.arr #[]), ("source", toJson module.source)]
  let names (modules : Array SourceModule) := modules.map (toJson ·.name.toString)
  let importing (file : Json) (modules : Array SourceModule) : Json :=
    file.setObjVal! "imports" (.arr (names modules ++ ((arr file "imports").toOption.getD #[])))
  let mut translations := #[]
  let mut laws := #[]
  for file in files do
    if ← IO.ofExcept (hasLaws file) then laws := laws.push (importing file (preludes ++ postludes))
    else translations := translations.push (importing file preludes)
  return entries preludes ++ translations ++ entries postludes ++ laws

private def hex (value : UInt64) : String :=
  let digits := Nat.toDigits 16 value.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- Give each file a cache key from its entry and the keys of the request's modules it
imports. The runtime is identified by the cache directory. Lean's hash has 64 bits, so
keys join two of them over differently aligned inputs. -/
private def withCacheKeys (files : Array Json) : Array Json := Id.run do
  let mut keys : Std.HashMap String String := {}
  let mut result := #[]
  for file in files do
    let imports := ((arr file "imports").toOption.getD #[]).filterMap (·.getStr?.toOption)
    let content := file.compress ++
      String.join (imports.toList.map fun name => s!"\n{name} {keys.getD name ""}")
    let key := hex (hash ("lynx-key:" ++ content)) ++ hex (hash ("lynx-cache-key:" ++ content))
    keys := keys.insert ((str file "module").toOption.getD "") key
    result := result.push (file.setObjVal! "cache_key" (toJson key))
  return result

private def runFiles (j : Json) (cache : IO.Ref (Option Runtime)) (emit : Json → IO Unit) : IO Unit := do
  let (files, options) ← IO.ofExcept do
    fields j ["command", "version", "files", "prelude_dirs", "postlude_dirs", "cache_dir", "options",
      "export", "debug_dir", "debug", "check_source"]
    pure (← arr j "files", ← optionCommands j)
  let cacheDirectory? := (str j "cache_dir").toOption.map System.FilePath.mk
  let export? := (str j "export").toOption.map System.FilePath.mk
  let debug? ← IO.ofExcept (ε := String) do
    let .ok dir := str j "debug_dir" | pure none
    match (str j "debug").toOption.getD "" with
    | "" => pure (some { dir, always := false, mode := .lean : Debug })
    | "lean" => pure (some { dir, always := true, mode := .lean : Debug })
    | "olean" => pure (some { dir, always := true, mode := .olean : Debug })
    | mode => throw s!"unsupported debug mode '{mode}'"
  let checkSource := (field j "check_source" >>= (·.getBool?)).toOption.getD false
  let directories := ["prelude_dirs", "postlude_dirs"].any fun key => (field j key).isOk
  unless files.isEmpty && !directories do
    -- Directory modules are named and ordered before the runtime loads, so
    -- requests whose directories cannot be fail at once. The modules of every
    -- directory of a kind are ordered together, so they may import each other.
    let directory (key : String) : IO (Array SourceModule) := do
      let .ok value := field j key | return #[]
      let some dirs := value.getArr?.toOption.bind (·.mapM (·.getStr?.toOption))
        | throw (IO.userError s!"{key} must be an array of directories")
      let modules ← dirs.foldlM (fun modules dir => return modules ++ (← directoryModules dir)) #[]
      -- Sorting keeps one module of each name, so names are checked first.
      let mut names : NameSet := {}
      for module in modules do
        if names.contains module.name then
          throw (IO.userError s!"{module.path}: module {module.name} is already defined")
        names := names.insert module.name
      sortModules modules
    let preludes ← directory "prelude_dirs"
    let postludes ← directory "postlude_dirs"
    let runtime ← getRuntime cache
    -- Options change elaboration, so artifacts are cached per set of options.
    let optionKey := if options.isEmpty then "" else
      s!"-{hash ((j.getObjValD "options").compress)}"
    let files ← requestFiles j runtime.env preludes postludes
    -- Without a cache directory, files have no keys, so nothing reads the directory.
    let (files, directory) ← match cacheDirectory? with
      | some directory => pure (withCacheKeys files,
          directory / s!"lean-{Lean.versionString}-{← runtimeFingerprint}{optionKey}")
      | none => pure (files, ".")
    verify files (j.getObjValD "options") runtime directory export? debug? checkSource emit

private def run (request : String) (cache : IO.Ref (Option Runtime)) (emit : Json → IO Unit) : IO Unit := do
  try
    let j ← IO.ofExcept (Json.parse request)
    let command ← IO.ofExcept (str j "command")
    let version ← IO.ofExcept (str j "version")
    unless version == "1.0" do throw (IO.userError "unsupported version")
    unless command == "verify" do throw (IO.userError s!"unsupported runner command '{command}'")
    runFiles j cache emit
    emit (Json.mkObj [("status", toJson "done")])
  catch err =>
    emit (Json.mkObj [("status", toJson "failure"), ("message", toJson err.toString)])

/-- Process newline-delimited JSON requests until stdin closes, as the runner's
executable (`Lynx.Runner`). -/
public def serve (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    Lean.initSearchPath (← Lean.findSysroot)
    let cache ← IO.mkRef (none : Option Runtime)
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let emit := fun payload : Json => do
      stdout.putStrLn payload.compress
      stdout.flush
    -- Requests run in order on a dedicated thread while this one keeps reading
    -- stdin, so the runner exits once it closes, even during an evaluation that
    -- never checks for it.
    let mut pending : Task (Except IO.Error Unit) := .pure (.ok ())
    repeat
      let request ← stdin.getLine
      if request.isEmpty then break
      pending ← IO.bindTask pending (fun _ => IO.asTask (run request cache emit) .dedicated)
    IO.Process.forceExit 0
  | ["--worker"] => serveWorker
  | _ =>
    IO.println (Json.mkObj [("status", toJson "failure"),
      ("message", toJson "usage: Lynx.Runner")]).compress
    return 2

end Lynx.Runner
