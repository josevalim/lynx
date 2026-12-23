import Lean
-- Built before these audits, which load them again with private data.
import Lynx
import Lynx.Modules
import Lynx.Runner
import Lynx.Servers.Counterexample
import Lynx.Equivariant.Builtins
import Lynx.Equivariant.Servers

/-! Laws over any number of turns merge configurations that differ only by a
renaming of pids and references, which is sound when the code they reach
compares them for equality alone. That code is translated to call the marked
variants of the built-ins that observe them beyond equality (`Lynx.Term.Marked`),
which exhaust on pids or references. Translated code calls nothing else but
other translated code and the runtime helpers the decoder emits, so this audit
covers it: no built-in or helper may observe pids or references without a
marked variant.

Code observes when its definitions reach an observing root: the opaque orders
of pids and references, the opaque map enumeration, the hash of runtime
identities, or canceling a timer asking the time it had left. The search stops at marked variants, and at
the reviewed definitions of `allowed`, whose results do not depend on what
they observe. It reads every definition's body, so it imports the runtime with
private data.

A reference names no resource by default (`Lynx.Term.reference`), and patterns
fill in the default too: `.reference id` matches only the references that name
none. Code that cases on references names the resource, as `.reference id _` or
`.reference ..`, so the runtime, the runner and the equivariance proofs have no
`match` with an arm for references that name none. -/

namespace LynxTest.Observing
open Lean

/-- The opaque definitions that observe pids or references beyond equality,
and the request canceling a timer, whose reply reads elapsed time and which
grows a count of canceled timers that renaming cannot shift. -/
def roots : Array Name :=
  #[`Lynx.Term.Compare.pidOrder, `Lynx.Term.Compare.referenceOrder, `Lynx.Term.mapEnumeration,
    `Lynx.Hashing.hashIdentity, `Lynx.Request.cancelTimer]

/-- Definitions that reach an observing root, but whose results do not depend
on it, reviewed one by one:

* `Lynx.Sets.elements?` and `sets:is_subset/2` enumerate maps only to test every
  binding with `List.all`. -/
def allowed : Array Name :=
  #[`Lynx.Sets.elements?, (`Erlang.sets).str "is_subset/2"]

/-- The runtime helpers the decoder (`Lynx/Runner/Terms.lean` and
`Lynx/Runner/Declarations.lean`) emits in translated code, apart from those
checking laws. -/
def helpers : Array Name :=
  #[`Lynx.Except.andAlso, `Lynx.Except.guard, `Lynx.Except.orElse, `Lynx.Except.tryWith,
    `Lynx.Result.andAlso, `Lynx.Result.guard, `Lynx.Result.ofExcept, `Lynx.Result.orElse,
    `Lynx.Result.receiveWith, `Lynx.Result.toExceptRead, `Lynx.Result.tryWith,
    `Lynx.Dispatcher.call, `Lynx.Dispatcher.pure, `Lynx.Dispatcher.find, `Lynx.Dispatcher.ofTable,
    `Lynx.Exception.classTerm, `Lynx.Exception.reason, `Lynx.Exception.stacktrace,
    `Lynx.Exception.withReason, `Lynx.Term.FunEntry.apply, `Lynx.Term.getMapKeys,
    `Lynx.Term.isMember, `Lynx.Term.list, `Lynx.Term.mapPutAll,
    `Lynx.Term.Bitstring.append, `Lynx.Term.Bitstring.binarySegment, `Lynx.Term.Bitstring.extract,
    `Lynx.Term.Bitstring.floatSegment, `Lynx.Term.Bitstring.floatWidth,
    `Lynx.Term.Bitstring.integerSegment, `Lynx.Term.Bitstring.matchBinary,
    `Lynx.Term.Bitstring.matchEnd, `Lynx.Term.Bitstring.matchFloat,
    `Lynx.Term.Bitstring.matchInteger, `Lynx.Term.Bitstring.matchTail,
    `Lynx.Term.Bitstring.matchUtf16, `Lynx.Term.Bitstring.matchUtf32,
    `Lynx.Term.Bitstring.matchUtf8, `Lynx.Term.Bitstring.utf16Segment,
    `Lynx.Term.Bitstring.utf32Segment, `Lynx.Term.Bitstring.utf8Segment,
    `Lynx.Servers.GenServer.start]

/-- Whether a definition is the marked variant of a built-in, such as `«max/2_marked»`. -/
def isMarkedVariant (name : Name) : Bool :=
  match name with
  | .str _ last => last.endsWith "_marked"
  | _ => false

/-- A path from `start` to an observing root, through the definitions each one
uses, without passing through marked variants or reviewed definitions. -/
partial def pathToRoot (env : Environment) (start : Name) : Option (List Name) := Id.run do
  let env := env.setExporting false
  let isRoot (name : Name) := roots.contains (privateToUserName name)
  let mut seen : NameSet := {}
  let mut queue : Array (Name × List Name) := #[(start, [start])]
  let mut index := 0
  while h : index < queue.size do
    let (name, path) := queue[index]
    index := index + 1
    if isRoot name then return some path.reverse
    if seen.contains name then continue
    seen := seen.insert name
    if isMarkedVariant name || allowed.contains name then continue
    let constants := match env.find? name with
      | some (.defnInfo info) => info.value.getUsedConstants
      | some (.opaqueInfo info) => info.value.getUsedConstants
      | _ => #[]
    for constant in constants do
      unless seen.contains constant do queue := queue.push (constant, constant :: path)
  return none

/-- The runtime, the runner and the equivariance proofs, with private data, so
that every definition's body is visible. -/
def runtime : IO Environment := do
  unsafe enableInitializersExecution
  importModules #[{ module := `Lynx }, { module := `Lynx.Modules }, { module := `Lynx.Runner },
    { module := `Lynx.Servers.Counterexample }, { module := `Lynx.Equivariant.Builtins },
    { module := `Lynx.Equivariant.Servers }] {} (loadExts := true)

/-- The built-ins, as `ExportModules.lean` lists them, and the helpers that
observe pids or references beyond equality without a marked variant, with the
path to what they observe. -/
def unmarkedObservers : IO (Array (Name × List Name)) := do
  let env ← runtime
  let exports := env.setExporting true
  let mut found := #[]
  for name in helpers do
    unless (env.find? name).isSome do throw (.userError s!"unknown helper {name}")
    if let some path := pathToRoot env name then found := found.push (name, path)
  for (name, info) in env.constants.toList do
    let module := name.getPrefix
    unless (module.getPrefix == `Erlang || module.getRoot == `Elixir) && (exports.find? name).isSome do
      continue
    unless info matches .defnInfo _ do continue
    let .str _ function := name | continue
    unless ((function.splitOn "/").getLast!.toNat?).isSome do continue
    if (env.find? (module.str (function ++ "_marked"))).isSome then continue
    if let some path := pathToRoot env name then found := found.push (name, path)
  return found

/-- The reviewed definitions that no longer reach what they observe. -/
def staleAllowed : IO (Array Name) := do
  let env ← runtime
  return allowed.filter fun name =>
    let uses := match (env.setExporting false).find? name with
      | some (.defnInfo info) => info.value.getUsedConstants
      | _ => #[]
    uses.all fun used => (pathToRoot env used).isNone

-- A new built-in that orders, hashes or enumerates pids or references needs a
-- marked variant, or a review in `allowed`.
/-- info: #[] -/
#guard_msgs in
#eval unmarkedObservers

/-- info: #[] -/
#guard_msgs in
#eval staleAllowed

/-- Whether an expression is a reference that names no resource. -/
def namesNoResource (expression : Expr) : Bool :=
  expression.isAppOfArity `Lynx.Term.reference 2 &&
    (expression.getArg! 1).isAppOfArity `Option.none 1

/-- The patterns of a matcher's alternatives: the motive's arguments each
alternative's type ends with. A matcher takes its parameters, the motive, the
discriminants and then the alternatives. -/
def patterns (info : Meta.MatcherInfo) (type : Expr) : Array Expr := Id.run do
  let mut type := type
  for _ in [0:info.numParams + 1 + info.numDiscrs] do
    let .forallE _ _ body _ := type | return #[]
    type := body
  let mut found := #[]
  for _ in [0:info.numAlts] do
    let .forallE _ alternative body _ := type | return found
    found := found ++ alternative.getForallBody.getAppArgs.extract 0 info.numDiscrs
    type := body
  return found

/-- The matchers in an environment with an arm for references that name no resource. -/
def matchersOf (env : Environment) : Array Name := Id.run do
  let mut found := #[]
  for (name, constant) in env.constants.toList do
    let some info := Meta.getMatcherInfoCore? env name | continue
    if (patterns info constant.type).any fun pattern => (pattern.find? namesNoResource).isSome then
      found := found.push name
  return found.qsort Name.lt

-- A `match` on references names their resource.
/-- info: #[] -/
#guard_msgs in
#eval return matchersOf ((← runtime).setExporting false)

end LynxTest.Observing
