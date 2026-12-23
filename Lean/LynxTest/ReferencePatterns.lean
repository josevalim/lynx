import Lean
-- Built before this audit, which loads them again with private data.
import Lynx.Runner
import Lynx.Servers.Counterexample
import Lynx.Equivariant.Builtins
import Lynx.Equivariant.Servers

/-! A reference names no resource by default (`Lynx.Term.reference`), and
patterns fill in the default too: `.reference id` matches only the references
that name no resource. Code that cases on references names the resource, as
`.reference id _` or `.reference ..`, so this audit finds no `match` with an
arm for references that name none. It reads private definitions, so it
imports the runtime, the runner and the equivariance proofs with private data. -/

namespace LynxTest.ReferencePatterns
open Lean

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

/-- The matchers of the runtime, the runner and the equivariance proofs, with
private data, with an arm for references that name no resource. -/
def runtimeMatchers : IO (Array Name) := do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Lynx }, { module := `Lynx.Modules }, { module := `Lynx.Runner }, { module := `Lynx.Servers.Counterexample },
    { module := `Lynx.Equivariant.Builtins }, { module := `Lynx.Equivariant.Servers }] {} (loadExts := true)
  return matchersOf (env.setExporting false)

/-- info: #[] -/
#guard_msgs in
#eval runtimeMatchers

end LynxTest.ReferencePatterns
