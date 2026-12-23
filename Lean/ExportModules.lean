module

import Lean

/-! Emit the public Erlang and Elixir runtime functions.
Run from Lean/: lake env lean --run ExportModules.lean > modules.json
Each function's kind follows from its type: `except` functions return
`Except Exception Term`, `dispatcher` functions run in any monad and call
function values through the dispatcher, and `result` functions return `Result`.
Functions with a `_marked` variant are marked.
-/

open Lean

/-- The kind of a function, from the type it returns after all its parameters:
`Except`, a monad it takes as a parameter, or `Result`. -/
private def kind : Expr → String
  | .forallE _ _ body _ => kind body
  | type =>
    if type.isAppOf ``Except then "except"
    else if type.getAppFn.isBVar then "dispatcher"
    else "result"

private def manifest (env : Environment) : Json := Id.run do
  let exports := env.setExporting true
  let mut modules : Std.TreeMap String (List (String × Json)) := {}
  for (name, info) in env.constants.toList do
    -- Erlang modules are `Erlang.module`, and Elixir ones keep their full name.
    let module := name.getPrefix
    let erlang := module.getPrefix == `Erlang
    unless (erlang || module.getRoot == `Elixir) &&
        (exports.find? name).isSome && !isMarkedMeta env name do continue
    unless info matches .defnInfo _ do continue
    let function := name.getString!
    -- Only Erlang functions carry an arity; supporting declarations do not.
    unless (function.splitOn "/").getLast!.toNat?.isSome do continue
    -- Built-ins observing pids or references beyond equality have a marked
    -- variant, which code reached by laws over any number of turns calls.
    let marked := (exports.find? (module.str (function ++ "_marked"))).isSome
    let fields := [("kind", toJson (kind info.type))] ++
      (if marked then [("marked", toJson true)] else [])
    let entry := (function, Json.mkObj fields)
    let moduleName := if erlang then module.getString! else module.toString
    modules := modules.insert moduleName (entry :: modules.getD moduleName [])
  return Json.mkObj <| modules.toList.map fun (name, functions) =>
    (name, Json.mkObj (functions.mergeSort (fun a b => a.1 < b.1)))

public def main : IO Unit := do
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := `Lynx.Modules.Erlang.erlang }, { module := `Lynx.Modules.Erlang.lists },
    { module := `Lynx.Modules.Erlang.binary },
    { module := `Lynx.Modules.Erlang.maps }, { module := `Lynx.Modules.Erlang.math },
    { module := `Lynx.Modules.Erlang.sets },
    { module := `Lynx.Modules.Erlang.unicode },
    { module := `Lynx.Modules.Erlang.erts_internal },
    { module := `Lynx.Modules.Erlang.persistent_term },
    { module := `Lynx.Modules.Erlang.atomics }, { module := `Lynx.Modules.Erlang.ets },
    { module := `Lynx.Modules.Erlang.elixir_erl_pass },
    { module := `Lynx.Modules.Erlang.gen_server },
    { module := `Lynx.Modules.Elixir.GenServer },
    { module := `Lynx.Modules.Elixir.Lynx.Client }]
    {} (loadExts := true)
  IO.println (manifest env).pretty
