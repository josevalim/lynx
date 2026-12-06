module

meta import Lean
import Lynx.Modules
import Lynx.Equivariant.Servers

/-! Laws over any number of turns relate each function their programs run to
its run on renamed arguments (`lynx_injected_equivariant`), so a program that
calls a built-in without an equivariance lemma cannot have such laws. This
audit checks that each built-in has one: `f.equivariant`, or
`f.equivariantResult` and `f.equivariantExcept` for a built-in over any monad,
which translated code runs in `Result` or `Except`, on its marked variant when
it has one (`Lynx.Term.Marked`). It lists the built-ins as
`ExportModules.lean` lists them in `modules.json`, and the helpers that build
and match bitstrings, which the decoder emits in translated code. -/

namespace LynxTest.EquivariantBuiltins
open Lean

/-- The helpers that build and match bitstrings, which the decoder
(`Lynx/Runner/Terms.lean`) emits in translated code. -/
meta def bitstringHelpers : Array Name :=
  #[`Lynx.Term.Bitstring.append, `Lynx.Term.Bitstring.binarySegment, `Lynx.Term.Bitstring.extract,
    `Lynx.Term.Bitstring.floatSegment, `Lynx.Term.Bitstring.floatWidth, `Lynx.Term.Bitstring.integerSegment,
    `Lynx.Term.Bitstring.matchBinary, `Lynx.Term.Bitstring.matchEnd, `Lynx.Term.Bitstring.matchFloat,
    `Lynx.Term.Bitstring.matchInteger, `Lynx.Term.Bitstring.matchTail, `Lynx.Term.Bitstring.matchUtf16,
    `Lynx.Term.Bitstring.matchUtf32, `Lynx.Term.Bitstring.matchUtf8, `Lynx.Term.Bitstring.utf16Segment,
    `Lynx.Term.Bitstring.utf32Segment, `Lynx.Term.Bitstring.utf8Segment]

/-- Built-ins without a lemma yet, which programs with laws over any number of
turns cannot call. Remove a built-in once its lemma is proven. -/
meta def unproven : Array Name :=
  #[(`Erlang.binary).str "copy/1", (`Erlang.binary).str "copy/2", (`Erlang.binary).str "encode_unsigned/1",
    (`Erlang.binary).str "last/1", (`Erlang.binary).str "match/2", (`Erlang.binary).str "match/3",
    (`Erlang.binary).str "split/2", (`Erlang.binary).str "split/3",
    (`Erlang.erlang).str "--/2", (`Erlang.erlang).str "atom_to_list/1", (`Erlang.erlang).str "binary_to_atom/1",
    (`Erlang.erlang).str "binary_to_atom/2", (`Erlang.erlang).str "binary_to_float/1",
    (`Erlang.erlang).str "binary_to_integer/1", (`Erlang.erlang).str "cancel_timer/1_marked",
    (`Erlang.erlang).str "erase/0", (`Erlang.erlang).str "erase/1", (`Erlang.erlang).str "float_to_binary/2",
    (`Erlang.erlang).str "get/0", (`Erlang.erlang).str "get/1", (`Erlang.erlang).str "get_keys/0",
    (`Erlang.erlang).str "get_keys/1", (`Erlang.erlang).str "integer_to_binary/2",
    (`Erlang.erlang).str "iolist_size/1", (`Erlang.erlang).str "iolist_to_binary/1",
    (`Erlang.erlang).str "list_to_bitstring/1", (`Erlang.erlang).str "list_to_integer/1",
    (`Erlang.erlang).str "list_to_tuple/1", (`Erlang.erlang).str "make_tuple/2", (`Erlang.erlang).str "put/2",
    (`Erlang.erlang).str "raise/3", (`Erlang.erlang).str "send/3", (`Erlang.erlang).str "setelement/3",
    (`Erlang.erlang).str "spawn_monitor/1",
    (`Erlang.erts_internal).str "mc_iterator/1_marked",
    (`Erlang.maps).str "filter/2_marked", (`Erlang.maps).str "from_keys/2", (`Erlang.maps).str "from_list/1",
    (`Erlang.maps).str "intersect_with/3_marked", (`Erlang.maps).str "iterator/1_marked",
    (`Erlang.maps).str "merge_with/3_marked",
    (`Erlang.math).str "ceil/1", (`Erlang.math).str "floor/1",
    (`Erlang.sets).str "intersection/2_marked", (`Erlang.sets).str "is_subset/2",
    (`Erlang.sets).str "subtract/2_marked", (`Erlang.sets).str "union/2"] ++ bitstringHelpers

/-- Whether a type ends in `Except`, `Result` or any monad, after all its
parameters. -/
meta def returnsComputation : Expr → Bool
  | .forallE _ _ body _ => returnsComputation body
  | type => type.isAppOf ``Except || type.isAppOf ``Lynx.Result || type.getAppFn.isBVar

/-- The built-ins, each by the name translated code calls: its marked variant
when it has one. -/
meta def builtins (env : Environment) : Array Name := Id.run do
  let mut names := #[]
  for (name, info) in env.constants.toList do
    if info matches .thmInfo _ then continue
    let module := name.getPrefix
    unless module.getPrefix == `Erlang || module.getRoot == `Elixir do continue
    -- Definitions whose bodies are not exposed are imported as axioms, so
    -- built-ins are told apart by what they return.
    unless returnsComputation info.type do continue
    let .str _ function := name | continue
    unless ((function.splitOn "/").getLast!.toNat?).isSome do continue
    let marked := module.str (function ++ "_marked")
    names := names.push (if env.contains marked then marked else name)
  return names

/-- The built-ins and helpers without a lemma that `unproven` does not list,
and those it lists that have one or are neither. -/
meta def coverage (env : Environment) : Array Name × Array Name :=
  let builtins := builtins env ++ bitstringHelpers
  let proven (name : Name) := env.contains (name ++ `equivariant) ||
    (env.contains (name ++ `equivariantResult) && env.contains (name ++ `equivariantExcept))
  (builtins.filter fun name => !proven name && !unproven.contains name,
    unproven.filter fun name => proven name || !builtins.contains name)

-- A new built-in needs an equivariance lemma, or a place in `unproven`.
/-- info: (#[], #[]) -/
#guard_msgs in
#eval do return coverage (← getEnv)

end LynxTest.EquivariantBuiltins
