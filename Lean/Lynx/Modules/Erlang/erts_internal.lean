module

public import Lynx.Term
public import Lynx.Term.Marked
public import Lynx.Modules.Erlang.maps

@[expose] public section

/-! Internal BIFs emitted by the Erlang compiler or called by OTP's libraries. -/

namespace Erlang.erts_internal
open Lynx

/-- Compares terms in exact term order, which `maps:iterator/2` uses to order
keys: every integer before every float, and `-0.0` before `0.0`. OTP 29
compares maps of up to 32 keys with atom keys in the order it stores them,
where atoms are sorted by atom index; this follows term order instead. -/
def «cmp_term/2» (a b : Term) : Except Exception Term :=
  .ok (.integer (match Term.compareExact (Term.fuel a b) a b with
    | .lt => -1
    | .eq => 0
    | .gt => 1))

/-- `cmp_term/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «cmp_term/2_marked» (a b : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [a, b] fun _ => «cmp_term/2» a b

/-- Starts a map generator in a comprehension. The iterator is returned fully
expanded as nested `{Key, Value, Next}` tuples ending in `none`, in the
unspecified order of `Term.mapEntries`. Other generators yield `[]`, which the
compiled comprehension reports as `bad_generator`. -/
def «mc_iterator/1» : Term → Except Exception Term
  | .map entries =>
    .ok ((Term.mapEntries entries).foldr (fun entry rest => .tuple #[entry.1, entry.2, rest]) (.atom "none"))
  | _ => .ok .nil

/-- `mc_iterator/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «mc_iterator/1_marked» (input : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [input] fun _ => «mc_iterator/1» input

/-- The bindings of an iterator `[Path | Map]`, for `maps:next/1` and
`maps:to_list/1`: as nested `{Key, Value, Next}` tuples ending in `none` when
the accumulator is `iterator`, or as `{Key, Value}` pairs before a list
accumulator. Every binding the path reaches is returned at once. -/
def «map_next/3» (path input accumulator : Term) : Except Exception Term :=
  match input, accumulator, path with
  | .map entries, .atom "iterator", path =>
    match Lynx.Maps.pathPairs path entries with
    | some pairs => .ok (pairs.foldr (fun entry rest => .tuple #[entry.1, entry.2, rest]) (.atom "none"))
    | none => .error (.error (.atom "badarg"))
  | .map entries, .nil, path@(.integer _) | .map entries, .cons .., path@(.integer _) =>
    match Lynx.Maps.pathPairs path entries with
    | some pairs => .ok (pairs.foldr (fun entry rest => .cons (.tuple #[entry.1, entry.2]) rest) accumulator)
    | none => .error (.error (.atom "badarg"))
  | _, _, _ => .error (.error (.atom "badarg"))

/-- From path 0, as `maps:iterator/1` starts, an iterator yields every visible
binding, in the order `maps:to_list/1` lists them. -/
theorem «map_next/3_zero» (entries : List (Term × Term)) :
    «map_next/3» (.integer 0) (.map entries) (.atom "iterator") =
      .ok ((Term.mapEntries entries).foldr (fun entry rest => .tuple #[entry.1, entry.2, rest]) (.atom "none")) := by
  simp [«map_next/3», Lynx.Maps.pathPairs]

private theorem keyPairs_list (entries : List (Term × Term)) : ∀ keys : List Term,
    Lynx.Maps.keyPairs entries (Term.list keys) =
      keys.mapM fun key => (Term.mapLookup entries key).map (key, ·)
  | [] => rfl
  | key :: rest => by
    simp only [Term.list, List.mapM_cons]
    rw [Lynx.Maps.keyPairs, keyPairs_list entries rest]
    cases Term.mapLookup entries key <;> cases rest.mapM (fun key => (Term.mapLookup entries key).map (key, ·)) <;> rfl

/-- An ordered iterator yields the bindings of its keys in turn, and raises
`badarg` when one is missing. -/
theorem «map_next/3_list» (keys : List Term) (entries : List (Term × Term)) :
    «map_next/3» (Term.list keys) (.map entries) (.atom "iterator") =
      match keys.mapM fun key => (Term.mapLookup entries key).map (key, ·) with
      | some pairs => .ok (pairs.foldr (fun entry rest => .tuple #[entry.1, entry.2, rest]) (.atom "none"))
      | none => .error (.error (.atom "badarg")) := by
  have shape : Lynx.Maps.pathPairs (Term.list keys) entries = Lynx.Maps.keyPairs entries (Term.list keys) := by
    cases keys <;> rfl
  simp only [«map_next/3», shape, keyPairs_list]

/-- `map_next/3`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «map_next/3_marked» (path input accumulator : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [path, input, accumulator] fun _ => «map_next/3» path input accumulator

/-- Refills a partially traversed iterator. Iterators from `mc_iterator/1` are
fully expanded, so compiled comprehensions never reach this function. -/
def «mc_refill/1» (_iterator : Term) : Except Exception Term :=
  .error (.error (.atom "badarg"))

@[simp] theorem mc_refill_eq (iterator : Term) :
    «mc_refill/1» iterator = .error (.error (.atom "badarg")) := rfl

/-- Comprehensions recurse on refilled iterators, which cannot occur. Well-founded
definitions drop that recursive call before proving termination and deriving
their induction principles. -/
@[wf_preprocess ↓ high] theorem mc_refill_bind {α : Type} (iterator : Term)
    (next : Term → Except Exception α) :
    («mc_refill/1» iterator >>= next) = .error (.error (.atom "badarg")) := rfl

@[wf_preprocess ↓ high] theorem mc_refill_bind_result {α : Type} (iterator : Term)
    (next : Term → Result α) :
    (Result.ofExcept («mc_refill/1» iterator) >>= next) = .error (.error (.atom "badarg")) := rfl

end Erlang.erts_internal

end
