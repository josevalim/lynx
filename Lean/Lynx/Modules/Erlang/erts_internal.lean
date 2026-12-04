module

public import Lynx.Term
public import Lynx.Term.Marked

public section

/-! Internal BIFs emitted by the Erlang compiler or called by OTP's libraries. -/

namespace Erlang.erts_internal
open Lynx

/-- Compares terms in exact term order, which `maps:iterator/2` uses to order
keys: every integer before every float, and `-0.0` before `0.0`. OTP 29
compares maps of up to 32 keys with atom keys in the order it stores them,
where atoms are sorted by atom index; this follows term order instead. -/
@[expose] def «cmp_term/2» (a b : Term) : Except Exception Term :=
  .ok (.integer (match Term.compareExact (Term.fuel a b) a b with
    | .lt => -1
    | .eq => 0
    | .gt => 1))

/-- `cmp_term/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
@[expose] def «cmp_term/2_marked» (a b : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [a, b] fun _ => «cmp_term/2» a b

/-- Starts a map generator in a comprehension. The iterator is returned fully
expanded as nested `{Key, Value, Next}` tuples ending in `none`, in the
unspecified order of `Term.mapEntries`. Other generators yield `[]`, which the
compiled comprehension reports as `bad_generator`. Iterators from
`maps:iterator/1` are not modeled. -/
@[expose] def «mc_iterator/1» : Term → Except Exception Term
  | .map entries =>
    .ok ((Term.mapEntries entries).foldr (fun entry rest => .tuple #[entry.1, entry.2, rest]) (.atom "none"))
  | _ => .ok .nil

/-- `mc_iterator/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
@[expose] def «mc_iterator/1_marked» (input : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [input] fun _ => «mc_iterator/1» input

/-- Refills a partially traversed iterator. Iterators from `mc_iterator/1` are
fully expanded, so compiled comprehensions never reach this function. -/
@[expose] def «mc_refill/1» (_iterator : Term) : Except Exception Term :=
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
