module

public import Lynx.Term.DataTypes
public import Lynx.Term.Result
public import Lynx.Term.Compare
public import Lynx.Term.Maps

/-! Helpers for the marked variants of built-ins, named `«f/n_marked»` next to
each built-in `«f/n»` that observes pids or references beyond equality:
ordering them, hashing them, or enumerating a map holding them. Map enumeration
is opaque over the whole map, values and shadowed bindings included, so a pid
or reference anywhere in the map counts. Code reached by a law over any number of turns (`turns: :infinity`)
is translated to call the marked variants, as its proof merges configurations
that differ only by a renaming of pids and references. Each variant ends the
run as exhausted when an operand holds a pid or reference, and is otherwise the
ordinary built-in. Other code calls the ordinary built-ins, so ordinary laws and
their proofs are unchanged. -/

public section

namespace Lynx.Term.Marked

mutual
/-- Whether a term holds a pid or reference. -/
@[expose] def hasPidOrRef : Term → Bool
  | .reference _ | .pid _ => Bool.true
  | .function _ _ _ _ captures => hasPidOrRefList captures.toList
  | .tuple elements => hasPidOrRefList elements.toList
  | .map entries => hasPidOrRefEntries entries
  | .cons head tail => hasPidOrRef head || hasPidOrRef tail
  | _ => Bool.false
termination_by structural term => term

/-- Whether terms hold a pid or reference. -/
@[expose] def hasPidOrRefList : List Term → Bool
  | [] => Bool.false
  | term :: rest => hasPidOrRef term || hasPidOrRefList rest
termination_by structural terms => terms

/-- Whether bindings hold a pid or reference. -/
@[expose] def hasPidOrRefEntries : List (Term × Term) → Bool
  | [] => Bool.false
  | (key, value) :: rest => hasPidOrRef key || hasPidOrRef value || hasPidOrRefEntries rest
termination_by structural entries => entries
end

/-- How a law over any number of turns ends when its code observes pids or
references beyond equality. -/
@[expose] def observes : Exception :=
  Exception.exhaustedBy "a law over any number of turns cannot order, hash or enumerate pids or references"

/-- Continue with `next` unless one of `terms` holds a pid or reference. -/
@[expose] def unobserved (terms : List Term) (next : Unit → Except Exception α) : Except Exception α :=
  if terms.any hasPidOrRef then .error observes else next ()

/-- Continue with `next`, in any monad, unless one of `terms` holds a pid or
reference. -/
@[expose] def unobservedM {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] (terms : List Term)
    (next : Unit → m α) : m α :=
  if terms.any hasPidOrRef then throw observes else next ()

@[simp] theorem unobserved_of_any {terms : List Term} (observed : terms.any hasPidOrRef = Bool.true)
    (next : Unit → Except Exception α) : unobserved terms next = .error observes := by
  simp [unobserved, observed]

@[simp] theorem unobserved_of_not {terms : List Term} (clean : terms.any hasPidOrRef = Bool.false)
    (next : Unit → Except Exception α) : unobserved terms next = next () := by
  simp [unobserved, clean]

end Lynx.Term.Marked
