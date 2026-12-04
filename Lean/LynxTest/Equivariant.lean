module

import Lynx
import Lynx.Modules
import Lynx.Runner.Equivariant.Builtins

/-! `lynx_equivariant` on code shaped as the translation writes it: matches on
tuples, atoms and lists, the fall-through combinator, guards, and structural
and mutual recursion. -/

namespace LynxTest.Equivariant

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant

set_option «match».ignoreUnusedAlts true

/-- Clauses on tuples tagged by atoms, falling through to an error. -/
def tagged (_0 : Term) : Except Exception Term :=
  match _0 with
  | Term.tuple ⟨[Term.atom "ok", v]⟩ => pure (Term.tuple #[Term.atom "value", v])
  | Term.tuple ⟨[Term.atom "error", e]⟩ => Except.error (Exception.error e)
  | other => Except.error (Exception.error (Term.tuple #[Term.atom "badarg", other]))

theorem tagged.equivariant (ρ : Renaming) (x : Term) : XRel ρ (tagged x) (tagged (x.rename ρ)) := by
  lynx_equivariant

/-- The fall-through combinator, as translated clauses with guards write it. -/
def fallthrough (_0 _1 : Term) : Except Exception Term :=
  (fun {lynxValue : Type} (lynxBody : (Unit → Except Exception lynxValue) → Except Exception lynxValue)
        (lynxNext : Unit → Except Exception lynxValue) => lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0 with
      | Term.cons head _ => pure (Term.tuple #[head, _1])
      | _ => lynxMatchNext ())
    (fun (_ : Unit) =>
      match _1 with
      | Term.atom "default" => pure Term.nil
      | other => pure other)

theorem fallthrough.equivariant (ρ : Renaming) (x y : Term) :
    XRel ρ (fallthrough x y) (fallthrough (x.rename ρ) (y.rename ρ)) := by
  lynx_equivariant

/-- Structural recursion over a list. -/
def count : Term → Except Exception Term
  | Term.nil => pure (Term.integer 0)
  | Term.cons _ rest => do
    let n ← count rest
    match n with
    | Term.integer n => pure (Term.integer (n + 1))
    | other => pure other
  | other => Except.error (Exception.error (Term.tuple #[Term.atom "badarg", other]))

theorem count.equivariant (ρ : Renaming) (x : Term) : XRel ρ (count x) (count (x.rename ρ)) := by
  lynx_equivariant

mutual
def odd (_0 : Term) : Except Exception Term :=
  match _0 with
  | Term.nil => pure (Term.atom "false")
  | Term.cons _ rest => even rest
  | other => Except.error (Exception.error other)
def even (_0 : Term) : Except Exception Term :=
  match _0 with
  | Term.nil => pure (Term.atom "true")
  | Term.cons _ rest => odd rest
  | other => Except.error (Exception.error other)
end

mutual
theorem odd.equivariant (ρ : Renaming) (_0 : Term) : XRel ρ (odd _0) (odd (_0.rename ρ)) := by
  lynx_equivariant
theorem even.equivariant (ρ : Renaming) (_0 : Term) : XRel ρ (even _0) (even (_0.rename ρ)) := by
  lynx_equivariant
end

/-- Effectful code: binds and errors over a pure call. -/
def effectful (_0 : Term) : Result Term := do
  let v ← Result.ofExcept (tagged _0)
  match v with
  | Term.tuple ⟨[_, inner]⟩ => pure inner
  | other => Result.error (Exception.error other)

theorem effectful.equivariant (ρ : Renaming) (owner : PID) (x : Term) :
    Rel ρ owner (effectful x) (effectful (x.rename ρ)) := by
  lynx_equivariant

end LynxTest.Equivariant

namespace LynxTest.Equivariant.Builtins
open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant

-- Built-ins have their lemmas, which translated code's proofs use.
example (ρ : Renaming) (x y : Term) :
    XRel ρ (Erlang.erlang.«++/2» x y) (Erlang.erlang.«++/2» (x.rename ρ) (y.rename ρ)) :=
  Erlang.erlang.«++/2».equivariant ρ x y

end LynxTest.Equivariant.Builtins
