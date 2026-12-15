module

import Lynx
import Lynx.Modules
import Lynx.Equivariant.Builtins

/-! `lynx_injected_equivariant` on code shaped as the translation writes it: matches on
tuples, atoms and lists, the fall-through combinator, guards, and structural
and mutual recursion. -/

namespace LynxTest.Equivariant

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

set_option «match».ignoreUnusedAlts true

/-- Clauses on tuples tagged by atoms, falling through to an error. -/
def tagged (_0 : Term) : Except Exception Term :=
  match _0 with
  | Term.tuple ⟨[Term.atom "ok", v]⟩ => pure (Term.tuple #[Term.atom "value", v])
  | Term.tuple ⟨[Term.atom "error", e]⟩ => Except.error (Exception.error e)
  | other => Except.error (Exception.error (Term.tuple #[Term.atom "badarg", other]))

theorem tagged.equivariant (ρ : Renaming) (x : Term) : XRel ρ (tagged x) (tagged (x.rename ρ)) := by
  lynx_injected_equivariant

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
  lynx_injected_equivariant

/-- Clauses that match on a map, with a guard, each falling through to the
next clause, nested as the translation writes them. The proof walks the code
each one falls through to once, and holds each arm's proof once, so its cost
is linear in the clauses: walking it once per fall-through, or copying arm
proofs, takes more than twice these heartbeats. -/
def scaled (_0 _1 : Term) : Except Exception Term :=
  (fun {lynxValue : Type}
      (lynxBody : (Unit → Except Exception lynxValue) → Except Exception lynxValue)
      (lynxNext : Unit → Except Exception lynxValue) => lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0, _1 with
      | Term.integer 0, map =>
        match Term.getMapKeys [Term.atom "unit"] map with
        | [unit] =>
          Lynx.Except.guard (Erlang.erlang.«>=/2_marked» unit (Term.integer 1))
            (fun _ => pure unit) lynxMatchNext
        | _ => lynxMatchNext ()
      | _, _ => lynxMatchNext ())
    (fun (_ : Unit) =>
      match _0, _1 with
      | Term.integer 0, _ => pure (Term.integer 1)
      | _, _ => (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Exception lynxValue) → Except Exception lynxValue)
            (lynxNext : Unit → Except Exception lynxValue) => lynxBody lynxNext)
          (fun lynxMatchNext =>
            match _0, _1 with
            | Term.integer 1, map =>
              match Term.getMapKeys [Term.atom "unit"] map with
              | [unit] =>
                Lynx.Except.guard (Erlang.erlang.«>=/2_marked» unit (Term.integer 1))
                  (fun _ => pure unit) lynxMatchNext
              | _ => lynxMatchNext ()
            | _, _ => lynxMatchNext ())
          (fun (_ : Unit) =>
            match _0, _1 with
            | Term.integer 1, _ => pure (Term.integer 10)
            | _, _ => (fun {lynxValue : Type}
                  (lynxBody : (Unit → Except Exception lynxValue) → Except Exception lynxValue)
                  (lynxNext : Unit → Except Exception lynxValue) => lynxBody lynxNext)
                (fun lynxMatchNext =>
                  match _0, _1 with
                  | Term.integer 2, map =>
                    match Term.getMapKeys [Term.atom "unit"] map with
                    | [unit] =>
                      Lynx.Except.guard (Erlang.erlang.«>=/2_marked» unit (Term.integer 1))
                        (fun _ => pure unit) lynxMatchNext
                    | _ => lynxMatchNext ()
                  | _, _ => lynxMatchNext ())
                (fun (_ : Unit) =>
                  match _0, _1 with
                  | Term.integer 2, _ => pure (Term.integer 100)
                  | _, _ => pure (Term.integer 0))))

set_option maxHeartbeats 2000 in
theorem scaled.equivariant (ρ : Renaming) (x y : Term) :
    XRel ρ (scaled x y) (scaled (x.rename ρ) (y.rename ρ)) := by
  lynx_injected_equivariant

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
  lynx_injected_equivariant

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
  lynx_injected_equivariant
theorem even.equivariant (ρ : Renaming) (_0 : Term) : XRel ρ (even _0) (even (_0.rename ρ)) := by
  lynx_injected_equivariant
end

/-- Effectful code: binds and errors over a pure call. -/
def effectful (_0 : Term) : Result Term := do
  let v ← Result.ofExcept (tagged _0)
  match v with
  | Term.tuple ⟨[_, inner]⟩ => pure inner
  | other => Result.error (Exception.error other)

theorem effectful.equivariant (ρ : Renaming) (owner : PID) (x : Term) :
    Rel ρ owner (effectful x) (effectful (x.rename ρ)) := by
  lynx_injected_equivariant

/-- A selective receive bounded by the call depth, in the shape of translated code: a message
tagged by the caller's pid, matched by equality, or a stop. -/
def selective (lynxDispatch : Dispatcher) (_0 : Term) : Result Term :=
  match lynxDispatch with
  | Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Result.receiveWith (Term.atom "infinity")
      (fun (_ : Environment) (message : Term) =>
        (match message with
          | Term.tuple ⟨[tag, value]⟩ =>
            if Term.equalExact (Term.fuel tag _0) tag _0 then some (Sum.inl value) else none
          | Term.atom "stop" => some (Sum.inr ())
          | _ => none : Option (Sum Term Unit)))
      (fun
        | some (Sum.inl value) => do
          let me ← Erlang.erlang.«self/0» lynxDispatch
          Erlang.erlang.«send/2» lynxDispatch value me
        | some (Sum.inr ()) => pure (Term.atom "stopped")
        | none => pure (Term.atom "timeout"))
  | _ => Result.error (Exception.exhaustedBy "the depth ran out")

theorem selective.equivariant (ρ : Renaming) (owner : PID) (lynxDispatch : Dispatcher) (_0 : Term)
    (lynxEquivariant : lynxDispatch.Equivariant ρ) :
    Rel ρ owner (selective lynxDispatch _0) (selective lynxDispatch (_0.rename ρ)) := by
  lynx_injected_equivariant

namespace Receives
/-! Receives as the translation writes them (`test/fixtures/translations/receives.erl`):
fall-through `let`s per clause, guards read with `toExceptRead`, and a receive
with no clauses. -/

def «self_guard/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
      (fun (_lynxReceiveEnv : Lynx.Environment) (_1 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Lynx.Term)
          match _1 with
          | Lynx.Term.tuple ⟨[vPid, vX]⟩ =>
            match
              (Lynx.Result.toExceptRead
                (Lynx.Result.tryWith
                  (do
                    let _0 ← Erlang.erlang.«self/0» lynxDispatch
                    Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» vPid _0))
                  (fun vTry => pure vTry)
                  (fun lynxException =>
                    have vT := Lynx.Exception.classTerm lynxException
                    have vR := Lynx.Exception.reason lynxException
                    pure (Lynx.Term.atom "false")))
                _lynxReceiveEnv (by simp (config := { maxDischargeDepth := 64 }))) with
            | Except.ok (Lynx.Term.atom "true") => Option.some vX
            | _ => lynxReceiveNext ()
          | _ => lynxReceiveNext () :
          Option Lynx.Term))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | vX => pure vX
        | Option.none => pure (Lynx.Term.atom "true"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «poll/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some _) .. =>
    Lynx.Result.receiveWith (Lynx.Term.integer 0)
      (fun (_lynxReceiveEnv : Lynx.Environment) (_0 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Lynx.Term)
          match _0 with
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", vX]⟩ => Option.some vX
          | _ => lynxReceiveNext () :
          Option Lynx.Term))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | vX => pure vX
        | Option.none => pure (Lynx.Term.atom "timeout"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «sleep/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some _) .. =>
    Lynx.Result.receiveWith _0
      (fun (_ : Lynx.Environment) (_ : Lynx.Term) => (Option.none : Option Empty))
      (fun
        | Option.some lynxReceived => nomatch lynxReceived
        | Option.none => pure (Lynx.Term.atom "done"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «alias/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some _) .. =>
    Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
      (fun (_lynxReceiveEnv : Lynx.Environment) (_0 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) =>
            (Option.none : Option (Lynx.Term × Lynx.Term × Lynx.Term))
          match _0 with
          | vPair@(Lynx.Term.tuple ⟨[Lynx.Term.atom "pair", vX, vY]⟩) =>
            Option.some (vPair, (vX, vY))
          | _ => lynxReceiveNext () :
          Option (Lynx.Term × Lynx.Term × Lynx.Term)))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | (vPair, (vX, vY)) => pure (Lynx.Term.tuple #[vPair, vX, vY])
        | Option.none => pure (Lynx.Term.atom "true"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «lists/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some _) .. =>
    Lynx.Result.receiveWith (Lynx.Term.integer 0)
      (fun (_lynxReceiveEnv : Lynx.Environment) (_0 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) =>
            (Option.none : Option (Lynx.Term × Lynx.Term × Lynx.Term))
          match _0 with
          | Lynx.Term.cons vX (Lynx.Term.cons vY vRest) => Option.some (vRest, (vX, vY))
          | _ => lynxReceiveNext () :
          Option (Lynx.Term × Lynx.Term × Lynx.Term)))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | (vRest, (vX, vY)) => pure (Lynx.Term.tuple #[vX, vY, vRest])
        | Option.none => pure (Lynx.Term.atom "timeout"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

theorem «self_guard/0».equivariant (ρ : Renaming) (owner : PID) (lynxDispatch : Dispatcher) 
    (lynxEquivariant : lynxDispatch.Equivariant ρ) :
    Rel ρ owner («self_guard/0» lynxDispatch ) («self_guard/0» lynxDispatch ) := by
  lynx_injected_equivariant

theorem «poll/0».equivariant (ρ : Renaming) (owner : PID) (lynxDispatch : Dispatcher) 
    (lynxEquivariant : lynxDispatch.Equivariant ρ) :
    Rel ρ owner («poll/0» lynxDispatch ) («poll/0» lynxDispatch ) := by
  lynx_injected_equivariant

theorem «sleep/1».equivariant (ρ : Renaming) (owner : PID) (lynxDispatch : Dispatcher) (_0 : Lynx.Term)
    (lynxEquivariant : lynxDispatch.Equivariant ρ) :
    Rel ρ owner («sleep/1» lynxDispatch _0) («sleep/1» lynxDispatch (_0.rename ρ)) := by
  lynx_injected_equivariant

theorem «alias/0».equivariant (ρ : Renaming) (owner : PID) (lynxDispatch : Dispatcher) 
    (lynxEquivariant : lynxDispatch.Equivariant ρ) :
    Rel ρ owner («alias/0» lynxDispatch ) («alias/0» lynxDispatch ) := by
  lynx_injected_equivariant

theorem «lists/0».equivariant (ρ : Renaming) (owner : PID) (lynxDispatch : Dispatcher) 
    (lynxEquivariant : lynxDispatch.Equivariant ρ) :
    Rel ρ owner («lists/0» lynxDispatch ) («lists/0» lynxDispatch ) := by
  lynx_injected_equivariant

end Receives

end LynxTest.Equivariant

namespace LynxTest.Equivariant.Builtins
open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

-- Built-ins have their lemmas, which translated code's proofs use.
example (ρ : Renaming) (x y : Term) :
    XRel ρ (Erlang.erlang.«++/2» x y) (Erlang.erlang.«++/2» (x.rename ρ) (y.rename ρ)) :=
  Erlang.erlang.«++/2».equivariant ρ x y

end LynxTest.Equivariant.Builtins
