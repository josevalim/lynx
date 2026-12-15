module

public import Lynx
import Lynx.Runner.Elab
public import Erlang.cutoff_termination._cutoffs
public import Lynx.Modules.Erlang.erlang
public import Lynx.Equivariant.Builtins
public import Lynx.Equivariant.Servers

@[expose] public section

namespace Erlang.cutoff_termination

section

set_option «match».ignoreUnusedAlts true

def «count/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.integer 0 => pure (Lynx.Term.integer 0)
  | vN => do
    let _1 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
    «count/1» _1
partial_fixpoint

theorem «count/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («count/1» _0) («count/1» (Lynx.Term.rename ρ _0)) := by
  lynx_injected_equivariant

def «pow10/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.integer 0 => pure (Lynx.Term.integer 1)
  | _0 =>
    match _0 with
    | Lynx.Term.integer 1 => pure (Lynx.Term.integer 10)
    | Lynx.Term.integer 2 => pure (Lynx.Term.integer 100)
    | _0 =>
      match _0 with
      | Lynx.Term.integer 3 => pure (Lynx.Term.integer 1000)
      | Lynx.Term.integer 4 => pure (Lynx.Term.integer 10000)
      | _0 =>
        (fun {lynxValue : Type}
              (lynxBody :
                (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
              (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
            lynxBody lynxNext)
          (fun lynxMatchNext =>
            match (generalizing := false) _0 with
            | vN =>
              Lynx.Except.guard (Erlang.erlang.«>/2_marked» vN (Lynx.Term.integer 4))
                (fun _ => do
                  let _1 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
                  let _2 ← «pow10/1» _1
                  Erlang.erlang.«*/2» (Lynx.Term.integer 10) _2)
                lynxMatchNext)
          (fun (_ : Unit) =>
            match (generalizing := false) _0 with
            | _3 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause")))
partial_fixpoint

theorem «pow10/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («pow10/1» _0) («pow10/1» (Lynx.Term.rename ρ _0)) := by
  lynx_injected_equivariant

def «pair/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _0 with
  | Lynx.Term.integer 1, _4 => pure (Lynx.Term.atom "a")
  | _0, _ =>
    match _0, _0 with
    | _5, Lynx.Term.integer 2 => pure (Lynx.Term.atom "b")
    | _0, _ =>
      match _0, _0 with
      | Lynx.Term.integer 3, Lynx.Term.integer 3 => pure (Lynx.Term.atom "c")
      | _7, _8 => do
        let _1 ← Erlang.erlang.«-/2» _0 (Lynx.Term.integer 1)
        «pair/1» _1
partial_fixpoint

theorem «pair/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («pair/1» _0) («pair/1» (Lynx.Term.rename ρ _0)) := by
  lynx_injected_equivariant

def «shrink/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match (generalizing := false) _0 with
      | vValue =>
        Lynx.Except.guard (Erlang.erlang.«=/=/2» vValue (Lynx.Term.atom "none"))
          (fun _ =>
            match vValue with
            | Lynx.Term.atom "top" => «shrink/1» (Lynx.Term.atom "none")
            | _4 => pure vValue)
          lynxMatchNext)
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | vValue =>
        match vValue with
        | Lynx.Term.cons (Lynx.Term.atom "top") Lynx.Term.nil => «shrink/1» (Lynx.Term.atom "top")
        | _2 =>
          Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", _2])))
partial_fixpoint

theorem «shrink/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («shrink/1» _0) («shrink/1» (Lynx.Term.rename ρ _0)) := by
  lynx_injected_equivariant

def «countdown/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match (generalizing := false) _0 with
      | vN =>
        Lynx.Except.guard (Erlang.erlang.«>/2_marked» vN (Lynx.Term.integer 0))
          (fun _ => do
            let _1 ← Erlang.erlang.«div/2» vN (Lynx.Term.integer 2)
            «countdown/1» _1)
          lynxMatchNext)
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _3 => pure (Lynx.Term.atom "done"))
termination_by
  match _0 with
  | .integer n => n.toNat
  | _ => 0
decreasing_by
  have next : Erlang.erlang.«div/2» vN (.integer 2) = .ok _1 := by assumption
  cases vN with
  | integer n => ?_
  | _ => simp [Erlang.erlang.«div/2»] at next
  simp [Erlang.erlang.«div/2»] at next
  subst next
  have positive : 0 < n := by
    false_or_by_contra
    simp_all [Erlang.erlang.«>/2_marked», Lynx.Term.Marked.unobserved, Lynx.Term.Marked.hasPidOrRef,
      Erlang.erlang.«>/2», Lynx.Except.guardPassed, Int.compare_eq_gt]
  show (n.tdiv 2).toNat < n.toNat
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt positive)]
  omega

theorem «countdown/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («countdown/1» _0) («countdown/1» (Lynx.Term.rename ρ _0)) :=
  by lynx_injected_equivariant

def «power/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _1 with
  | _6, Lynx.Term.integer 0 => pure (Lynx.Term.integer 1)
  | vBase, vExponent => do
    let _2 ← Erlang.erlang.«-/2» vExponent (Lynx.Term.integer 1)
    let _3 ← «power/2» vBase _2
    Erlang.erlang.«*/2» vBase _3
partial_fixpoint

theorem «power/2».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term)
    (_1 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («power/2» _0 _1)
      («power/2» (Lynx.Term.rename ρ _0) (Lynx.Term.rename ρ _1)) :=
  by lynx_injected_equivariant

def «alternate/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  match _0, _1, _2 with
  | vLeft, vRight, Lynx.Term.cons _6 vRest => «alternate/3» vRight vLeft vRest
  | vLeft, _7, Lynx.Term.nil => pure vLeft
  | _5, _4, _3 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))
termination_by sizeOf _2

theorem «alternate/3».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term)
    (_1 : Lynx.Term) (_2 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («alternate/3» _0 _1 _2)
      («alternate/3» (Lynx.Term.rename ρ _0) (Lynx.Term.rename ρ _1) (Lynx.Term.rename ρ _2)) :=
  by lynx_injected_equivariant

def «choose/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.atom "true" => pure (Lynx.Term.atom "true")
  | vValue => Erlang.cutoff_termination.«unavailable/1» vValue

theorem «choose/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («choose/1» _0) («choose/1» (Lynx.Term.rename ρ _0)) := by
  lynx_injected_equivariant

def «returns_requires/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure _0

theorem «returns_requires/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («returns_requires/1» _0)
      («returns_requires/1» (Lynx.Term.rename ρ _0)) :=
  by lynx_injected_equivariant

def «returns_ensures/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  «choose/1» _0

theorem «returns_ensures/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («returns_ensures/1» _0)
      («returns_ensures/1» (Lynx.Term.rename ρ _0)) :=
  by lynx_injected_equivariant

end

end Erlang.cutoff_termination
