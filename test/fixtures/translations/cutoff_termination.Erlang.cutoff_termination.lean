module

public import Lynx
import Lynx.Runner.Elab
public import Erlang.cutoff_termination._cutoffs
public import Lynx.Modules.Erlang.erlang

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
              Lynx.Except.guard (Erlang.erlang.«>/2» vN (Lynx.Term.integer 4))
                (fun _ => do
                  let _1 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
                  let _2 ← «pow10/1» _1
                  Erlang.erlang.«*/2» (Lynx.Term.integer 10) _2)
                lynxMatchNext)
          (fun (_ : Unit) =>
            match (generalizing := false) _0 with
            | _3 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause")))
partial_fixpoint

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

def «countdown/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match (generalizing := false) _0 with
      | vN =>
        Lynx.Except.guard (Erlang.erlang.«>/2» vN (Lynx.Term.integer 0))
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
  have passed : Lynx.Except.guardPassed (Erlang.erlang.«>/2» vN (.integer 0)) = true := by
    assumption
  have next : Erlang.erlang.«div/2» vN (.integer 2) = .ok _1 := by assumption
  cases vN with
  | integer n => ?_
  | _ => simp [Erlang.erlang.«div/2»] at next
  simp [Erlang.erlang.«div/2»] at next
  subst next
  simp [Erlang.erlang.«>/2», Lynx.Except.guardPassed] at passed
  have positive : 0 < n := by
    by_cases h : compare n 0 = .gt
    · simpa [Int.compare_eq_gt] using h
    · simp [h] at passed
  show (n.tdiv 2).toNat < n.toNat
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt positive)]
  omega

def «choose/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.atom "true" => pure (Lynx.Term.atom "true")
  | vValue => Erlang.cutoff_termination.«unavailable/1» vValue

def «returns_requires/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure _0

def «returns_ensures/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  «choose/1» _0

end

end Erlang.cutoff_termination
