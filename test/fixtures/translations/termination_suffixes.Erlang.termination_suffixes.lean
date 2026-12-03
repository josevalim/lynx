module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.termination_suffixes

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
            match _0 with
            | vN =>
              Lynx.Except.guard (Erlang.erlang.«>/2» _0 (Lynx.Term.integer 4))
                (fun _ => do
                  let _1 ← Erlang.erlang.«-/2» vN (Lynx.Term.integer 1)
                  let _2 ← «pow10/1» _1
                  Erlang.erlang.«*/2» (Lynx.Term.integer 10) _2)
                lynxMatchNext)
          (fun (_ : Unit) =>
            match _0 with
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

end

end Erlang.termination_suffixes
