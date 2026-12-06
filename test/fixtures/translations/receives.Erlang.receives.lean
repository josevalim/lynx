module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.receives

section

set_option «match».ignoreUnusedAlts true

def «plain/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
      (fun (_lynxReceiveEnv : Lynx.Environment) (_0 : Lynx.Term) =>
        (match _0 with
          | _0 => Option.some _0 :
          Option Lynx.Term))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | _0 => pure _0
        | Option.none => pure (Lynx.Term.atom "true"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «selective/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
      (fun (_lynxReceiveEnv : Lynx.Environment) (_3 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) =>
            (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option (Sum Lynx.Term Unit))
              match _3 with
              | Lynx.Term.atom "stop" => Option.some (Sum.inr ())
              | _ => lynxReceiveNext () :
              Option (Sum Lynx.Term Unit))
          match _3 with
          | Lynx.Term.tuple ⟨[_2, vX]⟩ =>
            match
              (Lynx.Result.toExceptRead (Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _2 _0))
                _lynxReceiveEnv (by simp (config := { maxDischargeDepth := 64 }))) with
            | Except.ok (Lynx.Term.atom "true") => Option.some (Sum.inl vX)
            | _ => lynxReceiveNext ()
          | _ => lynxReceiveNext () :
          Option (Sum Lynx.Term Unit)))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | Sum.inl vX => pure vX
          | Sum.inr () => pure (Lynx.Term.atom "done")
        | Option.none => pure (Lynx.Term.atom "true"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «guarded/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
      (fun (_lynxReceiveEnv : Lynx.Environment) (_12 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) =>
            (let lynxReceiveNext := fun (_ : Unit) =>
                (let lynxReceiveNext := fun (_ : Unit) =>
                    (let lynxReceiveNext := fun (_ : Unit) =>
                        (Option.none : Option (Sum Lynx.Term (Sum Lynx.Term (Sum Lynx.Term Unit))))
                      match _12 with
                      | Lynx.Term.atom "stop" => Option.some (Sum.inr (Sum.inr (Sum.inr ())))
                      | _ => lynxReceiveNext () :
                      Option (Sum Lynx.Term (Sum Lynx.Term (Sum Lynx.Term Unit))))
                  match _12 with
                  | Lynx.Term.tuple ⟨[_11, vX]⟩ =>
                    match
                      (Lynx.Result.toExceptRead
                        (Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _11 _0)) _lynxReceiveEnv
                        (by simp (config := { maxDischargeDepth := 64 }))) with
                    | Except.ok (Lynx.Term.atom "true") =>
                      Option.some (Sum.inr (Sum.inr (Sum.inl vX)))
                    | _ => lynxReceiveNext ()
                  | _ => lynxReceiveNext () :
                  Option (Sum Lynx.Term (Sum Lynx.Term (Sum Lynx.Term Unit))))
              match _12 with
              | Lynx.Term.tuple ⟨[_8, vX@(Lynx.Term.integer _)]⟩ =>
                match
                  (Lynx.Result.toExceptRead
                    (do
                      let _9 ← Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _8 _0)
                      let _10 ←
                        (do
                            let _3 ←
                              Lynx.Result.ofExcept (Erlang.erlang.«>/2» vX (Lynx.Term.integer 0))
                            Lynx.Result.ofExcept (Erlang.erlang.«and/2» (Lynx.Term.atom "true") _3))
                      Lynx.Result.ofExcept (Erlang.erlang.«and/2» _9 _10))
                    _lynxReceiveEnv (by simp (config := { maxDischargeDepth := 64 }))) with
                | Except.ok (Lynx.Term.atom "true") => Option.some (Sum.inr (Sum.inl vX))
                | _ => lynxReceiveNext ()
              | _ => lynxReceiveNext () :
              Option (Sum Lynx.Term (Sum Lynx.Term (Sum Lynx.Term Unit))))
          match _12 with
          | Lynx.Term.tuple ⟨[_5, vX]⟩ =>
            match
              (Lynx.Result.toExceptRead
                (do
                  let _6 ← Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _5 _0)
                  let _7 ←
                    Lynx.Result.tryWith
                        (do
                          let _1 ← Lynx.Result.ofExcept (Erlang.erlang.«byte_size/1» vX)
                          Lynx.Result.ofExcept (Erlang.erlang.«==/2» _1 (Lynx.Term.integer 1)))
                        (fun vTry => pure vTry)
                        (fun lynxException =>
                          have vT := Lynx.Exception.classTerm lynxException
                          have vR := Lynx.Exception.reason lynxException
                          pure (Lynx.Term.atom "false"))
                  Lynx.Result.ofExcept (Erlang.erlang.«and/2» _6 _7))
                _lynxReceiveEnv (by simp (config := { maxDischargeDepth := 64 }))) with
            | Except.ok (Lynx.Term.atom "true") => Option.some (Sum.inl vX)
            | _ => lynxReceiveNext ()
          | _ => lynxReceiveNext () :
          Option (Sum Lynx.Term (Sum Lynx.Term (Sum Lynx.Term Unit)))))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | Sum.inl vX => pure (Lynx.Term.tuple #[Lynx.Term.atom "first", vX])
          | Sum.inr (Sum.inl vX) => pure (Lynx.Term.tuple #[Lynx.Term.atom "second", vX])
          | Sum.inr (Sum.inr (Sum.inl vX)) =>
            pure (Lynx.Term.tuple #[Lynx.Term.atom "fallback", vX])
          | Sum.inr (Sum.inr (Sum.inr ())) => pure (Lynx.Term.atom "done")
        | Option.none => pure (Lynx.Term.atom "true"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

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
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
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

def «timed/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith _0
      (fun (_lynxReceiveEnv : Lynx.Environment) (_2 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Lynx.Term)
          match _2 with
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
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith _0
      (fun (_ : Lynx.Environment) (_ : Lynx.Term) => (Option.none : Option Empty))
      (fun
        | Option.some lynxReceived => nomatch lynxReceived
        | Option.none => pure (Lynx.Term.atom "done"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «computed/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term := do
  let _2 ← Lynx.Result.ofExcept (Erlang.erlang.«+/2» _0 (Lynx.Term.integer 1))
  (match lynxDispatch with
    | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
      Lynx.Result.receiveWith _2
        (fun (_lynxReceiveEnv : Lynx.Environment) (_3 : Lynx.Term) =>
          (match _3 with
            | _3 => Option.some _3 :
            Option Lynx.Term))
        (fun
          | Option.some lynxReceived =>
            match lynxReceived with
            | _3 => pure _3
          | Option.none => pure (Lynx.Term.atom "timeout"))
    | _ =>
      Lynx.Result.error
        (Lynx.Exception.exhaustedBy
          "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth"))

def «nested/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
      (fun (_lynxReceiveEnv : Lynx.Environment) (_4 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) =>
            (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option (Sum Lynx.Term Unit))
              match _4 with
              | Lynx.Term.atom "stop" => Option.some (Sum.inr ())
              | _ => lynxReceiveNext () :
              Option (Sum Lynx.Term Unit))
          match _4 with
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "ok", vX]⟩ => Option.some (Sum.inl vX)
          | _ => lynxReceiveNext () :
          Option (Sum Lynx.Term Unit)))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | Sum.inl vX =>
            match lynxDispatch with
            | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
              Lynx.Result.receiveWith (Lynx.Term.integer 0)
                (fun (_lynxReceiveEnv : Lynx.Environment) (_1 : Lynx.Term) =>
                  (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Unit)
                    match _1 with
                    | _0 =>
                      match
                        (Lynx.Result.toExceptRead
                          (Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _1 vX)) _lynxReceiveEnv
                          (by simp (config := { maxDischargeDepth := 64 }))) with
                      | Except.ok (Lynx.Term.atom "true") => Option.some ()
                      | _ => lynxReceiveNext () :
                    Option Unit))
                (fun
                  | Option.some lynxReceived =>
                    match lynxReceived with
                    | () => pure (Lynx.Term.atom "yes")
                  | Option.none => pure (Lynx.Term.atom "no"))
            | _ =>
              Lynx.Result.error
                (Lynx.Exception.exhaustedBy
                  "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")
          | Sum.inr () => pure (Lynx.Term.atom "no")
        | Option.none => pure (Lynx.Term.atom "true"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «bindings/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.atom "infinity")
      (fun (_lynxReceiveEnv : Lynx.Environment) (_0 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) =>
            (let lynxReceiveNext := fun (_ : Unit) =>
                (Option.none : Option (Sum (Lynx.Term × Lynx.Term) Unit))
              match _0 with
              | Lynx.Term.atom "stop" => Option.some (Sum.inr ())
              | _ => lynxReceiveNext () :
              Option (Sum (Lynx.Term × Lynx.Term) Unit))
          match _0 with
          | Lynx.Term.tuple ⟨[Lynx.Term.atom "pair", vX, vY]⟩ => Option.some (Sum.inl (vX, vY))
          | _ => lynxReceiveNext () :
          Option (Sum (Lynx.Term × Lynx.Term) Unit)))
      (fun
        | Option.some lynxReceived =>
          match lynxReceived with
          | Sum.inl (vX, vY) => pure (Lynx.Term.tuple #[vX, vY])
          | Sum.inr () => pure (Lynx.Term.atom "done")
        | Option.none => pure (Lynx.Term.atom "true"))
  | _ =>
    Lynx.Result.error
      (Lynx.Exception.exhaustedBy
        "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

def «repeated/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.integer 0)
      (fun (_lynxReceiveEnv : Lynx.Environment) (_1 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Lynx.Term)
          match _1 with
          | Lynx.Term.tuple ⟨[vX, _0]⟩ =>
            match
              (Lynx.Result.toExceptRead (Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _0 vX))
                _lynxReceiveEnv (by simp (config := { maxDischargeDepth := 64 }))) with
            | Except.ok (Lynx.Term.atom "true") => Option.some vX
            | _ => lynxReceiveNext ()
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

def «alias/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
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
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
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

def «alternatives/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term :=
  match lynxDispatch with
  | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
    Lynx.Result.receiveWith (Lynx.Term.integer 0)
      (fun (_lynxReceiveEnv : Lynx.Environment) (_3 : Lynx.Term) =>
        (let lynxReceiveNext := fun (_ : Unit) => (Option.none : Option Lynx.Term)
          match _3 with
          | vX =>
            match
              (Lynx.Result.toExceptRead
                (do
                  let _1 ←
                    (do
                        let _0 ← Lynx.Result.ofExcept (Erlang.erlang.«is_integer/1» _3)
                        Lynx.Result.ofExcept (Erlang.erlang.«not/1» _0))
                  let _2 ← Lynx.Result.ofExcept (Erlang.erlang.«>/2» _3 (Lynx.Term.integer 0))
                  Lynx.Result.ofExcept (Erlang.erlang.«or/2» _1 _2))
                _lynxReceiveEnv (by simp (config := { maxDischargeDepth := 64 }))) with
            | Except.ok (Lynx.Term.atom "true") => Option.some vX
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

def «sequence/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let _ ←
    (match lynxDispatch with
      | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
        Lynx.Result.receiveWith (Lynx.Term.integer 0)
          (fun (_ : Lynx.Environment) (_ : Lynx.Term) => (Option.none : Option Empty))
          (fun
            | Option.some lynxReceived => nomatch lynxReceived
            | Option.none => pure (Lynx.Term.atom "ok"))
      | _ =>
        Lynx.Result.error
          (Lynx.Exception.exhaustedBy
            "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth"))
  (match lynxDispatch with
    | Lynx.Dispatcher.mk _ _ _ (Option.some lynxDispatch) .. =>
      Lynx.Result.receiveWith (Lynx.Term.integer 0)
        (fun (_ : Lynx.Environment) (_ : Lynx.Term) => (Option.none : Option Empty))
        (fun
          | Option.some lynxReceived => nomatch lynxReceived
          | Option.none => pure (Lynx.Term.atom "done"))
    | _ =>
      Lynx.Result.error
        (Lynx.Exception.exhaustedBy
          "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth"))

end

end Erlang.receives
