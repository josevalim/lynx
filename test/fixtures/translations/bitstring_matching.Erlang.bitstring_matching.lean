module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.bitstring_matching

section

set_option «match».ignoreUnusedAlts true

def «empty_or_byte/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 8) 1 Bool.false Bool.false)
        (fun vX lynxBits0 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits0 (Lynx.Term.atom "all") 8) with
          | Bool.true =>
            match (lynxBits0) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
          lynxBody lynxNext)
        (fun lynxMatchNext =>
          match (Lynx.Term.Bitstring.matchEnd _0) with
          | Bool.true => pure (Lynx.Term.atom "empty")
          | _ => lynxMatchNext ())
        (fun (_ : Unit) =>
          match (generalizing := false) _0 with
          | _2 => pure (Lynx.Term.atom "other")))

def «empty/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.bitstring ⟨⟨[]⟩⟩ 0 _ => pure (Lynx.Term.atom "empty")
  | _2 => pure (Lynx.Term.atom "other")

def «literal/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.bitstring ⟨⟨[1, 2, 160]⟩⟩ ⟨3, _⟩ _ => pure (Lynx.Term.atom "matched")
  | _2 => pure (Lynx.Term.atom "other")

def «partial_literal/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.bitstring ⟨⟨[160]⟩⟩ ⟨3, _⟩ _ => pure (Lynx.Term.atom "matched")
  | _2 => pure (Lynx.Term.atom "other")

def «binary_literal/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.bitstring ⟨⟨[97, 98, 99]⟩⟩ 0 _ => pure (Lynx.Term.atom "matched")
  | _2 => pure (Lynx.Term.atom "other")

def «string_literal/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.bitstring ⟨⟨[97, 98, 99]⟩⟩ 0 _ => pure (Lynx.Term.atom "matched")
  | _2 => pure (Lynx.Term.atom "other")

def «signed_literal/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.bitstring ⟨⟨[255, 35, 1, 0]⟩⟩ 0 _ => pure (Lynx.Term.atom "matched")
  | _2 => pure (Lynx.Term.atom "other")

def «integers/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 8) 1 Bool.false Bool.false)
        (fun vA lynxBits1 =>
          Lynx.Term.Bitstring.extract
            (Lynx.Term.Bitstring.matchInteger lynxBits1 (Lynx.Term.integer 12) 1 Bool.true
              Bool.false)
            (fun vB lynxBits2 =>
              Lynx.Term.Bitstring.extract
                (Lynx.Term.Bitstring.matchInteger lynxBits2 (Lynx.Term.integer 12) 1 Bool.true
                  Bool.true)
                (fun vC lynxBits3 =>
                  match (Lynx.Term.Bitstring.matchEnd lynxBits3) with
                  | Bool.true => pure (Lynx.Term.tuple #[vA, vB, vC])
                  | _ => lynxMatchNext ())
                (fun _ => lynxMatchNext ()))
            (fun _ => lynxMatchNext ()))
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «integer_sized/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun «lynxLabel_label^0» =>
      (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
          lynxBody lynxNext)
        (fun lynxMatchNext =>
          Lynx.Term.Bitstring.extract
            (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 8) 1 Bool.false Bool.false)
            (fun vSize lynxBits4 =>
              match (Lynx.Term.Bitstring.matchTail lynxBits4 (Lynx.Term.atom "all") 1) with
              | Bool.true =>
                match (lynxBits4) with
                | _3 =>
                  (fun {lynxValue : Type}
                        (lynxBody :
                          (Unit → Except Lynx.Exception lynxValue) →
                            Except Lynx.Exception lynxValue)
                        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
                      lynxBody lynxNext)
                    (fun lynxMatchNext =>
                      Lynx.Term.Bitstring.extract
                        (Lynx.Term.Bitstring.matchInteger _3 vSize 1 Bool.true Bool.true)
                        (fun vX lynxBits5 =>
                          match
                            (Lynx.Term.Bitstring.matchTail lynxBits5 (Lynx.Term.atom "all") 1) with
                          | Bool.true =>
                            match (lynxBits5) with
                            | vTail => pure (Lynx.Term.tuple #[vSize, vX, vTail])
                          | _ => lynxMatchNext ())
                        (fun _ => lynxMatchNext ()))
                    (fun (_ : Unit) =>
                      match (generalizing := false) _3 with
                      | _4 => «lynxLabel_label^0» ())
              | _ => lynxMatchNext ())
            (fun _ => lynxMatchNext ()))
        (fun (_ : Unit) =>
          match (generalizing := false) _0 with
          | _5 => «lynxLabel_label^0» ()))
    (fun (_ : Unit) => pure (Lynx.Term.atom "other"))

def «integer_external_size/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchInteger _1 _0 3 Bool.false Bool.false)
        (fun vX lynxBits6 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits6 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits6) with
            | vTail => pure (Lynx.Term.tuple #[vX, vTail])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _1 with
      | _5 => pure (Lynx.Term.atom "other"))

def «float16/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchFloat _0 16 Bool.false)
        (fun vX lynxBits7 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits7 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits7) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «float32/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchFloat _0 32 Bool.false)
        (fun vX lynxBits8 =>
          Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchFloat lynxBits8 32 Bool.true)
            (fun vY lynxBits9 =>
              match (Lynx.Term.Bitstring.matchEnd lynxBits9) with
              | Bool.true => pure (Lynx.Term.tuple #[vX, vY])
              | _ => lynxMatchNext ())
            (fun _ => lynxMatchNext ()))
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «float64/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchFloat _0 64 Bool.false)
        (fun vX lynxBits10 =>
          Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchFloat lynxBits10 64 Bool.true)
            (fun vY lynxBits11 =>
              match (Lynx.Term.Bitstring.matchEnd lynxBits11) with
              | Bool.true => pure (Lynx.Term.tuple #[vX, vY])
              | _ => lynxMatchNext ())
            (fun _ => lynxMatchNext ()))
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «float_sized/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchFloat _1 (Lynx.Term.Bitstring.floatWidth _0 2) Bool.false)
        (fun vX lynxBits12 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits12 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits12) with
            | vTail => pure (Lynx.Term.tuple #[vX, vTail])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _1 with
      | _5 => pure (Lynx.Term.atom "other"))

def «binary_tail/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 3) 1 Bool.false Bool.false)
        (fun vTag lynxBits13 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits13 (Lynx.Term.atom "all") 8) with
          | Bool.true =>
            match (lynxBits13) with
            | vTail => pure (Lynx.Term.tuple #[vTag, vTail])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «bitstring_tail/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 3) 1 Bool.false Bool.false)
        (fun vTag lynxBits14 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits14 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits14) with
            | vTail => pure (Lynx.Term.tuple #[vTag, vTail])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «binary_literal_tail/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 3) 1 Bool.false Bool.false)
        (fun lynxExtracted lynxBits15 =>
          match lynxExtracted with
          | Lynx.Term.integer 1 =>
            match (Lynx.Term.Bitstring.matchTail lynxBits15 (Lynx.Term.atom "all") 8) with
            | Bool.true =>
              match (lynxBits15) with
              | vTail => pure vTail
            | _ => lynxMatchNext ()
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «bitstring_literal_tail/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 3) 1 Bool.false Bool.false)
        (fun lynxExtracted lynxBits16 =>
          match lynxExtracted with
          | Lynx.Term.integer 1 =>
            match (Lynx.Term.Bitstring.matchTail lynxBits16 (Lynx.Term.atom "all") 1) with
            | Bool.true =>
              match (lynxBits16) with
              | vTail => pure vTail
            | _ => lynxMatchNext ()
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «binary_fixed/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _1 (Lynx.Term.integer 3) 1 Bool.false Bool.false)
        (fun vTag lynxBits17 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits17 _0 8) with
          | Bool.true =>
            match (lynxBits17) with
            | vTail => pure (Lynx.Term.tuple #[vTag, vTail])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _1 with
      | _5 => pure (Lynx.Term.atom "other"))

def «bitstring_fixed/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _1 (Lynx.Term.integer 3) 1 Bool.false Bool.false)
        (fun vTag lynxBits18 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits18 _0 1) with
          | Bool.true =>
            match (lynxBits18) with
            | vTail => pure (Lynx.Term.tuple #[vTag, vTail])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _1 with
      | _5 => pure (Lynx.Term.atom "other"))

def «binary_prefix/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchBinary _1 _0 8)
        (fun vPrefix lynxBits19 =>
          Lynx.Term.Bitstring.extract
            (Lynx.Term.Bitstring.matchInteger lynxBits19 (Lynx.Term.integer 3) 1 Bool.false
              Bool.false)
            (fun vTag lynxBits20 =>
              match (Lynx.Term.Bitstring.matchTail lynxBits20 (Lynx.Term.atom "all") 1) with
              | Bool.true =>
                match (lynxBits20) with
                | vTail => pure (Lynx.Term.tuple #[vPrefix, vTag, vTail])
              | _ => lynxMatchNext ())
            (fun _ => lynxMatchNext ()))
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _1 with
      | _5 => pure (Lynx.Term.atom "other"))

def «nested/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0 with
      | Lynx.Term.tuple ⟨[Lynx.Term.atom "tag", Lynx.Term.cons lynxMap460 Lynx.Term.nil]⟩ =>
        match (Lynx.Term.getMapKeys [Lynx.Term.atom "bits"] lynxMap460) with
        | [lynxBits21] =>
          Lynx.Term.Bitstring.extract
            (Lynx.Term.Bitstring.matchInteger lynxBits21 (Lynx.Term.integer 8) 1 Bool.false
              Bool.false)
            (fun vX lynxBits22 =>
              match (Lynx.Term.Bitstring.matchTail lynxBits22 (Lynx.Term.atom "all") 1) with
              | Bool.true =>
                match (lynxBits22) with
                | vRest => pure (Lynx.Term.tuple #[vX, vRest])
              | _ => lynxMatchNext ())
            (fun _ => lynxMatchNext ())
        | _ => lynxMatchNext ()
      | _0 => lynxMatchNext ())
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «guarded/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 8) 1 Bool.false Bool.false)
        (fun vX lynxBits23 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits23 (Lynx.Term.atom "all") 8) with
          | Bool.true =>
            match (lynxBits23) with
            | vRest =>
              Lynx.Except.guard (Erlang.erlang.«>/2» vX (Lynx.Term.integer 10))
                (fun _ => pure (Lynx.Term.tuple #[Lynx.Term.atom "large", vX, vRest])) lynxMatchNext
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      (fun {lynxValue : Type}
            (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
            (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
          lynxBody lynxNext)
        (fun lynxMatchNext =>
          Lynx.Term.Bitstring.extract
            (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 8) 1 Bool.false Bool.false)
            (fun vX lynxBits24 =>
              match (Lynx.Term.Bitstring.matchTail lynxBits24 (Lynx.Term.atom "all") 1) with
              | Bool.true =>
                match (lynxBits24) with
                | vRest => pure (Lynx.Term.tuple #[Lynx.Term.atom "small", vX, vRest])
              | _ => lynxMatchNext ())
            (fun _ => lynxMatchNext ()))
        (fun (_ : Unit) =>
          match (generalizing := false) _0 with
          | _2 => pure (Lynx.Term.atom "other")))

def «alias/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      match _0 with
      | vWhole@lynxBits25 =>
        Lynx.Term.Bitstring.extract
          (Lynx.Term.Bitstring.matchInteger lynxBits25 (Lynx.Term.integer 8) 1 Bool.false
            Bool.false)
          (fun vX lynxBits26 =>
            match (Lynx.Term.Bitstring.matchTail lynxBits26 (Lynx.Term.atom "all") 1) with
            | Bool.true =>
              match (lynxBits26) with
              | vRest => pure (Lynx.Term.tuple #[vX, vRest, vWhole])
            | _ => lynxMatchNext ())
          (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «pinned/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _1 (Lynx.Term.integer 8) 1 Bool.false Bool.false)
        (fun _5 lynxBits27 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits27 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits27) with
            | vRest =>
              Lynx.Except.guard (Erlang.erlang.«=:=/2» _5 _0)
                (fun _ => pure (Lynx.Term.tuple #[_0, vRest])) lynxMatchNext
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _1 with
      | _6 => pure (Lynx.Term.atom "other"))

def «utf8/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf8 _0)
        (fun vX lynxBits28 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits28 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits28) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf8_little/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf8 _0)
        (fun vX lynxBits29 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits29 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits29) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf16/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf16 _0 Bool.false)
        (fun vX lynxBits30 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits30 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits30) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf16_big/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf16 _0 Bool.false)
        (fun vX lynxBits31 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits31 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits31) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf16_little/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf16 _0 Bool.true)
        (fun vX lynxBits32 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits32 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits32) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf32/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf32 _0 Bool.false)
        (fun vX lynxBits33 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits33 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits33) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf32_big/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf32 _0 Bool.false)
        (fun vX lynxBits34 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits34 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits34) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf32_little/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf32 _0 Bool.true)
        (fun vX lynxBits35 =>
          match (Lynx.Term.Bitstring.matchTail lynxBits35 (Lynx.Term.atom "all") 1) with
          | Bool.true =>
            match (lynxBits35) with
            | vRest => pure (Lynx.Term.tuple #[vX, vRest])
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf_mixed/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger _0 (Lynx.Term.integer 3) 1 Bool.false Bool.false)
        (fun vTag lynxBits36 =>
          Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf8 lynxBits36)
            (fun vX lynxBits37 =>
              Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf16 lynxBits37 Bool.true)
                (fun vY lynxBits38 =>
                  Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf32 lynxBits38 Bool.false)
                    (fun vZ lynxBits39 =>
                      match (Lynx.Term.Bitstring.matchTail lynxBits39 (Lynx.Term.atom "all") 1) with
                      | Bool.true =>
                        match (lynxBits39) with
                        | vRest => pure (Lynx.Term.tuple #[vTag, vX, vY, vZ, vRest])
                      | _ => lynxMatchNext ())
                    (fun _ => lynxMatchNext ()))
                (fun _ => lynxMatchNext ()))
            (fun _ => lynxMatchNext ()))
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf_literal/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf8 _0)
        (fun lynxExtracted lynxBits40 =>
          match lynxExtracted with
          | Lynx.Term.integer 8364 =>
            Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf16 lynxBits40 Bool.true)
              (fun lynxExtracted lynxBits41 =>
                match lynxExtracted with
                | Lynx.Term.integer 128512 =>
                  Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf32 lynxBits41 Bool.false)
                    (fun lynxExtracted lynxBits42 =>
                      match lynxExtracted with
                      | Lynx.Term.integer 1114111 =>
                        match (Lynx.Term.Bitstring.matchEnd lynxBits42) with
                        | Bool.true => pure (Lynx.Term.atom "matched")
                        | _ => lynxMatchNext ()
                      | _ => lynxMatchNext ())
                    (fun _ => lynxMatchNext ())
                | _ => lynxMatchNext ())
              (fun _ => lynxMatchNext ())
          | _ => lynxMatchNext ())
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _0 with
      | _2 => pure (Lynx.Term.atom "other"))

def «utf_pinned/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  (fun {lynxValue : Type}
        (lynxBody : (Unit → Except Lynx.Exception lynxValue) → Except Lynx.Exception lynxValue)
        (lynxNext : Unit → Except Lynx.Exception lynxValue) =>
      lynxBody lynxNext)
    (fun lynxMatchNext =>
      Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf8 _1)
        (fun _5 lynxBits43 =>
          Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf16 lynxBits43 Bool.false)
            (fun _6 lynxBits44 =>
              Lynx.Term.Bitstring.extract (Lynx.Term.Bitstring.matchUtf32 lynxBits44 Bool.true)
                (fun _7 lynxBits45 =>
                  match (Lynx.Term.Bitstring.matchEnd lynxBits45) with
                  | Bool.true =>
                    Lynx.Except.guard
                      (do
                        let _10 ← Erlang.erlang.«=:=/2» _5 _0
                        let _8 ← Erlang.erlang.«=:=/2» _6 _0
                        let _9 ← Erlang.erlang.«=:=/2» _7 _0
                        let _11 ← Erlang.erlang.«and/2» _8 _9
                        Erlang.erlang.«and/2» _10 _11)
                      (fun _ => pure (Lynx.Term.atom "matched")) lynxMatchNext
                  | _ => lynxMatchNext ())
                (fun _ => lynxMatchNext ()))
            (fun _ => lynxMatchNext ()))
        (fun _ => lynxMatchNext ()))
    (fun (_ : Unit) =>
      match (generalizing := false) _1 with
      | _12 => pure (Lynx.Term.atom "other"))

end

end Erlang.bitstring_matching
