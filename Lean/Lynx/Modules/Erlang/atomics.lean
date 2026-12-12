module

public import Lynx.Term

@[expose] public section

/-! Arrays of atomics, which every process holding their reference shares.
Modeled after `atomics.erl` and `erl_bif_atomics.c` in OTP: each operation is
one step every process sees at once, as OTP's atomics are sequentially
consistent. Atomics are 64-bit integers, signed or unsigned, that wrap around.

OTP frees an array once no term refers to it, which no process observes, so
arrays here are never freed. OTP aborts when it cannot allocate an array, which
is not modeled: an array of any size below `2^61 - 2` is created. `info/1`
reports memory as OTP does on 64-bit builds. -/

namespace Lynx.Atomics

/-- The options of `new/2`: whether the atomics are signed, the last
`{signed, Boolean}` deciding, or `none` for anything but a proper list of
those (`encode_opts`). -/
def signedOption (signed : Bool) : Term → Option Bool
  | .nil => some signed
  | .cons (.tuple ⟨[.atom "signed", .atom "true"]⟩) rest => signedOption true rest
  | .cons (.tuple ⟨[.atom "signed", .atom "false"]⟩) rest => signedOption false rest
  | _ => none

/-- An integer OTP reads as a machine word (`term_to_UWord`): `badarg` when
negative or not an integer, and `system_limit` when it takes more than 64 bits. -/
def word : Term → Except Exception Nat
  | .integer (.ofNat value) =>
      if value < 18446744073709551616 then .ok value else .error (.error (.atom "system_limit"))
  | _ => .error (.error (.atom "badarg"))

/-- Do an operation on the array a reference names, raising `badarg` when it
names none, the index is not in it, or a value is not in its range. -/
def operate (ref : Term) (op : AtomicsOp) : Result :=
  match ref with
  | .reference reference =>
      .request (.atomics reference op) fun reply =>
        match reply with
        | .cons reply _ => .ok reply
        | _ => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- The index of an operation, as OTP reads it as a machine word, any failure
raising `badarg`. -/
def index : Term → Option Nat
  | .integer (.ofNat value) => if value < 18446744073709551616 then some value else none
  | _ => none

/-- The negation `sub/3` and `sub_get/3` apply before adding: `badarith`
unless it is a number. A float is kept as it is, as adding any float raises
`badarg`. -/
def negate : Term → Except Exception Term
  | .integer value => .ok (.integer (-value))
  | .float value => .ok (.float value)
  | _ => .error (.error (.atom "badarith"))

/-- An increment OTP accepts for any array, from `-2^63` to `2^64 - 1` (`get_incr`). -/
def increment : Term → Option Int
  | .integer value =>
      if -9223372036854775808 ≤ value && value < 18446744073709551616 then some value else none
  | _ => none

end Lynx.Atomics

namespace Erlang.atomics

open Lynx Lynx.Atomics

/-- Create an array of `arity` atomics, all `0`, signed unless the options say
otherwise. Invalid options raise `badarg` before the arity is read. An arity of
`0` raises `badarg`, and one that takes more than 64 bits, or whose memory does
not fit in a machine word, `system_limit`. OTP 29.1 and earlier crash instead
for arities from `2^61 - 2` to `2^61 - 1`, a bug fixed by OTP's commit 3f7a602
("erts: Fix size overflow when creating (very large) atomic arrays"). -/
def «new/2» (_ : Dispatcher) (arity options : Term) : Result :=
  match signedOption true options with
  | none => .error (.error (.atom "badarg"))
  | some signed =>
      match word arity with
      | .error exception => .error exception
      | .ok 0 => .error (.error (.atom "badarg"))
      | .ok size =>
          -- The array's bytes, 8 for each atomic and 16 before them, must fit
          -- in a machine word (`erts_internal_atomics_new_2`).
          if 2305843009213693950 ≤ size then .error (.error (.atom "system_limit"))
          else .request (.atomicsNew signed size) .ok

/-- The atomic at an index. -/
def «get/2» (_ : Dispatcher) (ref ix : Term) : Result :=
  match index ix with
  | some ix => operate ref (.get ix)
  | none => .error (.error (.atom "badarg"))

/-- Set the atomic at an index, returning `ok`. -/
def «put/3» (_ : Dispatcher) (ref ix value : Term) : Result :=
  match index ix, value with
  | some ix, .integer value => operate ref (.put ix value)
  | _, _ => .error (.error (.atom "badarg"))

/-- Add to the atomic at an index, wrapping around, returning `ok`. -/
def «add/3» (_ : Dispatcher) (ref ix incr : Term) : Result :=
  match index ix, increment incr with
  | some ix, some incr => operate ref (.add ix incr false)
  | _, _ => .error (.error (.atom "badarg"))

/-- Add to the atomic at an index, wrapping around, returning the result. -/
def «add_get/3» (_ : Dispatcher) (ref ix incr : Term) : Result :=
  match index ix, increment incr with
  | some ix, some incr => operate ref (.add ix incr true)
  | _, _ => .error (.error (.atom "badarg"))

/-- Subtract from the atomic at an index, wrapping around, returning `ok`, as
OTP adds the negation. -/
def «sub/3» (dispatcher : Dispatcher) (ref ix decr : Term) : Result :=
  match negate decr with
  | .ok incr => «add/3» dispatcher ref ix incr
  | .error exception => .error exception

/-- Subtract from the atomic at an index, wrapping around, returning the
result, as OTP adds the negation. -/
def «sub_get/3» (dispatcher : Dispatcher) (ref ix decr : Term) : Result :=
  match negate decr with
  | .ok incr => «add_get/3» dispatcher ref ix incr
  | .error exception => .error exception

/-- Set the atomic at an index, returning what it was. -/
def «exchange/3» (_ : Dispatcher) (ref ix desired : Term) : Result :=
  match index ix, desired with
  | some ix, .integer desired => operate ref (.exchange ix desired)
  | _, _ => .error (.error (.atom "badarg"))

/-- Set the atomic at an index to `desired` if it is `expected`, returning
`ok`, or otherwise what it is. -/
def «compare_exchange/4» (_ : Dispatcher) (ref ix expected desired : Term) : Result :=
  match index ix, expected, desired with
  | some ix, .integer expected, .integer desired => operate ref (.compareExchange ix expected desired)
  | _, _, _ => .error (.error (.atom "badarg"))

/-- The range, size and memory of an array, the memory as OTP reports it on
64-bit builds: 8 bytes for each atomic, and 40 for the array. -/
def «info/1» (_ : Dispatcher) (ref : Term) : Result :=
  operate ref .info >>= fun reply =>
    match reply with
    | .cons (.atom signed) (.cons (.integer size) _) =>
        let (min, max) : Int × Int := if signed == "true"
          then (-9223372036854775808, 9223372036854775807) else (0, 18446744073709551615)
        .ok (.map [(.atom "max", .integer max), (.atom "memory", .integer (40 + 8 * size)),
          (.atom "min", .integer min), (.atom "size", .integer size)])
    | _ => .error (.error (.atom "badarg"))

end Erlang.atomics

end
