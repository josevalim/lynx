module

public import Lynx.Term
public import Lynx.Term.Bitstring.Construction

@[expose] public section

namespace Erlang.erlang
open Lynx

-- Only list elements may be bytes. A tail is itself iodata, so an integer
-- improper tail is rejected while a binary improper tail is accepted.
def _root_.Lynx.Conversions.iodataBytes : Term → Option ByteArray
  | .nil => some ⟨#[]⟩
  | .bitstring bytes last _ => if last = 0 then some bytes else none
  | .cons head tail => do
    let first ← match head with
      | .integer byte =>
        if 0 ≤ byte ∧ byte ≤ 255 then some ⟨#[UInt8.ofNat byte.toNat]⟩ else none
      | _ => iodataBytes head
    let rest ← iodataBytes tail
    pure (first ++ rest)
  | _ => none

open Lynx.Conversions

/-- Flatten nested byte lists and byte-aligned binaries. Binary tails are valid;
integer tails and unaligned bitstrings raise badarg. -/
public def «iolist_to_binary/1» (value : Term) : Except Exception Term :=
  match iodataBytes value with
  | some bytes => .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes))
  | none => .error (.error (.atom "badarg"))

/-- The number of bytes `iolist_to_binary/1` would return. Like binary
construction, it does not model OTP's `system_limit` for obscene sizes. -/
public def «iolist_size/1» (value : Term) : Except Exception Term :=
  match iodataBytes value with
  | some bytes => .ok (.integer bytes.size)
  | none => .error (.error (.atom "badarg"))

-- As `iodataBytes`, but any bitstring is an element or a tail.
def _root_.Lynx.Conversions.bitstringList : Term → Option Term
  | .nil => some (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _))
  | .bitstring bytes last valid => some (.bitstring bytes last valid)
  | .cons head tail => do
    let first ← match head with
      | .integer byte =>
        if 0 ≤ byte ∧ byte ≤ 255 then
          some (.bitstring ⟨#[UInt8.ofNat byte.toNat]⟩ 0 (Term.Bitstring.valid_aligned _))
        else none
      | _ => bitstringList head
    let rest ← bitstringList tail
    (Term.Bitstring.append first rest).toOption
  | _ => none

/-- Concatenate a list of bytes, bitstrings and such lists, with an optional
bitstring tail. Unlike `iolist_to_binary/1`, the argument must be a list. Like
binary construction, it does not model the maximum binary size. -/
public def «list_to_bitstring/1» (value : Term) : Except Exception Term :=
  match value with
  | .nil | .cons _ _ =>
    match bitstringList value with
    | some bitstring => .ok bitstring
    | none => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- `iolist_to_binary/1` on a list: a binary tail is valid, but a binary
argument raises badarg. -/
public def «list_to_binary/1» (value : Term) : Except Exception Term :=
  match value with
  | .nil | .cons _ _ => «iolist_to_binary/1» value
  | _ => .error (.error (.atom "badarg"))

/-- An OTP digit: `0-9`, then upper-case letters. -/
def _root_.Lynx.Conversions.radixDigit (digit : Nat) : UInt8 :=
  UInt8.ofNat (if digit < 10 then 48 + digit else 55 + digit)

/-- The digits of `value` in `base`, most significant first, before `digits`.
`fuel` bounds the number of digits. -/
def _root_.Lynx.Conversions.radixBytes (base : Nat) : Nat → Nat → List UInt8 → List UInt8
  | 0, _, digits => digits
  | fuel + 1, value, digits =>
    let digits := radixDigit (value % base) :: digits
    if value < base then digits else radixBytes base fuel (value / base) digits

/-- The text of an integer in a base from 2 to 36, with upper-case letter digits
and a leading `-` when negative. -/
def _root_.Lynx.Conversions.signedRadix (base : Nat) (value : Int) : List UInt8 :=
  let digits := radixBytes base (value.natAbs + 1) value.natAbs []
  if value < 0 then 45 :: digits else digits

/-- Characters as a list of their codes. -/
def _root_.Lynx.Conversions.charList (bytes : List UInt8) : Term :=
  Term.list (bytes.map fun byte => .integer byte.toNat)

/-- The bytes of a binary, in order, as integers. Bitstrings whose size is not a
multiple of eight bits, and terms that are not bitstrings, raise `badarg`. -/
public def «binary_to_list/1» : Term → Except Exception Term
  | .bitstring bytes 0 _ => .ok (charList bytes.data.toList)
  | _ => .error (.error (.atom "badarg"))

/-- An integer in a base from 2 to 36, with upper-case letter digits and a
leading `-` when negative. -/
public def «integer_to_binary/2» : Term → Term → Except Exception Term
  | .integer value, .integer base =>
    if 2 ≤ base ∧ base ≤ 36 then
      .ok (.bitstring ⟨(signedRadix base.toNat value).toArray⟩ 0 (Term.Bitstring.valid_aligned _))
    else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

/-- `integer_to_binary/2` as a list of characters. -/
public def «integer_to_list/2» : Term → Term → Except Exception Term
  | .integer value, .integer base =>
    if 2 ≤ base ∧ base ≤ 36 then .ok (charList (signedRadix base.toNat value))
    else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

/-- The Unicode code points in an atom's name. -/
public def «atom_to_list/1» : Term → Except Exception Term
  | .atom name => .ok (Term.list (name.toList.map fun c => .integer c.toNat))
  | _ => .error (.error (.atom "badarg"))

/-- ASCII digits of a natural number, most significant first. -/
def _root_.Lynx.Conversions.decimalBytes (m : Nat) : List UInt8 :=
  if m < 10 then [UInt8.ofNat (48 + m)] else decimalBytes (m / 10) ++ [UInt8.ofNat (48 + m % 10)]
decreasing_by omega

/-- Decimal formatting of an arbitrary Erlang integer. -/
public def «integer_to_binary/1» : Term → Except Exception Term
  | .integer value => .ok (.bitstring ⟨(signedRadix 10 value).toArray⟩ 0 (Term.Bitstring.valid_aligned _))
  | _ => .error (.error (.atom "badarg"))

/-- `integer_to_binary/1` as a list of characters. -/
public def «integer_to_list/1» : Term → Except Exception Term
  | .integer value => .ok (charList (signedRadix 10 value))
  | _ => .error (.error (.atom "badarg"))

/-- The name of an atom as UTF-8, or as Latin-1 when every character fits a byte. -/
public def «atom_to_binary/2» : Term → Term → Except Exception Term
  | .atom name, .atom "utf8" | .atom name, .atom "unicode" =>
    .ok (.bitstring name.toUTF8 0 (Term.Bitstring.valid_aligned _))
  | .atom name, .atom "latin1" =>
    if name.toList.all (·.toNat < 256) then
      let bytes := ByteArray.mk (name.toList.map (UInt8.ofNat ·.toNat)).toArray
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned _))
    else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

public def «atom_to_binary/1» (atom : Term) : Except Exception Term :=
  «atom_to_binary/2» atom (.atom "utf8")

/-- Convert a proper list to a tuple, preserving its element order.
OTP accepts at most `2^24 - 1` elements and otherwise raises badarg. -/
public def «list_to_tuple/1» (value : Term) : Except Exception Term :=
  match value.properList? with
  | some elements =>
    let tuple := elements.toArray
    if tuple.size < 2 ^ 24 then .ok (.tuple tuple) else .error (.error (.atom "badarg"))
  | none => .error (.error (.atom "badarg"))

/-- The parts per second of a time unit of `convert_time_unit/3`: `some (some n)`
for a fixed unit, `some none` for `native` and `perf_counter`, whose rates the
platform decides, and `none` for anything else. -/
def _root_.Lynx.Conversions.timeUnitRate : Term → Option (Option Int)
  | .atom "second" | .atom "seconds" => some (some 1)
  | .atom "millisecond" | .atom "milli_seconds" => some (some 1000)
  | .atom "microsecond" | .atom "micro_seconds" => some (some 1000000)
  | .atom "nanosecond" | .atom "nano_seconds" => some (some 1000000000)
  | .atom "native" | .atom "perf_counter" => some none
  | .integer parts => if 0 < parts then some (some parts) else none
  | _ => none

/-- Converts an integer time between units, rounding toward negative infinity,
as OTP's `erlang.erl` does by adjusting negative times before its truncating
`div`. A unit is a name, a deprecated name such as `milli_seconds`, or a
positive integer of parts per second. Anything else, or a time that is not an
integer, raises `badarg`. The platform decides the rates of `native` and
`perf_counter`, so a conversion with them exhausts unless its result does not
depend on them: the time is zero, or both units are the same one. -/
public def «convert_time_unit/3» (time fromUnit toUnit : Term) : Except Exception Term :=
  match time, timeUnitRate fromUnit, timeUnitRate toUnit with
  | .integer value, some (some source), some (some target) => .ok (.integer (target * value / source))
  | .integer value, some _, some _ =>
    match fromUnit, toUnit with
    | .atom "native", .atom "native" | .atom "perf_counter", .atom "perf_counter" => .ok (.integer value)
    | _, _ =>
      if value = 0 then .ok (.integer 0)
      else .error (Exception.exhaustedBy "the native and perf_counter time units are not modeled")
  | _, _, _ => .error (.error (.atom "badarg"))

/-- The elements of a tuple, in order. -/
public def «tuple_to_list/1» : Term → Except Exception Term
  | .tuple elements => .ok (Term.list elements.toList)
  | _ => .error (.error (.atom "badarg"))

/-- One UTF-8 character at the head of the bytes, as OTP's `analyze_utf8` accepts it:
continuation bytes in place, and no overlong forms, surrogates, or code points
above U+10FFFF. -/
def _root_.Lynx.Conversions.utf8Char : List UInt8 → Option (Char × List UInt8)
  | b0 :: rest =>
    let continues (b : UInt8) := b &&& 0xC0 == 0x80
    let low (b : UInt8) := (b &&& 0x3F).toNat
    if b0 < 0x80 then some (Char.ofNat b0.toNat, rest)
    else if b0 &&& 0xE0 == 0xC0 then
      match rest with
      | b1 :: rest =>
        if continues b1 && 0xC2 ≤ b0 then
          some (Char.ofNat ((b0 &&& 0x1F).toNat * 64 + low b1), rest)
        else none
      | [] => none
    else if b0 &&& 0xF0 == 0xE0 then
      match rest with
      | b1 :: b2 :: rest =>
        if continues b1 && continues b2 && !(b0 == 0xE0 && b1 < 0xA0) &&
            !(b0 &&& 0x0F == 0x0D && b1 &&& 0x20 != 0) then
          some (Char.ofNat ((b0 &&& 0x0F).toNat * 4096 + low b1 * 64 + low b2), rest)
        else none
      | _ => none
    else if b0 &&& 0xF8 == 0xF0 then
      match rest with
      | b1 :: b2 :: b3 :: rest =>
        if continues b1 && continues b2 && continues b3 && !(b0 == 0xF0 && b1 < 0x90) &&
            !(b0 &&& 0x07 > 4 || (b0 &&& 0x07 == 4 && b1 &&& 0x3F > 0x0F)) then
          some (Char.ofNat ((b0 &&& 0x07).toNat * 262144 + low b1 * 4096 + low b2 * 64 + low b3),
            rest)
        else none
      | _ => none
    else none
  | [] => none

/-- The characters of an atom name in UTF-8, after `count` of them, or the error
`binary_to_atom/2` raises: `system_limit` once 255 characters leave bytes behind,
otherwise `badarg` at the first invalid character. Each character consumes a
byte of `fuel` at least. -/
def _root_.Lynx.Conversions.utf8AtomChars : Nat → Nat → List UInt8 → Except Exception (List Char)
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error (.error (.atom "badarg"))
  | fuel + 1, count, bytes =>
    match utf8Char bytes with
    | none => .error (.error (.atom "badarg"))
    | some (char, rest) =>
      if count + 1 = 255 ∧ rest ≠ [] then .error (.error (.atom "system_limit"))
      else (char :: ·) <$> utf8AtomChars fuel (count + 1) rest

/-- The atom named by a binary in an encoding. Atoms hold at most 255 characters,
and UTF-8 names of more than 1020 bytes are rejected before decoding, as OTP's
`erts_atom_put_index` does. -/
public def «binary_to_atom/2» : Term → Term → Except Exception Term
  | .bitstring bytes 0 _, .atom "latin1" =>
    if bytes.size > 255 then .error (.error (.atom "system_limit"))
    else .ok (.atom (String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat)))
  | .bitstring bytes 0 _, .atom "utf8" | .bitstring bytes 0 _, .atom "unicode" =>
    if bytes.size > 1020 then .error (.error (.atom "system_limit"))
    else (fun chars => .atom (String.ofList chars)) <$> utf8AtomChars bytes.size 0 bytes.toList
  | _, _ => .error (.error (.atom "badarg"))

public def «binary_to_atom/1» (binary : Term) : Except Exception Term :=
  «binary_to_atom/2» binary (.atom "utf8")

def _root_.Lynx.Conversions.binaryOfString (text : String) : Term :=
  .bitstring text.toUTF8 0 (Term.Bitstring.valid_aligned _)

def _root_.Lynx.Conversions.isDigit (byte : UInt8) : Bool := 48 ≤ byte && byte ≤ 57

/-- The value of a nonempty run of decimal digits. -/
def _root_.Lynx.Conversions.digitsValue (digits : List UInt8) : Option Nat :=
  if digits.isEmpty || !digits.all isDigit then none
  else some (digits.foldl (fun value byte => value * 10 + (byte.toNat - 48)) 0)

/-- Split an optional leading sign. -/
def _root_.Lynx.Conversions.splitSign : List UInt8 → Bool × List UInt8
  | 45 :: rest => (true, rest)
  | 43 :: rest => (false, rest)
  | bytes => (false, bytes)

/-- A decimal integer as OTP reads it from bytes: an optional sign, then digits.
OTP 29 reads more than 17 significant digits in segments of 17 bytes and wrongly
accepts a segment that starts with a sign, as in
`<<"12345678901234567+1234567890123456">>`. This follows the fix that rejects
them (erlang/otp#11946, erlang/otp#12225). Like arithmetic, it does not model
OTP's `system_limit` for integers too large to represent. -/
def _root_.Lynx.Conversions.integerText (bytes : List UInt8) : Option Int :=
  let (negative, digits) := splitSign bytes
  (digitsValue digits).map fun value => if negative then -(value : Int) else value

/-- An optionally signed decimal integer, without whitespace or underscores.
Like arithmetic, it does not model OTP's `system_limit` for integers too large
to represent. -/
public def «binary_to_integer/1» : Term → Except Exception Term
  | .bitstring bytes 0 _ =>
    match integerText bytes.toList with
    | some value => .ok (.integer value)
    | none => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- The character in a list element. OTP's `erts_internal:list_to_integer/2`
reads the low byte of any small integer, so `[305]` reads as `"1"`. This
follows the fix, where only a byte is a character (erlang/otp#12340). -/
def _root_.Lynx.Conversions.listChar : Term → Option UInt8
  | .integer value => if 0 ≤ value ∧ value ≤ 255 then some (UInt8.ofNat value.toNat) else none
  | _ => none

/-- Skip leading `0` characters, counting them. -/
def _root_.Lynx.Conversions.skipZeros (count : Nat) : Term → Nat × Term
  | .cons head tail =>
    if listChar head == some 48 then skipZeros (count + 1) tail else (count, .cons head tail)
  | rest => (count, rest)

/-- The digits OTP reads into one small integer, by base from 2 to 36, on
64-bit systems (`digits_per_small_lookup` in `erts/emulator/beam/big.c`). -/
def _root_.Lynx.Conversions.digitsPerSmall (base : Nat) : Nat :=
  [59, 37, 29, 25, 22, 21, 19, 18, 17, 17, 16, 15, 15, 15, 14, 14, 14, 13, 13,
    13, 13, 13, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11].getD (base - 2) 0

/-- The value of a digit in a base from 2 to 36: `0-9`, then letters of either
case. -/
def _root_.Lynx.Conversions.digitIn (base : Nat) (char : UInt8) : Option Nat :=
  let code := char.toNat
  let value :=
    if 48 ≤ code ∧ code ≤ 57 then code - 48
    else if 65 ≤ code ∧ code ≤ 90 then code - 55
    else if 97 ≤ code ∧ code ≤ 122 then code - 87
    else base
  if value < base then some value else none

/-- An optionally signed integer in a base from bytes, as OTP reads the binaries
of `binary_to_integer/2`, and the lists of `list_to_integer/1` and
`list_to_integer/2` with more digits than fit a small integer. OTP 29 reads them
in segments and wrongly accepts a segment that starts with a sign. This follows
the fix that rejects them (erlang/otp#11946, erlang/otp#12225). -/
def _root_.Lynx.Conversions.integerTextIn (base : Nat) (bytes : List UInt8) : Option Int :=
  let (negative, digits) := splitSign bytes
  if digits.isEmpty then none
  else (digits.mapM (digitIn base)).map fun values =>
    let value : Nat := values.foldl (fun value digit => value * base + digit) 0
    if negative then -(value : Int) else value

/-- Read digits in a base until one more than `limit` are read, returning their
count, value and the rest of the list. -/
def _root_.Lynx.Conversions.readDigitsIn (base limit count value : Nat) : Term → Nat × Nat × Term
  | .cons head tail =>
    match (listChar head).bind (digitIn base) with
    | some digit =>
      if count ≤ limit then readDigitsIn base limit (count + 1) (value * base + digit) tail
      else (count, value, .cons head tail)
    | none => (count, value, .cons head tail)
  | rest => (count, value, rest)

/-- OTP's `list_to_integer/2`: `erts_internal:list_to_integer/2` reads an
optional sign, zeros and as many digits as fit a small integer from the list.
With more digits, the list is converted by `list_to_binary/1` and read as
`binary_to_integer/2` reads it. -/
def _root_.Lynx.Conversions.listIntegerIn (base : Nat) (list : Term) : Option Int :=
  let (negative, rest) := match list with
    | .cons (.integer 45) tail => (true, tail)
    | .cons (.integer 43) tail => (false, tail)
    | rest => (false, rest)
  let (zeros, rest) := skipZeros 0 rest
  match rest with
  | .cons _ _ =>
    let limit := digitsPerSmall base
    let (count, value, rest) := readDigitsIn base limit 0 0 rest
    if count = 0 then none
    else if limit < count then iodataBytes list >>= fun bytes => integerTextIn base bytes.toList
    else match rest with
      | .nil => some (if negative then -(value : Int) else value)
      | _ => none
  | .nil => if zeros = 0 then none else some 0
  | _ => none

/-- An optionally signed decimal integer from a list of characters. A list of
more than 17 digits may also contain binaries and nested lists after them, as in
OTP. It does not model OTP's `system_limit` for integers too large to represent. -/
public def «list_to_integer/1» (value : Term) : Except Exception Term :=
  match listIntegerIn 10 value with
  | some value => .ok (.integer value)
  | none => .error (.error (.atom "badarg"))

/-- An optionally signed integer in a base from 2 to 36, from a list of
characters, with letter digits of either case. As with `list_to_integer/1`, a
list of more digits than fit a small integer may also contain binaries and
nested lists after them. It does not model OTP's `system_limit`. -/
public def «list_to_integer/2» (value base : Term) : Except Exception Term :=
  match base with
  | .integer base =>
    if 2 ≤ base ∧ base ≤ 36 then
      match listIntegerIn base.toNat value with
      | some value => .ok (.integer value)
      | none => .error (.error (.atom "badarg"))
    else .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- An optionally signed integer in a base from 2 to 36, from a binary, with
letter digits of either case. -/
public def «binary_to_integer/2» (value base : Term) : Except Exception Term :=
  match value, base with
  | .bitstring bytes 0 _, .integer base =>
    if 2 ≤ base ∧ base ≤ 36 then
      match integerTextIn base.toNat bytes.toList with
      | some value => .ok (.integer value)
      | none => .error (.error (.atom "badarg"))
    else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

/-! The bytes of `ByteArray.toList`, defined by an index loop, are those of its array. -/

private theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction i, r using ByteArray.toList.loop.induct bs with
  | case1 i r h ih =>
    rw [ByteArray.toList.loop, ite_eq_left h, ih]
    have hi : i < bs.data.size := h
    have hd : i < bs.data.toList.length := by rw [Array.length_toList]; exact hi
    rw [List.drop_eq_getElem_cons hd]
    simp [ByteArray.get!, getElem!_pos bs.data i hi]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h]
    have : bs.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le this, List.append_nil]

private theorem toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, toList_loop]; simp

private theorem utf8AtomChars_ascii : ∀ (fuel count : Nat) (bytes : List UInt8), bytes.length ≤ fuel →
    count + bytes.length ≤ 255 → (∀ b ∈ bytes, b < 0x80) →
    utf8AtomChars fuel count bytes = .ok (bytes.map fun b => Char.ofNat b.toNat)
  | _, _, [], _, _, _ => by simp [utf8AtomChars]
  | 0, _, _ :: _, fits, _, _ => by simp at fits
  | fuel + 1, count, b :: rest, fits, short, ascii => by
    have head : b < 0x80 := ascii b (by simp)
    have tail := utf8AtomChars_ascii fuel (count + 1) rest (by simp at fits; omega)
      (by simp at short; omega) (fun c mc => ascii c (by simp [mc]))
    have limit : ¬(count = 254 ∧ ¬rest = []) := by
      rintro ⟨e, ne⟩
      cases rest with
      | nil => exact ne rfl
      | cons _ _ => simp at short; omega
    simp [utf8AtomChars, utf8Char, head, limit, tail]
    rfl

/-- ASCII binaries of at most 255 bytes name the atom of their characters. -/
public theorem binary_to_atom_ascii (bytes : List UInt8) (valid : Term.Bitstring.Valid ⟨bytes.toArray⟩ 0)
    (short : bytes.length ≤ 255) (ascii : ∀ b ∈ bytes, b < 0x80) :
    «binary_to_atom/1» (.bitstring ⟨bytes.toArray⟩ 0 valid) =
      .ok (.atom (String.ofList (bytes.map fun b => Char.ofNat b.toNat))) := by
  have size : (ByteArray.mk bytes.toArray).size = bytes.length := by simp [ByteArray.size]
  have chars := utf8AtomChars_ascii bytes.length 0 bytes (Nat.le_refl _) (by omega) ascii
  simp only [«binary_to_atom/1», «binary_to_atom/2», size, show ¬bytes.length > 1020 by omega,
    ↓reduceIte, toList_eq_data]
  simp [chars]
  rfl

private theorem decimalBytes_value (m : Nat) :
    (decimalBytes m).foldl (fun value byte => value * 10 + (byte.toNat - 48)) 0 = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [decimalBytes]
    split
    · simp [UInt8.toNat_ofNat]; omega
    · rw [List.foldl_append, ih (m / 10) (by omega)]
      simp [UInt8.toNat_ofNat]
      have := Nat.mod_lt m (show 10 > 0 by decide)
      omega

private theorem decimalBytes_digits (m : Nat) : ∀ byte ∈ decimalBytes m, isDigit byte = true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [decimalBytes]
    split
    · simp [isDigit]; constructor <;> (apply UInt8.le_iff_toNat_le.mpr; simp [UInt8.toNat_ofNat]; omega)
    · intro byte mem
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact ih (m / 10) (by omega) byte mem
      · have := Nat.mod_lt m (show 10 > 0 by decide)
        simp [isDigit]; constructor <;> (apply UInt8.le_iff_toNat_le.mpr; simp [UInt8.toNat_ofNat]; omega)

private theorem decimalBytes_ne_nil (m : Nat) : decimalBytes m ≠ [] := by
  rw [decimalBytes]; split <;> simp

private theorem splitSign_decimalBytes (m : Nat) : splitSign (decimalBytes m) = (false, decimalBytes m) := by
  match h : decimalBytes m with
  | [] => exact absurd h (decimalBytes_ne_nil m)
  | byte :: rest =>
    have digit := decimalBytes_digits m byte (by simp [h])
    unfold splitSign
    split
    · rename_i r eq; cases eq; simp [isDigit] at digit
    · rename_i r eq; cases eq; simp [isDigit] at digit
    · rfl

private theorem digitsValue_decimalBytes (m : Nat) : digitsValue (decimalBytes m) = some m := by
  have nonempty := decimalBytes_ne_nil m
  have digits := decimalBytes_digits m
  have empty : (decimalBytes m).isEmpty = false := by cases h : decimalBytes m <;> simp_all
  simp [digitsValue, empty, List.all_eq_true.mpr digits, decimalBytes_value]

private theorem radixBytes_decimal : ∀ (fuel m : Nat) (digits : List UInt8), m < fuel →
    radixBytes 10 fuel m digits = decimalBytes m ++ digits
  | 0, _, _, small => by omega
  | fuel + 1, m, digits, small => by
    rw [radixBytes, decimalBytes]
    by_cases below : m < 10
    · simp [below, radixDigit, Nat.mod_eq_of_lt below]
    · have rest := radixBytes_decimal fuel (m / 10) (radixDigit (m % 10) :: digits) (by omega)
      simp only [below, ↓reduceIte, rest, List.append_assoc, List.singleton_append]
      simp [radixDigit, Nat.mod_lt m (by decide : 10 > 0)]

/-- Decimal text is the minus sign when negative, then `decimalBytes`. -/
private theorem signedRadix_decimal (value : Int) :
    signedRadix 10 value = if value < 0 then 45 :: decimalBytes value.natAbs else decimalBytes value.natAbs := by
  simp [signedRadix, radixBytes_decimal _ _ _ (Nat.lt_succ_self _)]

/-- `binary_to_integer/1` reads back the decimal text of `integer_to_binary/1`. -/
public theorem binary_to_integer_integer_to_binary (n : Int) :
    («integer_to_binary/1» (.integer n) >>= «binary_to_integer/1») = .ok (.integer n) := by
  simp only [«integer_to_binary/1», signedRadix_decimal, Except.ok_bind, «binary_to_integer/1», integerText,
    toList_eq_data]
  by_cases negative : n < 0
  · simp only [negative, ite_true, splitSign, digitsValue_decimalBytes]
    simp; omega
  · simp only [negative, ite_false, splitSign_decimalBytes, digitsValue_decimalBytes]
    simp; omega

private theorem decimalBytes_head (m : Nat) (positive : 0 < m) :
    ∃ first rest, decimalBytes m = first :: rest ∧ 49 ≤ first.toNat ∧ first.toNat ≤ 57 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [decimalBytes]
    split
    · exact ⟨_, _, rfl, by simp [UInt8.toNat_ofNat]; omega, by simp [UInt8.toNat_ofNat]; omega⟩
    · obtain ⟨first, rest, eq, low, high⟩ := ih (m / 10) (by omega) (by omega)
      exact ⟨first, rest ++ [UInt8.ofNat (48 + m % 10)], by simp [eq], low, high⟩

private theorem decimalBytes_zero : decimalBytes 0 = [48] := by
  rw [decimalBytes]; simp

/-- The text of `integer_to_binary/1` is an optional minus sign followed by decimal
digits, which start with zero only for zero. -/
public theorem integer_to_binary_decimal (n : Int) :
    ∃ (first : UInt8) (rest : List UInt8),
      «integer_to_binary/1» (.integer n) =
        .ok (.bitstring ⟨((if n < 0 then [45] else []) ++ first :: rest).toArray⟩ 0
          (Term.Bitstring.valid_aligned _)) ∧
      (∀ d ∈ first :: rest, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (first.toNat = 48 → n = 0 ∧ rest = []) := by
  have bounds (byte : UInt8) (digit : isDigit byte = true) : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 := by
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at digit
    exact ⟨UInt8.le_iff_toNat_le.mp digit.1, UInt8.le_iff_toNat_le.mp digit.2⟩
  -- A positive magnitude has a leading digit other than zero.
  have positive (m : Nat) (zero : 0 < m) : ∃ (first : UInt8) (rest : List UInt8),
      decimalBytes m = first :: rest ∧ (∀ d ∈ first :: rest, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
        49 ≤ first.toNat := by
    obtain ⟨first, rest, digits, low, _⟩ := decimalBytes_head m zero
    exact ⟨first, rest, digits, fun d mem => bounds d (decimalBytes_digits m d (by rw [digits]; exact mem)), low⟩
  simp only [«integer_to_binary/1», signedRadix_decimal]
  by_cases negative : n < 0
  · obtain ⟨first, rest, digits, valid, low⟩ := positive n.natAbs (by omega)
    exact ⟨first, rest, by simp [negative, digits], valid, fun _ => by omega⟩
  · by_cases zero : n = 0
    · subst zero
      exact ⟨48, [], by simp [decimalBytes_zero], by simp, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨first, rest, digits, valid, low⟩ := positive n.natAbs (by omega)
      exact ⟨first, rest, by simp [negative, digits], valid, fun _ => by omega⟩

/-- Erlang float syntax: a signed mantissa with digits on both sides of the
point and an optional signed exponent. Returns the sign, the digits as an
integer, and the decimal exponent applied to them. -/
def _root_.Lynx.Conversions.parseFloat (bytes : List UInt8) : Option (Bool × Nat × Int) := do
  let (negative, rest) := splitSign bytes
  let (whole, rest) := rest.span isDigit
  let rest ← match rest with
    | 46 :: rest => some rest
    | _ => none
  let (fraction, rest) := rest.span isDigit
  let mantissa ← digitsValue (whole ++ fraction)
  if fraction.isEmpty || whole.isEmpty then none
  let exponent : Int ← match rest with
    | [] => some 0
    | marker :: rest =>
      if marker == 101 || marker == 69 then
        let (exponentNegative, digits) := splitSign rest
        let value ← digitsValue digits
        some (if exponentNegative then -(value : Int) else value)
      else none
  pure (negative, mantissa, exponent - fraction.length)

/-- Parse an Erlang float, rounding to the nearest binary64 value. Results that
overflow binary64 raise `badarg`. -/
public def «binary_to_float/1» : Term → Except Exception Term
  | .bitstring bytes 0 _ =>
    match parseFloat bytes.toList with
    | some (negative, mantissa, exponent) =>
      match Term.FiniteFloat.ofScientific negative mantissa exponent with
      | some value => .ok (.float value)
      | none => .error (.error (.atom "badarg"))
    | none => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

def _root_.Lynx.Conversions.powerOfTen (exponent : Int) : Rat :=
  if exponent < 0 then 1 / ((10 : Rat) ^ exponent.natAbs) else (10 : Rat) ^ exponent.toNat

/-- The decimal exponent `e` with `10 ^ e ≤ magnitude < 10 ^ (e + 1)`, for a
positive magnitude. Binary64 magnitudes lie within `10 ^ -324` and `10 ^ 309`. -/
def _root_.Lynx.Conversions.decimalExponent (magnitude : Rat) : Int :=
  -- By structural recursion over the 634 candidates, which the kernel reduces.
  go 634 (-324)
where
  go : Nat → Int → Int
    | 0, exponent => exponent
    | remaining + 1, exponent =>
      go remaining (if powerOfTen (exponent + 1) ≤ magnitude then exponent + 1 else exponent)

/-- How far digits lie from the scaled value. -/
def _root_.Lynx.Conversions.distance (scaled : Rat) (digits : Nat) : Rat :=
  let difference := (digits : Rat) - scaled
  if difference < 0 then -difference else difference

/-- Whether `low` is nearer to the scaled value than `high`, or as near and even. -/
def _root_.Lynx.Conversions.nearer (scaled : Rat) (low high : Nat) : Bool :=
  distance scaled low < distance scaled high ||
    (distance scaled low == distance scaled high && low % 2 == 0)

/-- The digits of `count` significant figures that round back to the positive
value, preferring the candidate nearest to it and then an even one. -/
def _root_.Lynx.Conversions.candidateDigits (positive : Term.FiniteFloat) (exponent : Int) (count : Nat) :
    Option (Nat × Int) :=
  let shift := exponent - count + 1
  let scaled := positive.magnitude / powerOfTen shift
  let lower := scaled.floor.toNat
  let candidates := [lower, lower + 1].filter fun digits =>
    digits ≠ 0 && Term.FiniteFloat.ofScientific false digits shift == some positive
  match candidates with
  | [digits] => some (digits, shift)
  | [low, high] => some (if nearer scaled low high then low else high, shift)
  | _ => none

/-- The exact decimal value of a positive float: its significand times a power of
two, written with a power of ten. -/
def _root_.Lynx.Conversions.exactDigits (value : Term.FiniteFloat) : Nat × Int :=
  let (significand, exponent) : Nat × Int :=
    if value.exponent.val = 0 then (value.fraction.val, -1074)
    else (2 ^ 52 + value.fraction.val, (value.exponent.val : Int) - 1075)
  if 0 ≤ exponent then (significand * 2 ^ exponent.toNat, 0)
  else (significand * 5 ^ (-exponent).toNat, exponent)

/-- The shortest digits `d` and exponent `k` such that `d * 10 ^ k` rounds back
to the positive value. Seventeen significant digits always suffice; the exact
decimal value only stands behind them. -/
def _root_.Lynx.Conversions.shortestDigits (value : Term.FiniteFloat) : Nat × Int :=
  let positive := { value with negative := false }
  let exponent := decimalExponent value.magnitude
  ((List.range' 1 17).findSome? (candidateDigits positive exponent)).getD (exactDigits value)

/-- Remove up to `fuel` trailing zeros, raising the exponent accordingly. -/
def _root_.Lynx.Conversions.stripZeros : Nat → Nat → Int → Nat × Int
  | 0, digits, exponent => (digits, exponent)
  | fuel + 1, digits, exponent =>
    if digits ≠ 0 && digits % 10 == 0 then stripZeros fuel (digits / 10) (exponent + 1)
    else (digits, exponent)

/-- The ASCII text of an integer. -/
def _root_.Lynx.Conversions.intBytes (value : Int) : List UInt8 :=
  if value < 0 then 45 :: decimalBytes value.natAbs else decimalBytes value.toNat

/-- `float_to_binary(Float, [short])`: the shortest round-tripping digits in
fixed or scientific notation, whichever is shorter, preferring fixed on ties.
Magnitudes from `2 ^ 53`, where binary64 stops representing every integer,
always use scientific notation. -/
def _root_.Lynx.Conversions.shortBytes (value : Term.FiniteFloat) : List UInt8 :=
  let sign : List UInt8 := if value.negative then [45] else []
  if value.magnitude == 0 then sign ++ [48, 46, 48] else
    let (digits, shift) := shortestDigits value
    let (digits, shift) := stripZeros 20 digits shift
    let text := decimalBytes digits
    let count := text.length
    let point : Int := count + shift
    let fixed :=
      if point ≤ 0 then 48 :: 46 :: (List.replicate point.natAbs 48 ++ text)
      else if point < count then text.take point.toNat ++ 46 :: text.drop point.toNat
      else text ++ List.replicate (point.toNat - count) 48 ++ [46, 48]
    let rest := text.drop 1
    let scientific :=
      text.take 1 ++ 46 :: ((if rest.isEmpty then [48] else rest) ++ 101 :: intBytes (point - 1))
    let exact := value.magnitude < (2 : Rat) ^ 53
    sign ++ if exact && fixed.length ≤ scientific.length then fixed else scientific

/-- Whether `float_to_binary/2` accepts a proper list of options whose last
format selector is `short`, given whether the selection so far is `short`.
Options read left to right: `short`, `{decimals, Digits}` and
`{scientific, Digits}` select a format, whose precision must be a small
integer of 64-bit OTP, and `compact` selects none. -/
def _root_.Lynx.Conversions.shortOptions (short : Bool) : Term → Bool
  | .nil => short
  | .cons (.atom "short") tail => shortOptions true tail
  | .cons (.atom "compact") tail => shortOptions short tail
  | .cons (.tuple ⟨[.atom mode, .integer digits]⟩) tail =>
    (mode == "decimals" || mode == "scientific") && -2 ^ 59 ≤ digits && digits < 2 ^ 59 &&
      shortOptions false tail
  | _ => false

/-- Whether `float_to_binary/2` accepts a proper list of options, whatever
format they select: `short`, `compact`, and `{decimals, Digits}` and
`{scientific, Digits}` with a small integer of 64-bit OTP. -/
def _root_.Lynx.Conversions.floatOptions : Term → Bool
  | .nil => true
  | .cons (.atom "short") tail => floatOptions tail
  | .cons (.atom "compact") tail => floatOptions tail
  | .cons (.tuple ⟨[.atom mode, .integer digits]⟩) tail =>
    (mode == "decimals" || mode == "scientific") && -2 ^ 59 ≤ digits && digits < 2 ^ 59 &&
      floatOptions tail
  | _ => false

/-- `float_to_binary(Float, Options)` when the last format selector of
`Options` is `short`, as `do_float_to_charbuf` in OTP's `erts/emulator/beam/bif.c`
reads them. Options OTP rejects raise `badarg`. -/
public def «float_to_binary/2» : Term → Term → Except Exception Term
  | .float value, options =>
    if shortOptions false options then
      .ok (.bitstring ⟨(shortBytes value).toArray⟩ 0 (Term.Bitstring.valid_aligned _))
    else if floatOptions options then
      .error (Exception.exhaustedBy "float formats other than short are not modeled")
    else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

/-! Reading back the text of `float_to_binary/2`. -/

private abbrev digitStep (value : Nat) (byte : UInt8) : Nat := value * 10 + (byte.toNat - 48)

private theorem foldl_digitStep (l : List UInt8) (start : Nat) :
    l.foldl digitStep start = start * 10 ^ l.length + l.foldl digitStep 0 := by
  induction l generalizing start with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (digitStep 0 b)]
    simp only [digitStep, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10, Nat.add_assoc]
    simp

private theorem foldl_digitStep_append (l r : List UInt8) :
    (l ++ r).foldl digitStep 0 = l.foldl digitStep 0 * 10 ^ r.length + r.foldl digitStep 0 := by
  rw [List.foldl_append, foldl_digitStep]

private theorem foldl_digitStep_zeros (n : Nat) : (List.replicate n (48 : UInt8)).foldl digitStep 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, foldl_digitStep, ih]
    have : digitStep 0 48 = 0 := rfl
    simp [this]

private theorem decimalBytes_value' (m : Nat) : (decimalBytes m).foldl digitStep 0 = m :=
  decimalBytes_value m

private theorem isDigit_48 : isDigit 48 = true := rfl

private theorem isDigit_zeros (n : Nat) : ∀ b ∈ List.replicate n (48 : UInt8), isDigit b = true := by
  intro b mem
  rw [List.eq_of_mem_replicate mem]
  rfl

private theorem digitsValue_eq {l : List UInt8} (ne : l ≠ []) (digits : ∀ b ∈ l, isDigit b = true) :
    digitsValue l = some (l.foldl digitStep 0) := by
  have empty : l.isEmpty = false := by cases l <;> simp_all
  simp [digitsValue, empty, List.all_eq_true.mpr digits]

private theorem span_digits {l : List UInt8} (digits : ∀ b ∈ l, isDigit b = true) (rest : List UInt8)
    (stop : ∀ b r, rest = b :: r → isDigit b = false) :
    (l ++ rest).span isDigit = (l, rest) := by
  suffices loop : ∀ acc, List.span.loop isDigit (l ++ rest) acc = (acc.reverse ++ l, rest) by
    unfold List.span
    simpa using loop []
  induction l with
  | nil =>
    intro acc
    cases rest with
    | nil => simp [List.span.loop]
    | cons b r => simp [List.span.loop, stop b r rfl]
  | cons b l ih =>
    intro acc
    have hb := digits b (by simp)
    simp only [List.cons_append, List.span.loop, hb]
    rw [ih (fun x mem => digits x (by simp [mem]))]
    simp

private theorem splitSign_intBytes (k : Int) :
    splitSign (intBytes k) = (decide (k < 0), decimalBytes k.natAbs) := by
  unfold intBytes
  by_cases neg : k < 0
  · simp [neg, splitSign]
  · simp only [neg, ite_false, splitSign_decimalBytes, decide_false]
    congr 2
    omega

/-- The parts of a float's text: a signed whole part, a point, a fraction, and an
optional exponent. -/
private theorem parseFloat_parts (negative : Bool) {whole fraction tail : List UInt8} {e : Int}
    (wne : whole ≠ []) (wd : ∀ b ∈ whole, isDigit b = true) (fne : fraction ≠ [])
    (fd : ∀ b ∈ fraction, isDigit b = true)
    (tl : (tail = [] ∧ e = 0) ∨ ∃ k, tail = 101 :: intBytes k ∧ e = k) :
    parseFloat ((if negative then [45] else []) ++ (whole ++ 46 :: (fraction ++ tail))) =
      some (negative, (whole ++ fraction).foldl digitStep 0, e - fraction.length) := by
  have sign : splitSign ((if negative then [45] else []) ++ (whole ++ 46 :: (fraction ++ tail))) =
      (negative, whole ++ 46 :: (fraction ++ tail)) := by
    cases negative
    · obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil wne
      have hb := wd b (by simp)
      simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append]
      unfold splitSign
      split
      · rename_i r eq; cases eq; simp [isDigit] at hb
      · rename_i r eq; cases eq; simp [isDigit] at hb
      · rfl
    · rfl
  have wholeSpan := span_digits wd (46 :: (fraction ++ tail)) (by intro b r h; cases h; rfl)
  have fractionSpan := span_digits fd tail (by
    intro b r h
    rcases tl with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
    · cases h
    · cases h; rfl)
  have value := digitsValue_eq (l := whole ++ fraction) (by simp [wne])
    (by intro b mem; simp only [List.mem_append] at mem; rcases mem with m | m
        · exact wd b m
        · exact fd b m)
  have wEmpty : whole.isEmpty = false := by cases whole <;> simp_all
  rcases tl with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · rw [List.append_nil] at fractionSpan
    simp only [List.append_nil] at sign wholeSpan ⊢
    simp [parseFloat, sign, wholeSpan, fractionSpan, value, wEmpty, fne]
  · simp [parseFloat, sign, wholeSpan, fractionSpan, value, wEmpty, fne, splitSign_intBytes,
      digitsValue_decimalBytes]
    split <;> omega

private theorem ten_zpow_add (a b : Int) : (10 : Rat) ^ (a + b) = 10 ^ a * 10 ^ b :=
  Rat.zpow_add (by decide) a b

private theorem scale_ten (d j : Nat) (s : Int) :
    ((d * 10 ^ j : Nat) : Rat) * 10 ^ (s - j) = d * 10 ^ s := by
  have : s = (s - j) + (j : Int) := by omega
  conv => rhs; rw [this, ten_zpow_add, Rat.zpow_natCast]
  rw [Rat.natCast_mul, Rat.natCast_pow]
  grind

private theorem stripZeros_value (fuel d : Nat) (e : Int) :
    ((stripZeros fuel d e).1 : Rat) * 10 ^ (stripZeros fuel d e).2 = d * 10 ^ e ∧
      (d ≠ 0 → (stripZeros fuel d e).1 ≠ 0) := by
  induction fuel generalizing d e with
  | zero => exact ⟨rfl, id⟩
  | succ fuel ih =>
    simp only [stripZeros]
    by_cases strip : (d ≠ 0 && d % 10 == 0) = true
    · rw [ite_eq_left strip]
      simp only [Bool.and_eq_true, ne_eq, decide_eq_true_eq, beq_iff_eq] at strip
      obtain ⟨value, nonzero⟩ := ih (d / 10) (e + 1)
      refine ⟨?_, fun _ => nonzero (by omega)⟩
      rw [value]
      have := scale_ten (d / 10) 1 (e + 1)
      rw [show d / 10 * 10 ^ 1 = d by omega, show e + 1 - ((1 : Nat) : Int) = e by omega] at this
      exact this.symm
    · rw [ite_eq_right strip]
      exact ⟨rfl, id⟩

private theorem candidateDigits_spec {positive : Term.FiniteFloat} {exponent : Int} {count d : Nat}
    {s : Int} (h : candidateDigits positive exponent count = some (d, s)) :
    d ≠ 0 ∧ Term.FiniteFloat.ofScientific false d s = some positive := by
  unfold candidateDigits at h
  simp only at h
  generalize hc : List.filter _ _ = candidates at h
  have mem : ∀ x ∈ candidates, x ≠ 0 ∧ Term.FiniteFloat.ofScientific false x
      (exponent - count + 1) = some positive := by
    intro x m
    rw [← hc, List.mem_filter] at m
    simpa using m.2
  split at h
  · cases h; exact mem _ (by simp)
  · cases h
    split <;> exact mem _ (by simp)
  · cases h

private theorem exactDigits_spec (value : Term.FiniteFloat) (nonzero : value.magnitude ≠ 0) :
    (exactDigits value).1 ≠ 0 ∧
      ((exactDigits value).1 : Rat) * 10 ^ (exactDigits value).2 = value.magnitude := by
  -- The significand times a power of two, written in decimal.
  have decimal (sig : Nat) (e : Int) (pos : sig ≠ 0) :
      (if 0 ≤ e then (sig * 2 ^ e.toNat, (0 : Int)) else (sig * 5 ^ (-e).toNat, e)).1 ≠ 0 ∧
        (((if 0 ≤ e then (sig * 2 ^ e.toNat, (0 : Int)) else (sig * 5 ^ (-e).toNat, e)).1 : Nat) :
          Rat) * 10 ^ (if 0 ≤ e then (sig * 2 ^ e.toNat, (0 : Int)) else (sig * 5 ^ (-e).toNat, e)).2 =
          (sig : Rat) * 2 ^ e := by
    by_cases nonneg : 0 ≤ e
    · simp only [nonneg, ite_true]
      refine ⟨Nat.mul_ne_zero pos (by simp), ?_⟩
      rw [Rat.zpow_zero, Rat.mul_one, Rat.natCast_mul, Rat.natCast_pow,
        show e = ((e.toNat : Nat) : Int) by omega, Rat.zpow_natCast]
      simp
      rw [show (max e 0).toNat = e.toNat by omega]
    · simp only [nonneg, ite_false]
      refine ⟨Nat.mul_ne_zero pos (by simp), ?_⟩
      have k : e = -(((-e).toNat : Nat) : Int) := by omega
      generalize (-e).toNat = n at k
      subst k
      have ten : (10 : Rat) ^ n = 5 ^ n * 2 ^ n := by
        have nat : (10 : Nat) ^ n = 5 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
        have := congrArg (fun x : Nat => (x : Rat)) nat
        simpa [Rat.natCast_mul, Rat.natCast_pow] using this
      have p5 : (0 : Rat) < 5 ^ n := Rat.pow_pos (by decide)
      have c5 : ((5 : Nat) : Rat) = 5 := rfl
      rw [Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast, Rat.natCast_mul,
        Rat.natCast_pow, c5, ten, Rat.inv_mul_rev, Rat.mul_assoc]
      congr 1
      rw [Rat.mul_comm ((2 : Rat) ^ n)⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt p5),
        Rat.one_mul]
  unfold exactDigits
  unfold Term.FiniteFloat.magnitude at nonzero ⊢
  by_cases e0 : value.exponent.val = 0
  · have f0 : value.fraction.val ≠ 0 := by
      intro f0; simp [e0, f0] at nonzero
    simp only [e0, ite_true, ite_eq_right f0]
    exact decimal _ _ f0
  · simp only [e0, ite_false]
    exact decimal _ _ (by omega)

private theorem shortestDigits_spec (value : Term.FiniteFloat) (nonzero : value.magnitude ≠ 0) :
    (shortestDigits value).1 ≠ 0 ∧
      (Term.FiniteFloat.ofScientific false (shortestDigits value).1 (shortestDigits value).2 =
          some { value with negative := false } ∨
        ((shortestDigits value).1 : Rat) * 10 ^ (shortestDigits value).2 = value.magnitude) := by
  unfold shortestDigits
  simp only
  cases found : (List.range' 1 17).findSome? (candidateDigits { value with negative := false }
      (decimalExponent value.magnitude)) with
  | some r =>
    obtain ⟨count, -, eq⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨d, s⟩ := r
    obtain ⟨nz, rounds⟩ := candidateDigits_spec eq
    exact ⟨nz, Or.inl rounds⟩
  | none =>
    obtain ⟨nz, exact⟩ := exactDigits_spec value nonzero
    exact ⟨nz, Or.inr exact⟩

/-- A float's text after its sign: a whole part, a point, a fraction, and an optional
exponent, denoting `value`. Only zero starts with the digit zero. -/
private def Parts (body : List UInt8) (value : Rat) : Prop :=
  ∃ whole fraction tail e, body = whole ++ 46 :: (fraction ++ tail) ∧
    whole ≠ [] ∧ (∀ b ∈ whole, isDigit b = true) ∧ (∀ r, whole = 48 :: r → r = []) ∧
    fraction ≠ [] ∧ (∀ b ∈ fraction, isDigit b = true) ∧
    ((tail = [] ∧ e = 0) ∨ ∃ k, tail = 101 :: intBytes k ∧ e = k) ∧
    (((whole ++ fraction).foldl digitStep 0 : Nat) : Rat) * 10 ^ (e - fraction.length) = value

private theorem decimalBytes_parts {d : Nat} (nonzero : d ≠ 0) :
    ∃ first rest, decimalBytes d = first :: rest ∧ first ≠ 48 ∧
      (∀ b ∈ decimalBytes d, isDigit b = true) ∧ (decimalBytes d).foldl digitStep 0 = d := by
  obtain ⟨first, rest, eq, low, -⟩ := decimalBytes_head d (by omega)
  refine ⟨first, rest, eq, ?_, decimalBytes_digits d, decimalBytes_value' d⟩
  intro h; subst h; simp at low

private theorem fixed_parts {d : Nat} (nonzero : d ≠ 0) (s : Int) :
    Parts (if ((decimalBytes d).length + s : Int) ≤ 0 then
        48 :: 46 :: (List.replicate ((decimalBytes d).length + s : Int).natAbs 48 ++ decimalBytes d)
      else if ((decimalBytes d).length + s : Int) < (decimalBytes d).length then
        (decimalBytes d).take ((decimalBytes d).length + s : Int).toNat ++
          46 :: (decimalBytes d).drop ((decimalBytes d).length + s : Int).toNat
      else decimalBytes d ++
        List.replicate (((decimalBytes d).length + s : Int).toNat - (decimalBytes d).length) 48 ++
          [46, 48])
      ((d : Rat) * 10 ^ s) := by
  obtain ⟨first, rest, text, first48, digits, value⟩ := decimalBytes_parts nonzero
  generalize decimalBytes d = t at text digits value
  subst text
  generalize hc : (first :: rest).length = count
  have count1 : 1 ≤ count := by rw [← hc]; simp
  split
  · rename_i nonpos
    refine ⟨[48], List.replicate ((count : Int) + s).natAbs 48 ++ first :: rest, [], 0,
      by simp, by simp, by simp [isDigit_48], fun r h => (List.cons.inj h).2.symm, by simp, ?_,
      Or.inl ⟨rfl, rfl⟩, ?_⟩
    · intro b mem
      simp only [List.mem_append] at mem
      rcases mem with m | m
      · exact isDigit_zeros _ b m
      · exact digits b m
    · have z : digitStep 0 48 = 0 := rfl
      rw [List.singleton_append, List.foldl_cons, z, foldl_digitStep, foldl_digitStep_append,
        foldl_digitStep_zeros, value, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
      have : (0 : Int) - ((List.replicate ((count : Int) + s).natAbs (48 : UInt8) ++ first :: rest).length
          : Nat) = s := by simp [hc]; omega
      rw [this]
  · rename_i pos
    split
    · rename_i inside
      have p1 : 1 ≤ ((count : Int) + s).toNat := by omega
      refine ⟨(first :: rest).take ((count : Int) + s).toNat,
        (first :: rest).drop ((count : Int) + s).toNat, [], 0, by simp, ?_, ?_, ?_, ?_, ?_,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      · obtain ⟨k, hk⟩ : ∃ k, ((count : Int) + s).toNat = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos p1).symm⟩
        rw [hk]; simp
      · exact fun b m => digits b (List.mem_of_mem_take m)
      · obtain ⟨k, hk⟩ : ∃ k, ((count : Int) + s).toNat = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos p1).symm⟩
        rw [hk]; intro r h
        simp only [List.take_succ_cons, List.cons.injEq] at h
        exact absurd h.1 first48
      · intro h
        rw [List.drop_eq_nil_iff, hc] at h
        omega
      · exact fun b m => digits b (List.mem_of_mem_drop m)
      · rw [List.take_append_drop, value]
        have : (0 : Int) - ((first :: rest).drop ((count : Int) + s).toNat).length = s := by
          rw [List.length_drop, hc]; omega
        rw [this]
    · rename_i outside
      refine ⟨first :: rest ++ List.replicate (((count : Int) + s).toNat - count) 48, [48], [], 0,
        by simp, by simp, ?_, ?_, by simp, by simp [isDigit_48], Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro b mem
        simp only [List.mem_append] at mem
        rcases mem with m | m
        · exact digits b m
        · exact isDigit_zeros _ b m
      · intro r h
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd h.1 first48
      · rw [foldl_digitStep_append, foldl_digitStep_append, foldl_digitStep_zeros, value]
        have zero : [(48 : UInt8)].foldl digitStep 0 = 0 := rfl
        rw [zero]
        simp only [List.length_replicate, List.length_singleton, Nat.add_zero, Nat.pow_one]
        have := scale_ten d ((((count : Int) + s).toNat - count) + 1) s
        rw [show s - (((((count : Int) + s).toNat - count) + 1 : Nat) : Int) = 0 - ((1 : Nat) : Int)
          by omega, Nat.pow_succ, ← Nat.mul_assoc] at this
        exact this

private theorem scientific_parts {d : Nat} (nonzero : d ≠ 0) (s : Int) :
    Parts ((decimalBytes d).take 1 ++ 46 ::
        ((if ((decimalBytes d).drop 1).isEmpty then [48] else (decimalBytes d).drop 1) ++
          101 :: intBytes (((decimalBytes d).length + s : Int) - 1)))
      ((d : Rat) * 10 ^ s) := by
  obtain ⟨first, rest, text, first48, digits, value⟩ := decimalBytes_parts nonzero
  generalize decimalBytes d = t at text digits value
  subst text
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  have leading : ∀ r, [first] = 48 :: r → r = [] := by
    intro r h; simp only [List.cons.injEq] at h; exact absurd h.1 first48
  have firstDigit : ∀ b ∈ [first], isDigit b = true := fun b m => digits b (by simp_all)
  cases rest with
  | nil =>
    refine ⟨[first], [48], _, _, rfl, by simp, firstDigit, leading, by simp, by simp [isDigit_48],
      Or.inr ⟨_, rfl, rfl⟩, ?_⟩
    rw [foldl_digitStep_append, show [first].foldl digitStep 0 = d from value]
    have zero : [(48 : UInt8)].foldl digitStep 0 = 0 := rfl
    rw [zero]
    have := scale_ten d 1 s
    simp only [List.length_singleton, Nat.pow_one, Nat.add_zero] at this ⊢
    have key : ∀ x : Int, x = s - ((1 : Nat) : Int) → ((d * 10 : Nat) : Rat) * 10 ^ x = d * 10 ^ s := by
      intro x hx; subst hx; exact this
    exact key _ (by omega)
  | cons r rs =>
    refine ⟨[first], r :: rs, 101 :: intBytes (((rs.length + 1 + 1 : Nat) : Int) + s - 1),
      ((rs.length + 1 + 1 : Nat) : Int) + s - 1, by simp, by simp, firstDigit, leading, by simp,
      fun b m => digits b (by simp_all), Or.inr ⟨_, rfl, rfl⟩, ?_⟩
    rw [List.singleton_append, value]
    rw [show ((rs.length + 1 + 1 : Nat) : Int) + s - 1 - ((r :: rs).length : Nat) = s by
      simp; omega]

private theorem parts_ite {c : Prop} [Decidable c] {a b : List UInt8} {value : Rat}
    (ha : Parts a value) (hb : Parts b value) : Parts (if c then a else b) value := by
  split <;> assumption

private theorem shortBytes_parts (value : Term.FiniteFloat) :
    ∃ body digits, shortBytes value = (if value.negative then [45] else []) ++ body ∧
      Parts body digits ∧ ∀ (m : Nat) (e : Int), (m : Rat) * 10 ^ e = digits →
        Term.FiniteFloat.ofScientific value.negative m e = some value := by
  by_cases zero : value.magnitude = 0
  · refine ⟨[48, 46, 48], 0, ?_, ⟨[48], [48], [], 0, rfl, by simp, by simp [isDigit_48],
      fun r h => (List.cons.inj h).2.symm, by simp, by simp [isDigit_48], Or.inl ⟨rfl, rfl⟩,
      by rw [show ([48] ++ [48] : List UInt8).foldl digitStep 0 = 0 from rfl]; simp⟩, ?_⟩
    · unfold shortBytes
      simp [zero]
    · intro m e h
      exact Term.FiniteFloat.ofScientific_magnitude value (by rw [h, zero])
  · obtain ⟨nonzero, rounds⟩ := shortestDigits_spec value zero
    generalize found : shortestDigits value = pair at nonzero rounds
    obtain ⟨d₀, s₀⟩ := pair
    simp only at nonzero rounds
    obtain ⟨stripped, strippedNonzero⟩ := stripZeros_value 20 d₀ s₀
    have strippedNonzero := strippedNonzero nonzero
    refine ⟨?body, ((stripZeros 20 d₀ s₀).1 : Rat) * 10 ^ (stripZeros 20 d₀ s₀).2, ?eq, ?parts,
      ?round⟩
    case eq =>
      unfold shortBytes
      rw [ite_eq_right (by simpa using zero), found]
    case parts =>
      exact parts_ite (fixed_parts strippedNonzero _) (scientific_parts strippedNonzero _)
    case round =>
      intro m e h
      have scaled : (m : Rat) * 10 ^ e = d₀ * 10 ^ s₀ := h.trans stripped
      rcases rounds with rounds | exact
      · have positive := (Term.FiniteFloat.ofScientific_congr scaled).trans rounds
        cases value with
        | mk negative exponent fraction =>
        cases negative
        · exact positive
        · exact Term.FiniteFloat.ofScientific_neg positive
      · exact Term.FiniteFloat.ofScientific_magnitude value (scaled.trans exact)

/-- `binary_to_float/1` reads back the text of `float_to_binary(Float, [short])`. -/
public theorem binary_to_float_float_to_binary (value : Term.FiniteFloat) :
    («float_to_binary/2» (.float value) (.cons (.atom "short") .nil) >>= «binary_to_float/1») =
      .ok (.float value) := by
  obtain ⟨body, digits, eq, ⟨whole, fraction, tail, e, parts, wne, wd, -, fne, fd, tl, scaled⟩,
    round⟩ := shortBytes_parts value
  have bytes : (ByteArray.mk (shortBytes value).toArray).toList = shortBytes value := by
    rw [toList_eq_data]
  simp only [«float_to_binary/2», shortOptions, ite_true, Except.ok_bind, «binary_to_float/1»]
  rw [bytes, eq, parts, parseFloat_parts value.negative wne wd fne fd tl]
  simp only [round _ _ scaled]

private theorem isDigit_bounds {b : UInt8} (h : isDigit b = true) : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨UInt8.le_iff_toNat_le.mp h.1, UInt8.le_iff_toNat_le.mp h.2⟩

/-- The text of `float_to_binary(Float, [short])`: an optional minus sign, decimal
digits that start with zero only for zero, a point, decimal digits, and an optional
exponent of `e`, an optional minus sign, and decimal digits. -/
public theorem float_to_binary_decimal (value : Term.FiniteFloat) :
    ∃ (sign whole fraction exponent : List UInt8),
      «float_to_binary/2» (.float value) (.cons (.atom "short") .nil) =
        .ok (.bitstring ⟨(sign ++ whole ++ 46 :: (fraction ++ exponent)).toArray⟩ 0
          (Term.Bitstring.valid_aligned _)) ∧
      (sign = [] ∨ sign = [45]) ∧ whole ≠ [] ∧ (∀ d ∈ whole, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (∀ rest, whole = 48 :: rest → rest = []) ∧ fraction ≠ [] ∧
      (∀ d ∈ fraction, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (exponent = [] ∨ ∃ esign digits, exponent = 101 :: (esign ++ digits) ∧
        (esign = [] ∨ esign = [45]) ∧ digits ≠ [] ∧ ∀ d ∈ digits, 48 ≤ d.toNat ∧ d.toNat ≤ 57) := by
  obtain ⟨body, -, eq, ⟨whole, fraction, tail, e, parts, wne, wd, leading, fne, fd, tl, -⟩, -⟩ :=
    shortBytes_parts value
  refine ⟨if value.negative then [45] else [], whole, fraction, tail, ?_, ?_, wne,
    fun d m => isDigit_bounds (wd d m), leading, fne, fun d m => isDigit_bounds (fd d m), ?_⟩
  · simp only [«float_to_binary/2», shortOptions, ite_true, eq, parts, List.append_assoc]
  · split <;> simp
  · rcases tl with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨if k < 0 then [45] else [], decimalBytes k.natAbs, ?_, by split <;> simp,
        decimalBytes_ne_nil _, fun d m => isDigit_bounds (decimalBytes_digits _ d m)⟩
      unfold intBytes
      by_cases neg : k < 0
      · simp [neg]
      · simp only [neg, ite_false, List.nil_append]
        congr 2
        omega

public theorem iolist_to_binary_nil :
    «iolist_to_binary/1» .nil = .ok (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) := by
  simp [«iolist_to_binary/1», iodataBytes]

public theorem iolist_to_binary_binary (bytes : ByteArray) :
    «iolist_to_binary/1» (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) := by
  simp [«iolist_to_binary/1», iodataBytes]

public theorem list_to_binary_nil :
    «list_to_binary/1» .nil = .ok (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) :=
  iolist_to_binary_nil

/-- On a non-empty list, `list_to_binary/1` is `iolist_to_binary/1`. -/
public theorem list_to_binary_cons (head tail : Term) :
    «list_to_binary/1» (.cons head tail) = «iolist_to_binary/1» (.cons head tail) := rfl

/-- Nesting two valid iodata values preserves their concatenated byte sequence. -/
public theorem iolist_to_binary_join (left right : Term) (a b : ByteArray)
    (leftReturned : «iolist_to_binary/1» left = .ok (.bitstring a 0 (Term.Bitstring.valid_aligned a)))
    (rightReturned : «iolist_to_binary/1» right = .ok (.bitstring b 0 (Term.Bitstring.valid_aligned b))) :
    «iolist_to_binary/1» (.cons left right) =
      .ok (.bitstring (a ++ b) 0 (Term.Bitstring.valid_aligned _)) := by
  cases hl : iodataBytes left <;> simp [«iolist_to_binary/1», hl] at leftReturned
  cases hr : iodataBytes right <;> simp [«iolist_to_binary/1», hr] at rightReturned
  subst a b
  cases left <;> simp [iodataBytes] at hl <;>
    simp [«iolist_to_binary/1», iodataBytes, hl, hr]

/-- Adding a valid byte to an iolist prepends exactly that byte. -/
public theorem iolist_to_binary_byte_cons (byte : Int) (tail : Term) (bytes : ByteArray)
    (lower : 0 ≤ byte) (upper : byte ≤ 255)
    (returned : «iolist_to_binary/1» tail = .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes))) :
    «iolist_to_binary/1» (.cons (.integer byte) tail) =
      .ok (.bitstring (ByteArray.mk #[UInt8.ofNat byte.toNat] ++ bytes) 0 (Term.Bitstring.valid_aligned _)) := by
  cases ht : iodataBytes tail <;> simp [«iolist_to_binary/1», ht] at returned
  subst bytes
  simp [«iolist_to_binary/1», iodataBytes, lower, upper, ht]

private theorem iolist_to_binary_charList (bytes : List UInt8) :
    «iolist_to_binary/1» (charList bytes) =
      .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) := by
  induction bytes with
  | nil => exact iolist_to_binary_nil
  | cons byte bytes ih =>
    have upper : (byte.toNat : Int) ≤ 255 := by
      have := byte.toNat_lt
      omega
    change «iolist_to_binary/1» (.cons (.integer byte.toNat) (charList bytes)) = _
    rw [iolist_to_binary_byte_cons _ _ _ (Int.natCast_nonneg _) upper ih, Int.toNat_natCast,
      UInt8.ofNat_toNat]
    congr 3

/-- `iolist_to_binary/1` turns the bytes of a binary back into it. -/
public theorem iolist_to_binary_binary_to_list (bytes : ByteArray) :
    («binary_to_list/1» (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) >>=
      «iolist_to_binary/1») = .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) := by
  change «iolist_to_binary/1» (charList bytes.data.toList) = _
  simpa only [Array.toArray_toList] using iolist_to_binary_charList bytes.data.toList

end Erlang.erlang

end
