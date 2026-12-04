module

import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.erlang
meta import LynxTest.ProofAudit
meta import Lynx.Term.Bitstring.Construction

namespace LynxTest.Modules.Conversions
open Lynx

-- The iodata grammar permits arbitrarily nested lists, binary tails, and byte
-- elements. Integer tails and partial bytes are outside that grammar.
inductive Flattens : Term → ByteArray → Prop
  | binary (bytes : ByteArray) : Flattens (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) bytes
  | nil : Flattens .nil ⟨#[]⟩
  | byte (value : Int) (tail : Term) (bytes : ByteArray)
      (lower : 0 ≤ value) (upper : value ≤ 255) (rest : Flattens tail bytes) :
      Flattens (.cons (.integer value) tail) (ByteArray.mk #[UInt8.ofNat value.toNat] ++ bytes)
  | nested (head tail : Term) (a b : ByteArray) (first : Flattens head a) (rest : Flattens tail b) :
      Flattens (.cons head tail) (a ++ b)

theorem iodata_total_and_exact (input : Term) (bytes : ByteArray) (valid : Flattens input bytes) :
    Erlang.erlang.«iolist_to_binary/1» input =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) := by
  induction valid with
  | binary bytes => exact Erlang.erlang.iolist_to_binary_binary bytes
  | nil => exact Erlang.erlang.iolist_to_binary_nil
  | byte value tail bytes lower upper _ ih =>
    exact Erlang.erlang.iolist_to_binary_byte_cons value tail bytes lower upper ih
  | nested head tail a b _ _ first rest =>
    exact Erlang.erlang.iolist_to_binary_join head tail a b first rest

/-! Number conversions, checked against Erlang/OTP 29.1.2. -/

private meta def binary (text : String) : Term := .bitstring text.toUTF8 0 (Term.Bitstring.valid_aligned _)

private meta def rendered : Except Exception Term → String
  | .ok (.integer value) => toString value
  | .ok (.float value) =>
    match Erlang.erlang.«float_to_binary/2» (.float value) (.cons (.atom "short") .nil) with
    | .ok (.bitstring bytes 0 _) => String.fromUTF8! bytes
    | _ => "invalid"
  | .ok (.bitstring bytes 0 _) =>
    match String.fromUTF8? bytes with
    | some text => text
    | none => String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat)
  | .error (.error (.atom "badarg")) => "badarg"
  | _ => "invalid"

private meta def integerCases : List (String × String) := [  ("+12", "12"),
  ("-0", "0"),
  ("007", "7"),
  ("", "badarg"),
  ("-", "badarg"),
  ("1_000", "badarg"),
  (" 1", "badarg"),
  ("1 ", "badarg"),
  ("1.0", "badarg"),
  ("123456789012345678901234567890", "123456789012345678901234567890"),
  ("--1", "badarg"),
  ("+-1", "badarg"),
  ("0x10", "badarg")]
#guard integerCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«binary_to_integer/1» (binary input)) == expected

-- Float syntax, overflow to `badarg`, underflow, and rounding at the subnormal midpoint.
private meta def floatCases : List (String × String) := [
  ("1.0", "1.0"),
  ("1e5", "badarg"),
  ("1.e5", "badarg"),
  (".5", "badarg"),
  ("1.0E+5", "1.0e5"),
  ("1.0e400", "badarg"),
  ("-0.0", "-0.0"),
  ("+1.5", "1.5"),
  ("1.0e-400", "0.0"),
  ("1.5e", "badarg"),
  ("1.5e+", "badarg"),
  ("1", "badarg"),
  ("0.1e1_0", "badarg"),
  ("1.7976931348623157e308", "1.7976931348623157e308"),
  ("1.7976931348623159e308", "badarg"),
  ("2.4703282292062327e-324", "0.0"),
  ("2.4703282292062328e-324", "5.0e-324"),
  ("00.10", "0.1")]
#guard floatCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«binary_to_float/1» (binary input)) == expected

-- Shortest digits, notation choice and its tie, and scientific notation from 2 ^ 53.
private meta def shortCases : List (String × String) := [
  ("0.0", "0.0"),
  ("-0.0", "-0.0"),
  ("4.9406564584124654e-324", "5.0e-324"),
  ("1.7976931348623157e308", "1.7976931348623157e308"),
  ("100.0", "100.0"),
  ("1000.0", "1.0e3"),
  ("1230.0", "1230.0"),
  ("12300.0", "1.23e4"),
  ("0.0012", "0.0012"),
  ("0.00012", "1.2e-4"),
  ("0.1", "0.1"),
  ("0.3", "0.3"),
  ("123456.0", "123456.0"),
  ("12345.678", "12345.678"),
  ("1.0e23", "1.0e23"),
  ("9.999999999999999e22", "1.0e23"),
  ("9007199254740991.0", "9007199254740991.0"),
  ("9007199254740992.0", "9.007199254740992e15"),
  ("-1230.0", "-1230.0"),
  ("2.5e-7", "2.5e-7")]
#guard shortCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«binary_to_float/1» (binary input)) == expected

theorem atom_to_list_codepoints :
    Erlang.erlang.«atom_to_list/1» (.atom "aλ🙂") =
      .ok (Lynx.Term.list [.integer 97, .integer 955, .integer 128578]) ∧
    Erlang.erlang.«atom_to_list/1» (.atom "") = .ok .nil ∧
    Erlang.erlang.«atom_to_list/1» (.integer 1) = .error (.error (.atom "badarg")) := by
  refine ⟨rfl, rfl, rfl⟩

#guard rendered (Erlang.erlang.«atom_to_binary/2» (.atom "héllo") (.atom "utf8")) == "héllo"
#guard rendered (Erlang.erlang.«atom_to_binary/2» (.atom "café") (.atom "latin1")) == "caf\xe9"
#guard rendered (Erlang.erlang.«atom_to_binary/2» (.atom "π") (.atom "latin1")) == "badarg"

/-! Atoms from binaries, checked against Erlang/OTP 29.1.2: UTF-8 without overlong forms,
surrogates, or code points above U+10FFFF, and at most 255 characters. -/

private meta def bytes (values : List Nat) : Term :=
  .bitstring ⟨(values.map UInt8.ofNat).toArray⟩ 0 (Term.Bitstring.valid_aligned _)

private meta def atomCodes : Except Exception Term → String
  | .ok (.atom name) => toString (name.toList.map Char.toNat)
  | .error (.error (.atom error)) => error
  | _ => "invalid"

private meta def atomCases : List (List Nat × String × String) := [
  ([], "[]", "[]"),
  ([104, 105], "[104, 105]", "[104, 105]"),
  ([0xC0, 0x80], "badarg", "[192, 128]"),
  ([0xC2, 0x80], "[128]", "[194, 128]"),
  ([0xE0, 0x9F, 0x80], "badarg", "[224, 159, 128]"),
  ([0xE0, 0xA0, 0x80], "[2048]", "[224, 160, 128]"),
  ([0xED, 0xA0, 0x80], "badarg", "[237, 160, 128]"),
  ([0xED, 0x9F, 0xBF], "[55295]", "[237, 159, 191]"),
  ([0xF0, 0x8F, 0x80, 0x80], "badarg", "[240, 143, 128, 128]"),
  ([0xF0, 0x90, 0x80, 0x80], "[65536]", "[240, 144, 128, 128]"),
  ([0xF4, 0x8F, 0xBF, 0xBF], "[1114111]", "[244, 143, 191, 191]"),
  ([0xF4, 0x90, 0x80, 0x80], "badarg", "[244, 144, 128, 128]"),
  ([0xF5, 0x80, 0x80, 0x80], "badarg", "[245, 128, 128, 128]"),
  ([0x80], "badarg", "[128]"),
  ([0xC3], "badarg", "[195]"),
  (List.replicate 256 97, "system_limit", "system_limit"),
  (List.replicate 255 97 ++ [0xFF], "system_limit", "system_limit"),
  (List.replicate 254 97 ++ [0xFF], "badarg", toString (List.replicate 254 97 ++ [255])),
  (List.replicate 1021 97, "system_limit", "system_limit"),
  ((List.replicate 300 [0xC3, 0xA9]).flatten, "system_limit", "system_limit")]

#guard atomCases.all fun (input, utf8, latin1) =>
  atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes input) (.atom "utf8")) == utf8 &&
    atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes input) (.atom "unicode")) == utf8 &&
    atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes input) (.atom "latin1")) == latin1

#guard atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes (List.replicate 255 97)) (.atom "utf8")) ==
  toString (List.replicate 255 97)
#guard atomCodes (Erlang.erlang.«binary_to_atom/1» (bytes [104, 105])) == "[104, 105]"
#guard atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes [104]) (.atom "ascii")) == "badarg"
#guard atomCodes (Erlang.erlang.«binary_to_atom/2» (.atom "a") (.atom "utf8")) == "badarg"
#guard atomCodes (Erlang.erlang.«binary_to_atom/2»
  (.bitstring ⟨#[128]⟩ 1 (by decide)) (.atom "utf8")) == "badarg"

theorem tuple_to_list_elements :
    Erlang.erlang.«tuple_to_list/1» (.tuple #[.atom "a", .integer 1]) =
      .ok (.cons (.atom "a") (.cons (.integer 1) .nil)) ∧
    Erlang.erlang.«tuple_to_list/1» (.tuple #[]) = .ok .nil ∧
    Erlang.erlang.«tuple_to_list/1» .nil = .error (.error (.atom "badarg")) := by
  refine ⟨rfl, rfl, rfl⟩

theorem list_to_tuple_elements :
    Erlang.erlang.«list_to_tuple/1» (.cons (.atom "a") (.cons (.tuple #[.integer 1]) .nil)) =
      .ok (.tuple #[.atom "a", .tuple #[.integer 1]]) ∧
    Erlang.erlang.«list_to_tuple/1» .nil = .ok (.tuple #[]) ∧
    Erlang.erlang.«list_to_tuple/1» (.cons (.atom "a") (.integer 1)) =
      .error (.error (.atom "badarg")) ∧
    Erlang.erlang.«list_to_tuple/1» (.atom "a") = .error (.error (.atom "badarg")) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-! `list_to_integer/1`, `binary_to_integer/1`, `integer_to_binary/2`, `iolist_size/1` and
`list_to_bitstring/1`, checked against Erlang/OTP 29.1.2 on a 64-bit system, except
for two OTP bugs where the cases expect `badarg`: OTP accepts a sign at the start of each
17-byte segment of a long number (erlang/otp#11946, fixed by erlang/otp#12225), and
`list_to_integer/1` reads the low byte of each small integer, so `[305]` reads as `1`. -/

private meta def codes (values : List Int) (tail : Term) : Term :=
  values.foldr (fun value rest => .cons (.integer value) rest) tail

private meta def bits (values : List Nat) (last : Nat) : Term :=
  if last = 0 then .bitstring ⟨(values.map UInt8.ofNat).toArray⟩ 0 (Term.Bitstring.valid_aligned _)
  else Term.Bitstring.ofBits ((Term.Bitstring.toBits ⟨(values.map UInt8.ofNat).toArray⟩ 0).take
    ((values.length - 1) * 8 + last))

-- Results as Erlang prints them with `~w`.
private meta def erlang : Except Exception Term → String
  | .ok (.integer value) => toString value
  | .ok (.bitstring bytes last _) =>
    let values := bytes.toList.map (·.toNat)
    let whole := if last = 0 then values else values.dropLast
    let tail := if last = 0 then [] else
      [s!"{(values.getLast!) / 2 ^ (8 - last.val)}:{last.val}"]
    "<<" ++ ",".intercalate (whole.map toString ++ tail) ++ ">>"
  | .error (.error (.atom error)) => error
  | _ => "invalid"

private meta def listIntegerCases : List (Term × String) := [
  ((codes [49,50,51] .nil), "123"),
  ((codes [45,49,50,51] .nil), "-123"),
  ((codes [43,49,50,51] .nil), "123"),
  ((codes [45,48] .nil), "0"),
  ((codes [43,48] .nil), "0"),
  ((codes [48,48,48] .nil), "0"),
  ((codes [48] .nil), "0"),
  (.nil, "badarg"),
  ((codes [45] .nil), "badarg"),
  ((codes [43] .nil), "badarg"),
  ((codes [43,45,49] .nil), "badarg"),
  ((codes [45,45,49] .nil), "badarg"),
  ((codes [32,49] .nil), "badarg"),
  ((codes [49,32] .nil), "badarg"),
  ((codes [49,95,48] .nil), "badarg"),
  ((codes [48,120,49,48] .nil), "badarg"),
  ((codes [305] .nil), "badarg"),
  ((codes [304,53] .nil), "badarg"),
  ((codes [49,-207] .nil), "badarg"),
  ((codes [49,50] (.atom "x")), "badarg"),
  ((codes [49] (bits [50] 0)), "badarg"),
  ((codes [48,48] (.atom "x")), "badarg"),
  ((codes [48] (.cons (.atom "a") .nil)), "badarg"),
  ((.cons (.atom "a") .nil), "badarg"),
  ((codes [49] (.cons (.atom "a") .nil)), "badarg"),
  ((codes [1180591620717411303424] .nil), "badarg"),
  ((codes [49,1180591620717411303424] .nil), "badarg"),
  ((codes [576460752303423537] .nil), "badarg"),
  ((codes [-576460752303422415] .nil), "badarg"),
  ((codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] .nil), "99999999999999999"),
  ((codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] .nil), "999999999999999999"),
  ((codes [45,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] .nil), "-999999999999999999"),
  ((codes [48,48,48,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] .nil), "999999999999999999"),
  ((codes [305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305,305] .nil), "badarg"),
  ((codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,305] .nil), "badarg"),
  ((codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] (.cons (bits [53] 0) .nil)), "9999999999999999995"),
  ((codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] (bits [53] 0)), "9999999999999999995"),
  ((codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] (.cons (codes [53] .nil) .nil)), "9999999999999999995"),
  ((.cons (codes [49] .nil) (codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] .nil)), "badarg"),
  ((codes [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,43,53] .nil), "badarg"),
  ((codes [49,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,43,53] .nil), "badarg"),
  ((codes [49,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55,43,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54] .nil), "badarg"),
  ((codes [49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55,43,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54] .nil), "badarg"),
  ((codes [45,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,49] .nil), "-1"),
  ((.cons (bits [49] 0) .nil), "badarg"),
  ((bits [49] 0), "badarg"),
  ((.atom "a"), "badarg"),
  ((.integer (12)), "badarg")]
#guard listIntegerCases.all fun (input, expected) =>
  erlang (Erlang.erlang.«list_to_integer/1» input) == expected

private meta def binaryIntegerCases : List (Term × String) := [
  ((bits [49,50,51] 0), "123"),
  ((bits [45,49,50,51] 0), "-123"),
  ((bits [43,48] 0), "0"),
  ((bits [] 0), "badarg"),
  ((bits [45] 0), "badarg"),
  ((bits [49,32] 0), "badarg"),
  ((bits [49,46,48] 0), "badarg"),
  ((bits [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] 0), "99999999999999999"),
  ((bits [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] 0), "999999999999999999"),
  ((bits [45,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] 0), "-999999999999999999999999999999"),
  ((bits [49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55,43,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54] 0), "badarg"),
  ((bits [49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55,45,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54] 0), "badarg"),
  ((bits [43,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55] 0), "123456789012345612345678901234567"),
  ((bits [45,43,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] 0), "badarg"),
  ((bits [45,43,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57] 0), "badarg"),
  ((bits [49,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55,43,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54] 0), "badarg"),
  ((bits [57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,120] 0), "badarg"),
  ((bits [48,48,48,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,120] 0), "badarg"),
  ((bits [45,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54,55,45,49,50,51,52,53,54,55,56,57,48,49,50,51,52,53,54] 0), "badarg")]
#guard binaryIntegerCases.all fun (input, expected) =>
  erlang (Erlang.erlang.«binary_to_integer/1» input) == expected

private meta def radixCases : List ((Term × Term) × String) := [
  (((.integer (255)), (.integer (16))), "<<70,70>>"),
  (((.integer (-255)), (.integer (16))), "<<45,70,70>>"),
  (((.integer (0)), (.integer (2))), "<<48>>"),
  (((.integer (35)), (.integer (36))), "<<90>>"),
  (((.integer (-35)), (.integer (36))), "<<45,90>>"),
  (((.integer (1)), (.integer (1))), "badarg"),
  (((.integer (1)), (.integer (37))), "badarg"),
  (((.integer (1)), (.atom "a")), "badarg"),
  (((.atom "a"), (.integer (10))), "badarg"),
  (((.integer (1180591620717411303424)), (.integer (36))), "<<54,88,53,75,88,84,86,85,87,73,76,85,75,71>>"),
  (((.integer (-1180591620717411303424)), (.integer (2))), "<<45,49,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48>>"),
  (((.integer (1)), (.integer (1180591620717411303424))), "badarg"),
  (((.integer (123456789)), (.integer (10))), "<<49,50,51,52,53,54,55,56,57>>"),
  (((.integer (1295)), (.integer (36))), "<<90,90>>")]
#guard radixCases.all fun ((value, base), expected) =>
  erlang (Erlang.erlang.«integer_to_binary/2» value base) == expected

/-! `integer_to_list/1`, checked against Erlang/OTP 29.1.1 on a 64-bit system, around
the bounds of small integers, where OTP switches between its two formatting paths. -/

private meta def charCodes : Term → Option (List String)
  | .nil => some []
  | .cons (.integer code) rest => (charCodes rest).map (toString code :: ·)
  | _ => none

/-- A list of integers as Erlang's `~w` writes it, or the error. -/
private meta def charlist : Except Exception Term → String
  | .ok list => match charCodes list with
    | some values => "[" ++ ",".intercalate values ++ "]"
    | none => "invalid"
  | .error (.error (.atom error)) => error
  | _ => "invalid"

private meta def integerListCases : List (Term × String) := [
  ((.integer (0)), "[48]"),
  ((.integer (-45)), "[45,52,53]"),
  ((.integer (576460752303423487)), "[53,55,54,52,54,48,55,53,50,51,48,51,52,50,51,52,56,55]"),
  ((.integer (576460752303423488)), "[53,55,54,52,54,48,55,53,50,51,48,51,52,50,51,52,56,56]"),
  ((.integer (-576460752303423488)), "[45,53,55,54,52,54,48,55,53,50,51,48,51,52,50,51,52,56,56]"),
  ((.integer (-576460752303423489)), "[45,53,55,54,52,54,48,55,53,50,51,48,51,52,50,51,52,56,57]"),
  ((.integer (1180591620717411303424)),
    "[49,49,56,48,53,57,49,54,50,48,55,49,55,52,49,49,51,48,51,52,50,52]"),
  ((.atom "1"), "badarg"),
  (.nil, "badarg"),
  ((binary "12"), "badarg")]
#guard integerListCases.all fun (input, expected) =>
  charlist (Erlang.erlang.«integer_to_list/1» input) == expected

private meta def iolistSizeCases : List (Term × String) := [
  ((bits [1,2] 0), "2"),
  ((codes [1] (.cons (bits [2,3] 0) (bits [4] 0))), "4"),
  ((codes [1] (.integer (2))), "badarg"),
  ((bits [32] 3), "badarg"),
  ((.cons (bits [32] 3) .nil), "badarg"),
  ((.integer (256)), "badarg"),
  ((codes [256] .nil), "badarg"),
  ((codes [-1] .nil), "badarg"),
  ((.atom "a"), "badarg"),
  (.nil, "0"),
  ((.cons .nil (.cons (.cons .nil .nil) .nil)), "0"),
  ((.cons (codes [1] (.cons (codes [2] .nil) .nil)) (.cons (bits [] 0) (bits [3,4,5] 0))), "5"),
  ((.cons (.atom "a") .nil), "badarg")]
#guard iolistSizeCases.all fun (input, expected) =>
  erlang (Erlang.erlang.«iolist_size/1» input) == expected

private meta def bitstringListCases : List (Term × String) := [
  ((.cons (bits [32] 3) (codes [1] (.cons (.cons (bits [16] 5) .nil) (bits [192] 2)))), "<<32,34,3:2>>"),
  ((bits [32] 3), "badarg"),
  ((codes [1] (.integer (2))), "badarg"),
  ((codes [256] .nil), "badarg"),
  (.nil, "<<>>"),
  ((.atom "a"), "badarg"),
  ((.cons (bits [] 0) (bits [128] 1)), "<<1:1>>"),
  ((codes [1] (bits [] 0)), "<<1>>"),
  ((.cons (bits [128] 1) .nil), "<<1:1>>"),
  ((.cons (.cons (bits [128] 1) .nil) .nil), "<<1:1>>"),
  ((.cons (bits [128] 1) (.cons (bits [2] 7) .nil)), "<<129>>"),
  ((codes [1,2,3] .nil), "<<1,2,3>>"),
  ((codes [-1] .nil), "badarg"),
  ((.cons .nil (.cons (bits [160] 3) (.cons (.cons (.cons (bits [128] 2) .nil) .nil) .nil))), "<<22:5>>"),
  ((.cons (.atom "a") .nil), "badarg")]
#guard bitstringListCases.all fun (input, expected) =>
  erlang (Erlang.erlang.«list_to_bitstring/1» input) == expected

/-- Decimal text produced by `integer_to_binary/1` reads back as the same integer. -/
theorem integer_binary_round_trip (n : Int) :
    (Erlang.erlang.«integer_to_binary/1» (.integer n) >>= Erlang.erlang.«binary_to_integer/1») =
      .ok (.integer n) :=
  Erlang.erlang.binary_to_integer_integer_to_binary n

/-- Shortest float text produced by `float_to_binary/2` reads back as the same float. -/
theorem float_binary_round_trip (value : Lynx.Term.FiniteFloat) :
    (Erlang.erlang.«float_to_binary/2» (.float value) (.cons (.atom "short") .nil) >>=
        Erlang.erlang.«binary_to_float/1») = .ok (.float value) :=
  Erlang.erlang.binary_to_float_float_to_binary value

/-- The part spanning a whole binary is the binary itself. -/
theorem binary_part_of_whole :
    Erlang.erlang.«binary_part/3» (.bitstring ⟨#[1, 2]⟩ 0) (.integer 0) (.integer 2) =
      .ok (.bitstring ⟨#[1, 2]⟩ 0) :=
  Erlang.erlang.binary_part_whole ⟨#[1, 2]⟩

end LynxTest.Modules.Conversions

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Conversions
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.erlang.Conversions
