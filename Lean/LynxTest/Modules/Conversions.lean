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
  | .error .exhausted => "exhausted"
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

-- Float syntax, overflow to `badarg`, underflow, and rounding at the subnormal midpoint and
-- at the overflow midpoint `2 ^ 1024 - 2 ^ 970`, whose tie rounds to `2 ^ 1024`, as Erlang/OTP 29
-- reads them.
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
  ("1.797693134862316e308", "badarg"),
  ("1.7976931348623158079e308", "1.7976931348623157e308"),
  ("1.797693134862315808e308", "badarg"),
  ("-1.797693134862315808e308", "badarg"),
  ("179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791.0", "1.7976931348623157e308"),
  ("179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.0", "badarg"),
  ("-179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792.0", "badarg"),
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

-- The last format selector wins, `compact` selects none, and a precision must be
-- a small integer. Formats other than `short` exhaust,
-- where OTP gives `1.00` for `[short, {decimals, 2}]` and
-- `1.00000000000000000000e+00` for `[]` and `[compact]`.
private meta def shortOptionCases : List (Term × String) :=
  let short := Term.atom "short"
  let compact := Term.atom "compact"
  let decimals (digits : Int) := Term.tuple #[.atom "decimals", .integer digits]
  let scientific (digits : Int) := Term.tuple #[.atom "scientific", .integer digits]
  [(Term.list [short], "1.0"),
  (Term.list [short, compact], "1.0"),
  (Term.list [compact, short], "1.0"),
  (Term.list [short, short], "1.0"),
  (Term.list [decimals 254, short], "1.0"),
  (Term.list [scientific (-1), short], "1.0"),
  (Term.list [decimals (2 ^ 59 - 1), short], "1.0"),
  (Term.list [decimals (-2 ^ 59), short], "1.0"),
  (Term.list [decimals (2 ^ 59), short], "badarg"),
  (Term.list [scientific (-2 ^ 59 - 1), short], "badarg"),
  (Term.list [.tuple #[.atom "decimals", .float ⟨false, 1023, 0⟩], short], "badarg"),
  (Term.list [.tuple #[.atom "foo", .integer 1], short], "badarg"),
  (Term.list [.tuple #[.atom "decimals", .integer 1, .integer 2], short], "badarg"),
  (Term.list [.atom "foo", short], "badarg"),
  (.cons short compact, "badarg"),
  (short, "badarg"),
  (Term.list [short, decimals 2], "exhausted"),
  (Term.list [scientific 3], "exhausted"),
  (.nil, "exhausted"),
  (Term.list [compact], "exhausted")]
#guard shortOptionCases.all fun (options, expected) =>
  rendered (Erlang.erlang.«float_to_binary/2» (.float ⟨false, 1023, 0⟩) options) == expected
#guard rendered (Erlang.erlang.«float_to_binary/2» (.integer 1) (Term.list [.atom "short"])) ==
  "badarg"

-- Expected values from `erlang:binary_to_list/1` on OTP 29.
theorem binary_to_list_bytes :
    Erlang.erlang.«binary_to_list/1»
        (.bitstring ⟨#[0, 255, 128, 65]⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok (Term.list [.integer 0, .integer 255, .integer 128, .integer 65]) ∧
    Erlang.erlang.«binary_to_list/1» (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok .nil ∧
    Erlang.erlang.«binary_to_list/1» (Term.Bitstring.ofBits [true]) =
      .error (.error (.atom "badarg")) ∧
    Erlang.erlang.«binary_to_list/1» (Term.Bitstring.ofBits (List.replicate 9 true)) =
      .error (.error (.atom "badarg")) ∧
    Erlang.erlang.«binary_to_list/1» (Term.list [.integer 1]) =
      .error (.error (.atom "badarg")) ∧
    Erlang.erlang.«binary_to_list/1» (.atom "abc") = .error (.error (.atom "badarg")) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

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

private abbrev convertTime (time : Int) (fromUnit toUnit : Term) :=
  Erlang.erlang.«convert_time_unit/3» (.integer time) fromUnit toUnit

private abbrev timeBadarg : Except Exception Term := .error (.error (.atom "badarg"))

-- Expected values from `erlang:convert_time_unit/3` on OTP 29.
theorem convert_time_unit_values :
    convertTime 5 (.atom "second") (.atom "millisecond") = .ok (.integer 5000) ∧
    convertTime 1 (.atom "microsecond") (.atom "nanosecond") = .ok (.integer 1000) ∧
    convertTime 1999 (.atom "millisecond") (.atom "second") = .ok (.integer 1) ∧
    convertTime (-1) (.atom "microsecond") (.atom "second") = .ok (.integer (-1)) ∧
    convertTime (-1000) (.atom "millisecond") (.atom "second") = .ok (.integer (-1)) ∧
    convertTime (-1001) (.atom "millisecond") (.atom "second") = .ok (.integer (-2)) ∧
    convertTime (-10) (.integer 3) (.integer 7) = .ok (.integer (-24)) ∧
    convertTime 1 (.atom "seconds") (.atom "milli_seconds") = .ok (.integer 1000) ∧
    convertTime 1 (.atom "nano_seconds") (.atom "micro_seconds") = .ok (.integer 0) ∧
    convertTime (2 ^ 64 + 5) (.atom "second") (.atom "nanosecond") =
      .ok (.integer 18446744073709551621000000000) ∧
    convertTime (-(2 ^ 64) - 5) (.atom "nanosecond") (.atom "second") =
      .ok (.integer (-18446744074)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A unit that is not one, or a time that is not an integer, raises badarg
-- whatever the other operand is, `native` included.
theorem convert_time_unit_badarg :
    convertTime 1 (.atom "foo") (.atom "second") = timeBadarg ∧
    convertTime 1 (.atom "second") (.integer 0) = timeBadarg ∧
    convertTime 1 (.integer (-1)) (.atom "second") = timeBadarg ∧
    convertTime 1 (.float ⟨false, 1023, 0⟩) (.atom "second") = timeBadarg ∧
    convertTime 0 (.atom "native") (.tuple #[]) = timeBadarg ∧
    convertTime 1 (.atom "native") (.atom "foo") = timeBadarg ∧
    Erlang.erlang.«convert_time_unit/3» (.float ⟨false, 1023, 0⟩) (.atom "second")
      (.atom "second") = timeBadarg ∧
    Erlang.erlang.«convert_time_unit/3» (.atom "foo") (.atom "native") (.atom "native") =
      timeBadarg := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The platform decides the rates of `native` and `perf_counter`: a conversion
-- with them returns only where they cancel.
theorem convert_time_unit_platform :
    convertTime 0 (.atom "native") (.atom "second") = .ok (.integer 0) ∧
    convertTime (-7) (.atom "native") (.atom "native") = .ok (.integer (-7)) ∧
    convertTime 7 (.atom "perf_counter") (.atom "perf_counter") = .ok (.integer 7) ∧
    convertTime 1 (.atom "native") (.atom "second") =
      .error (Exception.exhaustedBy "the native and perf_counter time units are not modeled") ∧
    convertTime 1 (.atom "native") (.atom "perf_counter") =
      .error (Exception.exhaustedBy "the native and perf_counter time units are not modeled") := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! `list_to_integer/1`, `binary_to_integer/1`, `binary_to_integer/2`, `integer_to_binary/2`,
`iolist_size/1`, `list_to_bitstring/1` and `list_to_binary/1`, checked against Erlang/OTP
29.1.2 on a 64-bit system, except for two OTP bugs where the cases expect `badarg`: OTP
accepts a sign at the start of each segment after the first of a long number, which
holds 17 bytes in base 10 (erlang/otp#11946, fixed by erlang/otp#12225), and
`list_to_integer/1` reads the low byte of each small integer, so `[305]` reads as `1`
(erlang/otp#12340). -/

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

private meta def binaryIntegerBaseCases : List ((Term × Term) × String) := [
  ((binary "3FF", .integer 16), "1023"),
  ((binary "-3fF", .integer 16), "-1023"),
  ((binary "+101", .integer 2), "5"),
  ((binary "102", .integer 2), "badarg"),
  ((binary "zZ", .integer 36), "1295"),
  ((binary "Z", .integer 35), "badarg"),
  ((binary "g", .integer 16), "badarg"),
  ((binary "G", .integer 17), "16"),
  ((binary ":", .integer 11), "badarg"),
  ((binary "@", .integer 11), "badarg"),
  ((binary "[", .integer 36), "badarg"),
  ((binary "`", .integer 36), "badarg"),
  ((binary "{", .integer 36), "badarg"),
  ((binary "", .integer 10), "badarg"),
  ((binary "-", .integer 16), "badarg"),
  ((binary "-0", .integer 8), "0"),
  ((binary "000", .integer 3), "0"),
  ((binary "+-1", .integer 10), "badarg"),
  ((binary " 1", .integer 10), "badarg"),
  ((binary "0x10", .integer 16), "badarg"),
  ((binary "111111111111111111111111111111111111111111111111111111111111", .integer 2),
    "1152921504606846975"),
  ((binary "-zzzzzzzzzzzz", .integer 36), "-4738381338321616895"),
  ((binary "0000000000000000000000000000000000000000000000000001", .integer 7), "1"),
  ((binary "123456789abcdefABCDEF0123456789", .integer 16), "1512366075204170941347410564067190665"),
  ((binary "123456789abcdef0123+456789abcdef0", .integer 16), "badarg"),
  ((binary "10", .integer 1), "badarg"),
  ((binary "10", .integer 37), "badarg"),
  ((binary "10", .integer 18446744073709551616), "badarg"),
  ((binary "10", .atom "a"), "badarg"),
  ((bits [49, 32] 3, .integer 10), "badarg"),
  ((codes [49, 50] .nil, .integer 10), "badarg"),
  ((.integer 12, .integer 10), "badarg")]
#guard binaryIntegerBaseCases.all fun ((input, base), expected) =>
  erlang (Erlang.erlang.«binary_to_integer/2» input base) == expected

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

-- Unlike `iolist_to_binary/1`, a binary is a valid tail but not a valid argument.
private meta def listBinaryCases : List (Term × String) := [
  (.nil, "<<>>"),
  ((codes [65] (.cons (codes [66] .nil) (.cons (bits [67] 0) .nil))), "<<65,66,67>>"),
  ((codes [65] (bits [66] 0)), "<<65,66>>"),
  ((.cons (bits [65] 0) .nil), "<<65>>"),
  ((codes [1180591620717411303424] .nil), "badarg"),
  ((codes [1] (bits [128] 1)), "badarg"),
  ((bits [65] 0), "badarg"),
  ((bits [] 0), "badarg"),
  ((bits [32] 3), "badarg"),
  ((.atom "a"), "badarg"),
  ((.integer (65)), "badarg")]
#guard listBinaryCases.all fun (input, expected) =>
  erlang (Erlang.erlang.«list_to_binary/1» input) == expected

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

/-- The digits of the largest finite float convert, and `1.797693134862316e308`, the next
shortest candidate above it, overflows: it lies past the midpoint between that float and
`2 ^ 1024`. -/
theorem largest_float_digits :
    (Lynx.Term.FiniteFloat.ofScientific false 17976931348623157 292).isSome ∧
      Lynx.Term.FiniteFloat.ofScientific false 1797693134862316 293 = none := by
  refine ⟨Lynx.Term.FiniteFloat.ofScientific_isSome _ _ _ (by decide +kernel), ?_⟩
  cases h : Lynx.Term.FiniteFloat.ofScientific false 1797693134862316 293 with
  | none => rfl
  | some _ => exact absurd (Lynx.Term.FiniteFloat.ofScientific_lt h) (by decide +kernel)

/-- The part spanning a whole binary is the binary itself. -/
theorem binary_part_of_whole :
    Erlang.erlang.«binary_part/3» (.bitstring ⟨#[1, 2]⟩ 0) (.integer 0) (.integer 2) =
      .ok (.bitstring ⟨#[1, 2]⟩ 0) :=
  Erlang.erlang.binary_part_whole ⟨#[1, 2]⟩

/-! `integer_to_list/1`, `integer_to_list/2` and `list_to_integer/2`, checked against
Erlang/OTP 29 on a 64-bit system, across every base, at the digits each base
reads into a small integer and past them, except where OTP reads the low byte of
each small integer (erlang/otp#12340) and accepts a sign inside a long number
(erlang/otp#11946, fixed by erlang/otp#12225), where the cases expect `badarg`. -/

-- Results as Erlang prints them with `~w`: integers, and proper lists of them.
private meta def erlangTerm (term : Term) : String :=
  match term with
  | .integer value => toString value
  | _ => match Term.properList? term with
    | some elements => "[" ++ ",".intercalate (elements.map fun
        | .integer value => toString value
        | _ => "?") ++ "]"
    | none => "?"

private meta def integerTextCases : List (Except Exception Term × String) := [
  (Erlang.erlang.«list_to_integer/2» (codes [49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,43,50,50,50,50,50,50,50,50,50,50,50,50,50] .nil) (.integer 16), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (codes [49,50,51,52,53,54,55,56,57,48,65,66,67,68,69,70,43,49] .nil) (.integer 16), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (codes [45,49,50,51,52,53,54,55,56,57,48,97,98,99,100,101,102,48] .nil) (.integer 16), "-20988295476718395120"),
  (Erlang.erlang.«integer_to_list/1» (.integer (0)), "[48]"),
  (Erlang.erlang.«integer_to_list/1» (.integer (-12404900082)), "[45,49,50,52,48,52,57,48,48,48,56,50]"),
  (Erlang.erlang.«integer_to_list/1» (.integer (9169220842622302871834)), "[57,49,54,57,50,50,48,56,52,50,54,50,50,51,48,50,56,55,49,56,51,52]"),
  (Erlang.erlang.«integer_to_list/2» (.integer (-1)) (.integer (3)), "[45,49]"),
  (Erlang.erlang.«integer_to_list/2» (.integer (10)) (.integer (35)), "[65]"),
  (Erlang.erlang.«integer_to_list/2» (.integer (255)) (.integer (8)), "[51,55,55]"),
  (Erlang.erlang.«integer_to_list/2» (.integer (2147483648)) (.integer (36)), "[90,73,75,48,90,75]"),
  (Erlang.erlang.«integer_to_list/2» (.integer (9223372036854775807)) (.integer (10)), "[57,50,50,51,51,55,50,48,51,54,56,53,52,55,55,53,56,48,55]"),
  (Erlang.erlang.«integer_to_list/2» (.integer (1000000000000000000)) (.integer (2)), "[49,49,48,49,49,49,49,48,48,48,48,48,49,48,49,49,48,49,49,48,49,48,49,49,48,48,49,49,49,48,49,48,48,49,49,49,48,49,49,48,48,49,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48,48]"),
  (Erlang.erlang.«integer_to_list/2» (.integer (-10000000000000000000000000000000000000000)) (.integer (16)), "[45,49,68,54,51,50,57,70,49,67,51,53,67,65,52,66,70,65,66,66,57,70,53,54,49,48,48,48,48,48,48,48,48,48,48]"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (51)) (.cons (.integer (70)) (.cons (.integer (70)) .nil))) (.integer (16)), "1023"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (51)) (.cons (.integer (70)) (.cons (.integer (70)) .nil)))) (.integer (16)), "1023"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (51)) (.cons (.integer (102)) (.cons (.integer (102)) .nil))) (.integer (16)), "1023"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (51)) (.cons (.integer (70)) (.cons (.integer (70)) .nil)))) (.integer (16)), "-1023"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (66)) (.cons (.integer (97)) (.cons (.integer (115)) (.cons (.integer (101)) (.cons (.integer (51)) (.cons (.integer (54)) (.cons (.integer (73)) (.cons (.integer (115)) (.cons (.integer (70)) (.cons (.integer (117)) (.cons (.integer (110)) .nil))))))))))) (.integer (36)), "41313437507787071"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (50)) .nil))) (.integer (2)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» .nil (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) .nil) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) .nil) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) .nil)) (.integer (10)), "0"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) .nil) (.integer (2)), "0"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (55)) .nil))) (.integer (8)), "7"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (122)) .nil) (.integer (36)), "35"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (90)) .nil) (.integer (35)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (90)) (.cons (.integer (122)) .nil)) (.integer (36)), "1295"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (32)) .nil)) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (32)) (.cons (.integer (49)) .nil)) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (45)) (.cons (.integer (49)) .nil))) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (48)) .nil)) (.integer (16)), "0"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (103)) .nil) (.integer (16)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (71)) .nil) (.integer (17)), "16"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (48)) .nil)) (.integer (1)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (48)) .nil)) (.integer (37)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (48)) .nil)) (.integer (0)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.integer (2)), "300275371599866780"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.integer (2)), "-275351212182654753807836"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) .nil))))))))))))))))))))))))))))))))))))))) (.integer (3)), "689942632182138936"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (52)) .nil))))))))))))))))))))))))))))) (.integer (4)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (49)) .nil)))))))))))))))))))))))))))))))))))) (.integer (4)), "3687403309850142301"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (51)) (bits [48] 0)))))))))))))))))))))))))) (.integer (5)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (bits [49] 0) .nil)))))))))))))))))))))))))))))))))))))))))))))) (.integer (5)), "91204297200857052710681346387581"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (52)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (53)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.atom "x")))))))))))))))))))))))) (.integer (6)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (53)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (52)) (.cons (.integer (54)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (53)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (54)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (48)) .nil))))))))))))))))))))) (.integer (7)), "423782963990518454"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (52)) (.cons (.integer (54)) (.cons (.integer (48)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (53)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (52)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (53)) (.cons (.integer (48)) (.cons (.integer (53)) .nil)))))))))))))))))))))))))))))))))))))))))) (.integer (7)), "-30999522646266661453719284176329438"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (53)) (.cons (.integer (53)) (.cons (.integer (53)) (.cons (.integer (49)) (.cons (.integer (52)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (52)) (.cons (.integer (53)) (.cons (.integer (54)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (54)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (49)) .nil))))))))))))))))))))) (.integer (8)), "192993029077974145"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (54)) (.cons (.integer (49)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (53)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (56)) (.cons (.integer (53)) (.cons (.integer (56)) (.cons (.integer (52)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (57)) .nil)))))))))))))))))) (.integer (9)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (53)) (.cons (.integer (53)) (.cons (.integer (54)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (55)) (.cons (.integer (55)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (56)) (.cons (.integer (55)) (.cons (.integer (50)) (.cons (.integer (53)) .nil))))))))))))))))))))))))) (.integer (9)), "4096344856541443331"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (56)) (.cons (.integer (50)) (.cons (.integer (54)) (.cons (.integer (57)) (.cons (.integer (57)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (53)) (.cons (.integer (57)) (.cons (.integer (52)) (.cons (.integer (57)) (.cons (.integer (57)) (.cons (.integer (54)) (.cons (.integer (53)) (.cons (.integer (55)) (.cons (.integer (50)) (.cons (.integer (52)) (bits [48] 0)))))))))))))))))) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (53)) (.cons (.integer (49)) (.cons (.integer (53)) (.cons (.integer (56)) (.cons (.integer (53)) (.cons (.integer (57)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (53)) (.cons (.integer (51)) (.cons (.integer (55)) (.cons (.integer (48)) (.cons (.integer (57)) (.cons (.integer (55)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (55)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (52)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (56)) (.cons (.integer (52)) (.cons (.integer (54)) (.cons (.integer (50)) (.cons (.integer (57)) (.cons (.integer (52)) (.cons (.integer (56)) (.cons (.integer (52)) (.cons (.integer (55)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (53)) (.cons (.integer (50)) (.cons (bits [49] 0) .nil)))))))))))))))))))))))))))))))))))))) (.integer (10)), "51585910345370971071142284629484700521"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (54)) (.cons (.integer (49)) (.cons (.integer (55)) (.cons (.integer (53)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (56)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (97)) (.cons (.integer (52)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (54)) (.cons (.integer (55)) (.atom "x"))))))))))))))))))) (.integer (11)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (57)) (.cons (.integer (57)) (.cons (.integer (55)) (.cons (.integer (51)) (.cons (.integer (57)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (66)) (.cons (.integer (53)) (.cons (.integer (48)) (.cons (.integer (55)) (.cons (.integer (50)) (.cons (.integer (54)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (97)) .nil)))))))))))))))) (.integer (12)), "151000868556644314"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (97)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (57)) (.cons (.integer (56)) (.cons (.integer (52)) (.cons (.integer (66)) (.cons (.integer (57)) (.cons (.integer (66)) (.cons (.integer (54)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (65)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (57)) (.cons (.integer (48)) (.cons (.integer (66)) (.cons (.integer (48)) (.cons (.integer (54)) (.cons (.integer (98)) (.cons (.integer (56)) (.cons (.integer (53)) (.cons (.integer (65)) (.cons (.integer (65)) (.cons (.integer (55)) (.cons (.integer (56)) (.cons (.integer (97)) (.cons (.integer (53)) (.cons (.integer (55)) (.cons (.integer (57)) (.cons (.integer (48)) (.cons (.integer (55)) (.cons (.integer (66)) (.cons (.integer (97)) (.cons (.integer (55)) .nil))))))))))))))))))))))))))))))))))))) (.integer (12)), "-592230399312948223655296475198342631919"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (67)) (.cons (.integer (53)) (.cons (.integer (48)) (.cons (.integer (66)) (.cons (.integer (55)) (.cons (.integer (54)) (.cons (.integer (53)) (.cons (.integer (48)) (.cons (.integer (66)) (.cons (.integer (67)) (.cons (.integer (52)) (.cons (.integer (54)) (.cons (.integer (54)) (.cons (.integer (65)) (.cons (.integer (57)) (.cons (.integer (99)) .nil))))))))))))))))) (.integer (13)), "634187303079965972"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (54)) (.cons (.integer (98)) (.cons (.integer (55)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (54)) (.cons (.integer (100)) (.cons (.integer (97)) (.cons (.integer (49)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (100)) (.cons (.integer (101)) .nil))))))))))))))) (.integer (14)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (55)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (55)) (.cons (.integer (52)) (.cons (.integer (100)) (.cons (.integer (52)) (.cons (.integer (57)) (.cons (.integer (57)) (.cons (.integer (56)) (.cons (.integer (67)) (.cons (.integer (49)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (55)) (.cons (.integer (52)) (.cons (.integer (99)) .nil)))))))))))))))))))))) (.integer (14)), "15440414261294034976"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (67)) (.cons (.integer (99)) (.cons (.integer (55)) (.cons (.integer (57)) (.cons (.integer (69)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (53)) (.cons (.integer (69)) (.cons (.integer (54)) (.cons (.integer (99)) (.cons (.integer (54)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (99)) (bits [48] 0)))))))))))))))) (.integer (15)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (65)) (.cons (.integer (68)) (.cons (.integer (99)) (.cons (.integer (53)) (.cons (.integer (97)) (.cons (.integer (57)) (.cons (.integer (101)) (.cons (.integer (68)) (.cons (.integer (54)) (.cons (.integer (99)) (.cons (.integer (52)) (.cons (.integer (48)) (.cons (.integer (52)) (.cons (.integer (55)) (.cons (.integer (57)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (101)) (.cons (.integer (99)) (.cons (.integer (55)) (.cons (.integer (54)) (.cons (.integer (54)) (.cons (.integer (57)) (.cons (.integer (52)) (.cons (.integer (55)) (.cons (.integer (50)) (.cons (.integer (53)) (.cons (.integer (56)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (53)) (.cons (.integer (54)) (.cons (.integer (100)) (.cons (.integer (55)) (.cons (.integer (57)) (.cons (bits [49] 0) .nil)))))))))))))))))))))))))))))))))))) (.integer (15)), "1590318088600305553781327594040100630849336"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (70)) (.cons (.integer (49)) (.cons (.integer (66)) (.cons (.integer (52)) (.cons (.integer (54)) (.cons (.integer (49)) (.cons (.integer (53)) (.cons (.integer (57)) (.cons (.integer (53)) (.cons (.integer (57)) (.cons (.integer (49)) (.cons (.integer (57)) (.cons (.integer (99)) (.cons (.integer (98)) (.cons (.integer (53)) (.atom "x")))))))))))))))) (.integer (16)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (66)) (.cons (.integer (65)) (.cons (.integer (56)) (.cons (.integer (50)) (.cons (.integer (70)) (.cons (.integer (52)) (.cons (.integer (100)) (.cons (.integer (69)) (.cons (.integer (69)) (.cons (.integer (54)) (.cons (.integer (97)) (.cons (.integer (54)) (.cons (.integer (51)) .nil)))))))))))))) (.integer (17)), "16672613345050693"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (69)) (.cons (.integer (102)) (.cons (.integer (54)) (.cons (.integer (48)) (.cons (.integer (55)) (.cons (.integer (54)) (.cons (.integer (98)) (.cons (.integer (99)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (52)) (.cons (.integer (54)) (.cons (.integer (69)) (.cons (.integer (69)) (.cons (.integer (69)) (.cons (.integer (50)) (.cons (.integer (49)) (.cons (.integer (102)) (.cons (.integer (53)) (.cons (.integer (67)) (.cons (.integer (55)) (.cons (.integer (102)) (.cons (.integer (102)) (.cons (.integer (52)) (.cons (.integer (51)) (.cons (.integer (102)) (.cons (.integer (67)) (.cons (.integer (50)) (.cons (.integer (55)) (.cons (.integer (55)) (.cons (.integer (48)) (.cons (.integer (67)) (.cons (.integer (55)) (.cons (.integer (49)) .nil))))))))))))))))))))))))))))))))))) (.integer (17)), "-599920930405441637189463536447551649083343"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (48)) (.cons (.integer (52)) (.cons (.integer (100)) (.cons (.integer (49)) (.cons (.integer (53)) (.cons (.integer (57)) (.cons (.integer (101)) (.cons (.integer (56)) (.cons (.integer (52)) (.cons (.integer (56)) (.cons (.integer (57)) (.cons (.integer (66)) (.cons (.integer (48)) (.cons (.integer (65)) (.cons (.integer (99)) .nil)))))))))))))))) (.integer (18)), "98414732730433512"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (56)) (.cons (.integer (52)) (.cons (.integer (66)) (.cons (.integer (98)) (.cons (.integer (72)) (.cons (.integer (53)) (.cons (.integer (52)) (.cons (.integer (66)) (.cons (.integer (56)) (.cons (.integer (66)) (.cons (.integer (66)) (.cons (.integer (53)) (.cons (.integer (106)) .nil))))))))))))) (.integer (19)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (98)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (70)) (.cons (.integer (70)) (.cons (.integer (56)) (.cons (.integer (53)) (.cons (.integer (71)) (.cons (.integer (48)) (.cons (.integer (103)) (.cons (.integer (48)) (.cons (.integer (102)) (.cons (.integer (49)) (.cons (.integer (72)) (.cons (.integer (55)) .nil)))))))))))))))))))) (.integer (19)), "8881661455931844653"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (71)) (.cons (.integer (104)) (.cons (.integer (54)) (.cons (.integer (68)) (.cons (.integer (50)) (.cons (.integer (105)) (.cons (.integer (56)) (.cons (.integer (105)) (.cons (.integer (99)) (.cons (.integer (53)) (.cons (.integer (56)) (.cons (.integer (55)) (.cons (.integer (100)) (bits [48] 0)))))))))))))) (.integer (20)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (104)) (.cons (.integer (56)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (48)) (.cons (.integer (53)) (.cons (.integer (50)) (.cons (.integer (55)) (.cons (.integer (48)) (.cons (.integer (53)) (.cons (.integer (55)) (.cons (.integer (53)) (.cons (.integer (56)) (.cons (.integer (55)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (50)) (.cons (.integer (54)) (.cons (.integer (52)) (.cons (.integer (70)) (.cons (.integer (65)) (.cons (.integer (50)) (.cons (.integer (103)) (.cons (.integer (66)) (.cons (.integer (65)) (.cons (.integer (57)) (.cons (.integer (100)) (.cons (.integer (102)) (.cons (.integer (56)) (.cons (.integer (65)) (.cons (.integer (49)) (.cons (bits [49] 0) .nil)))))))))))))))))))))))))))))))))) (.integer (20)), "149467023121722446132059908077596967020068021"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (70)) (.cons (.integer (103)) (.cons (.integer (57)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (50)) (.cons (.integer (106)) (.cons (.integer (99)) (.cons (.integer (68)) (.cons (.integer (70)) (.cons (.integer (50)) (.cons (.integer (56)) (.cons (.integer (103)) (.cons (.integer (55)) (.atom "x"))))))))))))))) (.integer (21)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (104)) (.cons (.integer (101)) (.cons (.integer (65)) (.cons (.integer (70)) (.cons (.integer (101)) (.cons (.integer (54)) (.cons (.integer (65)) (.cons (.integer (98)) (.cons (.integer (55)) (.cons (.integer (50)) (.cons (.integer (51)) (.cons (.integer (51)) (.cons (.integer (97)) .nil))))))))))))) (.integer (22)), "226999993634304824"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (53)) (.cons (.integer (53)) (.cons (.integer (48)) (.cons (.integer (107)) (.cons (.integer (104)) (.cons (.integer (51)) (.cons (.integer (73)) (.cons (.integer (98)) (.cons (.integer (49)) (.cons (.integer (49)) (.cons (.integer (54)) (.cons (.integer (71)) (.cons (.integer (48)) (.cons (.integer (103)) (.cons (.integer (54)) (.cons (.integer (103)) (.cons (.integer (69)) (.cons (.integer (52)) (.cons (.integer (104)) (.cons (.integer (54)) (.cons (.integer (52)) (.cons (.integer (52)) (.cons (.integer (107)) (.cons (.integer (69)) (.cons (.integer (48)) (.cons (.integer (100)) (.cons (.integer (52)) (.cons (.integer (106)) (.cons (.integer (56)) (.cons (.integer (74)) (.cons (.integer (56)) (.cons (.integer (55)) (.cons (.integer (68)) .nil)))))))))))))))))))))))))))))))))) (.integer (22)), "-47420164853371960260828169608326334724382511"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (102)) (.cons (.integer (66)) (.cons (.integer (103)) (.cons (.integer (107)) (.cons (.integer (109)) (.cons (.integer (76)) (.cons (.integer (67)) (.cons (.integer (100)) (.cons (.integer (74)) (.cons (.integer (57)) (.cons (.integer (53)) (.cons (.integer (104)) (.cons (.integer (107)) (.cons (.integer (76)) .nil))))))))))))))) (.integer (23)), "7817721096946624491"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (105)) (.cons (.integer (48)) (.cons (.integer (101)) (.cons (.integer (101)) (.cons (.integer (48)) (.cons (.integer (74)) (.cons (.integer (75)) (.cons (.integer (97)) (.cons (.integer (76)) (.cons (.integer (99)) (.cons (.integer (103)) (.cons (.integer (111)) .nil)))))))))))) (.integer (24)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (105)) (.cons (.integer (52)) (.cons (.integer (51)) (.cons (.integer (99)) (.cons (.integer (56)) (.cons (.integer (51)) (.cons (.integer (74)) (.cons (.integer (68)) (.cons (.integer (101)) (.cons (.integer (110)) (.cons (.integer (56)) (.cons (.integer (50)) (.cons (.integer (110)) (.cons (.integer (101)) .nil))))))))))))))))))) (.integer (24)), "15928218920554538678"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (98)) (.cons (.integer (51)) (.cons (.integer (72)) (.cons (.integer (102)) (.cons (.integer (111)) (.cons (.integer (73)) (.cons (.integer (97)) (.cons (.integer (53)) (.cons (.integer (65)) (.cons (.integer (51)) (.cons (.integer (66)) (.cons (.integer (67)) (bits [48] 0))))))))))))) (.integer (25)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (54)) (.cons (.integer (51)) (.cons (.integer (56)) (.cons (.integer (73)) (.cons (.integer (110)) (.cons (.integer (71)) (.cons (.integer (65)) (.cons (.integer (76)) (.cons (.integer (67)) (.cons (.integer (99)) (.cons (.integer (109)) (.cons (.integer (48)) (.cons (.integer (50)) (.cons (.integer (106)) (.cons (.integer (109)) (.cons (.integer (68)) (.cons (.integer (51)) (.cons (.integer (78)) (.cons (.integer (56)) (.cons (.integer (71)) (.cons (.integer (52)) (.cons (.integer (100)) (.cons (.integer (66)) (.cons (.integer (108)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (68)) (.cons (.integer (74)) (.cons (.integer (104)) (.cons (.integer (75)) (.cons (.integer (99)) (.cons (bits [49] 0) .nil))))))))))))))))))))))))))))))))) (.integer (25)), "3325254873365378241906383396955665588757700301"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (76)) (.cons (.integer (101)) (.cons (.integer (50)) (.cons (.integer (55)) (.cons (.integer (69)) (.cons (.integer (48)) (.cons (.integer (77)) (.cons (.integer (55)) (.cons (.integer (108)) (.cons (.integer (67)) (.cons (.integer (51)) (.cons (.integer (54)) (.cons (.integer (100)) (.atom "x")))))))))))))) (.integer (26)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (78)) (.cons (.integer (69)) (.cons (.integer (98)) (.cons (.integer (109)) (.cons (.integer (57)) (.cons (.integer (101)) (.cons (.integer (98)) (.cons (.integer (50)) (.cons (.integer (79)) (.cons (.integer (66)) (.cons (.integer (78)) (.cons (.integer (107)) .nil)))))))))))) (.integer (27)), "130831063628687138"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (111)) (.cons (.integer (97)) (.cons (.integer (97)) (.cons (.integer (52)) (.cons (.integer (76)) (.cons (.integer (49)) (.cons (.integer (74)) (.cons (.integer (77)) (.cons (.integer (54)) (.cons (.integer (54)) (.cons (.integer (48)) (.cons (.integer (73)) (.cons (.integer (108)) (.cons (.integer (73)) (.cons (.integer (106)) (.cons (.integer (55)) (.cons (.integer (57)) (.cons (.integer (51)) (.cons (.integer (54)) (.cons (.integer (77)) (.cons (.integer (55)) (.cons (.integer (55)) (.cons (.integer (102)) (.cons (.integer (73)) (.cons (.integer (79)) (.cons (.integer (73)) (.cons (.integer (97)) (.cons (.integer (51)) (.cons (.integer (49)) (.cons (.integer (105)) (.cons (.integer (65)) (.cons (.integer (103)) .nil))))))))))))))))))))))))))))))))) (.integer (27)), "-5746289837399079425291134936747285160084432701"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (97)) (.cons (.integer (76)) (.cons (.integer (114)) (.cons (.integer (51)) (.cons (.integer (65)) (.cons (.integer (53)) (.cons (.integer (100)) (.cons (.integer (48)) (.cons (.integer (98)) (.cons (.integer (55)) (.cons (.integer (67)) (.cons (.integer (48)) (.cons (.integer (53)) .nil)))))))))))))) (.integer (28)), "2504379249533794309"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (74)) (.cons (.integer (112)) (.cons (.integer (56)) (.cons (.integer (104)) (.cons (.integer (48)) (.cons (.integer (80)) (.cons (.integer (49)) (.cons (.integer (78)) (.cons (.integer (57)) (.cons (.integer (55)) (.cons (.integer (57)) (.cons (.integer (116)) .nil)))))))))))) (.integer (29)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (112)) (.cons (.integer (48)) (.cons (.integer (82)) (.cons (.integer (112)) (.cons (.integer (57)) (.cons (.integer (56)) (.cons (.integer (80)) (.cons (.integer (81)) (.cons (.integer (52)) (.cons (.integer (104)) (.cons (.integer (72)) (.cons (.integer (106)) (.cons (.integer (73)) (.cons (.integer (75)) .nil))))))))))))))))))) (.integer (29)), "256855784281563517220"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (50)) (.cons (.integer (74)) (.cons (.integer (112)) (.cons (.integer (103)) (.cons (.integer (110)) (.cons (.integer (69)) (.cons (.integer (76)) (.cons (.integer (68)) (.cons (.integer (105)) (.cons (.integer (111)) (.cons (.integer (103)) (.cons (.integer (113)) (bits [48] 0))))))))))))) (.integer (30)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (51)) (.cons (.integer (71)) (.cons (.integer (69)) (.cons (.integer (57)) (.cons (.integer (70)) (.cons (.integer (101)) (.cons (.integer (67)) (.cons (.integer (51)) (.cons (.integer (68)) (.cons (.integer (116)) (.cons (.integer (55)) (.cons (.integer (67)) (.cons (.integer (54)) (.cons (.integer (97)) (.cons (.integer (102)) (.cons (.integer (107)) (.cons (.integer (109)) (.cons (.integer (81)) (.cons (.integer (99)) (.cons (.integer (67)) (.cons (.integer (103)) (.cons (.integer (79)) (.cons (.integer (104)) (.cons (.integer (56)) (.cons (.integer (113)) (.cons (.integer (51)) (.cons (.integer (105)) (.cons (.integer (49)) (.cons (.integer (75)) (.cons (.integer (101)) (.cons (.integer (56)) (.cons (.integer (114)) (.cons (bits [49] 0) .nil))))))))))))))))))))))))))))))))) (.integer (30)), "657681584606774910551728590251021981731372886011"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (65)) (.cons (.integer (55)) (.cons (.integer (98)) (.cons (.integer (51)) (.cons (.integer (97)) (.cons (.integer (71)) (.cons (.integer (81)) (.cons (.integer (71)) (.cons (.integer (57)) (.cons (.integer (110)) (.cons (.integer (57)) (.cons (.integer (66)) (.atom "x"))))))))))))) (.integer (31)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (50)) (.cons (.integer (55)) (.cons (.integer (49)) (.cons (.integer (118)) (.cons (.integer (57)) (.cons (.integer (80)) (.cons (.integer (57)) (.cons (.integer (84)) (.cons (.integer (72)) (.cons (.integer (109)) (.cons (.integer (80)) .nil))))))))))) (.integer (32)), "2500265594767065"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (45)) (.cons (.integer (48)) (.cons (.integer (107)) (.cons (.integer (50)) (.cons (.integer (82)) (.cons (.integer (99)) (.cons (.integer (101)) (.cons (.integer (108)) (.cons (.integer (48)) (.cons (.integer (49)) (.cons (.integer (54)) (.cons (.integer (51)) (.cons (.integer (82)) (.cons (.integer (118)) (.cons (.integer (118)) (.cons (.integer (110)) (.cons (.integer (54)) (.cons (.integer (111)) (.cons (.integer (75)) (.cons (.integer (48)) (.cons (.integer (111)) (.cons (.integer (103)) (.cons (.integer (81)) (.cons (.integer (52)) (.cons (.integer (118)) (.cons (.integer (111)) (.cons (.integer (54)) (.cons (.integer (118)) (.cons (.integer (54)) (.cons (.integer (80)) (.cons (.integer (54)) (.cons (.integer (118)) .nil)))))))))))))))))))))))))))))))) (.integer (32)), "-896010373914208620320969577708050540037104863"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (43)) (.cons (.integer (57)) (.cons (.integer (79)) (.cons (.integer (56)) (.cons (.integer (106)) (.cons (.integer (50)) (.cons (.integer (55)) (.cons (.integer (84)) (.cons (.integer (119)) (.cons (.integer (57)) (.cons (.integer (86)) (.cons (.integer (55)) (.cons (.integer (100)) .nil))))))))))))) (.integer (33)), "492034963359245374"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (80)) (.cons (.integer (57)) (.cons (.integer (106)) (.cons (.integer (113)) (.cons (.integer (119)) (.cons (.integer (56)) (.cons (.integer (73)) (.cons (.integer (75)) (.cons (.integer (115)) (.cons (.integer (84)) (.cons (.integer (121)) .nil))))))))))) (.integer (34)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (48)) (.cons (.integer (68)) (.cons (.integer (102)) (.cons (.integer (118)) (.cons (.integer (74)) (.cons (.integer (83)) (.cons (.integer (81)) (.cons (.integer (52)) (.cons (.integer (50)) (.cons (.integer (52)) (.cons (.integer (66)) (.cons (.integer (100)) (.cons (.integer (53)) (.cons (.integer (111)) .nil)))))))))))))))))) (.integer (34)), "32141502249931537614"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (74)) (.cons (.integer (71)) (.cons (.integer (87)) (.cons (.integer (81)) (.cons (.integer (104)) (.cons (.integer (84)) (.cons (.integer (105)) (.cons (.integer (76)) (.cons (.integer (71)) (.cons (.integer (48)) (.cons (.integer (69)) (bits [48] 0)))))))))))) (.integer (35)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (98)) (.cons (.integer (54)) (.cons (.integer (88)) (.cons (.integer (57)) (.cons (.integer (79)) (.cons (.integer (56)) (.cons (.integer (74)) (.cons (.integer (100)) (.cons (.integer (76)) (.cons (.integer (117)) (.cons (.integer (53)) (.cons (.integer (117)) (.cons (.integer (76)) (.cons (.integer (112)) (.cons (.integer (68)) (.cons (.integer (77)) (.cons (.integer (49)) (.cons (.integer (118)) (.cons (.integer (118)) (.cons (.integer (67)) (.cons (.integer (99)) (.cons (.integer (121)) (.cons (.integer (119)) (.cons (.integer (55)) (.cons (.integer (116)) (.cons (.integer (101)) (.cons (.integer (54)) (.cons (.integer (76)) (.cons (.integer (57)) (.cons (.integer (54)) (.cons (.integer (99)) (.cons (bits [49] 0) .nil)))))))))))))))))))))))))))))))) (.integer (35)), "8227593984507275364444379616084528566578934866146"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (78)) (.cons (.integer (54)) (.cons (.integer (87)) (.cons (.integer (89)) (.cons (.integer (87)) (.cons (.integer (66)) (.cons (.integer (120)) (.cons (.integer (100)) (.cons (.integer (56)) (.cons (.integer (49)) (.cons (.integer (53)) (.cons (.integer (108)) (.atom "x"))))))))))))) (.integer (36)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (81)) (.cons (.integer (51)) (.cons (.integer (56)) (.cons (.integer (108)) (.cons (.integer (82)) (.cons (.integer (81)) (.cons (.integer (52)) (.cons (.integer (82)) (.cons (.integer (102)) (.cons (.integer (122)) (.cons (.integer (88)) (.cons (.integer (78)) (.cons (.integer (120)) (.cons (.integer (112)) (.cons (.integer (57)) (.cons (.integer (82)) (.cons (.integer (71)) (.cons (.integer (110)) (.cons (.integer (106)) (.cons (.integer (53)) (.cons (.integer (83)) (.cons (.integer (49)) (.cons (.integer (107)) (.cons (.integer (55)) (.cons (.integer (80)) (.cons (.integer (86)) (.cons (.integer (83)) (.cons (.integer (98)) (.cons (.integer (55)) (.cons (.integer (110)) (.cons (.integer (50)) (.atom "x")))))))))))))))))))))))))))))))) (.integer (36)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (305)) .nil) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (305)) .nil)) (.integer (10)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» .nil (.integer (16)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.atom "a") (.integer (16)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (bits [49] 0) (.integer (16)), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (70)) .nil)) (.atom "a"), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.cons (.integer (70)) .nil)) (.float ⟨false, 1023, 0⟩), "badarg"),
  (Erlang.erlang.«list_to_integer/2» (.cons (.integer (49)) (.integer (2))) (.integer (10)), "badarg")]
#guard integerTextCases.all fun (result, expected) =>
  (match result with
    | .ok term => erlangTerm term
    | .error (.error (.atom error)) => error
    | _ => "invalid") == expected

end LynxTest.Modules.Conversions

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Conversions
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.erlang.Conversions
