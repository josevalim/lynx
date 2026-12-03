module

import Lynx
public meta import LynxTest.ProofAudit

namespace LynxTest.Term.Bitstring.Matching

open Lynx

private def bits (term : Term) : List Bool :=
  match term with
  | .bitstring bytes last _ => Term.Bitstring.toBits bytes last
  | _ => []

private def empty : Term := .bitstring ⟨#[]⟩ 0 (by decide)

theorem binary_consumes_exact_width (input : List Bool) (width unit : Nat)
    (positive : 1 ≤ unit) (bounded : unit ≤ 256) (enough : width * unit ≤ input.length) :
    Term.Bitstring.matchBinary (Term.Bitstring.ofBits input) (.integer width) unit =
      some (Term.Bitstring.ofBits (input.take (width * unit)),
        Term.Bitstring.ofBits (input.drop (width * unit))) := by
  simp [Term.Bitstring.matchBinary_eq_bitwise, Term.Bitstring.ofBits, Term.Bitstring.pack_toBits,
    positive, bounded, enough]

theorem short_binary_input (input : List Bool) (width unit : Nat)
    (short : input.length < width * unit) :
    Term.Bitstring.matchBinary (Term.Bitstring.ofBits input) (.integer width) unit = none := by
  simp [Term.Bitstring.matchBinary_eq_bitwise, Term.Bitstring.ofBits, Term.Bitstring.pack_toBits,
    Nat.not_le_of_gt short]

/-- The head and suffix remain byte arrays even when their contents are symbolic. -/
theorem binary_match_splits_packed_bytes (first : UInt8) (rest : List UInt8) :
    Term.Bitstring.matchBinary
        (.bitstring ⟨(first :: rest).toArray⟩ 0 (Term.Bitstring.valid_aligned _)) (.integer 1) 8 =
      some (.bitstring ⟨#[first]⟩ 0 (Term.Bitstring.valid_aligned _),
        .bitstring ⟨rest.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) := by
  have fits : 8 ≤ (rest.length + 1) * 8 := by omega
  simp [Term.Bitstring.matchBinary, Term.Bitstring.bitSize, ByteArray.size, fits]

-- Extraction preserves the remainder for every value, width, unit, and endian.
theorem integer_consumes_exact_width (input : List Bool) (width unit : Nat)
    (signed little : Bool) (positive : 1 ≤ unit) (bounded : unit ≤ 256)
    (enough : width * unit ≤ input.length) :
    ∃ value rest, Term.Bitstring.matchInteger (Term.Bitstring.ofBits input)
      (.integer width) unit signed little = some (.integer value, rest) ∧
      bits rest = input.drop (width * unit) := by
  simp [Term.Bitstring.matchInteger, Term.Bitstring.ofBits, Term.Bitstring.pack_toBits,
    positive, bounded, enough, bits]
  refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
  simpa using Term.Bitstring.pack_toBits (input.drop (width * unit))

theorem short_integer_input (input : List Bool) (width unit : Nat) (signed little : Bool)
    (short : input.length < width * unit) :
    Term.Bitstring.matchInteger (Term.Bitstring.ofBits input)
      (.integer width) unit signed little = none := by
  simp [Term.Bitstring.matchInteger, Term.Bitstring.ofBits,
    Term.Bitstring.pack_toBits, Nat.not_le_of_gt short]

theorem integer_zero_width (input : List Bool) (signed little : Bool) :
    Term.Bitstring.matchInteger (Term.Bitstring.ofBits input) (.integer 0) 1 signed little =
      some (.integer 0, Term.Bitstring.ofBits input) := by
  simp [Term.Bitstring.matchInteger, Term.Bitstring.ofBits, Term.Bitstring.pack_toBits,
    Term.Bitstring.decodeInteger]

theorem integer_signed_boundaries :
    Term.Bitstring.matchInteger (.bitstring ⟨#[0x7f]⟩ 0 (by decide)) (.integer 8) 1 true false =
      some (.integer 127, empty) ∧
    Term.Bitstring.matchInteger (.bitstring ⟨#[0x80]⟩ 0 (by decide)) (.integer 8) 1 true false =
      some (.integer (-128), empty) ∧
    Term.Bitstring.matchInteger (.bitstring ⟨#[0xff]⟩ 0 (by decide)) (.integer 8) 1 true false =
      some (.integer (-1), empty) ∧
    Term.Bitstring.matchInteger (.bitstring ⟨#[0xff]⟩ 0 (by decide)) (.integer 8) 1 false false =
      some (.integer 255, empty) := by
  repeat first | apply And.intro | rfl

theorem integer_partial_little_endian :
    Term.Bitstring.matchInteger (.bitstring ⟨#[0x23, 0x10]⟩ 4 (by decide)) (.integer 12) 1 false true =
      some (.integer 0x123, empty) ∧
    Term.Bitstring.matchInteger (.bitstring ⟨#[0xfe, 0xf0]⟩ 4 (by decide)) (.integer 12) 1 true true =
      some (.integer (-2), empty) ∧
    Term.Bitstring.matchInteger (.bitstring ⟨#[0xff, 0x70]⟩ 4 (by decide)) (.integer 12) 1 true true =
      some (.integer 2047, empty) ∧
    Term.Bitstring.matchInteger (.bitstring ⟨#[0x12, 0x3a]⟩ 0 (by decide)) (.integer 4) 3 false false =
      some (.integer 0x123, .bitstring ⟨#[0xa0]⟩ 4 (by decide)) := by
  repeat first | apply And.intro | rfl

theorem integer_pattern_failures :
    Term.Bitstring.matchInteger (.atom "bad") (.integer 0) 1 false false = none ∧
    Term.Bitstring.matchInteger empty (.atom "bad") 1 false false = none ∧
    Term.Bitstring.matchInteger empty (.integer (-1)) 1 false false = none ∧
    Term.Bitstring.matchInteger empty (.integer 1) 1 false false = none ∧
    Term.Bitstring.matchInteger empty (.integer 0) 0 false false = none ∧
    Term.Bitstring.matchInteger empty (.integer 0) 257 false false = none := by
  repeat first | apply And.intro | rfl

/-- Successful float extraction always returns a finite float term. -/
theorem float_extraction_returns_float (input : Term) (width : Nat) (little : Bool)
    (value rest : Term) (returned : Term.Bitstring.matchFloat input width little = some (value, rest)) :
    ∃ float : Term.FiniteFloat, value = .float float := by
  simp only [Term.Bitstring.matchFloat] at returned
  split at returned
  · split at returned <;> try contradiction
    unfold Term.Bitstring.matchNarrowFloat at returned
    split at returned
    · split at returned <;> try contradiction
      cases returned
      exact ⟨_, rfl⟩
    · cases read : Term.Bitstring.matchInteger input (.integer width) 1 Bool.false little with
      | none => simp [read] at returned
      | some pair =>
        rcases pair with ⟨head, tail⟩
        cases head <;> simp only [read] at returned <;> try contradiction
        obtain ⟨float, -, same⟩ := Option.map_eq_some_iff.mp returned
        cases same
        exact ⟨float, rfl⟩
  · cases read : Term.Bitstring.matchInteger input (.integer 64) 1 Bool.false little with
    | none => simp [read] at returned
    | some pair =>
      rcases pair with ⟨head, tail⟩
      cases head <;> simp [read, Bind.bind, Option.bind] at returned
      obtain ⟨⟨_, equality⟩, _⟩ := returned
      exact ⟨_, equality.symm⟩


-- Invalid runtime sizes fail the pattern rather than raising.
theorem runtime_float_widths (input : Term) (little : Bool) :
    Term.Bitstring.matchFloat input (Term.Bitstring.floatWidth (.integer (-1)) 1) little = none ∧
    Term.Bitstring.matchFloat input (Term.Bitstring.floatWidth (.atom "size") 1) little = none := by
  constructor <;> rfl

-- Binary16 cases from OTP's erts bs_match_misc_SUITE fp16/1 and t_float/1,
-- with expected values checked against OTP 29.
set_option maxRecDepth 4096 in
theorem float16_matching :
    Term.Bitstring.matchFloat (.bitstring ⟨#[0, 1]⟩ 0 (by decide)) 16 false = some (.float ⟨false, 999, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[3, 255]⟩ 0 (by decide)) 16 false = some (.float ⟨false, 1008, 4494803534348288⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[4, 0]⟩ 0 (by decide)) 16 false = some (.float ⟨false, 1009, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[123, 255]⟩ 0 (by decide)) 16 false = some (.float ⟨false, 1038, 4499201580859392⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[53, 85]⟩ 0 (by decide)) 16 false = some (.float ⟨false, 1021, 1499733860286464⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[128, 0]⟩ 0 (by decide)) 16 false = some (.float ⟨true, 0, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[192, 0]⟩ 0 (by decide)) 16 false = some (.float ⟨true, 1024, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x7c, 0]⟩ 0 (by decide)) 16 false = none ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x7e, 0x2a]⟩ 0 (by decide)) 16 false = none ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x3c]⟩ 0 (by decide)) 16 false = none := by
  repeat first | apply And.intro | rfl

-- Binary32 cases from OTP's bs_match_misc_SUITE t_float/1 and little_float/1.
set_option maxRecDepth 4096 in
theorem float32_matching :
    Term.Bitstring.matchFloat (.bitstring ⟨#[63, 128, 0, 0]⟩ 0 (by decide)) 32 false = some (.float ⟨false, 1023, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0, 0, 0, 1]⟩ 0 (by decide)) 32 false = some (.float ⟨false, 874, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[127, 127, 255, 255]⟩ 0 (by decide)) 32 false = some (.float ⟨false, 1150, 4503599090499584⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[61, 204, 204, 205]⟩ 0 (by decide)) 32 false = some (.float ⟨false, 1019, 2702159883796480⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[128, 0, 0, 0]⟩ 0 (by decide)) 32 false = some (.float ⟨true, 0, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0, 0, 128, 63]⟩ 0 (by decide)) 32 true =
      some (.float ⟨false, 1023, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x7f, 0x80, 0, 0]⟩ 0 (by decide)) 32 false = none ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x7f, 0xc0, 0, 0]⟩ 0 (by decide)) 32 false = none := by
  repeat first | apply And.intro | rfl

-- A zero-width float matches 0.0 without consuming bits; other widths fail.
theorem float_zero_and_invalid_widths :
    Term.Bitstring.matchFloat (.bitstring ⟨#[1]⟩ 0 (by decide)) 0 false =
      some (.float ⟨false, 0, 0⟩, .bitstring ⟨#[1]⟩ 0 (by decide)) ∧
    Term.Bitstring.matchFloat empty 0 true = some (.float ⟨false, 0, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0, 0]⟩ 0 (by decide)) 8 false = none := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

set_option maxRecDepth 2048 in
theorem float64_signed_zero_and_subnormal :
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0]⟩ 0 (by decide)) 64 false =
      some (.float ⟨true, 0, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0, 0, 0, 0, 0, 0, 0, 0x80]⟩ 0 (by decide)) 64 true =
      some (.float ⟨true, 0, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0, 0, 0, 0, 0, 0, 0, 1]⟩ 0 (by decide)) 64 false =
      some (.float ⟨false, 0, 1⟩, empty) := by
  repeat first | apply And.intro | rfl

set_option maxRecDepth 2048 in
theorem float64_normal_and_extreme :
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x3f, 0xf0, 0, 0, 0, 0, 0, 0]⟩ 0 (by decide)) 64 false =
      some (.float ⟨false, 1023, 0⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0, 0, 0, 0, 0, 0, 0xf8, 0xbf]⟩ 0 (by decide)) 64 true =
      some (.float ⟨true, 1023, 2 ^ 51⟩, empty) ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x7f, 0xef, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]⟩
      0 (by decide)) 64 false = some (.float ⟨false, 2046, 2 ^ 52 - 1⟩, empty) := by
  repeat first | apply And.intro | rfl

set_option maxRecDepth 2048 in
theorem float64_rejects_nonfinite_and_short_inputs :
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x7f, 0xf0, 0, 0, 0, 0, 0, 0]⟩ 0 (by decide)) 64 false = none ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x7f, 0xf8, 0, 0, 0, 0, 0, 0]⟩ 0 (by decide)) 64 false = none ∧
    Term.Bitstring.matchFloat (.bitstring ⟨#[0x3f, 0xf0, 0, 0, 0, 0, 0]⟩ 0 (by decide)) 64 false = none := by
  repeat first | apply And.intro | rfl

theorem tail_alignment :
    Term.Bitstring.matchTail (.bitstring ⟨#[0xab]⟩ 0 (by decide)) (.atom "all") 8 = true ∧
    Term.Bitstring.matchTail (.bitstring ⟨#[0xa0]⟩ 3 (by decide)) (.atom "all") 8 = false ∧
    Term.Bitstring.matchTail (.bitstring ⟨#[0xa0]⟩ 3 (by decide)) (.atom "all") 1 = true ∧
    Term.Bitstring.matchTail empty (.atom "all") 8 = true ∧
    Term.Bitstring.matchTail (.atom "bad") (.atom "all") 1 = false := by
  repeat first | apply And.intro | rfl

theorem fixed_tail_sizes :
    Term.Bitstring.matchTail (.bitstring ⟨#[0xab]⟩ 0 (by decide)) (.integer 1) 8 = true ∧
    Term.Bitstring.matchTail (.bitstring ⟨#[0xab]⟩ 0 (by decide)) (.integer 2) 8 = false ∧
    Term.Bitstring.matchTail (.bitstring ⟨#[0xab]⟩ 0 (by decide)) (.integer 0) 8 = false ∧
    Term.Bitstring.matchTail empty (.integer 0) 8 = true ∧
    Term.Bitstring.matchTail empty (.integer (-1)) 8 = false ∧
    Term.Bitstring.matchTail (.bitstring ⟨#[0xa0]⟩ 3 (by decide)) (.integer 3) 1 = true := by
  repeat first | apply And.intro | rfl

theorem finish_requires_no_remaining_bits :
    Term.Bitstring.matchEnd empty = true ∧
    Term.Bitstring.matchEnd (.bitstring ⟨#[0]⟩ 1 (by decide)) = false ∧
    Term.Bitstring.matchEnd (.atom "bad") = false := by
  repeat first | apply And.intro | rfl

theorem size_from_previous_segment :
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[12, 254, 250]⟩ 7 (by decide))
        (.integer 8) 1 false false).bind fun (width, remaining) =>
      (Term.Bitstring.matchInteger remaining width 1 true true).bind fun (value, tail) =>
        if Term.Bitstring.matchTail tail (.atom "all") 1 then some (width, value, tail) else none) =
      some (.integer 12, .integer (-2), .bitstring ⟨#[0xa0]⟩ 3 (by decide)) := by
  rfl

theorem consecutive_integer_segments :
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xff, 0x80, 0x0f, 0xff]⟩ 0 (by decide))
        (.integer 8) 1 false false).bind fun (first, remaining) =>
      (Term.Bitstring.matchInteger remaining (.integer 12) 1 true false).bind fun (second, remaining) =>
        (Term.Bitstring.matchInteger remaining (.integer 12) 1 true true).bind fun (third, remaining) =>
          if Term.Bitstring.matchEnd remaining then some (first, second, third) else none) =
      some (.integer 255, .integer (-2048), .integer (-1)) := by
  rfl

theorem unaligned_binary_capture :
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xb5, 0x60]⟩ 3 (by decide))
        (.integer 3) 1 false false).bind fun (tag, remaining) =>
      if Term.Bitstring.matchTail remaining (.atom "all") 8 then some (tag, remaining) else none) =
      some (.integer 5, .bitstring ⟨#[0xab]⟩ 0 (by decide)) := by
  rfl

theorem unaligned_capture_requires_binary_length :
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xb0]⟩ 4 (by decide))
        (.integer 3) 1 false false).bind fun (_, remaining) =>
      if Term.Bitstring.matchTail remaining (.atom "all") 8 then some remaining else none) = none ∧
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xb0]⟩ 4 (by decide))
        (.integer 3) 1 false false).bind fun (tag, remaining) =>
      if Term.Bitstring.matchTail remaining (.atom "all") 1 then some (tag, remaining) else none) =
      some (.integer 5, .bitstring ⟨#[0x80]⟩ 1 (by decide)) := by
  constructor <;> rfl

private def literalPrefixTail (input : Term) (unit : Nat) : Option Term :=
  match Term.Bitstring.matchInteger input (.integer 3) 1 false false with
  | some (.integer 1, remaining) =>
    if Term.Bitstring.matchTail remaining (.atom "all") unit then some remaining else none
  | _ => none

theorem literal_prefix_tail :
    literalPrefixTail (.bitstring ⟨#[0x35, 0x60]⟩ 3 (by decide)) 8 =
      some (.bitstring ⟨#[0xab]⟩ 0 (by decide)) ∧
    literalPrefixTail (.bitstring ⟨#[0x35, 0x60]⟩ 3 (by decide)) 1 =
      some (.bitstring ⟨#[0xab]⟩ 0 (by decide)) ∧
    literalPrefixTail (.bitstring ⟨#[0x30]⟩ 4 (by decide)) 1 =
      some (.bitstring ⟨#[0x80]⟩ 1 (by decide)) ∧
    literalPrefixTail (.bitstring ⟨#[0x30]⟩ 4 (by decide)) 8 = none ∧
    literalPrefixTail (.bitstring ⟨#[0x20]⟩ 3 (by decide)) 1 = some empty ∧
    literalPrefixTail (.bitstring ⟨#[0x20]⟩ 3 (by decide)) 8 = some empty ∧
    literalPrefixTail (.bitstring ⟨#[0x55, 0x60]⟩ 3 (by decide)) 1 = none ∧
    literalPrefixTail (.bitstring ⟨#[0]⟩ 2 (by decide)) 1 = none := by
  repeat first | apply And.intro | rfl

private def matchesFullLiteral (input : Term) : Bool :=
  match input with
  | .bitstring ⟨⟨[97, 98, 99]⟩⟩ 0 _ => true
  | _ => false

theorem full_literal_pattern_requires_exact_bytes_and_length :
    matchesFullLiteral (.bitstring ⟨#[97, 98, 99]⟩ 0 (by decide)) = true ∧
    matchesFullLiteral (.bitstring ⟨#[97, 98]⟩ 0 (by decide)) = false ∧
    matchesFullLiteral (.bitstring ⟨#[97, 98, 99, 100]⟩ 0 (by decide)) = false ∧
    matchesFullLiteral (.bitstring ⟨#[97, 98, 100]⟩ 0 (by decide)) = false ∧
    matchesFullLiteral (.bitstring ⟨#[97, 98, 98]⟩ 7 (by decide)) = false ∧
    matchesFullLiteral (.atom "abc") = false := by
  repeat first | apply And.intro | rfl

private def matchesPartialLiteral (input : Term) : Bool :=
  match input with
  | .bitstring ⟨⟨[160]⟩⟩ ⟨3, _⟩ _ => true
  | _ => false

theorem partial_literal_pattern :
    matchesPartialLiteral (Term.Bitstring.ofBits [true, false, true]) = true ∧
    matchesPartialLiteral (.bitstring ⟨#[0xa0]⟩ 3 (by decide)) = true ∧
    matchesPartialLiteral (.bitstring ⟨#[0x80]⟩ 3 (by decide)) = false ∧
    matchesPartialLiteral (.bitstring ⟨#[0xa0]⟩ 4 (by decide)) = false ∧
    matchesPartialLiteral (.bitstring ⟨#[0xa0]⟩ 0 (by decide)) = false ∧
    matchesPartialLiteral (.bitstring ⟨#[0xa0, 0]⟩ 3 (by decide)) = false ∧
    matchesPartialLiteral empty = false := by
  repeat first | apply And.intro | rfl

-- Expected encodings and malformed-input behavior checked against OTP 29.
private def utfMatches (value : Nat) (utf8 big16 little16 big32 little32 : List UInt8) : Prop :=
  Term.Bitstring.matchUtf8 (.bitstring ⟨utf8.toArray⟩ 0 (by simp)) =
    some (.integer value, empty) ∧
  Term.Bitstring.matchUtf16 (.bitstring ⟨big16.toArray⟩ 0 (by simp)) false =
    some (.integer value, empty) ∧
  Term.Bitstring.matchUtf16 (.bitstring ⟨little16.toArray⟩ 0 (by simp)) true =
    some (.integer value, empty) ∧
  Term.Bitstring.matchUtf32 (.bitstring ⟨big32.toArray⟩ 0 (by simp)) false =
    some (.integer value, empty) ∧
  Term.Bitstring.matchUtf32 (.bitstring ⟨little32.toArray⟩ 0 (by simp)) true =
    some (.integer value, empty)

set_option maxRecDepth 4096 in
theorem utf_scalar_boundaries :
    utfMatches 0x0 [0x0] [0x0, 0x0] [0x0, 0x0] [0x0, 0x0, 0x0, 0x0] [0x0, 0x0, 0x0, 0x0] ∧
    utfMatches 0x7f [0x7f] [0x0, 0x7f] [0x7f, 0x0] [0x0, 0x0, 0x0, 0x7f] [0x7f, 0x0, 0x0, 0x0] ∧
    utfMatches 0x80 [0xc2, 0x80] [0x0, 0x80] [0x80, 0x0] [0x0, 0x0, 0x0, 0x80] [0x80, 0x0, 0x0, 0x0] ∧
    utfMatches 0x7ff [0xdf, 0xbf] [0x7, 0xff] [0xff, 0x7] [0x0, 0x0, 0x7, 0xff] [0xff, 0x7, 0x0, 0x0] ∧
    utfMatches 0x800 [0xe0, 0xa0, 0x80] [0x8, 0x0] [0x0, 0x8] [0x0, 0x0, 0x8, 0x0] [0x0, 0x8, 0x0, 0x0] ∧
    utfMatches 0xd7ff [0xed, 0x9f, 0xbf] [0xd7, 0xff] [0xff, 0xd7] [0x0, 0x0, 0xd7, 0xff] [0xff, 0xd7, 0x0, 0x0] ∧
    utfMatches 0xe000 [0xee, 0x80, 0x80] [0xe0, 0x0] [0x0, 0xe0] [0x0, 0x0, 0xe0, 0x0] [0x0, 0xe0, 0x0, 0x0] ∧
    utfMatches 0xffff [0xef, 0xbf, 0xbf] [0xff, 0xff] [0xff, 0xff] [0x0, 0x0, 0xff, 0xff] [0xff, 0xff, 0x0, 0x0] ∧
    utfMatches 0x10000 [0xf0, 0x90, 0x80, 0x80] [0xd8, 0x0, 0xdc, 0x0] [0x0, 0xd8, 0x0, 0xdc] [0x0, 0x1, 0x0, 0x0] [0x0, 0x0, 0x1, 0x0] ∧
    utfMatches 0x10ffff [0xf4, 0x8f, 0xbf, 0xbf] [0xdb, 0xff, 0xdf, 0xff] [0xff, 0xdb, 0xff, 0xdf] [0x0, 0x10, 0xff, 0xff] [0xff, 0xff, 0x10, 0x0] ∧
    utfMatches 0x20ac [0xe2, 0x82, 0xac] [0x20, 0xac] [0xac, 0x20] [0x0, 0x0, 0x20, 0xac] [0xac, 0x20, 0x0, 0x0] ∧
    utfMatches 0x1f600 [0xf0, 0x9f, 0x98, 0x80] [0xd8, 0x3d, 0xde, 0x0] [0x3d, 0xd8, 0x0, 0xde] [0x0, 0x1, 0xf6, 0x0] [0x0, 0xf6, 0x1, 0x0] ∧
    utfMatches 0xfeff [0xef, 0xbb, 0xbf] [0xfe, 0xff] [0xff, 0xfe] [0x0, 0x0, 0xfe, 0xff] [0xff, 0xfe, 0x0, 0x0] := by
  repeat first | apply And.intro | rfl

set_option maxRecDepth 4096 in
theorem utf8_rejects_malformed :
    Term.Bitstring.matchUtf8 (.bitstring ⟨([] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xbf] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xc0, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xc1, 0xbf] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xc2] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xc2, 0x7f] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xc2, 0xc0] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xe0, 0x80, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xe0, 0x9f, 0xbf] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xe1, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xe1, 0x80, 0x7f] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xed, 0xa0, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xed, 0xbf, 0xbf] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xf0, 0x80, 0x80, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xf0, 0x8f, 0xbf, 0xbf] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xf0, 0x90, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xf0, 0x90, 0x80, 0x7f] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xf4, 0x90, 0x80, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xf5, 0x80, 0x80, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xf8, 0x88, 0x80, 0x80, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xfc, 0x84, 0x80, 0x80, 0x80, 0x80] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xfe] : List UInt8).toArray⟩ 0 (by simp)) = none ∧
    Term.Bitstring.matchUtf8 (.bitstring ⟨([0xff] : List UInt8).toArray⟩ 0 (by simp)) = none := by
  repeat first | apply And.intro | rfl

set_option maxRecDepth 4096 in
theorem utf16_rejects_malformed :
    Term.Bitstring.matchUtf16 (.bitstring ⟨([] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xd8, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0x0, 0xd8] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xdb, 0xff] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xff, 0xdb] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xdc, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0x0, 0xdc] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xdf, 0xff] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xff, 0xdf] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xd8, 0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xd8, 0x0, 0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0x0, 0xd8, 0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xd8, 0x0, 0xd8, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0x0, 0xd8, 0x0, 0xd8] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xd8, 0x0, 0xe0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0x0, 0xd8, 0x0, 0xe0] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0xdc, 0x0, 0xd8, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨([0x0, 0xdc, 0x0, 0xd8] : List UInt8).toArray⟩ 0 (by simp)) true = none := by
  repeat first | apply And.intro | rfl

set_option maxRecDepth 4096 in
theorem utf32_rejects_malformed :
    Term.Bitstring.matchUtf32 (.bitstring ⟨([] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0, 0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0, 0x0, 0xd8, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0, 0xd8, 0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0, 0x0, 0xdf, 0xff] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0xff, 0xdf, 0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0, 0x11, 0x0, 0x0] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0x0, 0x0, 0x11, 0x0] : List UInt8).toArray⟩ 0 (by simp)) true = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0xff, 0xff, 0xff, 0xff] : List UInt8).toArray⟩ 0 (by simp)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨([0xff, 0xff, 0xff, 0xff] : List UInt8).toArray⟩ 0 (by simp)) true = none := by
  repeat first | apply And.intro | rfl

set_option maxRecDepth 4096 in
theorem utf_unaligned_with_partial_suffix :
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xbe, 0x13, 0xf3, 0x10, 0x15]⟩ 0 (by decide))
        (.integer 3) 1 false false).bind fun (tag, remaining) =>
      (Term.Bitstring.matchUtf8 remaining).map fun (value, rest) => (tag, value, rest)) =
      some (.integer 5, .integer 0x1f600, .bitstring ⟨#[0xa8]⟩ 5 (by decide)) ∧
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xbb, 0x7, 0xbb, 0xc0, 0x15]⟩ 0 (by decide))
        (.integer 3) 1 false false).bind fun (tag, remaining) =>
      (Term.Bitstring.matchUtf16 remaining false).map fun (value, rest) => (tag, value, rest)) =
      some (.integer 5, .integer 0x1f600, .bitstring ⟨#[0xa8]⟩ 5 (by decide)) ∧
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xa7, 0xbb, 0x0, 0x1b, 0xd5]⟩ 0 (by decide))
        (.integer 3) 1 false false).bind fun (tag, remaining) =>
      (Term.Bitstring.matchUtf16 remaining true).map fun (value, rest) => (tag, value, rest)) =
      some (.integer 5, .integer 0x1f600, .bitstring ⟨#[0xa8]⟩ 5 (by decide)) ∧
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xa0, 0x0, 0x3e, 0xc0, 0x15]⟩ 0 (by decide))
        (.integer 3) 1 false false).bind fun (tag, remaining) =>
      (Term.Bitstring.matchUtf32 remaining false).map fun (value, rest) => (tag, value, rest)) =
      some (.integer 5, .integer 0x1f600, .bitstring ⟨#[0xa8]⟩ 5 (by decide)) ∧
    ((Term.Bitstring.matchInteger (.bitstring ⟨#[0xa0, 0x1e, 0xc0, 0x20, 0x15]⟩ 0 (by decide))
        (.integer 3) 1 false false).bind fun (tag, remaining) =>
      (Term.Bitstring.matchUtf32 remaining true).map fun (value, rest) => (tag, value, rest)) =
      some (.integer 5, .integer 0x1f600, .bitstring ⟨#[0xa8]⟩ 5 (by decide)) := by
  repeat first | apply And.intro | rfl

set_option maxRecDepth 4096 in
theorem utf_rejects_incomplete_final_code_unit :
    Term.Bitstring.matchUtf8 (.bitstring ⟨#[0xc2, 0x80]⟩ 7 (by decide)) = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨#[0, 0x40]⟩ 7 (by decide)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨#[0xd8, 0, 0xdc, 0]⟩ 7 (by decide)) false = none ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨#[0, 0xd8, 0, 0xdc]⟩ 7 (by decide)) true = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨#[0, 0, 0, 0x40]⟩ 7 (by decide)) false = none ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨#[0x40, 0, 0, 0]⟩ 7 (by decide)) true = none := by
  repeat first | apply And.intro | rfl

theorem utf_preserves_invalid_suffix :
    Term.Bitstring.matchUtf8 (.bitstring ⟨#[0x61, 0xff]⟩ 0 (by decide)) =
      some (.integer 0x61, .bitstring ⟨#[0xff]⟩ 0 (by decide)) ∧
    Term.Bitstring.matchUtf16 (.bitstring ⟨#[0, 0x61, 0xdc, 0]⟩ 0 (by decide)) false =
      some (.integer 0x61, .bitstring ⟨#[0xdc, 0]⟩ 0 (by decide)) ∧
    Term.Bitstring.matchUtf32 (.bitstring ⟨#[0, 0, 0, 0x61, 0xff]⟩ 0 (by decide)) false =
      some (.integer 0x61, .bitstring ⟨#[0xff]⟩ 0 (by decide)) := by
  repeat first | apply And.intro | rfl

theorem utf32_big_roundtrip (value : Nat) (tail : List Bool)
    (bounded : value ≤ 0x10ffff) (nonsurrogate : value < 0xd800 ∨ 0xdfff < value) :
    Term.Bitstring.matchUtf32
      (Term.Bitstring.ofBits (Term.Bitstring.integerBits value 32 false ++ tail)) false =
      some (.integer value, Term.Bitstring.ofBits tail) := by
  have low : value % 2 ^ 32 = value := Nat.mod_eq_of_lt (by omega)
  simp only [Term.Bitstring.matchUtf32, Term.Bitstring.ofBits, Term.Bitstring.pack_toBits]
  simp [Term.Bitstring.integerBits_length,
    Term.Bitstring.decodeInteger_integerBits, low, bounded, nonsurrogate]

theorem utf8_returns_scalar (input value rest : Term)
    (returned : Term.Bitstring.matchUtf8 input = some (value, rest)) :
    ∃ n : Int, value = .integer n ∧ 0 ≤ n ∧ n ≤ 0x10ffff ∧
      (n < 0xd800 ∨ 0xdfff < n) := by
  cases input <;> simp only [Term.Bitstring.matchUtf8] at returned <;> try contradiction
  repeat' first | contradiction | split at returned
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, rfl⟩ := returned
    refine ⟨_, rfl, ?_⟩
    omega

theorem utf16_returns_scalar (input value rest : Term) (little : Bool)
    (returned : Term.Bitstring.matchUtf16 input little = some (value, rest)) :
    ∃ n : Int, value = .integer n ∧ 0 ≤ n ∧ n ≤ 0x10ffff ∧
      (n < 0xd800 ∨ 0xdfff < n) := by
  cases input <;> simp only [Term.Bitstring.matchUtf16] at returned <;> try contradiction
  repeat' first | contradiction | split at returned
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, rfl⟩ := returned
    refine ⟨_, rfl, ?_⟩
    omega

theorem utf32_returns_scalar (input value rest : Term) (little : Bool)
    (returned : Term.Bitstring.matchUtf32 input little = some (value, rest)) :
    ∃ n : Int, value = .integer n ∧ 0 ≤ n ∧ n ≤ 0x10ffff ∧
      (n < 0xd800 ∨ 0xdfff < n) := by
  cases input <;> simp only [Term.Bitstring.matchUtf32] at returned <;> try contradiction
  repeat' first | contradiction | split at returned
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, rfl⟩ := returned
    refine ⟨_, rfl, ?_⟩
    omega

theorem utf_nonbitstring_inputs (input : Term) (little : Bool)
    (nonbitstring : ∀ bytes last valid, input ≠ .bitstring bytes last valid) :
    Term.Bitstring.matchUtf8 input = none ∧
    Term.Bitstring.matchUtf16 input little = none ∧
    Term.Bitstring.matchUtf32 input little = none := by
  cases input <;> try { exact ⟨rfl, rfl, rfl⟩ }
  exact False.elim (nonbitstring _ _ _ rfl)

/-- Byte-aligned binaries are matched one byte at a time. -/
theorem match_leading_byte :
    Lynx.Term.Bitstring.matchInteger (.bitstring ⟨#[110, 117]⟩ 0) (.integer 8) 1 false false =
      some (.integer 110, .bitstring ⟨#[117]⟩ 0) :=
  Lynx.Term.Bitstring.matchInteger_byte 110 [117] _

/-- Whole leading bytes are read as one big-endian integer. -/
theorem match_leading_bytes :
    Lynx.Term.Bitstring.matchInteger (.bitstring ⟨#[1, 2, 3]⟩ 0) (.integer 16) 1 false false =
      some (.integer 258, .bitstring ⟨#[3]⟩ 0) := by
  simpa using Lynx.Term.Bitstring.matchInteger_bytes [1, 2] [3]
    (Lynx.Term.Bitstring.valid_aligned _) 16 rfl

/-- Byte-aligned binaries are built by concatenating their bytes. -/
theorem build_from_bytes :
    Lynx.Term.Bitstring.append (.bitstring ⟨#[1]⟩ 0) (.bitstring ⟨#[2, 3]⟩ 0) =
        .ok (.bitstring ⟨#[1, 2, 3]⟩ 0) ∧
      Lynx.Term.Bitstring.integerSegment (.integer 200) (.integer 8) 1 false =
        .ok (.bitstring ⟨#[200]⟩ 0) ∧
      Lynx.Term.Bitstring.utf8Segment (.integer 65) = .ok (.bitstring ⟨#[65]⟩ 0) ∧
      Lynx.Term.Bitstring.binarySegment (.bitstring ⟨#[1, 2]⟩ 0) (.atom "all") 8 =
        .ok (.bitstring ⟨#[1, 2]⟩ 0) :=
  ⟨Lynx.Term.Bitstring.append_bytes [1] [2, 3], Lynx.Term.Bitstring.integerSegment_byte 200,
    Lynx.Term.Bitstring.utf8Segment_ascii 65 (by decide),
    Lynx.Term.Bitstring.binarySegment_aligned _⟩

/-- UTF-8 matches only well-formed sequences, so an overlong encoding never matches. -/
theorem match_utf8_rejects_overlong :
    Lynx.Term.Bitstring.matchUtf8 (.bitstring ⟨#[0xC0, 0x80]⟩ 0) = none := by
  rcases matched : Lynx.Term.Bitstring.matchUtf8 _ with _ | ⟨value, rest⟩
  · rfl
  · obtain ⟨head, tail, same, -, rows⟩ :=
      Lynx.Term.Bitstring.matchUtf8_bytes (bytes := [0xC0, 0x80]) matched
    rcases rows with ⟨b, rfl, low⟩ | ⟨b, c, rfl, low, -⟩ | ⟨b, c, d, rfl, -⟩ | ⟨b, c, d, e, rfl, -⟩
    all_goals simp at same
    · obtain ⟨rfl, -⟩ := same; exact absurd low (by decide)
    · obtain ⟨rfl, -⟩ := same; exact absurd low (by decide)

/-- Simp rewrites an extraction inside `extract`, then selects its branch. -/
theorem extract_rewrites (found : Lynx.Term → Lynx.Term → Lynx.Result) (missing : Unit → Lynx.Result) :
    Lynx.Term.Bitstring.extract
        (Lynx.Term.Bitstring.matchInteger (.bitstring ⟨#[110, 117]⟩ 0) (.integer 8) 1 false false)
        found missing =
      found (.integer 110) (.bitstring ⟨#[117]⟩ 0) := by
  simp [Lynx.Term.Bitstring.matchInteger_byte 110 [117]]

-- Partial fixed points relate extractions through their continuations.
private def skipBytes (input : Lynx.Term) : Lynx.Result :=
  Lynx.Term.Bitstring.extract
    (Lynx.Term.Bitstring.matchInteger input (.integer 8) 1 false false)
    (fun _ rest => skipBytes rest) (fun _ => .ok input)
partial_fixpoint monotonicity by
  intro f g below input
  exact Lynx.Term.Bitstring.extract_mono _ (fun _ rest => below rest)
    (fun _ => Lean.Order.PartialOrder.rel_refl)

/-- An empty binary has no leading byte. -/
theorem match_byte_empty :
    Lynx.Term.Bitstring.matchInteger (.bitstring ⟨#[]⟩ 0) (.integer 8) 1 false false = none :=
  Lynx.Term.Bitstring.matchInteger_byte_nil

end LynxTest.Term.Bitstring.Matching

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Term.Bitstring.Matching
  LynxTest.ProofAudit.checkModule `LynxTest.Term.Bitstring.Matching
