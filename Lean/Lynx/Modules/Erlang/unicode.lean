module

public import Lynx.Term
public import Lynx.Modules.Erlang.erlang.Conversions

@[expose] public section

namespace Lynx.Unicode
open Lynx

/-- An integer OTP stores in a word, whose 60 bits include the sign. -/
def small (n : Int) : Bool := -2 ^ 59 ≤ n && n < 2 ^ 59

/-- OTP's first pass over the data, `utf8_need` in erl_unicode.c, in order: `none`
when it raises badarg, otherwise whether it scanned on rather than stopped at a
bignum, which the conversion then rejects as invalid. As a list element, an
integer is a character, while a tail must be a list or a binary. -/
def scan : Term → Bool → Option Bool
  | .cons head tail, _ =>
    match scan head true with
    | some true => scan tail false
    | result => result
  | .nil, _ => some true
  | .integer n, element => if element then some (small n) else none
  | .bitstring _ last _, _ => if last = 0 then some true else none
  | _, _ => none

/-- The bytes of a UTF-8 character its first byte announces, or `0` for a byte
that starts none. -/
def utf8Length (first : UInt8) : Nat :=
  if first < 0x80 then 1
  else if first &&& 0xE0 == 0xC0 then 2
  else if first &&& 0xF0 == 0xE0 then 3
  else if first &&& 0xF8 == 0xF0 then 4
  else 0

/-- Decode the characters of `bytes`, which starts `offset` bytes into a binary,
as `copy_utf8_bin` does: a character cut short at the end is left pending, and an
invalid one stops at its offset. -/
def decode : Nat → List UInt8 → Nat → List Char → List Char × List UInt8 × Option Nat
  | _, [], _, chars => (chars, [], none)
  | 0, _ :: _, offset, chars => (chars, [], some offset)
  | fuel + 1, first :: rest, offset, chars =>
    let length := utf8Length first
    if length = 0 then (chars, [], some offset)
    else if (rest.take (length - 1)).length < length - 1 then (chars, first :: rest, none)
    else match Conversions.utf8Char (first :: rest) with
      | some (char, rest) => decode fuel rest (offset + length) (char :: chars)
      | none => (chars, [], some offset)

/-- Decode a binary after the bytes left pending by those before it. When the
pending character is invalid, the rest starts with the whole binary. -/
def binaryChars (pending bytes : List UInt8) (chars : List Char) :
    List Char × List UInt8 × Option Nat :=
  match pending with
  | [] => decode bytes.length bytes 0 chars
  | first :: _ =>
    let needed := utf8Length first - pending.length
    if bytes.length < needed then (chars, pending ++ bytes, none)
    else match Conversions.utf8Char (pending ++ bytes.take needed) with
      | some (char, _) => decode bytes.length (bytes.drop needed) needed (char :: chars)
      | none => (chars, pending, some 0)

/-- The character an integer element encodes, in latin1 or Unicode. -/
def character (latin1 : Bool) (n : Int) : Option Char :=
  if latin1 then
    if 0 ≤ n ∧ n ≤ 255 then some (Char.ofNat n.toNat) else none
  else if 0 ≤ n ∧ n < 0x110000 ∧ ¬(0xD800 ≤ n ∧ n ≤ 0xDFFF) then some (Char.ofNat n.toNat)
  else none

/-- A binary of bytes. -/
def binary (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

/-- Convert data scanned already, as `do_build_utf8` does: the characters so far,
most recent first, the bytes of a character a binary left pending, and what was
left of the data at an invalid character. A list whose element is invalid keeps
it, and the rest of the list, after what was converted.

OTP converts in chunks of the reductions a process has left, and may end a chunk
right after the first byte of a character. When the next byte is invalid, it
then returns that byte apart from the rest of its binary, as `[<<16#E2>>,
<<16#41>>]` rather than `<<16#E2, 16#41>>`, so the same call may return either.
The data is converted here as in a single chunk. -/
def convert (latin1 : Bool) : Term → Bool → List Char → List UInt8 →
    List Char × List UInt8 × Option Term
  | .cons head tail, _, chars, pending =>
    match convert latin1 head true chars pending with
    | (chars, pending, some rest) => (chars, pending, some (.cons rest tail))
    | (chars, pending, none) => convert latin1 tail false chars pending
  | .nil, _, chars, pending => (chars, pending, none)
  | .integer n, true, chars, [] =>
    match character latin1 n with
    | some char => (char :: chars, [], none)
    | none => (chars, [], some (.integer n))
  | .bitstring bytes 0 _, _, chars, pending =>
    if latin1 then
      (bytes.data.toList.reverse.map (Char.ofNat ·.toNat) ++ chars, pending, none)
    else
      let bytes := bytes.data.toList
      let decoded := binaryChars pending bytes chars
      (decoded.1, decoded.2.1, decoded.2.2.map fun offset => binary (bytes.drop offset))
  | value, _, chars, pending => (chars, pending, some value)

/-- Whether bytes left pending at the end may begin a character, as
`check_leftovers` decides: those after the first byte continue it. Then the data
is incomplete, otherwise invalid. -/
def incomplete : List UInt8 → Bool
  | [] => false
  | first :: rest =>
    let continues (b : UInt8) := b &&& 0xC0 == 0x80
    if first &&& 0xE0 == 0xC0 then true
    else if first &&& 0xF0 == 0xE0 then
      match rest with
      | [] => true
      | [b1] => continues b1
      | _ => false
    else if first &&& 0xF8 == 0xF0 then
      match rest with
      | [] => true
      | [b1] => continues b1
      | [b1, b2] => continues b1 && continues b2
      | _ => false
    else false

/-- Whether an encoding OTP converts itself is latin1, rather than UTF-8. -/
def encoding : Term → Option Bool
  | .atom "latin1" => some true
  | .atom "unicode" | .atom "utf8" => some false
  | _ => none

/-- Whether an encoding is one OTP converts in Erlang, rather than itself. -/
def utf16or32 : Term → Bool
  | .atom name => name == "utf16" || name == "utf32"
  | .tuple entries =>
    match entries.toList with
    | [.atom name, .atom endian] =>
      (name == "utf16" || name == "utf32") && (endian == "big" || endian == "little")
    | _ => false
  | _ => false

/-- The characters, most recent first, on a list. -/
def charList : List Char → Term → Term
  | [], list => list
  | char :: chars, list => charList chars (.cons (.integer char.toNat) list)

/-- The characters, most recent first, as a binary or a list. -/
def output (toBinary : Bool) (chars : List Char) : Term :=
  if toBinary then binary (chars.reverse.flatMap String.utf8EncodeChar)
  else charList chars .nil

/-- What OTP returns for the characters converted, as a binary or a list: all of
the data, `{error, Converted, Rest}` at an invalid character, or
`{incomplete, Converted, Rest}` when the data ends inside a character. -/
def reply (toBinary : Bool) (chars : List Char) : List UInt8 → Option Term → Term
  | [], none => output toBinary chars
  | [], some rest => .tuple #[.atom "error", output toBinary chars, rest]
  | pending, some rest =>
    .tuple #[.atom "error", output toBinary chars, Term.list [binary pending, rest]]
  | pending, none =>
    .tuple #[.atom (if incomplete pending then "incomplete" else "error"), output toBinary chars,
      binary pending]

/-- Convert data in an encoding to a binary or a list. -/
def characters (toBinary : Bool) (data encodingName : Term) : Except Exception Term :=
  match encoding encodingName with
  | none =>
    if utf16or32 encodingName then
      let name := if toBinary then "characters_to_binary" else "characters_to_list"
      .error (Exception.exhaustedBy s!"unicode:{name}/2 is not modeled for UTF-16 and UTF-32")
    else .error (.error (.atom "badarg"))
  | some latin1 =>
    match scan data false with
    | none => .error (.error (.atom "badarg"))
    | some _ =>
      match convert latin1 data false [] [] with
      | (chars, pending, rest) => .ok (reply toBinary chars pending rest)

/-! Facts the lemmas on `characters_to_binary/2` and `characters_to_list/2` use. -/

private theorem lead1 : ∀ x, x < 128 → UInt8.ofNat x < 0x80 ∧ (UInt8.ofNat x).toNat = x := by decide

private theorem lead2 : ∀ x, x < 32 →
    ¬UInt8.ofNat (x + 0xC0) < 0x80 ∧ (UInt8.ofNat (x + 0xC0) &&& 0xE0 == 0xC0) = true ∧
    (UInt8.ofNat (x + 0xC0) &&& 0x1F).toNat = x ∧ (0xC2 ≤ UInt8.ofNat (x + 0xC0) ↔ 2 ≤ x) := by
  decide

private theorem lead3 : ∀ x, x < 16 →
    ¬UInt8.ofNat (x + 0xE0) < 0x80 ∧ (UInt8.ofNat (x + 0xE0) &&& 0xE0 == 0xC0) = false ∧
    (UInt8.ofNat (x + 0xE0) &&& 0xF0 == 0xE0) = true ∧ (UInt8.ofNat (x + 0xE0) &&& 0x0F).toNat = x ∧
    (UInt8.ofNat (x + 0xE0) == 0xE0) = decide (x = 0) ∧
    (UInt8.ofNat (x + 0xE0) &&& 0x0F == 0x0D) = decide (x = 13) := by
  decide

private theorem lead4 : ∀ x, x < 8 →
    ¬UInt8.ofNat (x + 0xF0) < 0x80 ∧ (UInt8.ofNat (x + 0xF0) &&& 0xE0 == 0xC0) = false ∧
    (UInt8.ofNat (x + 0xF0) &&& 0xF0 == 0xE0) = false ∧ (UInt8.ofNat (x + 0xF0) &&& 0xF8 == 0xF0) = true ∧
    (UInt8.ofNat (x + 0xF0) &&& 0x07).toNat = x ∧ (UInt8.ofNat (x + 0xF0) == 0xF0) = decide (x = 0) ∧
    decide (UInt8.ofNat (x + 0xF0) &&& 0x07 > 4) = decide (x > 4) ∧
    (UInt8.ofNat (x + 0xF0) &&& 0x07 == 4) = decide (x = 4) := by
  decide

private theorem trail : ∀ y, y < 64 →
    (UInt8.ofNat (y + 0x80) &&& 0xC0 == 0x80) = true ∧ (UInt8.ofNat (y + 0x80) &&& 0x3F).toNat = y ∧
    decide (UInt8.ofNat (y + 0x80) < 0xA0) = decide (y < 32) ∧
    decide (UInt8.ofNat (y + 0x80) < 0x90) = decide (y < 16) ∧
    (UInt8.ofNat (y + 0x80) &&& 0x20 != 0) = decide (32 ≤ y) ∧
    decide (UInt8.ofNat (y + 0x80) &&& 0x3F > 0x0F) = decide (15 < y) := by
  decide

private theorem utf8Char_encode (c : Char) (rest : List UInt8) :
    Conversions.utf8Char (String.utf8EncodeChar c ++ rest) = some (c, rest) := by
  have range : c.val.toNat < 0xD800 ∨ (0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000) := c.valid
  have ofNat : Char.ofNat c.val.toNat = c := Char.ofNat_toNat c
  unfold String.utf8EncodeChar
  generalize c.val.toNat = v at range ofNat ⊢
  by_cases h1 : v ≤ 0x7f
  · obtain ⟨l1, l2⟩ := lead1 v (by omega)
    simp only [h1, ite_true, List.cons_append, List.nil_append, Conversions.utf8Char, l1, l2, ofNat]
  by_cases h2 : v ≤ 0x7ff
  · obtain ⟨l1, l2, l3, l4⟩ := lead2 (v / 64 % 32) (by omega)
    obtain ⟨t1, t2, -⟩ := trail (v % 64) (by omega)
    simp only [h1, h2, ite_true, ite_false, List.cons_append, List.nil_append, Conversions.utf8Char,
      l1, l2, l3, l4, t1, t2]
    split
    · rw [show v / 64 % 32 * 64 + v % 64 = v by omega, ofNat]
    · rename_i h
      simp only [Bool.true_and, decide_eq_true_eq] at h
      omega
  by_cases h3 : v ≤ 0xffff
  · obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lead3 (v / 4096 % 16) (by omega)
    obtain ⟨t1, t2, t3, -, t5, -⟩ := trail (v / 64 % 64) (by omega)
    obtain ⟨u1, u2, -⟩ := trail (v % 64) (by omega)
    simp only [h1, h2, h3, ite_true, ite_false, List.cons_append, List.nil_append, Conversions.utf8Char,
      l1, l2, l3, l4, l5, l6, t1, t2, t3, t5, u1, u2, Bool.false_eq_true, ite_false]
    split
    · rw [show v / 4096 % 16 * 4096 + v / 64 % 64 * 64 + v % 64 = v by omega, ofNat]
    · rename_i h
      simp at h
      omega
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := lead4 (v / 262144 % 8) (by omega)
  obtain ⟨t1, t2, -, t4, -, t6⟩ := trail (v / 4096 % 64) (by omega)
  obtain ⟨u1, u2, -⟩ := trail (v / 64 % 64) (by omega)
  obtain ⟨w1, w2, -⟩ := trail (v % 64) (by omega)
  simp only [h1, h2, h3, ite_false, List.cons_append, List.nil_append, Conversions.utf8Char,
    l1, l2, l3, l4, l5, l6, l7, l8, t1, t2, t4, t6, u1, u2, w1, w2, Bool.false_eq_true, ite_true]
  split
  · rw [show v / 262144 % 8 * 262144 + v / 4096 % 64 * 4096 + v / 64 % 64 * 64 + v % 64 = v by omega,
      ofNat]
  · rename_i h
    simp at h
    omega

private theorem encode_cons (c : Char) : ∃ first tail, String.utf8EncodeChar c = first :: tail ∧
    Unicode.utf8Length first = tail.length + 1 := by
  have range : c.val.toNat < 0xD800 ∨ (0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000) := c.valid
  unfold String.utf8EncodeChar
  generalize c.val.toNat = v at range ⊢
  by_cases h1 : v ≤ 0x7f
  · obtain ⟨l1, -⟩ := lead1 v (by omega)
    simp only [h1, ite_true]
    exact ⟨_, _, rfl, by simp only [Unicode.utf8Length, l1, ite_true, List.length_nil]⟩
  by_cases h2 : v ≤ 0x7ff
  · obtain ⟨l1, l2, -⟩ := lead2 (v / 64 % 32) (by omega)
    simp only [h1, h2, ite_true, ite_false]
    exact ⟨_, _, rfl, by simp only [Unicode.utf8Length, l1, l2, ite_false, ite_true, List.length_cons,
      List.length_nil]⟩
  by_cases h3 : v ≤ 0xffff
  · obtain ⟨l1, l2, l3, -⟩ := lead3 (v / 4096 % 16) (by omega)
    simp only [h1, h2, h3, ite_true, ite_false]
    exact ⟨_, _, rfl, by simp only [Unicode.utf8Length, l1, l2, l3, ite_false, ite_true,
      Bool.false_eq_true, List.length_cons, List.length_nil]⟩
  · obtain ⟨l1, l2, l3, l4, -⟩ := lead4 (v / 262144 % 8) (by omega)
    simp only [h1, h2, h3, ite_false]
    exact ⟨_, _, rfl, by simp only [Unicode.utf8Length, l1, l2, l3, l4, ite_false, ite_true,
      Bool.false_eq_true, List.length_cons, List.length_nil]⟩

private theorem decode_encode (cs : List Char) (fuel offset : Nat) (chars : List Char)
    (enough : (cs.flatMap String.utf8EncodeChar).length ≤ fuel) :
    Unicode.decode fuel (cs.flatMap String.utf8EncodeChar) offset chars = (cs.reverse ++ chars, [], none) := by
  induction cs generalizing fuel offset chars with
  | nil => cases fuel <;> rfl
  | cons c cs ih =>
    obtain ⟨first, tail, encoded, length⟩ := encode_cons c
    have decoded := utf8Char_encode c (cs.flatMap String.utf8EncodeChar)
    rw [encoded] at decoded
    simp only [List.flatMap_cons, encoded, List.cons_append, List.length_cons, List.length_append] at enough ⊢
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.cons_append] at decoded
    rw [Unicode.decode, length, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp only [List.length_take, List.length_append]; omega)),
      decoded]
    simp only
    rw [ih fuel _ _ (by omega)]
    simp

private theorem toUTF8_eq (s : String) : s.toUTF8 = ⟨(s.toList.flatMap String.utf8EncodeChar).toArray⟩ := by
  apply ByteArray.ext
  rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := s), String.toByteArray_ofList,
    String.ofList_toList, List.utf8Encode, List.data_toByteArray]

private theorem scan_chars (cs : List Char) :
    Unicode.scan (Term.list (cs.map fun c => .integer c.toNat)) false = some true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have range : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
    have small : Unicode.small c.toNat = true := by
      simp only [Unicode.small, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp only [List.map_cons, Term.list, Unicode.scan, small, ite_true] at ih ⊢
    exact ih

private theorem character_char (c : Char) : Unicode.character false c.toNat = some c := by
  have range : c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat < 0x110000) := c.valid
  have valid : 0 ≤ (c.toNat : Int) ∧ (c.toNat : Int) < 0x110000 ∧
      ¬(0xD800 ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ 0xDFFF) := by omega
  simp only [Unicode.character, Bool.false_eq_true, ite_false]
  rw [ite_eq_left_of_eq_true _ _ (eq_true valid), Int.toNat_natCast, Char.ofNat_toNat]

private theorem convert_chars (cs : List Char) (chars : List Char) :
    Unicode.convert false (Term.list (cs.map fun c => .integer c.toNat)) false chars [] =
      (cs.reverse ++ chars, [], none) := by
  induction cs generalizing chars with
  | nil => rw [List.map_nil, Term.list, Unicode.convert.eq_2, List.reverse_nil, List.nil_append]
  | cons c cs ih =>
    rw [List.map_cons, Term.list, Unicode.convert.eq_1, Unicode.convert.eq_3, character_char]
    dsimp only
    rw [ih]
    simp

private theorem charList_list (cs : List Char) (rest : List Term) :
    Unicode.charList cs (Term.list rest) = Term.list (cs.reverse.map (fun c => .integer c.toNat) ++ rest) := by
  induction cs generalizing rest with
  | nil => rfl
  | cons c cs ih =>
    simp only [Unicode.charList]
    rw [show Term.cons (.integer c.toNat) (Term.list rest) = Term.list (.integer c.toNat :: rest) from rfl, ih]
    simp

private theorem convert_binary (s : String) :
    Unicode.convert false (.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _)) false [] [] =
      (s.toList.reverse, [], none) := by
  rw [Unicode.convert.eq_4]
  simp only [Bool.false_eq_true, ite_false, Unicode.binaryChars, toUTF8_eq]
  rw [decode_encode _ _ _ _ (by simp)]
  simp

end Lynx.Unicode

namespace Erlang.unicode
open Lynx

/-- A list holding a single bitstring converts as that bitstring, whose rest is
then not wrapped in a list. -/
def «characters_to_binary/2» (data encoding : Term) : Except Exception Term :=
  match data with
  | .cons (.bitstring bytes last valid) .nil =>
    Unicode.characters true (.bitstring bytes last valid) encoding
  | data => Unicode.characters true data encoding

/-- Unlike `characters_to_binary/2`, a list holding a single binary keeps its rest
in a list. -/
def «characters_to_list/2» (data encoding : Term) : Except Exception Term :=
  Unicode.characters false data encoding

/-- A list of characters converts to itself. -/
theorem «characters_to_list/2_chars» (cs : List Char) :
    «characters_to_list/2» (Term.list (cs.map fun c => .integer c.toNat)) (.atom "unicode") =
      .ok (Term.list (cs.map fun c => .integer c.toNat)) := by
  simp only [«characters_to_list/2», Unicode.characters, Unicode.encoding, Unicode.scan_chars,
    Unicode.convert_chars, List.append_nil, Unicode.reply, Unicode.output, Bool.false_eq_true, ite_false]
  rw [show Term.nil = Term.list [] from rfl, Unicode.charList_list]
  simp

/-- The characters of a string convert to its UTF-8 encoding. -/
theorem «characters_to_binary/2_chars» (s : String) :
    «characters_to_binary/2» (Term.list (s.toList.map fun c => .integer c.toNat))
      (.atom "unicode") = .ok (.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _)) := by
  have result : Unicode.characters true (Term.list (s.toList.map fun c => .integer c.toNat)) (.atom "unicode") =
      .ok (.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _)) := by
    simp only [Unicode.characters, Unicode.encoding, Unicode.scan_chars, Unicode.convert_chars, List.append_nil,
      Unicode.reply, Unicode.output, ite_true, List.reverse_reverse, Unicode.binary, Unicode.toUTF8_eq]
  cases h : s.toList with
  | nil => simp only [h] at result; exact result
  | cons c cs => simp only [h] at result; exact result

/-- The UTF-8 encoding of a string converts to its characters. -/
theorem «characters_to_list/2_binary» (s : String) :
    «characters_to_list/2» (.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _))
      (.atom "unicode") = .ok (Term.list (s.toList.map fun c => .integer c.toNat)) := by
  simp only [«characters_to_list/2», Unicode.characters, Unicode.encoding, Unicode.scan,
    Unicode.convert_binary, Unicode.reply, Unicode.output, Bool.false_eq_true, ite_false, ite_true]
  rw [show Term.nil = Term.list [] from rfl, Unicode.charList_list]
  simp

/-- The UTF-8 encoding of a string converts to itself. -/
theorem «characters_to_binary/2_binary» (s : String) :
    «characters_to_binary/2» (.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _))
      (.atom "unicode") = .ok (.bitstring s.toUTF8 0 (Term.Bitstring.valid_aligned _)) := by
  simp only [«characters_to_binary/2», Unicode.characters, Unicode.encoding, Unicode.scan,
    Unicode.convert_binary, Unicode.reply, Unicode.output, ite_true, List.reverse_reverse, Unicode.binary]
  simp only [Unicode.toUTF8_eq]

end Erlang.unicode
