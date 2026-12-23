module

import Lynx.Modules.Erlang.binary
meta import Lynx.Modules.Erlang.binary
meta import LynxTest.ProofAudit

namespace LynxTest.Modules.Binary
open Lynx

private meta def bin (text : String) : Term :=
  .bitstring text.toUTF8 0 (Term.Bitstring.valid_aligned _)

private meta def bins (texts : List String) : Term := Term.list (texts.map bin)

private meta def badarg : Except Exception Term := .error (.error (.atom "badarg"))

private meta def global : Term := Term.list [.atom "global"]

private meta def scope (start length : Int) : Term :=
  .tuple #[.atom "scope", .tuple #[.integer start, .integer length]]

private meta def same (left right : Except Exception Term) : Bool :=
  match left, right with
  | .ok a, .ok b => Term.equalExact (Term.fuel a b) a b
  | .error (.error a), .error (.error b) => Term.equalExact (Term.fuel a b) a b
  | _, _ => false

-- Expected values come from Erlang/OTP 29.1.2.
private meta def splitCases : List ((Term × Term × Term) × Except Exception Term) := [
  ((bin "a&b&c", bin "&", .nil), .ok (bins ["a", "b&c"])),
  ((bin "a&b&c", bin "&", global), .ok (bins ["a", "b", "c"])),
  ((bin "&a&&b&", bin "&", global), .ok (bins ["", "a", "", "b", ""])),
  ((bin "&a&&b&", bin "&", Term.list [.atom "global", .atom "trim"]), .ok (bins ["", "a", "", "b"])),
  ((bin "&a&&b&", bin "&", Term.list [.atom "global", .atom "trim_all"]), .ok (bins ["a", "b"])),
  ((bin "abc", bin "&", global), .ok (bins ["abc"])),
  ((bin "", bin "&", global), .ok (bins [""])),
  ((bin "", bin "&", Term.list [.atom "global", .atom "trim"]), .ok .nil),
  ((bin "a,b,c", bin ",", Term.list [scope 2 3]), .ok (bins ["a,b", "c"])),
  ((bin "a,b,c", bin ",", Term.list [scope 2 3, .atom "global"]), .ok (bins ["a,b", "c"])),
  ((bin "a,b,c", bin ",", Term.list [scope 4 (-3), .atom "global"]), .ok (bins ["a", "b", "c"])),
  ((bin "abcab", bins ["a", "ab"], global), .ok (bins ["", "c", ""])),
  ((bin "abc", bin "", .nil), badarg),
  ((bin "abc", .nil, .nil), badarg),
  ((bin "abc", bin "b", Term.list [scope 2 5]), badarg),
  ((bin "abc", bin "b", Term.list [scope 0 10, scope 0 3]), badarg),
  ((bin "abc", bin "b", Term.list [.tuple #[.atom "scope", .atom "foo"], scope 0 3]), badarg),
  ((bin "ababa", bin "a", Term.list [scope 10 0, scope 5 (-3)]), badarg),
  ((bin "abc", bin "b", Term.list [.atom "bad"]), badarg),
  ((bin "ababa", bin "a", Term.list [scope 0 2, scope 5 (-3)]), .ok (bins ["ab", "ba"])),
  ((bin "ababa", bin "a", Term.list [scope 5 (-3), scope 0 2]), .ok (bins ["", "baba"])),
  ((bin "ababab", bin "a", Term.list [scope 0 3, scope 4 2, .atom "global"]), .ok (bins ["abab", "b"]))]

#guard splitCases.all fun ((subject, pattern, options), expected) =>
  same (Erlang.binary.«split/3» subject pattern options) expected

#guard same (Erlang.binary.«split/2» (bin "k=v=w") (bin "=")) (.ok (bins ["k", "v=w"]))

-- Big-endian bytes, at least one, from Erlang/OTP 29.1.2.
private meta def unsignedCases : List (Int × Except Exception Term) := [
  (0, .ok (.bitstring ⟨#[0]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (255, .ok (.bitstring ⟨#[255]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (256, .ok (.bitstring ⟨#[1, 0]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (2 ^ 64 + 5, .ok (.bitstring ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 5]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (-1, badarg)]

#guard unsignedCases.all fun (input, expected) => same (Erlang.binary.«encode_unsigned/1» (.integer input)) expected
#guard same (Erlang.binary.«encode_unsigned/1» (.atom "a")) badarg

private meta def matchCases : List ((Term × Term × Term) × Except Exception Term) := [
  ((bin "a[b]", bin "[", .nil), .ok (.tuple #[.integer 1, .integer 1])),
  ((bin "ab", bin "[", .nil), .ok (.atom "nomatch")),
  ((bin "abcab", bins ["a", "ab"], .nil), .ok (.tuple #[.integer 0, .integer 2])),
  ((bin "abcab", bin "ab", Term.list [scope 1 4]), .ok (.tuple #[.integer 3, .integer 2])),
  ((bin "abcab", bin "ab", Term.list [scope 1 3]), .ok (.atom "nomatch"))]

#guard matchCases.all fun ((subject, pattern, options), expected) =>
  same (Erlang.binary.«match/3» subject pattern options) expected

-- Compiled patterns, from Erlang/OTP 29.1.2. Compiling allocates the
-- process's next reference, which names the patterns, and nothing on `badarg`.
private meta def compile (pattern : Term) (env : Environment := {}) : Outcome Term × Environment :=
  Result.run (Erlang.binary.«compile_pattern/1» (Dispatcher.ofTable [] 0) pattern) env []

private meta def compiled (pattern : Term) (env : Environment := {}) : Term :=
  match (compile pattern env).1 with
  | .ok term => term
  | _ => .nil

private meta def compileCases : List (Term × Option String) := [
  (bin "ab", some "bm"), (bins ["ab"], some "bm"), (bins ["a", "a"], some "ac"),
  (bin "", none), (.nil, none), (bins [""], none), (bins ["a", ""], none),
  (Term.list [bin "a", .bitstring ⟨#[194]⟩ 7 (by decide)], none), (.cons (bin "a") (bin "b"), none),
  (.bitstring ⟨#[32]⟩ 3 (by decide), none), (Term.list [.atom "a"], none), (compiled (bin "a"), none)]

#guard compileCases.all fun (pattern, tag) =>
  match compile pattern, tag with
  | (.ok (.tuple ⟨[.atom name, .reference [1] (some (.binaryPattern _))]⟩), { refCounter := 1, .. }),
    some expected => name == expected
  | (.error (.error (.atom "badarg")), { refCounter := 0, .. }), none => true
  | _, _ => false

-- Each compilation takes the next reference.
#guard match (compile (bin "a") { refCounter := 4 }).1 with
  | .ok (.tuple ⟨[_, .reference [5] _]⟩) => true
  | _ => false

/-- A `{Tag, Ref}` with the tag of the other kind of compiled pattern. -/
private meta def retag (tag : String) : Term → Term
  | .tuple ⟨[_, reference]⟩ => .tuple #[.atom tag, reference]
  | term => term

-- Searches take compiled patterns only as `compile_pattern/1` returned them.
private meta def compiledCases : List (Term × Except Exception Term × Except Exception Term) := [
  (compiled (bin "a"), .ok (.tuple #[.integer 2, .integer 1]), .ok (bins ["xb", "b"])),
  (compiled (bins ["a", "b"]), .ok (.tuple #[.integer 1, .integer 1]), .ok (bins ["x", "", "", ""])),
  (retag "ac" (compiled (bin "a")), badarg, badarg),
  (retag "bm" (compiled (bins ["a", "b"])), badarg, badarg),
  (retag "cm" (compiled (bin "a")), badarg, badarg),
  (.tuple #[.atom "bm", .reference [1]], badarg, badarg),
  (.tuple #[.atom "bm", bin "a"], badarg, badarg),
  (.tuple #[.atom "bm", .reference [1] (some (.binaryPattern [[97]])), .atom "x"], badarg, badarg)]

#guard compiledCases.all fun (pattern, matched, split) =>
  same (Erlang.binary.«match/2» (bin "xbab") pattern) matched &&
    same (Erlang.binary.«split/3» (bin "xbab") pattern global) split

#guard same (Erlang.binary.«match/2» (.atom "xbab") (compiled (bin "a"))) badarg

#guard same (Erlang.binary.«last/1» (bin "ab]")) (.ok (.integer 93))
#guard same (Erlang.binary.«last/1» (bin "")) badarg

private meta def atCases : List ((Term × Term) × Except Exception Term) := [
  ((bin "abc", .integer 0), .ok (.integer 97)),
  ((bin "abc", .integer 2), .ok (.integer 99)),
  ((bin "abc", .integer 3), badarg),
  ((bin "abc", .integer (-1)), badarg),
  ((bin "abc", .integer (2 ^ 64)), badarg),
  ((bin "", .integer 0), badarg),
  ((bin "abc", .atom "a"), badarg),
  ((.bitstring ⟨#[97, 32]⟩ 3 (by decide), .integer 0), badarg),
  ((.atom "a", .integer 0), badarg)]

#guard atCases.all fun ((subject, index), expected) =>
  same (Erlang.binary.«at/2» subject index) expected

private meta def copyCases : List ((Term × Term) × Except Exception Term) := [
  ((bin "ab", .integer 3), .ok (bin "ababab")),
  ((bin "ab", .integer 0), .ok (bin "")),
  ((bin "", .integer 5), .ok (bin "")),
  ((bin "", .integer (2 ^ 64 - 1)), .ok (bin "")),
  ((bin "", .integer (2 ^ 64)), badarg),
  ((bin "ab", .integer (-1)), badarg),
  ((bin "ab", .atom "a"), badarg),
  ((.bitstring ⟨#[32]⟩ 3 (by decide), .integer 2), badarg),
  ((.atom "a", .integer 1), badarg),
  ((bin "ab", .integer (2 ^ 60)), .error (.error (.atom "system_limit")))]

#guard copyCases.all fun ((subject, count), expected) =>
  same (Erlang.binary.«copy/2» subject count) expected

#guard same (Erlang.binary.«copy/1» (bin "ab")) (.ok (bin "ab"))
#guard same (Erlang.binary.«copy/1» (bin "")) (.ok (bin ""))
#guard same (Erlang.binary.«copy/1» (.atom "a")) badarg

/-- `split/2` cuts at the first separator, whatever follows it, so a later
separator stays in the second part. A subject without the separator is left
whole, and one with the separator earlier is cut there instead. -/
theorem split_first_separator (after : List UInt8) (n : Nat) :
    Erlang.binary.«split/2» (Binary.binary (107 :: 61 :: after)) (Binary.binary [61]) =
      .ok (Term.list [Binary.binary [107], Binary.binary after]) ∧
    Erlang.binary.«split/2» (Binary.binary (List.replicate n 107)) (Binary.binary [61]) =
      .ok (Term.list [Binary.binary (List.replicate n 107)]) ∧
    Erlang.binary.«split/2» (Binary.binary [107, 61, 118, 61, 119]) (Binary.binary [61]) ≠
      .ok (Term.list [Binary.binary [107, 61, 118], Binary.binary [119]]) := by
  refine ⟨Erlang.binary.split_first 61 [107] after (by decide),
    Erlang.binary.split_absent 61 _ (by simp), fun split => ?_⟩
  have first := Erlang.binary.split_first 61 [107] [118, 61, 119] (by decide)
  simp only [List.cons_append, List.nil_append] at first
  have := first.symm.trans split
  simp [Term.list, Binary.binary] at this

/-- `match/2` finds the first occurrence of a byte, whatever follows it, and
`nomatch` in a subject without it. -/
theorem match_first_occurrence (after : List UInt8) (n : Nat) :
    Erlang.binary.«match/2» (Binary.binary (107 :: 118 :: 61 :: after)) (Binary.binary [61]) =
      .ok (.tuple #[.integer 2, .integer 1]) ∧
    Erlang.binary.«match/2» (Binary.binary (List.replicate n 107)) (Binary.binary [61]) =
      .ok (.atom "nomatch") ∧
    Erlang.binary.«match/2» (Binary.binary [61, 118, 61]) (Binary.binary [61]) =
      .ok (.tuple #[.integer 0, .integer 1]) :=
  ⟨Erlang.binary.match_first 61 [107, 118] after (by decide),
    Erlang.binary.match_absent 61 _ (by simp), rfl⟩

/-- A global split gives back the parts between the separators when no part
holds the separator, whatever the parts are. -/
theorem split_global_between (before after : List UInt8) (clean : 38 ∉ before) (clean' : 38 ∉ after) :
    Erlang.binary.«split/3» (Binary.binary (before ++ 38 :: after)) (Binary.binary [38])
        (Term.list [.atom "global"]) = .ok (Term.list [Binary.binary before, Binary.binary after]) := by
  have := Erlang.binary.split_global_intercalate 38 [before, after] (by simp) (by simp [clean, clean'])
  simpa [List.intercalate, Binary.binary] using this

/-- `last/1` and `at/2` read a byte whatever the bytes around it, and an index
at the size is out of range. -/
theorem last_and_at (before after : List UInt8) :
    Erlang.binary.«last/1» (Binary.binary (before ++ [93])) = .ok (.integer 93) ∧
    Erlang.binary.«at/2» (Binary.binary (97 :: 98 :: after)) (.integer 1) = .ok (.integer 98) ∧
    Erlang.binary.«at/2» (Binary.binary [97, 98]) (.integer 2) = .error (.error (.atom "badarg")) := by
  refine ⟨?_, ?_, rfl⟩
  · unfold Binary.binary
    rw [Erlang.binary.last_binary (before ++ [93]) (by simp)]
    simp
  · exact Erlang.binary.at_binary (97 :: 98 :: after) 1 (by simp)

/-- `copy/1` returns a binary unchanged, so copying twice does too, while a
bitstring with trailing bits is not copied. -/
theorem copy_binary_twice (bytes : List UInt8) :
    (Erlang.binary.«copy/1» (Binary.binary bytes) >>= Erlang.binary.«copy/1») =
      .ok (Binary.binary bytes) ∧
    Erlang.binary.«copy/1» (.bitstring ⟨#[32]⟩ 3 (by decide)) = .error (.error (.atom "badarg")) := by
  refine ⟨?_, rfl⟩
  simp only [Binary.binary, Erlang.binary.copy_binary, Except.ok_bind]

/-- `copy/2` repeats a binary while the result fits: zero copies of anything,
any count of the empty binary, and one copy of a byte short of the limit,
which `system_limit` stops. -/
theorem copy_fits (bytes : List UInt8) (n : Nat) (word : n < 2 ^ 64) :
    Erlang.binary.«copy/2» (Binary.binary bytes) (.integer 0) = .ok (Binary.binary []) ∧
    Erlang.binary.«copy/2» (Binary.binary []) (.integer n) = .ok (Binary.binary []) ∧
    Erlang.binary.«copy/2» (Binary.binary [1]) (.integer ((2 ^ 64 - 1) / 8 - 1 : Nat)) =
      .ok (Binary.binary (List.replicate ((2 ^ 64 - 1) / 8 - 1) 1)) ∧
    Erlang.binary.«copy/2» (Binary.binary [1]) (.integer ((2 ^ 64 - 1) / 8)) =
      .error (.error (.atom "system_limit")) := by
  unfold Binary.binary
  refine ⟨?_, ?_, ?_, rfl⟩
  · simpa using Erlang.binary.copy_count bytes 0 (by decide) (.inl rfl)
  · simpa using Erlang.binary.copy_count [] n word (.inr (.inl rfl))
  · have := Erlang.binary.copy_count [1] ((2 ^ 64 - 1) / 8 - 1) (by decide) (.inr (.inr (by decide)))
    rw [this, List.flatten_replicate_singleton]

end LynxTest.Modules.Binary

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.binary
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Binary
