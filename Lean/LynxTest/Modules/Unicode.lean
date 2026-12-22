module

import Lynx.Modules.Erlang.unicode
meta import Lynx.Modules.Erlang.unicode

namespace LynxTest.Modules.Unicode
open Lynx

private meta def bin (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

private meta def ints (values : List Int) : Term := Term.list (values.map .integer)

private meta def badarg : Except Exception Term := .error (.error (.atom "badarg"))

private meta def failed (reason : String) (converted rest : Term) : Except Exception Term :=
  .ok (.tuple #[.atom reason, converted, rest])

private meta def same (left right : Except Exception Term) : Bool :=
  match left, right with
  | .ok a, .ok b => Term.equalExact (Term.fuel a b) a b
  | .error (.error a), .error (.error b) => Term.equalExact (Term.fuel a b) a b
  | _, _ => false

private meta def unicode : Term := .atom "unicode"

/-! Data and what `characters_to_binary/2` and `characters_to_list/2` return for it in
`unicode`, from Erlang/OTP 29. -/

private meta def cases : List (Term × Except Exception Term × Except Exception Term) := [
  -- Characters, binaries and nested lists.
  (Term.list [.integer 104, .integer 233, bin [120], ints [0x1F600]],
    .ok (bin [104, 195, 169, 120, 240, 159, 152, 128]), .ok (ints [104, 233, 120, 0x1F600])),
  (.cons (.integer 104) (bin [105]), .ok (bin [104, 105]), .ok (ints [104, 105])),
  (.nil, .ok (bin []), .ok .nil),
  -- An invalid byte, and a binary that ends inside a character.
  (bin [104, 255, 105], failed "error" (bin [104]) (bin [255, 105]),
    failed "error" (ints [104]) (bin [255, 105])),
  (bin [104, 0xC3], failed "incomplete" (bin [104]) (bin [0xC3]),
    failed "incomplete" (ints [104]) (bin [0xC3])),
  -- A truncated character whose bytes cannot continue it is invalid. OTP returns its
  -- bytes apart, as [<<16#E2>>, <<16#41>>], when it converts in chunks and one ends
  -- after the first byte.
  (bin [0xE2, 0x41], failed "error" (bin []) (bin [0xE2, 0x41]),
    failed "error" .nil (bin [0xE2, 0x41])),
  -- Bytes at the end that continue their first one are incomplete, even when no byte
  -- after them could complete a character.
  (bin [0xC0], failed "incomplete" (bin []) (bin [0xC0]), failed "incomplete" .nil (bin [0xC0])),
  (bin [65, 0xF5], failed "incomplete" (bin [65]) (bin [0xF5]),
    failed "incomplete" (ints [65]) (bin [0xF5])),
  (bin [0xED, 0xA0], failed "incomplete" (bin []) (bin [0xED, 0xA0]),
    failed "incomplete" .nil (bin [0xED, 0xA0])),
  (Term.list [bin [0xF4], bin [0x90]], failed "incomplete" (bin []) (bin [0xF4, 0x90]),
    failed "incomplete" .nil (bin [0xF4, 0x90])),
  -- Overlong encodings and surrogates.
  (bin [0xC0, 0x80], failed "error" (bin []) (bin [0xC0, 0x80]),
    failed "error" .nil (bin [0xC0, 0x80])),
  (bin [0xED, 0xA0, 0x80], failed "error" (bin []) (bin [0xED, 0xA0, 0x80]),
    failed "error" .nil (bin [0xED, 0xA0, 0x80])),
  (ints [0xD800], failed "error" (bin []) (ints [0xD800]), failed "error" .nil (ints [0xD800])),
  (ints [65, 0x110000, 66], failed "error" (bin [65]) (ints [0x110000, 66]),
    failed "error" (ints [65]) (ints [0x110000, 66])),
  -- `characters_to_binary/2` converts a list of one binary as that binary.
  (Term.list [bin [104, 255]], failed "error" (bin [104]) (bin [255]),
    failed "error" (ints [104]) (Term.list [bin [255]])),
  -- An invalid element keeps the rest of each list it is in.
  (Term.list [Term.list [.integer 65, .integer 0xD800, .integer 66], .integer 67],
    failed "error" (bin [65]) (Term.list [ints [0xD800, 66], .integer 67]),
    failed "error" (ints [65]) (Term.list [ints [0xD800, 66], .integer 67])),
  (.cons (.integer 65) (bin [255]), failed "error" (bin [65]) (bin [255]),
    failed "error" (ints [65]) (bin [255])),
  -- A character may continue into the next binary, but not into an integer.
  (Term.list [bin [0xC3], bin [0xA9]], .ok (bin [0xC3, 0xA9]), .ok (ints [0xE9])),
  (Term.list [bin [0xE2], bin [], bin [0x82], bin [0xAC]], .ok (bin [0xE2, 0x82, 0xAC]),
    .ok (ints [0x20AC])),
  (Term.list [bin [0xC3], .integer 65], failed "error" (bin []) (Term.list [bin [0xC3], ints [65]]),
    failed "error" .nil (Term.list [bin [0xC3], ints [65]])),
  (Term.list [bin [0xC3], bin [0x28]],
    failed "error" (bin []) (Term.list [bin [0xC3], Term.list [bin [0x28]]]),
    failed "error" .nil (Term.list [bin [0xC3], Term.list [bin [0x28]]])),
  (Term.list [bin [0xE2], bin [0x82]], failed "incomplete" (bin []) (bin [0xE2, 0x82]),
    failed "incomplete" .nil (bin [0xE2, 0x82])),
  -- Anything else raises badarg, unless OTP's first pass stopped at a bignum before it.
  (.atom "a", badarg, badarg),
  (.integer 65, badarg, badarg),
  (.cons (.integer 65) (.integer 66), badarg, badarg),
  (Term.list [.atom "a"], badarg, badarg),
  (.bitstring ⟨#[2]⟩ 7 (by decide), badarg, badarg),
  (Term.list [.integer (-1), .atom "a"], badarg, badarg),
  (Term.list [.integer (2 ^ 64), .atom "a"],
    failed "error" (bin []) (Term.list [.integer (2 ^ 64), .atom "a"]),
    failed "error" .nil (Term.list [.integer (2 ^ 64), .atom "a"])),
  (Term.list [.atom "a", .integer (2 ^ 64)], badarg, badarg)]

#guard cases.all fun (data, toBinary, toList) =>
  same (Erlang.unicode.«characters_to_binary/2» data unicode) toBinary &&
    same (Erlang.unicode.«characters_to_binary/2» data (.atom "utf8")) toBinary &&
    same (Erlang.unicode.«characters_to_list/2» data unicode) toList

-- In latin1, each byte is a character, and only characters up to 255 are valid.
#guard same (Erlang.unicode.«characters_to_binary/2» (Term.list [bin [104, 233], .integer 255])
  (.atom "latin1")) (.ok (bin [104, 195, 169, 195, 191]))
#guard same (Erlang.unicode.«characters_to_list/2» (Term.list [bin [0xC3], .integer 256])
  (.atom "latin1")) (failed "error" (ints [0xC3]) (ints [256]))

-- Encodings that are not ones raise badarg, while UTF-16 and UTF-32 are not modeled.
#guard same (Erlang.unicode.«characters_to_binary/2» (ints [65]) (.atom "latin2")) badarg
#guard same (Erlang.unicode.«characters_to_list/2» (ints [65]) (.tuple #[.atom "utf8", .atom "big"]))
  badarg
#guard match Erlang.unicode.«characters_to_list/2» (ints [65]) (.tuple #[.atom "utf16", .atom "little"]) with
  | .error .exhausted => true
  | _ => false

/-- The kernel evaluates conversions, as proofs of translated code do. -/
example :
    Erlang.unicode.«characters_to_binary/2» (Term.list [.integer 104, .bitstring ⟨#[0xC3]⟩ 0,
      .bitstring ⟨#[0xA9]⟩ 0]) (.atom "unicode") = .ok (.bitstring ⟨#[104, 0xC3, 0xA9]⟩ 0) ∧
    Erlang.unicode.«characters_to_list/2» (.bitstring ⟨#[104, 255]⟩ 0) (.atom "unicode") =
      .ok (.tuple #[.atom "error", Term.list [.integer 104], .bitstring ⟨#[255]⟩ 0]) :=
  ⟨by rfl, by rfl⟩

end LynxTest.Modules.Unicode
