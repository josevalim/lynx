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

end LynxTest.Modules.Binary

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.binary
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Binary
