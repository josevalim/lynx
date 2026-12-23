module

public import Lynx.Term
public import Lynx.Modules.Erlang.erlang.Guards

@[expose] public section

namespace Lynx.Binary
open Lynx

/-- The bytes of a binary. Bitstrings with trailing bits are not binaries. -/
def bytes? : Term → Option (List UInt8)
  | .bitstring bytes 0 _ => some bytes.data.toList
  | _ => none

def binary (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

/-- The elements of a proper list of nonempty binaries. -/
def patternList? : Term → Option (List (List UInt8))
  | .nil => some []
  | .cons element rest =>
    match bytes? element, patternList? rest with
    | some (byte :: bytes), some patterns => some ((byte :: bytes) :: patterns)
    | _, _ => none
  | _ => none

/-- A nonempty binary, or a nonempty list of them. -/
def patterns? (pattern : Term) : Option (List (List UInt8)) :=
  match pattern with
  | .cons _ _ => patternList? pattern
  | _ =>
    match bytes? pattern with
    | some (byte :: rest) => some [byte :: rest]
    | _ => none

/-- The bytes `[start, stop)` that a `{Start, Length}` part denotes, where a
negative length extends backwards from the start. -/
def scope? (size : Nat) : Term → Option (Nat × Nat)
  | .tuple ⟨[.integer start, .integer length]⟩ =>
    let stop := start + length
    let low := min start stop
    let high := max start stop
    if 0 ≤ low ∧ high ≤ size then some (low.toNat, high.toNat) else none
  | _ => none

/-- The length of the longest pattern that the bytes start with, within `limit` bytes. -/
def longest (patterns : List (List UInt8)) (bytes : List UInt8) (limit : Nat) :
    Option Nat :=
  patterns.foldl (fun best pattern =>
    if pattern.length ≤ limit ∧ pattern.isPrefixOf bytes then
      match best with
      | some length => some (max length pattern.length)
      | none => some pattern.length
    else best) none

/-- The leftmost match within `[low, high)` of the bytes from `offset` on, as an
absolute position and length. -/
def find (patterns : List (List UInt8)) (low high : Nat) :
    List UInt8 → Nat → Option (Nat × Nat)
  | [], _ => none
  | bytes@(_ :: rest), offset =>
    if high ≤ offset then none
    else if offset < low then find patterns low high rest (offset + 1)
    else match longest patterns bytes (high - offset) with
      | some length => some (offset, length)
      | none => find patterns low high rest (offset + 1)

/-- The parts between matches. `fuel` bounds the number of matches, as each
match consumes at least one byte. -/
def parts (patterns : List (List UInt8)) (low high : Nat) (global : Bool) :
    Nat → List UInt8 → Nat → List (List UInt8)
  | 0, bytes, _ => [bytes]
  | fuel + 1, bytes, offset =>
    match find patterns low high bytes offset with
    | none => [bytes]
    | some (position, length) =>
      let part := bytes.take (position - offset)
      let rest := bytes.drop (position - offset + length)
      if global then part :: parts patterns low high global fuel rest (position + length)
      else [part, rest]

structure SplitOptions where
  scope : Option Term := none
  global : Bool := false
  trim : Bool := false
  trimAll : Bool := false

/-- The options of `split/3` on a subject of `size` bytes, or none when one is
invalid. Every `{scope, Part}` must be in range, as OTP's
`parse_split_opts_list` checks each, and a later scope replaces an earlier one. -/
def splitOptions? (size : Nat) : List Term → Option SplitOptions
  | [] => some {}
  | option :: rest => (splitOptions? size rest).bind fun options =>
    match option with
    | .atom "global" => some { options with global := true }
    | .atom "trim" => some { options with trim := true }
    | .atom "trim_all" => some { options with trimAll := true }
    | .tuple ⟨[.atom "scope", part]⟩ =>
      (scope? size part).bind fun _ =>
        match options.scope with
        | some _ => some options
        | none => some { options with scope := some part }
    | _ => none

/-- The tag of compiled patterns: `bm` for one, which OTP searches for with
Boyer-Moore, and `ac` for more, with Aho-Corasick. -/
def compiledTag (patterns : List (List UInt8)) : String :=
  if patterns.length == 1 then "bm" else "ac"

/-- The patterns a search takes: a pattern (`patterns?`), or the `{Tag, Ref}`
`compile_pattern/1` returned, whose tag must be the one it was compiled with. -/
def searchPatterns? (pattern : Term) : Option (List (List UInt8)) :=
  match pattern with
  | .tuple ⟨[.atom tag, .reference _ (some (.binaryPattern patterns))]⟩ =>
    if tag == compiledTag patterns then some patterns else none
  | _ => patterns? pattern

def badarg : Except Exception Term := .error (.error (.atom "badarg"))

/-- The bytes `[low, high)` that the last of `match/3`'s options, each a
`{scope, Part}`, denotes, `range` when there are none, or none when an option
is not such a tuple or its part is out of range. -/
def matchScope? (size : Nat) : Option (Nat × Nat) → List Term → Option (Nat × Nat)
  | range, [] => range
  | none, _ :: _ => none
  | some _, option :: rest =>
    match option with
    | .tuple ⟨[.atom "scope", part]⟩ => matchScope? size (scope? size part) rest
    | _ => none

end Lynx.Binary

namespace Erlang.binary
open Lynx Lynx.Binary

/-- Split a binary at the occurrences of a pattern, the first one by default
and all of them with `global`. `trim` removes trailing empty parts, and
`trim_all` removes every empty part. A `{scope, Part}` restricts matches to
`Part`, a later scope replaces an earlier one, and every scope must be in
range. -/
def «split/3» (subject pattern options : Term) : Except Exception Term :=
  match bytes? subject with
  | some bytes =>
    match searchPatterns? pattern, (Term.properList? options).bind (splitOptions? bytes.length) with
    | some patterns, some options =>
      let range := match options.scope with
        | none => some (0, bytes.length)
        | some part => scope? bytes.length part
      match range with
      | some (low, high) =>
        let split := parts patterns low high options.global bytes.length bytes 0
        let split :=
          if options.trimAll then split.filter (· ≠ [])
          else if options.trim then (split.reverse.dropWhile (· = [])).reverse
          else split
        .ok (Term.list (split.map binary))
      | none => badarg
    | _, _ => badarg
  | none => badarg

/-- Compile a nonempty binary, or a nonempty list of them, for searches: to
`{bm, Ref}` for one and `{ac, Ref}` for more. The reference is the process's
next one, as `make_ref/0` allocates it, and names the patterns. -/
def «compile_pattern/1» (_ : Dispatcher) (pattern : Term) : Result :=
  match patterns? pattern with
  | some patterns => do
    let env ← get
    let id := env.refCounter + 1
    set { env with refCounter := id }
    .ok (.tuple #[.atom (compiledTag patterns),
      .reference (env.currentPid ++ [id]) (some (.binaryPattern patterns))])
  | none => .error (.error (.atom "badarg"))

theorem compile_pattern_apply (dispatcher : Dispatcher) (pattern : Term) (env : Environment) :
    «compile_pattern/1» dispatcher pattern env =
      match patterns? pattern with
      | some patterns =>
        (.ok (.tuple #[.atom (compiledTag patterns),
          .reference (env.currentPid ++ [env.refCounter + 1]) (some (.binaryPattern patterns))]),
          { env with refCounter := env.refCounter + 1 })
      | none => (.error (.error (.atom "badarg")), env) := by
  unfold «compile_pattern/1»
  split
  · rename_i patterns _
    change (Result.get fun initial => Result.set { initial with refCounter := initial.refCounter + 1 }
      (.ok (Term.tuple #[.atom (compiledTag patterns), .reference (initial.currentPid ++ [initial.refCounter + 1])
        (some (.binaryPattern patterns))]))) env = _
    simp
  · simp

/-- Searches take the patterns `compile_pattern/1` compiled. -/
@[simp] theorem searchPatterns?_compiled (patterns : List (List UInt8)) (id : List Nat) :
    searchPatterns? (.tuple #[.atom (compiledTag patterns), .reference id (some (.binaryPattern patterns))]) =
      some patterns := by
  simp [searchPatterns?]

def «split/2» (subject pattern : Term) : Except Exception Term :=
  «split/3» subject pattern .nil

/-- The position and length of the leftmost match, preferring the longest
pattern at that position, or `nomatch`. A `{scope, Part}` restricts matches
to `Part`, and a later scope replaces an earlier one. -/
def «match/3» (subject pattern options : Term) : Except Exception Term :=
  match bytes? subject, searchPatterns? pattern, Term.properList? options with
  | some bytes, some patterns, some options =>
    match matchScope? bytes.length (some (0, bytes.length)) options with
    | some (low, high) =>
      match find patterns low high bytes 0 with
      | some (position, length) => .ok (.tuple #[.integer position, .integer length])
      | none => .ok (.atom "nomatch")
    | none => badarg
  | _, _, _ => badarg

def «match/2» (subject pattern : Term) : Except Exception Term :=
  «match/3» subject pattern .nil

def «part/3» (subject position length : Term) : Except Exception Term :=
  Erlang.erlang.«binary_part/3» subject position length

theorem «part/3_binary_part» (subject position length : Term) :
    «part/3» subject position length = Erlang.erlang.«binary_part/3» subject position length :=
  rfl

def «part/2» (subject range : Term) : Except Exception Term :=
  Erlang.erlang.«binary_part/2» subject range

theorem «part/2_binary_part» (subject range : Term) :
    «part/2» subject range = Erlang.erlang.«binary_part/2» subject range :=
  rfl

end Erlang.binary

namespace Lynx.Binary
open Lynx

/-- The bytes of a natural number, least significant first, at least one, within
`fuel` bytes. -/
def unsignedBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n => if n < 256 then [UInt8.ofNat n] else UInt8.ofNat (n % 256) :: unsignedBytes fuel (n / 256)

end Lynx.Binary

namespace Erlang.binary
open Lynx Lynx.Binary

/-- The big-endian bytes of a non-negative integer, at least one. -/
def «encode_unsigned/1» : Term → Except Exception Term
  | .integer n => if n < 0 then badarg else .ok (binary (unsignedBytes (n.toNat + 1) n.toNat).reverse)
  | _ => badarg

def «last/1» (subject : Term) : Except Exception Term :=
  match bytes? subject with
  | some bytes =>
    match bytes.getLast? with
    | some byte => .ok (.integer byte.toNat)
    | none => badarg
  | none => badarg

/-- The byte at a zero-based index of a binary. OTP also rejects indexes from
`(2^64 - 1) / 8` on, which no binary reaches. -/
def «at/2» (subject index : Term) : Except Exception Term :=
  match bytes? subject, index with
  | some bytes, .integer n =>
    if n < 0 then badarg
    else match bytes[n.toNat]? with
      | some byte => .ok (.integer byte.toNat)
      | none => badarg
  | _, _ => badarg

end Erlang.binary

namespace Lynx.Binary
open Lynx

/-- `copy/2` raises `system_limit` from `(2^64 - 1) / bits` copies of a
`bits`-bit subject on. A large count reaches it without allocating. -/
def copyLimit (size : Nat) : Nat := (2 ^ 64 - 1) / (8 * size)

end Lynx.Binary

namespace Erlang.binary
open Lynx Lynx.Binary

/-- `count` copies of a binary, concatenated. As in OTP, the count must fit in
an unsigned 64-bit word, the subject must be a binary, and an empty result
needs no size check. -/
def «copy/2» (subject count : Term) : Except Exception Term :=
  match bytes? subject, count with
  | some bytes, .integer n =>
    if n < 0 ∨ 2 ^ 64 ≤ n then badarg
    else if n = 0 ∨ bytes = [] then .ok (binary [])
    else if copyLimit bytes.length ≤ n.toNat then .error (.error (.atom "system_limit"))
    else .ok (binary (List.replicate n.toNat bytes).flatten)
  | _, _ => badarg

/-- A copy of a binary. Lynx terms are values, so the copy equals the subject.
Like binary construction, it does not model the maximum binary size. -/
def «copy/1» (subject : Term) : Except Exception Term :=
  match bytes? subject with
  | some bytes => .ok (binary bytes)
  | none => badarg

end Erlang.binary

namespace Erlang.binary
open Lynx Lynx.Binary

private theorem binary_eq :
    binary = fun bytes => .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _) := rfl

private theorem bytes?_binary (bytes : List UInt8) :
    bytes? (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) = some bytes := by
  simp [bytes?]

private theorem longest_single (c : UInt8) (bytes : List UInt8) (limit : Nat) :
    longest [[c]] bytes limit =
      if 1 ≤ limit ∧ bytes.head? = some c then some 1 else none := by
  cases bytes with
  | nil => simp [longest]
  | cons b rest =>
    by_cases same : b = c
    · subst same; simp [longest]
    · simp [longest, same, Ne.symm same]

private theorem find_none (c : UInt8) (low high : Nat) :
    ∀ (bytes : List UInt8) (offset : Nat), c ∉ bytes →
      find [[c]] low high bytes offset = none
  | [], _, _ => by simp [find]
  | b :: rest, offset, absent => by
    simp only [List.mem_cons, not_or] at absent
    have ih := find_none c low high rest (offset + 1) absent.2
    have head : longest [[c]] (b :: rest) (high - offset) = none := by
      simp [longest_single, Ne.symm absent.1]
    rw [find, head, ih]
    split <;> (try split) <;> rfl

private theorem find_first (c : UInt8) (low high : Nat) (tail : List UInt8) :
    ∀ (before : List UInt8) (offset : Nat), c ∉ before → low ≤ offset →
      offset + before.length < high →
      find [[c]] low high (before ++ c :: tail) offset = some (offset + before.length, 1)
  | [], offset, _, lower, below => by
    simp only [List.length_nil, Nat.add_zero] at below
    have head : longest [[c]] (c :: tail) (high - offset) = some 1 := by
      simp [longest_single]; omega
    rw [List.nil_append, find, ite_eq_right (by omega), ite_eq_right (by omega), head]
    rfl
  | b :: rest, offset, absent, lower, below => by
    simp only [List.mem_cons, not_or] at absent
    simp only [List.length_cons] at below
    have ih := find_first c low high tail rest (offset + 1) absent.2 (by omega) (by omega)
    have head : longest [[c]] (b :: (rest ++ c :: tail)) (high - offset) = none := by
      simp [longest_single, Ne.symm absent.1]
    rw [List.cons_append, find, ite_eq_right (by omega), ite_eq_right (by omega), head, ih]
    simp only [List.length_cons]
    congr 2
    omega

private theorem length_le_intercalate (c : UInt8) :
    ∀ (separated : List (List UInt8)),
      separated.length ≤ (List.intercalate [c] separated).length + 1
  | [] => by simp
  | [_] => by simp
  | part :: next :: rest => by
    have := length_le_intercalate c (next :: rest)
    rw [List.intercalate_cons_cons]
    simp only [List.length_append, List.length_cons] at *
    omega

private theorem parts_global (c : UInt8) (high : Nat) :
    ∀ (separated : List (List UInt8)) (fuel offset : Nat), separated ≠ [] →
      (∀ part ∈ separated, c ∉ part) → separated.length ≤ fuel + 1 →
      offset + (List.intercalate [c] separated).length = high →
      parts [[c]] 0 high true fuel (List.intercalate [c] separated) offset = separated
  | [], _, _, nonempty, _, _, _ => absurd rfl nonempty
  | [part], fuel, offset, _, absent, _, _ => by
    have none := find_none c 0 high part offset (absent part (by simp))
    cases fuel <;> simp [parts, none]
  | part :: next :: rest, fuel, offset, _, absent, enough, size => by
    have partAbsent := absent part (by simp)
    have restAbsent : ∀ p ∈ next :: rest, c ∉ p := fun p mem => absent p (by simp [mem])
    rw [List.intercalate_cons_cons] at size ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at size
    obtain ⟨fuel, rfl⟩ : ∃ previous, fuel = previous + 1 :=
      ⟨fuel - 1, by simp only [List.length_cons] at enough; omega⟩
    have first := find_first c 0 high (List.intercalate [c] (next :: rest)) part offset
      partAbsent (Nat.zero_le _) (by omega)
    have ih := parts_global c high (next :: rest) fuel (offset + part.length + 1)
      (by simp) restAbsent (by simp only [List.length_cons] at enough ⊢; omega) (by omega)
    rw [List.append_assoc, List.singleton_append, parts, first]
    simp only [Nat.add_sub_cancel_left, ite_true]
    have take : List.take part.length (part ++ c :: List.intercalate [c] (next :: rest)) = part := by
      simp
    have drop : List.drop (part.length + 1) (part ++ c :: List.intercalate [c] (next :: rest)) =
        List.intercalate [c] (next :: rest) := by
      simp [List.drop_append]
    rw [take, drop, ih]

/-- Splitting at every separator recovers the parts that the separator joins. -/
theorem split_global_intercalate (c : UInt8) (separated : List (List UInt8))
    (nonempty : separated ≠ []) (absent : ∀ part ∈ separated, c ∉ part) :
    «split/3» (.bitstring ⟨(List.intercalate [c] separated).toArray⟩ 0 (Term.Bitstring.valid_aligned _))
        (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) (Term.list [.atom "global"]) =
      .ok (Term.list (separated.map fun part =>
        .bitstring ⟨part.toArray⟩ 0 (Term.Bitstring.valid_aligned _))) := by
  have whole := parts_global c (List.intercalate [c] separated).length separated
    (List.intercalate [c] separated).length 0 nonempty absent ?_ (by simp)
  · have pattern : bytes? (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) = some [c] :=
      bytes?_binary [c]
    simp [«split/3», bytes?_binary, searchPatterns?, patterns?, pattern, Term.properList?, splitOptions?, whole,
      binary_eq]
  · exact length_le_intercalate c separated

/-- Splitting once at a separator absent from the first part. -/
theorem split_first (c : UInt8) (before after : List UInt8) (absent : c ∉ before) :
    «split/2» (.bitstring ⟨(before ++ c :: after).toArray⟩ 0 (Term.Bitstring.valid_aligned _))
        (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok (Term.list [.bitstring ⟨before.toArray⟩ 0 (Term.Bitstring.valid_aligned _),
        .bitstring ⟨after.toArray⟩ 0 (Term.Bitstring.valid_aligned _)]) := by
  have first := find_first c 0 (before ++ c :: after).length after before 0 absent
    (Nat.zero_le _) (by simp)
  have pattern : bytes? (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) = some [c] :=
    bytes?_binary [c]
  obtain ⟨fuel, size⟩ : ∃ fuel, (before ++ c :: after).length = fuel + 1 := ⟨_, by simp; rfl⟩
  simp only [«split/2», «split/3», bytes?_binary, pattern, searchPatterns?, patterns?, Term.properList?,
    splitOptions?, Option.bind_some]
  generalize (before ++ c :: after).length = n at first size ⊢
  subst size
  simp [parts, first, binary_eq]

/-- A binary without the separator splits into itself. -/
theorem split_absent (c : UInt8) (bytes : List UInt8) (absent : c ∉ bytes) :
    «split/2» (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _))
        (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok (Term.list [.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)]) := by
  have pattern : bytes? (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) = some [c] :=
    bytes?_binary [c]
  have none := find_none c 0 bytes.length bytes 0 absent
  simp only [«split/2», «split/3», bytes?_binary, pattern, searchPatterns?, patterns?, Term.properList?,
    splitOptions?, Option.bind_some]
  generalize bytes.length = n at none ⊢
  cases n <;> simp [parts, none, binary_eq]

/-- The first occurrence of a byte is its leftmost match. -/
theorem match_first (c : UInt8) (before after : List UInt8) (absent : c ∉ before) :
    «match/2» (.bitstring ⟨(before ++ c :: after).toArray⟩ 0 (Term.Bitstring.valid_aligned _))
        (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.integer before.length, .integer 1]) := by
  have first := find_first c 0 (before ++ c :: after).length after before 0 absent
    (Nat.zero_le _) (by simp)
  have pattern : bytes? (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) = some [c] :=
    bytes?_binary [c]
  simp only [«match/2», «match/3», bytes?_binary, pattern, searchPatterns?, patterns?, Term.properList?, matchScope?]
  generalize (before ++ c :: after).length = n at first ⊢
  simp [first]

/-- A binary without the byte does not match it. -/
theorem match_absent (c : UInt8) (bytes : List UInt8) (absent : c ∉ bytes) :
    «match/2» (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _))
        (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) = .ok (.atom "nomatch") := by
  have pattern : bytes? (.bitstring ⟨#[c]⟩ 0 (Term.Bitstring.valid_aligned _)) = some [c] :=
    bytes?_binary [c]
  simp [«match/2», «match/3», bytes?_binary, pattern, searchPatterns?, patterns?, Term.properList?, matchScope?,
    find_none c 0 bytes.length bytes 0 absent]

theorem last_binary (bytes : List UInt8) (nonempty : bytes ≠ []) :
    «last/1» (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok (.integer (bytes.getLast nonempty).toNat) := by
  simp [«last/1», bytes?_binary, List.getLast?_eq_some_getLast nonempty]

/-- The byte at an index within a binary. -/
theorem at_binary (bytes : List UInt8) (n : Nat) (within : n < bytes.length) :
    «at/2» (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) (.integer n) =
      .ok (.integer bytes[n].toNat) := by
  simp [«at/2», bytes?_binary, within, Int.not_lt.mpr (Int.natCast_nonneg n)]

private theorem unsignedBytes_value : ∀ (fuel n : Nat), n < fuel →
    (unsignedBytes fuel n).foldr (fun byte value => value * 256 + byte.toNat) 0 = n ∧
      unsignedBytes fuel n ≠ []
  | 0, _, small => absurd small (Nat.not_lt_zero _)
  | fuel + 1, n, small => by
    by_cases byte : n < 256
    · simp [unsignedBytes, byte, Nat.mod_eq_of_lt byte]
    · have ih := unsignedBytes_value fuel (n / 256) (by omega)
      simp [unsignedBytes, byte, ih.1]
      omega

/-- A non-negative integer encodes to big-endian bytes, at least one, whose value is the integer. -/
theorem encode_unsigned_bytes (n : Nat) :
    ∃ bytes : List UInt8, bytes ≠ [] ∧
      «encode_unsigned/1» (.integer n) =
        .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) ∧
      bytes.foldl (fun value byte => value * 256 + byte.toNat) 0 = n := by
  have value := unsignedBytes_value (n + 1) n (by omega)
  refine ⟨(unsignedBytes (n + 1) n).reverse, by simpa using value.2, ?_, ?_⟩
  · simp [«encode_unsigned/1», binary_eq, Int.not_lt.mpr (Int.natCast_nonneg n)]
  · simpa [List.foldl_reverse] using value.1

/-- Copying a binary returns the same binary. -/
theorem copy_binary (bytes : List UInt8) :
    «copy/1» (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) =
      .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) := by
  simp [«copy/1», bytes?_binary, binary_eq]

/-- `n` copies of a binary are its bytes repeated `n` times, while the result
fits. A count of zero or an empty binary always fits. -/
theorem copy_count (bytes : List UInt8) (n : Nat) (word : n < 2 ^ 64)
    (fits : n = 0 ∨ bytes = [] ∨ n < (2 ^ 64 - 1) / (8 * bytes.length)) :
    «copy/2» (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) (.integer n) =
      .ok (.bitstring ⟨(List.replicate n bytes).flatten.toArray⟩ 0
        (Term.Bitstring.valid_aligned _)) := by
  unfold «copy/2»
  rw [bytes?_binary]
  dsimp only
  split
  · omega
  split
  · rename_i trivial
    rcases trivial with zero | empty
    · have : n = 0 := by omega
      subst n
      simp [binary_eq]
    · subst bytes
      simp [binary_eq]
  split
  · rename_i trivial limit
    exfalso
    unfold copyLimit at limit
    simp only [Int.toNat_natCast] at limit
    rcases fits with zero | empty | fits
    · exact trivial (Or.inl (by simp [zero]))
    · exact trivial (Or.inr empty)
    · omega
  · simp [binary_eq]

end Erlang.binary

end
