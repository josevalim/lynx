module

import Lynx.Modules.Erlang.maps
import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.erts_internal
meta import LynxTest.ProofAudit
import Lynx
import all Lynx.Term.Compare
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

namespace LynxTest.Modules.Maps
open Lynx

theorem get_after_put (m k v : Term)
    (hm : ∃ entries, m = .map entries) :
    (Erlang.maps.«put/3» k v m >>= Erlang.maps.«get/2» k) = .ok v := by
  exact Erlang.maps.get_after_put m k v hm

theorem merge_associative (a b c key : Term)
    (ha : ∃ entries, a = .map entries) (hb : ∃ entries, b = .map entries) (hc : ∃ entries, c = .map entries) :
    ((Erlang.maps.«merge/2» a b >>= fun ab => Erlang.maps.«merge/2» ab c) >>= Erlang.maps.«get/2» key) =
    ((Erlang.maps.«merge/2» b c >>= Erlang.maps.«merge/2» a) >>= Erlang.maps.«get/2» key) := by
  exact Erlang.maps.merge_associative a b c key ha hb hc

private def a : Term := .atom "a"
private def b : Term := .atom "b"
private def one : Term := .integer 1
private def two : Term := .integer 2
private def floatOne : Term.FiniteFloat :=
  ⟨false, 1023, 0⟩

theorem new_and_get :
    Erlang.maps.«new/0» = .ok (Term.map []) ∧
    Erlang.maps.«get/2» a (.map [(a, one)]) = .ok one := by
  repeat' first | apply And.intro | rfl

theorem missing_key (key : Term) :
    Erlang.maps.«get/2» key (Term.map []) = .error (.error (.tuple #[.atom "badkey", key])) := rfl

theorem numeric_key_types_are_distinct :
    Erlang.maps.«get/2» (.integer 1) (.map [(.float floatOne, a)]) =
      .error (.error (.tuple #[.atom "badkey", .integer 1])) ∧
    Erlang.maps.«get/2» (.float floatOne) (.map [(.integer 1, a)]) =
      .error (.error (.tuple #[.atom "badkey", .float floatOne])) := by
  exact ⟨rfl, rfl⟩

/-- A key's new binding replaces its old one in place, and new keys follow. -/
theorem put_overwrites :
    (Erlang.maps.«put/3» a one (Term.map []) >>= Erlang.maps.«put/3» a two) = .ok (.map [(a, two)]) ∧
    (Erlang.maps.«put/3» a one (.map [(a, two), (b, two)]) >>= Erlang.maps.«put/3» a two) =
      .ok (.map [(a, two), (b, two)]) ∧
    Erlang.maps.«put/3» a one (.map [(b, two)]) = .ok (.map [(b, two), (a, one)]) := by
  repeat' first | apply And.intro | rfl

theorem merge_bindings :
    Erlang.maps.«merge/2» (.map [(a, one)]) (.map [(b, two)]) = .ok (.map [(a, one), (b, two)]) ∧
    Erlang.maps.«merge/2» (.map [(a, one)]) (.map [(a, two)]) = .ok (.map [(a, two)]) ∧
    Erlang.maps.«merge/2» (.map [(a, two)]) (.map [(a, one)]) = .ok (.map [(a, one)]) ∧
    Erlang.maps.«merge/2» (.map [(b, two)]) (.map [(a, one), (a, two)]) = .ok (.map [(b, two), (a, one)]) := by
  repeat' first | apply And.intro | rfl

/-- Only nonmaps raise badmap, preserving the offending argument. -/
theorem bad_maps : ∀ bad ∈ [one, .nil, .tuple #[]],
    Erlang.maps.«get/2» a bad = .error (.error (.tuple #[.atom "badmap", bad])) ∧
    Erlang.maps.«put/3» a one bad = .error (.error (.tuple #[.atom "badmap", bad])) ∧
    Erlang.maps.«merge/2» bad (Term.map []) = .error (.error (.tuple #[.atom "badmap", bad])) ∧
    Erlang.maps.«merge/2» (Term.map []) bad = .error (.error (.tuple #[.atom "badmap", bad])) := by
  intro bad h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [Erlang.maps.«get/2», Erlang.maps.«put/3», Erlang.maps.«merge/2», one]

theorem update_existing :
    Erlang.maps.«update/3» a two (.map [(a, one)]) = .ok (.map [(a, two)]) := rfl

theorem update_missing (key value : Term) :
    Erlang.maps.«update/3» key value (.map []) =
      .error (.error (.tuple #[.atom "badkey", key])) := rfl

theorem update_numeric_keys :
    Erlang.maps.«update/3» (.integer 1) two (.map [(.float floatOne, one)]) =
      .error (.error (.tuple #[.atom "badkey", .integer 1])) := rfl

theorem mixed_same_key :
    (Erlang.maps.«put/3» a one (.map []) >>= Erlang.maps.«update/3» a two) =
      .ok (.map [(a, two)]) ∧
    (Erlang.maps.«update/3» a one (.map []) >>= Erlang.maps.«put/3» a two) =
      .error (.error (.tuple #[.atom "badkey", a])) := ⟨rfl, rfl⟩

theorem update_badmap (n : Int) :
    Erlang.maps.«update/3» a one (.integer n) =
      .error (.error (.tuple #[.atom "badmap", .integer n])) := rfl

theorem update_lookup (m key value old : Term)
    (present : Erlang.maps.«get/2» key m = .ok old) :
    (Erlang.maps.«update/3» key value m >>= Erlang.maps.«get/2» key) = .ok value :=
  Erlang.maps.get_after_update m key value old present

theorem update_other_lookup (entries : List (Term × Term)) (key other value old : Term)
    (present : Erlang.maps.«get/2» key (.map entries) = .ok old)
    (distinct : Term.compareExact (Term.fuel other key) other key ≠ .eq) :
    (Erlang.maps.«update/3» key value (.map entries) >>= Erlang.maps.«get/2» other) =
      Erlang.maps.«get/2» other (.map entries) :=
  Erlang.maps.get_after_update_other entries key other value old present distinct

theorem is_map_guard (entries : List (Term × Term)) :
    Erlang.erlang.«is_map/1» (.map entries) = .ok Term.true ∧
    Erlang.erlang.«is_map/1» one = .ok Term.false := ⟨rfl, rfl⟩

/-- Later pairs shadow earlier ones; anything but a proper list of pairs is badarg. -/
theorem from_list_pairs :
    Erlang.maps.«from_list/1» .nil = .ok (.map []) ∧
    (Erlang.maps.«from_list/1» (.cons (.tuple #[a, one]) (.cons (.tuple #[a, two]) .nil)) >>=
      Erlang.maps.«get/2» a) = .ok two ∧
    Erlang.maps.«from_list/1» (.cons (.tuple #[a, one]) one) = .error (.error (.atom "badarg")) ∧
    Erlang.maps.«from_list/1» (.cons (.tuple #[a]) .nil) = .error (.error (.atom "badarg")) ∧
    Erlang.maps.«from_list/1» one = .error (.error (.atom "badarg")) := by
  repeat' first | apply And.intro | rfl

/-- Map enumeration has no specified order, but keeps each visible binding once. -/
theorem enumeration_lookup (entries : List (Term × Term)) (key : Term) :
    Term.mapLookup (Term.mapEntries entries) key = Term.mapLookup entries key ∧
    (Term.mapEntries entries).Pairwise (fun x y => Term.compareExact (Term.fuel x.1 y.1) x.1 y.1 ≠ .eq) :=
  ⟨Term.mapLookup_mapEntries entries key, Term.mapEntries_distinct entries⟩

theorem enumeration_shadowed :
    Term.mapLookup (Term.mapEntries [(a, two), (a, one)]) a = some two := by
  rw [Term.mapLookup_mapEntries]
  rfl

/-- Listing a map yields its visible bindings as pairs. -/
theorem to_list_pairs (entries : List (Term × Term)) :
    Erlang.maps.«to_list/1» (.map entries) =
      .ok (Term.list ((Term.mapEntries entries).map fun entry => .tuple #[entry.1, entry.2])) ∧
    Erlang.maps.«to_list/1» (Term.map []) = .ok .nil ∧
    Erlang.maps.«to_list/1» one = .error (.error (.tuple #[.atom "badmap", one])) :=
  ⟨rfl, by simp [Erlang.maps.«to_list/1»], rfl⟩

private def folder : Term := .function false "test" "fold" 3 #[]

private def fold : Term → Term → Term → Except Exception Term :=
  Erlang.maps.«fold/3» (Dispatcher.ofTable [] 0)

theorem fold_inputs :
    fold folder one (Term.map []) = .ok one ∧
    fold folder one .nil = .error (.error (.tuple #[.atom "badmap", .nil])) ∧
    fold folder one (.atom "none") = .ok one ∧
    fold folder one one = .error (.error (.tuple #[.atom "badmap", one])) ∧
    fold (.function false "test" "fold" 2 #[]) one (Term.map []) = .error (.error (.atom "badarg")) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp [fold, Erlang.maps.«fold/3», Lynx.Maps.foldBindings, folder]

private def mapNext : Term → Term → Term → Except Exception Term := Erlang.erts_internal.«map_next/3»

private def badarg : Except Exception Term := .error (.error (.atom "badarg"))

/-- `map_next/3` reads an integer path as OTP reads paths into maps of up to 32
keys: any integer from 0 to the map's size yields every binding, and others
raise `badarg`. A list of keys, as ordered iterators hold, yields their
bindings in turn, and raises `badarg` for a missing key or an improper list,
or before a list accumulator, which only integer paths take. -/
theorem map_next_paths (key value : Term) :
    mapNext (.integer 0) (.map [(key, value)]) (.atom "iterator") = .ok (.tuple #[key, value, .atom "none"]) ∧
    mapNext (.integer 1) (.map [(key, value)]) (.atom "iterator") = .ok (.tuple #[key, value, .atom "none"]) ∧
    mapNext (.integer 2) (.map [(key, value)]) (.atom "iterator") = badarg ∧
    mapNext (.integer (-1)) (.map [(key, value)]) (.atom "iterator") = badarg ∧
    mapNext (.integer 0) (.map [(key, value)]) (Term.list [a]) = .ok (Term.list [.tuple #[key, value], a]) ∧
    mapNext (Term.list [b, a]) (.map [(a, one), (b, two)]) (.atom "iterator") =
      .ok (.tuple #[b, two, .tuple #[a, one, .atom "none"]]) ∧
    mapNext .nil (.map [(a, one)]) (.atom "iterator") = .ok (.atom "none") ∧
    mapNext (Term.list [a, b]) (.map [(a, one)]) (.atom "iterator") = badarg ∧
    mapNext (.cons a b) (.map [(a, one)]) (.atom "iterator") = badarg ∧
    mapNext (Term.list [a]) (.map [(a, one)]) .nil = badarg ∧
    mapNext (.integer 0) a (.atom "iterator") = badarg ∧
    mapNext (.integer 0) (.map [(a, one)]) a = badarg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp [mapNext, badarg, Erlang.erts_internal.«map_next/3», Lynx.Maps.pathPairs]

/-- `to_list/1` lists the bindings an iterator yields, and raises `badmap` for
anything else, such as the lists of pairs `from_list/1` takes. -/
theorem to_list_iterators :
    Erlang.maps.«to_list/1» (.tuple #[a, one, .cons (Term.list [b]) (.map [(a, one), (b, two)])]) =
      .ok (Term.list [.tuple #[a, one], .tuple #[b, two]]) ∧
    Erlang.maps.«to_list/1» (.atom "none") = .ok .nil ∧
    Erlang.maps.«to_list/1» (Term.list [.tuple #[a, one]]) =
      .error (.error (.tuple #[.atom "badmap", Term.list [.tuple #[a, one]]])) :=
  ⟨rfl, rfl, rfl⟩

/-- Pair lists simplify, so maps built from literal pairs reduce. -/
theorem from_literal_pairs (key value : Term) :
    Erlang.maps.«from_list/1» (Term.list [.tuple #[key, value]]) = .ok (.map [(key, value)]) := by
  simp [Erlang.maps.«from_list/1», Term.pairList?, Term.mapPutAll, Term.mapPut]

/-- Maps with bindings differ from the empty map and from atoms. -/
theorem nonempty_map_equality (key value : Term) :
    Erlang.erlang.«==/2» (.map [(key, value)]) (Term.map []) = .ok Term.false ∧
    Erlang.erlang.«==/2» (.map [(key, value)]) (.atom "term") = .ok Term.false := by
  simp [Erlang.erlang.«==/2», Term.false]

private def combiner : Term := .function false "test" "fold" 3 #[]

private def mergeWith : Term → Term → Term → Except Exception Term :=
  Erlang.maps.«merge_with/3» (Dispatcher.ofTable [] 0)

private def intersectWith : Term → Term → Term → Except Exception Term :=
  Erlang.maps.«intersect_with/3» (Dispatcher.ofTable [] 0)

/-- Merging with an empty map calls no combiner, and arguments are checked
as on the BEAM: the combiner first, then each map. -/
theorem combine_inputs :
    mergeWith combiner (.map [(a, one)]) (Term.map []) = .ok (.map [(a, one)]) ∧
    intersectWith combiner (.map [(a, one)]) (Term.map []) = .ok (Term.map []) ∧
    mergeWith one (Term.map []) (Term.map []) = .error (.error (.atom "badarg")) ∧
    mergeWith combiner one (Term.map []) = .error (.error (.tuple #[.atom "badmap", one])) ∧
    intersectWith combiner (Term.map []) one = .error (.error (.tuple #[.atom "badmap", one])) := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> simp [mergeWith, intersectWith, Erlang.maps.«merge_with/3»,
    Erlang.maps.«intersect_with/3», combiner, List.reduceOption, Term.mapLookup, Term.mapPutAll]

/-- Merging reads a key from the right map first, by exact key: a right binding
for `1.0` leaves the left binding for `1`, whatever else the left map binds. -/
theorem merge_lookup (left : List (Term × Term)) (v : Term) :
    (Erlang.maps.«merge/2» (.map left) (.map [(a, v)]) >>= Erlang.maps.«get/2» a) = .ok v ∧
    (Erlang.maps.«merge/2» (.map ((one, a) :: left)) (.map [(.float floatOne, b)]) >>=
      Erlang.maps.«get/2» one) = .ok a := by
  rw [Erlang.maps.get_merge, Erlang.maps.get_merge]
  simp [Erlang.maps.«get/2», a, one, floatOne]

/-- Maps whose lookups agree are equal, whatever the order of their bindings
or the bindings they shadow. -/
theorem equal_by_lookup (v w : Term) :
    Term.compare (Term.fuel (.map [(a, v), (b, w)]) (.map [(b, w), (a, v), (a, w)]))
      (.map [(a, v), (b, w)]) (.map [(b, w), (a, v), (a, w)]) = .eq := by
  apply Erlang.maps.compare_eq_of_get
  intro key
  have apart : Term.compareExact (Term.fuel a b) a b ≠ .eq := by simp [a, b]
  by_cases ka : Term.compareExact (Term.fuel key a) key a = .eq
  · have kb : Term.compareExact (Term.fuel key b) key b ≠ .eq := fun kb =>
      apart (Term.compareExact_eq_trans (Term.compareExact_eq_symm ka) kb)
    simp [Erlang.maps.«get/2», ka, kb]
  · by_cases kb : Term.compareExact (Term.fuel key b) key b = .eq <;>
      simp [Erlang.maps.«get/2», ka, kb]

private def combiners : Term.FunTable := [
  { module := "test", name := "pair", arity := 3, entry := .pure fun _ arguments =>
      match arguments.toList with
      | [_, x, y] => .ok (.tuple #[x, y])
      | _ => .error (.error (.atom "badarg")) },
  { module := "test", name := "fail", arity := 3, entry := .pure fun _ _ => .error (.throw (.atom "called")) },
  { module := "test", name := "positive", arity := 2, entry := .pure fun _ arguments =>
      match arguments.toList with
      | [_, .integer n] => .ok (if 0 < n then Term.true else Term.false)
      | _ => .ok Term.false },
  { module := "test", name := "double", arity := 2, entry := .pure fun _ arguments =>
      match arguments.toList with
      | [_, .integer n] => .ok (.integer (2 * n))
      | _ => .error (.error (.atom "badarith")) },
  -- `true` for 1, `{true, 10 * N}` for other positive N, `false` for 0, and
  -- `N` itself for negative N.
  { module := "test", name := "classify", arity := 2, entry := .pure fun _ arguments =>
      match arguments.toList with
      | [_, .integer n] =>
        .ok (if n = 1 then Term.true else if 0 < n then .tuple #[Term.true, .integer (10 * n)]
          else if n = 0 then Term.false else .integer n)
      | _ => .ok Term.false },
  { module := "test", name := "fail", arity := 2, entry := .pure fun _ _ => .error (.throw (.atom "called")) },
  { module := "test", name := "wrap", arity := 2, entry := .pure fun _ arguments =>
      match arguments.toList with
      | [_, value] => .ok (.tuple #[.atom "ok", value])
      | _ => .ok Term.false },
  { module := "test", name := "tenfold", arity := 2, entry := .pure fun _ arguments =>
      match arguments.toList with
      | [_, .integer n] => .ok (if 0 < n then .tuple #[Term.true, .integer (10 * n)] else Term.false)
      | _ => .ok Term.false },
  { module := "test", name := "sum", arity := 3, entry := .pure fun _ arguments =>
      match arguments.toList with
      | [_, .integer n, .integer acc] => .ok (.integer (n + acc))
      | _ => .error (.error (.atom "badarith")) }]

private def combine (name : String) (arity : Nat) : Term := .function false "test" name arity #[]

private def tableMergeWith : Term → Term → Term → Except Exception Term :=
  Erlang.maps.«merge_with/3» (Dispatcher.ofTable combiners 0)

private def tableIntersectWith : Term → Term → Term → Except Exception Term :=
  Erlang.maps.«intersect_with/3» (Dispatcher.ofTable combiners 0)

private theorem find_entries {entries : List (Term × Term)} {q : Term} {e : Term × Term}
    (hit : (Term.mapEntries entries).find?
      (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) = some e) :
    Term.compareExact (Term.fuel e.1 q) e.1 q = .eq ∧ Term.mapLookup entries q = some e.2 := by
  refine ⟨Term.compareExact_eq_symm (by simpa using List.find?_some hit), ?_⟩
  rw [← Term.mapLookup_mapEntries]
  simp [Term.mapLookup, hit]

private theorem find_entries_none {entries : List (Term × Term)} {q : Term}
    (hit : (Term.mapEntries entries).find?
      (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) = none) :
    Term.mapLookup entries q = none := by
  rw [← Term.mapLookup_mapEntries]
  simp [Term.mapLookup, hit]

/-- `merge_with/3` combines the values of keys in both maps, through
enumerations whose order is unspecified, and keeps every other binding. -/
theorem merge_with_pairs (l r : List (Term × Term)) :
    ∃ out, tableMergeWith (combine "pair" 3) (.map l) (.map r) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        match Term.mapLookup l q, Term.mapLookup r q with
        | some x, some y => some (.tuple #[x, y])
        | none, some y => some y
        | found, none => found := by
  obtain ⟨out, eq, lookup⟩ := Erlang.maps.merge_with_lookup (Dispatcher.ofTable combiners 0) false
    "test" "pair" #[] l r (fun _ x y => .tuple #[x, y]) (fun _ _ _ _ => rfl)
  refine ⟨out, eq, fun q => ?_⟩
  rw [lookup q]
  cases hit : (Term.mapEntries r).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
  | none => rw [find_entries_none hit]; cases Term.mapLookup l q <;> rfl
  | some e =>
    obtain ⟨same, found⟩ := find_entries hit
    simp only [found, Term.mapLookup_congr same l]
    cases Term.mapLookup l q <;> rfl

/-- `intersect_with/3` combines the values of keys in both maps and drops the others. -/
theorem intersect_with_pairs (l r : List (Term × Term)) :
    ∃ out, tableIntersectWith (combine "pair" 3) (.map l) (.map r) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        (Term.mapLookup l q).bind fun x => (Term.mapLookup r q).map fun y => .tuple #[x, y] := by
  obtain ⟨out, eq, lookup⟩ := Erlang.maps.intersect_with_lookup (Dispatcher.ofTable combiners 0) false
    "test" "pair" #[] l r (fun _ x y => .tuple #[x, y]) (fun _ _ _ _ => rfl)
  refine ⟨out, eq, fun q => ?_⟩
  rw [lookup q]
  cases hit : (Term.mapEntries l).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
  | none => rw [find_entries_none hit]; rfl
  | some e =>
    obtain ⟨same, found⟩ := find_entries hit
    simp only [found, Term.mapLookup_congr same r]
    rfl

/-- A combiner is called only for keys in both maps, by exact key: one that
raises leaves `1` and `1.0` apart, and raises on a key in both. -/
theorem combiner_exact_keys (x y : Term) :
    (∃ out, tableMergeWith (combine "fail" 3) (.map [(one, x)]) (.map [(.float floatOne, y)]) =
      .ok (.map out) ∧ Term.mapLookup out one = some x ∧ Term.mapLookup out (.float floatOne) = some y) ∧
    tableMergeWith (combine "fail" 3) (.map [(one, x)]) (.map [(one, y)]) =
      .error (.throw (.atom "called")) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨out, eq, lookup⟩ := Erlang.maps.merge_with_lookup (Dispatcher.ofTable combiners 0) false
      "test" "fail" #[] [(one, x)] [(.float floatOne, y)] (fun _ x _ => x) (fun entry member value found => by
        simp only [Term.mapEntries_singleton, List.mem_singleton] at member
        subst member
        simp [Term.mapLookup, one] at found)
    refine ⟨out, eq, ?_, ?_⟩ <;> rw [lookup] <;> simp [Term.mapLookup, one]
  · simp [tableMergeWith, Erlang.maps.«merge_with/3», combine, combiners, Term.mapLookup,
      Dispatch.dispatch, Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find]

/-- `filter/2` keeps the bindings its predicate accepts, through an enumeration
whose order is unspecified. -/
theorem filter_positive (entries : List (Term × Term)) :
    ∃ out, (Erlang.maps.«filter/2» (Dispatcher.ofTable combiners 0) (combine "positive" 2) (.map entries) :
        Except Exception Term) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q = (Term.mapLookup entries q).filter fun
        | .integer n => decide (0 < n)
        | _ => false := by
  let keep : Term × Term → Bool := fun e => match e.2 with
    | .integer n => decide (0 < n)
    | _ => false
  obtain ⟨out, eq, lookup⟩ := Erlang.maps.filter_lookup (Dispatcher.ofTable combiners 0) false
    "test" "positive" #[] entries keep (fun ⟨key, value⟩ _ => by
      cases value with
      | integer n =>
        by_cases positive : 0 < n <;> simp [keep, positive, Term.true, Term.false, combiners,
          Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find]
      | _ => rfl)
  refine ⟨out, eq, fun q => ?_⟩
  rw [lookup q]
  cases hit : (Term.mapEntries entries).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
  | none => rw [find_entries_none hit]; rfl
  | some e =>
    rw [(find_entries hit).2]
    simp only [keep, Option.filter]

private def table : Dispatcher := Dispatcher.ofTable combiners 0

private def mapWith (name : String) : Term → Except Exception Term :=
  Erlang.maps.«map/2» table (combine name 2)

private def filtermapWith (name : String) : Term → Except Exception Term :=
  Erlang.maps.«filtermap/2» table (combine name 2)

private def foreachWith (name : String) : Term → Except Exception Term :=
  Erlang.maps.«foreach/2» table (combine name 2)

private def foldWith (name : String) : Term → Except Exception Term :=
  Erlang.maps.«fold/3» table (combine name 3) (.integer 0)

private def c : Term := .atom "c"

/-- Iterators may chain `{Key, Value, Next}` tuples as OTP's `maps:next/1`
returns them. A callback is called on each binding before an invalid `Next`
raises `{badmap, Iterator}`, as on the BEAM (OTP 29), and the bindings of an
iterator are put in turn, so a later binding of a key takes precedence. -/
theorem iterator_inputs :
    mapWith "double" (.tuple #[a, one, .tuple #[b, two, .atom "none"]]) =
      .ok (.map [(a, .integer 2), (b, .integer 4)]) ∧
    mapWith "double" (.tuple #[a, one, .tuple #[a, two, .atom "none"]]) = .ok (.map [(a, .integer 4)]) ∧
    mapWith "double" (.tuple #[a, one, .atom "bad"]) =
      .error (.error (.tuple #[.atom "badmap", .tuple #[a, one, .atom "bad"]])) ∧
    mapWith "fail" (.tuple #[a, one, .atom "bad"]) = .error (.throw (.atom "called")) ∧
    foldWith "sum" (.tuple #[a, one, .tuple #[b, two, .cons (Term.list [c]) (.map [(c, two)])]]) = .ok (.integer 5) ∧
    foldWith "sum" (.tuple #[a, one, .atom "bad"]) =
      .error (.error (.tuple #[.atom "badmap", .tuple #[a, one, .atom "bad"]])) ∧
    Erlang.maps.«filter/2» table (combine "positive" 2) (.tuple #[a, one, .tuple #[b, .integer 0, .atom "none"]]) =
      (.ok (.map [(a, one)]) : Except Exception Term) ∧
    foreachWith "fail" (.tuple #[a, one, .atom "bad"]) = .error (.throw (.atom "called")) ∧
    foreachWith "double" (.tuple #[a, one, .atom "bad"]) =
      .error (.error (.tuple #[.atom "badmap", .tuple #[a, one, .atom "bad"]])) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, rfl, ?_, ?_, rfl⟩ <;> rfl

/-- `map/2`, `filtermap/2` and `foreach/2` check their function first, then
their input, as on the BEAM. `filtermap/2` keeps a binding for `true`, binds a
new value for `{true, Value}`, drops it for `false`, and raises `case_clause`
for anything else. -/
theorem callback_inputs :
    mapWith "double" (.map []) = .ok (.map []) ∧
    mapWith "double" (.atom "none") = .ok (.map []) ∧
    mapWith "double" a = .error (.error (.tuple #[.atom "badmap", a])) ∧
    Erlang.maps.«map/2» table (combine "sum" 3) a = (.error (.error (.atom "badarg")) : Except Exception Term) ∧
    Erlang.maps.«filtermap/2» table one (.map []) = (.error (.error (.atom "badarg")) : Except Exception Term) ∧
    Erlang.maps.«foreach/2» table one a = (.error (.error (.atom "badarg")) : Except Exception Term) ∧
    filtermapWith "classify" (.cons (Term.list [a, b, c]) (.map [(a, one), (b, two), (c, .integer 0)])) =
      .ok (.map [(a, one), (b, .integer 20)]) ∧
    filtermapWith "classify" (.tuple #[a, .integer (-1), .atom "none"]) =
      .error (.error (.tuple #[.atom "case_clause", .integer (-1)])) ∧
    foreachWith "double" (.cons (Term.list [a, b]) (.map [(a, one), (b, two)])) = .ok (.atom "ok") ∧
    mapWith "double" (Term.list [.tuple #[a, one]]) =
      .error (.error (.tuple #[.atom "badmap", Term.list [.tuple #[a, one]]])) ∧
    mapWith "double" (.cons (.integer 0) (.map [(a, one)])) = .ok (.map [(a, .integer 2)]) ∧
    foreachWith "double" (.map []) = .ok (.atom "ok") := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_, ?_⟩ <;> first
    | rfl
    | simp [mapWith, foreachWith, Erlang.maps.«map/2», Erlang.maps.«foreach/2», Lynx.Maps.filterMap,
        Lynx.Maps.foldBindings, Lynx.Maps.iteratorPairs, Lynx.Maps.pathPairs, combine, List.reduceOption,
        Term.mapPutAll, Term.mapPut, table, combiners, Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup,
        Dispatcher.find, a, one]

/-- `map/2` calls its function on the visible binding of a key alone, through an
enumeration whose order is unspecified, and keeps keys apart by exact equality. -/
theorem map_visible :
    ∃ out, (Erlang.maps.«map/2» table (combine "wrap" 2) (.map [(a, one), (a, two), (.float floatOne, two)]) :
        Except Exception Term) = .ok (.map out) ∧
      Term.mapLookup out a = some (.tuple #[.atom "ok", one]) ∧
      Term.mapLookup out one = none ∧
      Term.mapLookup out (.float floatOne) = some (.tuple #[.atom "ok", two]) := by
  obtain ⟨out, eq, lookup⟩ := Erlang.maps.map_lookup table false "test" "wrap" #[]
    [(a, one), (a, two), (.float floatOne, two)] (fun e => .tuple #[.atom "ok", e.2]) (fun _ _ => rfl)
  have found : ∀ q, Term.mapLookup out q =
      (Term.mapLookup [(a, one), (a, two), (.float floatOne, two)] q).map fun v => .tuple #[.atom "ok", v] := by
    intro q
    rw [lookup q]
    cases hit : (Term.mapEntries [(a, one), (a, two), (.float floatOne, two)]).find?
        (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
    | none => rw [find_entries_none hit]; rfl
    | some e => rw [(find_entries hit).2]; rfl
  refine ⟨out, eq, ?_, ?_, ?_⟩ <;> rw [found] <;> simp [Term.mapLookup, a, one, two, floatOne]

/-- `filtermap/2` binds the keys its function gives `{true, Value}` to `Value`,
and drops those it gives `false`. -/
theorem filtermap_tenfold (entries : List (Term × Term)) :
    ∃ out, (Erlang.maps.«filtermap/2» table (combine "tenfold" 2) (.map entries) : Except Exception Term) =
        .ok (.map out) ∧
      ∀ q, Term.mapLookup out q = (Term.mapLookup entries q).bind fun
        | .integer n => if 0 < n then some (.integer (10 * n)) else none
        | _ => none := by
  let keep : Term × Term → Option Term := fun e => match e.2 with
    | .integer n => if 0 < n then some (.integer (10 * n)) else none
    | _ => none
  obtain ⟨out, eq, lookup⟩ := Erlang.maps.filtermap_lookup table false "test" "tenfold" #[] entries keep
    (fun ⟨key, value⟩ _ => by
      cases value with
      | integer n =>
        by_cases positive : 0 < n <;> simp [keep, positive, Term.true, Term.false, combiners, table,
          Dispatcher.ofTable, Dispatcher.step, Dispatcher.lookup, Dispatcher.find]
      | _ => rfl)
  refine ⟨out, eq, fun q => ?_⟩
  rw [lookup q]
  cases hit : (Term.mapEntries entries).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
  | none => rw [find_entries_none hit]; rfl
  | some e => rw [(find_entries hit).2]; rfl

end LynxTest.Modules.Maps

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.maps
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Maps
