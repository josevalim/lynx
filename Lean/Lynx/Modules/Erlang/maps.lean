module

public import Lynx.Term
public import Lynx.Term.Marked

@[expose] public section

namespace Lynx.Maps

/-- The bindings of a list of keys in a map, in turn, or `none` if one is
missing or the list is improper. -/
def keyPairs (entries : List (Term × Term)) : Term → Option (List (Term × Term))
  | .nil => some []
  | .cons key rest => do
    let value ← Term.mapLookup entries key
    (keyPairs entries rest).map ((key, value) :: ·)
  | _ => none

/-- The bindings `erts_internal:map_next/3` returns from the path of an
iterator `[Path | Map]`, or `none` where it raises `badarg`. A list of keys,
as ordered iterators hold, yields their bindings in turn. An integer from 0 to
the map's size yields all its bindings. -/
def pathPairs (path : Term) (entries : List (Term × Term)) : Option (List (Term × Term)) :=
  match path with
  | .integer position =>
    let pairs := Term.mapEntries entries
    if 0 ≤ position ∧ position ≤ pairs.length then some pairs else none
  | .nil | .cons .. => keyPairs entries path
  | _ => none

/-- The bindings an iterator yields, in order, up to the first part that is
not an iterator, and whether the whole iterator is valid. It is walked as
`maps:next/1` and OTP's `try_next` walk it, so callbacks are called on the
bindings before an invalid part raises. -/
def iteratorPairs : Term → List (Term × Term) × Bool
  | .atom "none" => ([], true)
  | .tuple ⟨[key, value, next]⟩ =>
    let (pairs, valid) := iteratorPairs next
    ((key, value) :: pairs, valid)
  | .cons path (.map entries) =>
    match pathPairs path entries with
    | some pairs => (pairs, true)
    | none => ([], false)
  | _ => ([], false)

/-- Fold `step` over the bindings of a map or iterator, as `maps:fold/3` and
`maps:foreach/2` do. An invalid iterator raises `{badmap, Input}` once the
bindings before it are folded. -/
def foldBindings {m : Type → Type u} [Monad m] [MonadExceptOf Exception m]
    (step : Term → Term × Term → m Term) (init input : Term) : m Term :=
  match input with
  | .map entries => (Term.mapEntries entries).foldlM step init
  | _ => do
    let walked := iteratorPairs input
    let acc ← walked.1.foldlM step init
    if walked.2 then pure acc else throw (.error (.tuple #[.atom "badmap", input]))

/-- The map from the bindings of a map or iterator to the values `step` gives,
without those it gives none, as `maps:filter/2`, `maps:filtermap/2` and
`maps:map/2` build it. An invalid iterator raises `{badmap, Input}` once
`step` is called on the bindings before it. -/
def filterMap {m : Type → Type u} [Monad m] [MonadExceptOf Exception m]
    (step : Term × Term → m (Option Term)) (input : Term) : m Term :=
  let kept (pairs : List (Term × Term)) : m (List (Term × Term)) := do
    let kept ← pairs.mapM fun entry => do pure ((← step entry).map (entry.1, ·))
    pure kept.reduceOption
  match input with
  | .map entries => do pure (.map (← kept (Term.mapEntries entries)))
  | _ => do
    let walked := iteratorPairs input
    let kept ← kept walked.1
    -- The bindings of an iterator are put in turn, as OTP builds the result
    -- with `maps:from_list/1`.
    if walked.2 then pure (.map (Term.mapPutAll [] kept))
    else throw (.error (.tuple #[.atom "badmap", input]))

end Lynx.Maps

namespace Erlang.maps
open Lynx

def «new/0» : Except Exception Term := .ok (Term.map [])

def «get/2» (key input : Term) : Except Exception Term :=
  match input with
  | .map entries =>
    match (entries.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map Prod.snd with
    | some v => .ok v
    | none => .error (.error (.tuple #[.atom "badkey", key]))
  | _ => .error (.error (.tuple #[.atom "badmap", input]))

/-- The key's binding replaces its old one in place (`Term.mapPut`), so the
same keys put in the same order into the same map give equal terms. -/
def «put/3» (key value input : Term) : Except Exception Term :=
  match input with
  | .map entries => .ok (.map (Term.mapPut key value entries))
  | _ => .error (.error (.tuple #[.atom "badmap", input]))

def «update/3» (key value input : Term) : Except Exception Term :=
  match input with
  | .map entries =>
    if (Term.mapLookup entries key).isSome then
      .ok (.map (Term.mapPut key value entries))
    else
      .error (.error (.tuple #[.atom "badkey", key]))
  | _ => .error (.error (.tuple #[.atom "badmap", input]))

/-- The visible bindings as `{Key, Value}` pairs, in the order map generators
use, or the bindings an iterator yields. -/
def «to_list/1» : Term → Except Exception Term
  | .map entries => .ok (Term.list ((Term.mapEntries entries).map fun entry => .tuple #[entry.1, entry.2]))
  | input =>
    match Lynx.Maps.iteratorPairs input with
    | (pairs, true) => .ok (Term.list (pairs.map fun entry => .tuple #[entry.1, entry.2]))
    | (_, false) => .error (.error (.tuple #[.atom "badmap", input]))

/-- The iterator `iterator/1` returns lists the bindings of its map. -/
theorem «to_list/1_iterator» (entries : List (Term × Term)) :
    «to_list/1» (.cons (.integer 0) (.map entries)) = «to_list/1» (.map entries) := by
  simp [«to_list/1», Lynx.Maps.iteratorPairs, Lynx.Maps.pathPairs]

/-- Listing `{Key, Value, Next}` lists its binding before those of `Next`,
unless `Next` is a map, which is not an iterator. -/
theorem «to_list/1_tuple» {key value next list : Term} (notMap : ∀ entries, next ≠ .map entries)
    (listed : «to_list/1» next = .ok list) :
    «to_list/1» (.tuple #[key, value, next]) = .ok (.cons (.tuple #[key, value]) list) := by
  unfold «to_list/1» at listed ⊢
  split at listed
  · exact absurd rfl (notMap _)
  · simp only [Lynx.Maps.iteratorPairs]
    split at listed
    · rename_i pairs walked
      simp only [Except.ok.injEq] at listed
      subst listed
      simp [walked, Term.list]
    · cases listed

/-- `to_list/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «to_list/1_marked» (input : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [input] fun _ => «to_list/1» input

/-- Fold over the bindings of a map or iterator. Maps fold over their
visible bindings in the order `to_list/1` returns them. -/
def «fold/3» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function init input : Term) : m Term :=
  match function with
  | .function _ _ _ 3 _ =>
    Lynx.Maps.foldBindings (fun acc entry => Dispatch.dispatch dispatcher function #[entry.1, entry.2, acc])
      init input
  | _ => throw (.error (.atom "badarg"))

/-- `fold/3`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «fold/3_marked» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function init input : Term) : m Term :=
  Lynx.Term.Marked.unobservedM [input] fun _ => «fold/3» dispatcher function init input

def «find/2» (key input : Term) : Except Exception Term :=
  match input with
  | .map entries =>
    match Term.mapLookup entries key with
    | some value => .ok (.tuple #[.atom "ok", value])
    | none => .ok (.atom "error")
  | _ => .error (.error (.tuple #[.atom "badmap", input]))

def «is_key/2» (key input : Term) : Except Exception Term :=
  match input with
  | .map entries => .ok (if (Term.mapLookup entries key).isSome then Term.true else Term.false)
  | _ => .error (.error (.tuple #[.atom "badmap", input]))

/-- The visible keys, in the order `to_list/1` returns them. -/
def «keys/1» : Term → Except Exception Term
  | .map entries => .ok (Term.list ((Term.mapEntries entries).map Prod.fst))
  | input => .error (.error (.tuple #[.atom "badmap", input]))

/-- `keys/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «keys/1_marked» (input : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [input] fun _ => «keys/1» input

/-- The visible values, in the order `to_list/1` returns them. -/
def «values/1» : Term → Except Exception Term
  | .map entries => .ok (Term.list ((Term.mapEntries entries).map Prod.snd))
  | input => .error (.error (.tuple #[.atom "badmap", input]))

/-- `values/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «values/1_marked» (input : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [input] fun _ => «values/1» input

/-- Every binding of the key is removed, including shadowed ones. -/
def «remove/2» (key input : Term) : Except Exception Term :=
  match input with
  | .map entries => .ok (.map (entries.filter fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1))
  | _ => .error (.error (.tuple #[.atom "badmap", input]))

def «take/2» (key input : Term) : Except Exception Term :=
  match input with
  | .map entries =>
    match Term.mapLookup entries key with
    | some value =>
      .ok (.tuple #[value, .map (entries.filter fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1)])
    | none => .ok (.atom "error")
  | _ => .error (.error (.tuple #[.atom "badmap", input]))

def «from_keys/2» (keys value : Term) : Except Exception Term :=
  match Term.properList? keys with
  | some keys => .ok (.map (Term.mapPutAll [] (keys.map (·, value))))
  | none => .error (.error (.atom "badarg"))

/-- Combine the values of keys in both maps with `Combiner(Key, Value1, Value2)`,
keeping the other bindings of either map. The order of the calls is unspecified. -/
def «merge_with/3» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (combiner left right : Term) : m Term :=
  match combiner, left, right with
  | .function _ _ _ 3 _, .map l, .map r => do
    let combined ← (Term.mapEntries r).mapM fun entry =>
      match Term.mapLookup l entry.1 with
      | some value => (entry.1, ·) <$> Dispatch.dispatch dispatcher combiner #[entry.1, value, entry.2]
      | none => pure entry
    pure (.map (Term.mapPutAll l combined.reverse))
  | .function _ _ _ 3 _, .map _, _ => throw (.error (.tuple #[.atom "badmap", right]))
  | .function _ _ _ 3 _, _, _ => throw (.error (.tuple #[.atom "badmap", left]))
  | _, _, _ => throw (.error (.atom "badarg"))

/-- `merge_with/3`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «merge_with/3_marked» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (combiner left right : Term) : m Term :=
  Lynx.Term.Marked.unobservedM [left, right] fun _ => «merge_with/3» dispatcher combiner left right

/-- Combine the values of keys in both maps with `Combiner(Key, Value1, Value2)`,
dropping keys in only one of them. The order of the calls is unspecified. -/
def «intersect_with/3» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (combiner left right : Term) : m Term :=
  match combiner, left, right with
  | .function _ _ _ 3 _, .map l, .map r => do
    let combined ← (Term.mapEntries l).mapM fun entry =>
      match Term.mapLookup r entry.1 with
      | some value =>
        (fun result => some (entry.1, result)) <$>
          Dispatch.dispatch dispatcher combiner #[entry.1, entry.2, value]
      | none => pure none
    pure (.map combined.reduceOption)
  | .function _ _ _ 3 _, .map _, _ => throw (.error (.tuple #[.atom "badmap", right]))
  | .function _ _ _ 3 _, _, _ => throw (.error (.tuple #[.atom "badmap", left]))
  | _, _, _ => throw (.error (.atom "badarg"))

/-- `intersect_with/3`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «intersect_with/3_marked» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (combiner left right : Term) : m Term :=
  Lynx.Term.Marked.unobservedM [left, right] fun _ => «intersect_with/3» dispatcher combiner left right

/-- Keep the bindings for which `Pred(Key, Value)` returns `true`. Maps are
filtered in the order `to_list/1` returns their bindings. -/
def «filter/2» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (predicate input : Term) : m Term :=
  match predicate with
  | .function _ _ _ 2 _ =>
    Lynx.Maps.filterMap (fun entry => do
      match ← Dispatch.dispatch dispatcher predicate #[entry.1, entry.2] with
      | .atom "true" => pure (some entry.2)
      | .atom "false" => pure none
      | other => throw (.error (.tuple #[.atom "case_clause", other]))) input
  | _ => throw (.error (.atom "badarg"))

/-- `filter/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «filter/2_marked» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (predicate input : Term) : m Term :=
  Lynx.Term.Marked.unobservedM [input] fun _ => «filter/2» dispatcher predicate input

/-- Keep the bindings for which `Fun(Key, Value)` returns `true`, and bind
those for which it returns `{true, Value2}` to `Value2`. Maps are visited in
the order `to_list/1` returns their bindings. -/
def «filtermap/2» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function input : Term) : m Term :=
  match function with
  | .function _ _ _ 2 _ =>
    Lynx.Maps.filterMap (fun entry => do
      match ← Dispatch.dispatch dispatcher function #[entry.1, entry.2] with
      | .atom "true" => pure (some entry.2)
      | .tuple ⟨[.atom "true", value]⟩ => pure (some value)
      | .atom "false" => pure none
      | other => throw (.error (.tuple #[.atom "case_clause", other]))) input
  | _ => throw (.error (.atom "badarg"))

/-- `filtermap/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «filtermap/2_marked» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function input : Term) : m Term :=
  Lynx.Term.Marked.unobservedM [input] fun _ => «filtermap/2» dispatcher function input

/-- Bind each key to `Fun(Key, Value)`. Maps are visited in the order
`to_list/1` returns their bindings. -/
def «map/2» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function input : Term) : m Term :=
  match function with
  | .function _ _ _ 2 _ =>
    Lynx.Maps.filterMap (fun entry => some <$> Dispatch.dispatch dispatcher function #[entry.1, entry.2]) input
  | _ => throw (.error (.atom "badarg"))

/-- `map/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «map/2_marked» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function input : Term) : m Term :=
  Lynx.Term.Marked.unobservedM [input] fun _ => «map/2» dispatcher function input

/-- Call `Fun(Key, Value)` on each binding, in the order `to_list/1` returns
the bindings of a map. -/
def «foreach/2» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function input : Term) : m Term :=
  match function with
  | .function _ _ _ 2 _ =>
    Lynx.Maps.foldBindings (fun acc entry => do
      let _ ← Dispatch.dispatch dispatcher function #[entry.1, entry.2]
      pure acc) (.atom "ok") input
  | _ => throw (.error (.atom "badarg"))

/-- `foreach/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «foreach/2_marked» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function input : Term) : m Term :=
  Lynx.Term.Marked.unobservedM [input] fun _ => «foreach/2» dispatcher function input

/-- Later pairs take precedence (`Term.mapPutAll`). -/
def «from_list/1» (list : Term) : Except Exception Term :=
  match Term.pairList? list with
  | some entries => .ok (.map (Term.mapPutAll [] entries))
  | none => .error (.error (.atom "badarg"))

/-- The right map's bindings are put into the left map, the first binding of
each key last, so it takes precedence as lookups do. -/
def «merge/2» (left right : Term) : Except Exception Term :=
  match left, right with
  | .map a, .map b => .ok (.map (Term.mapPutAll a b.reverse))
  | .map _, _ => .error (.error (.tuple #[.atom "badmap", right]))
  | _, _ => .error (.error (.tuple #[.atom "badmap", left]))

/-- Lookup after merging prefers the right map, falling back to the left
when the key is absent. -/
theorem get_merge (key : Term) (left right : List (Term × Term)) :
    («merge/2» (.map left) (.map right) >>= «get/2» key) =
      match «get/2» key (.map right) with
      | .error _ => «get/2» key (.map left)
      | result => result := by
  simp only [«merge/2», Except.ok_bind, «get/2», ← Term.mapLookup.eq_1, Term.mapLookup_mapPutAll_reverse,
    Term.mapLookup_append]
  cases Term.mapLookup right key <;> rfl

/-- Maps with identical lookup results are semantically equal. -/
theorem compare_eq_of_get (left right : List (Term × Term))
    (h : ∀ key, «get/2» key (.map left) = «get/2» key (.map right)) :
    Term.compare (Term.fuel (.map left) (.map right)) (.map left) (.map right) = .eq := by
  apply Term.map_compare_eq_of_lookup
  intro key
  have equal := h key
  simp only [«get/2», ← Term.mapLookup.eq_1] at equal
  cases ha : Term.mapLookup left key <;> cases hb : Term.mapLookup right key <;> simp_all

/-- Map shape is the only requirement; keys and values may be arbitrary terms. -/
theorem get_after_put (m k v : Term)
    (hm : ∃ entries, m = .map entries) :
    («put/3» k v m >>= «get/2» k) = .ok v := by
  obtain ⟨entries, rfl⟩ := hm
  simp only [«put/3», «get/2», Except.ok_bind, ← Term.mapLookup.eq_1, Term.mapLookup_mapPut]
  simp [Std.ReflCmp.compare_self (cmp := Term.compareExact (Term.fuel k k))]

/-- Updating a present key has the same result as putting it. -/
@[simp] theorem update_eq_put_of_get (m k v old : Term)
    (present : «get/2» k m = .ok old) :
    «update/3» k v m = «put/3» k v m := by
  cases m <;> simp [«get/2»] at present
  rename_i entries
  cases found : entries.find? (fun entry => decide (Term.compareExact (Term.fuel k entry.1) k entry.1 = .eq)) <;>
    simp_all [«update/3», «put/3», Term.mapLookup]

/-- Updating a key that a map pattern matched, as translated code matches
`%{key: value}`, replaces its binding in place. -/
theorem update_of_getMapKeys {key value found : Term} {entries : List (Term × Term)}
    (matched : Term.getMapKeys [key] (.map entries) = [found]) :
    «update/3» key value (.map entries) = .ok (.map (Term.mapPut key value entries)) := by
  rw [Term.getMapKeys_single] at matched
  simp only [«update/3»]
  split
  · rfl
  · rename_i none
    simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at none
    simp [none] at matched

/-- A missing key raises badkey. -/
@[simp] theorem update_missing (entries : List (Term × Term)) (k v : Term)
    (missing : «get/2» k (.map entries) = .error (.error (.tuple #[.atom "badkey", k]))) :
    «update/3» k v (.map entries) = .error (.error (.tuple #[.atom "badkey", k])) := by
  cases found : entries.find? (fun entry => decide (Term.compareExact (Term.fuel k entry.1) k entry.1 = .eq)) <;>
    simp [«get/2», «update/3», Term.mapLookup, found] at missing ⊢

/-- Reading the updated key returns its new value. -/
theorem get_after_update (m k v old : Term) (present : «get/2» k m = .ok old) :
    («update/3» k v m >>= «get/2» k) = .ok v := by
  rw [update_eq_put_of_get m k v old present]
  cases m <;> simp [«get/2»] at present
  apply get_after_put
  exact ⟨_, rfl⟩

/-- Putting a distinct key preserves lookup. -/
theorem get_after_put_other (entries : List (Term × Term)) (key other value : Term)
    (distinct : Term.compareExact (Term.fuel other key) other key ≠ .eq) :
    («put/3» key value (.map entries) >>= «get/2» other) = «get/2» other (.map entries) := by
  simp only [«put/3», «get/2», Except.ok_bind, ← Term.mapLookup.eq_1, Term.mapLookup_mapPut, distinct, ite_false]

/-- Updating a present key preserves lookup at distinct keys. -/
theorem get_after_update_other (entries : List (Term × Term)) (key other value old : Term)
    (present : «get/2» key (.map entries) = .ok old)
    (distinct : Term.compareExact (Term.fuel other key) other key ≠ .eq) :
    («update/3» key value (.map entries) >>= «get/2» other) = «get/2» other (.map entries) := by
  rw [update_eq_put_of_get (.map entries) key value old present]
  exact get_after_put_other entries key other value distinct

/-- Right-biased map merge is associative: both groupings bind every key alike. -/
theorem merge_associative (a b c key : Term)
    (ha : ∃ entries, a = .map entries)
    (hb : ∃ entries, b = .map entries)
    (hc : ∃ entries, c = .map entries) :
    ((«merge/2» a b >>= fun ab => «merge/2» ab c) >>= «get/2» key) =
      ((«merge/2» b c >>= «merge/2» a) >>= «get/2» key) := by
  obtain ⟨left, rfl⟩ := ha
  obtain ⟨middle, rfl⟩ := hb
  obtain ⟨right, rfl⟩ := hc
  simp only [«merge/2», Except.ok_bind, «get/2», ← Term.mapLookup.eq_1, Term.mapLookup_mapPutAll_reverse,
    Term.mapLookup_append, Option.or_assoc]

private theorem mapM_ok {α β : Type} (f : α → Except Exception β) (h : α → β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = .ok (h x)) → xs.mapM f = .ok (xs.map h)
  | [], _ => rfl
  | x :: xs, all => by
    simp [List.mapM_cons, all x (by simp), mapM_ok f h xs (fun y my => all y (by simp [my]))]

private theorem lookup_append_map (es l : List (Term × Term)) (H : Term × Term → Term) (q : Term) :
    Term.mapLookup ((es.map fun e => (e.1, H e)) ++ l) q =
      match es.find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
      | some e => some (H e)
      | none => Term.mapLookup l q := by
  simp only [Term.mapLookup, Term.equalExact_eq_decide, List.find?_append, List.find?_map]
  dsimp only [Function.comp_def]
  cases es.find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) <;> rfl

private theorem lookup_reduceOption_absent (es : List (Term × Term)) (F : Term × Term → Option Term)
    (q : Term) (absent : ∀ p ∈ es, Term.compareExact (Term.fuel q p.1) q p.1 ≠ .eq) :
    Term.mapLookup ((es.map fun e => (F e).map fun v => (e.1, v)).reduceOption) q = none := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have miss := absent e (by simp)
    have rest' := ih fun p mp => absent p (by simp [mp])
    cases hF : F e <;> simp_all [List.reduceOption, Term.mapLookup]

private theorem lookup_reduceOption (es : List (Term × Term))
    (distinct : es.Pairwise (fun a b => Term.compareExact (Term.fuel a.1 b.1) a.1 b.1 ≠ .eq)) (F : Term × Term → Option Term)
    (q : Term) :
    Term.mapLookup ((es.map fun e => (F e).map fun v => (e.1, v)).reduceOption) q =
      match es.find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
      | some e => F e
      | none => none := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have tail := ih (List.pairwise_cons.mp distinct).2
    by_cases same : Term.compareExact (Term.fuel q e.1) q e.1 = .eq
    · have absent : ∀ p ∈ rest, Term.compareExact (Term.fuel q p.1) q p.1 ≠ .eq := fun p mp hit =>
        (List.pairwise_cons.mp distinct).1 p mp
          (Term.compareExact_eq_trans (Term.compareExact_eq_symm same) hit)
      have none := lookup_reduceOption_absent rest F q absent
      cases hF : F e <;> simp_all [List.reduceOption, Term.mapLookup]
    · cases hF : F e <;> simp_all [List.reduceOption, Term.mapLookup]

/-- When the combiner returns `g Key Value1 Value2`, merged keys take the combined
value, and other keys keep their value in either map. -/
theorem merge_with_lookup (dispatcher : Dispatcher) (external : Bool) (module name : String)
    (captures : Array Term)
    (l r : List (Term × Term)) (g : Term → Term → Term → Term)
    (calls : ∀ entry ∈ Term.mapEntries r, ∀ value, Term.mapLookup l entry.1 = some value →
      dispatcher.pure (.function external module name 3 captures) #[entry.1, value, entry.2] = .ok (g entry.1 value entry.2)) :
    ∃ out, («merge_with/3» dispatcher (.function external module name 3 captures) (.map l) (.map r) :
        Except Exception Term) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        match (Term.mapEntries r).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
        | some e => some (match Term.mapLookup l e.1 with | some v => g e.1 v e.2 | none => e.2)
        | none => Term.mapLookup l q := by
  let H : Term × Term → Term := fun e =>
    match Term.mapLookup l e.1 with | some v => g e.1 v e.2 | none => e.2
  have run := mapM_ok (fun entry => match Term.mapLookup l entry.1 with
      | some value => (entry.1, ·) <$> dispatcher.pure (.function external module name 3 captures) #[entry.1, value, entry.2]
      | none => pure entry) (fun e => (e.1, H e)) (Term.mapEntries r) (by
    intro e me
    cases hl : Term.mapLookup l e.1 with
    | none => simp [hl, H]
    | some v => simp only [hl, H, calls e me v hl]; rfl)
  refine ⟨_, ?_, fun q => (Term.mapLookup_mapPutAll_reverse l _ q).trans (lookup_append_map _ l H q)⟩
  simp only [«merge_with/3», Dispatch.dispatch]
  rw [run]
  rfl

/-- When the combiner returns `g Key Value1 Value2`, shared keys take the combined
value, and keys in only one map are dropped. -/
theorem intersect_with_lookup (dispatcher : Dispatcher) (external : Bool) (module name : String)
    (captures : Array Term)
    (l r : List (Term × Term)) (g : Term → Term → Term → Term)
    (calls : ∀ entry ∈ Term.mapEntries l, ∀ value, Term.mapLookup r entry.1 = some value →
      dispatcher.pure (.function external module name 3 captures) #[entry.1, entry.2, value] = .ok (g entry.1 entry.2 value)) :
    ∃ out, («intersect_with/3» dispatcher (.function external module name 3 captures) (.map l) (.map r) :
        Except Exception Term) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        match (Term.mapEntries l).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
        | some e => (Term.mapLookup r e.1).map (g e.1 e.2)
        | none => none := by
  let F : Term × Term → Option Term := fun e => (Term.mapLookup r e.1).map (g e.1 e.2)
  have run := mapM_ok (fun entry => match Term.mapLookup r entry.1 with
      | some value => (fun result => some (entry.1, result)) <$>
          dispatcher.pure (.function external module name 3 captures) #[entry.1, entry.2, value]
      | none => pure none) (fun e => (F e).map fun v => (e.1, v)) (Term.mapEntries l) (by
    intro e me
    cases hr : Term.mapLookup r e.1 with
    | none => simp [hr, F]
    | some v => simp only [hr, F, calls e me v hr]; rfl)
  refine ⟨_, ?_, fun q => lookup_reduceOption _ (Term.mapEntries_distinct l) F q⟩
  simp only [«intersect_with/3», Dispatch.dispatch]
  rw [run]
  rfl

/-- When `step` gives `F` on each binding of a map, its result binds the keys
`F` gives a value. -/
private theorem filterMap_lookup (step : Term × Term → Except Exception (Option Term))
    (entries : List (Term × Term)) (F : Term × Term → Option Term)
    (steps : ∀ entry ∈ Term.mapEntries entries, step entry = .ok (F entry)) :
    ∃ out, Lynx.Maps.filterMap step (.map entries) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        match (Term.mapEntries entries).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
        | some e => F e
        | none => none := by
  refine ⟨_, ?_, fun q => lookup_reduceOption _ (Term.mapEntries_distinct entries) F q⟩
  simp only [Lynx.Maps.filterMap]
  rw [mapM_ok _ (fun e => (F e).map fun v => (e.1, v)) _ fun e member => by simp [steps e member]]
  rfl

/-- When the predicate decides each binding by `keep`, the bindings it keeps remain. -/
theorem filter_lookup (dispatcher : Dispatcher) (external : Bool) (module name : String)
    (captures : Array Term)
    (entries : List (Term × Term)) (keep : Term × Term → Bool)
    (calls : ∀ entry ∈ Term.mapEntries entries,
      dispatcher.pure (.function external module name 2 captures) #[entry.1, entry.2] =
        .ok (if keep entry then Term.true else Term.false)) :
    ∃ out, («filter/2» dispatcher (.function external module name 2 captures) (.map entries) :
        Except Exception Term) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        match (Term.mapEntries entries).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
        | some e => if keep e then some e.2 else none
        | none => none :=
  filterMap_lookup _ entries (fun e => if keep e then some e.2 else none) fun e member => by
    simp only [Dispatch.dispatch, calls e member]
    cases keep e <;> rfl

/-- When the function returns `f Key Value` on each binding, it binds each key to that. -/
theorem map_lookup (dispatcher : Dispatcher) (external : Bool) (module name : String)
    (captures : Array Term)
    (entries : List (Term × Term)) (f : Term × Term → Term)
    (calls : ∀ entry ∈ Term.mapEntries entries,
      dispatcher.pure (.function external module name 2 captures) #[entry.1, entry.2] = .ok (f entry)) :
    ∃ out, («map/2» dispatcher (.function external module name 2 captures) (.map entries) :
        Except Exception Term) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        match (Term.mapEntries entries).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
        | some e => some (f e)
        | none => none :=
  filterMap_lookup _ entries (fun e => some (f e)) fun e member => by
    simp only [Dispatch.dispatch, calls e member]
    rfl

/-- When the function returns `{true, Value2}` for the bindings `keep` gives a
`Value2` and `false` for the others, they are bound to it and the others dropped. -/
theorem filtermap_lookup (dispatcher : Dispatcher) (external : Bool) (module name : String)
    (captures : Array Term)
    (entries : List (Term × Term)) (keep : Term × Term → Option Term)
    (calls : ∀ entry ∈ Term.mapEntries entries,
      dispatcher.pure (.function external module name 2 captures) #[entry.1, entry.2] =
        .ok (match keep entry with
          | some value => .tuple #[Term.true, value]
          | none => Term.false)) :
    ∃ out, («filtermap/2» dispatcher (.function external module name 2 captures) (.map entries) :
        Except Exception Term) = .ok (.map out) ∧
      ∀ q, Term.mapLookup out q =
        match (Term.mapEntries entries).find? (fun e => decide (Term.compareExact (Term.fuel q e.1) q e.1 = .eq)) with
        | some e => keep e
        | none => none :=
  filterMap_lookup _ entries keep fun e member => by
    simp only [Dispatch.dispatch, calls e member]
    cases keep e <;> rfl

end Erlang.maps

end
