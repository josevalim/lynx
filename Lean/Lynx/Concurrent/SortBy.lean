module

public import Init.Data.List.Lemmas

/-! Sorting by keys under a strict total order, by inserting each element after
those whose keys do not come after its own. The model keeps its records and
some PID lists sorted this way (`insertSorted`, `insertPid`), and its timers,
arrays of atomics and ETS tables by reference, and a renaming that permutes
PIDs sorts them again (`Lynx.Concurrent.Kernel.Renaming.state`). The sort is stable, and inserting
elements with different keys commutes, so it commutes with inserting,
filtering and looking up, whatever order its input is in. -/

public section

namespace Lynx.Concurrent.Kernel.SortBy

universe u v

variable {α : Type u} {K : Type v} (key : α → K) (before : K → K → Bool)

/-- Insert an element before the first whose key comes after its own. -/
@[expose] def insert (x : α) : List α → List α
  | [] => [x]
  | y :: rest => if before (key x) (key y) then x :: y :: rest else y :: insert x rest

/-- Sort by inserting each element in turn, from the first, which keeps
elements with the same key in their order. -/
@[expose] def sort (l : List α) : List α := l.foldl (fun sorted x => insert key before x sorted) []

/-- A strict total order. -/
structure Order : Prop where
  irrefl : ∀ k, before k k = false
  trans : ∀ {a b c}, before a b = true → before b c = true → before a c = true
  total : ∀ {a b}, a ≠ b → before a b = true ∨ before b a = true

/-- No element's key comes before that of an earlier one. -/
abbrev Sorted (l : List α) : Prop := l.Pairwise fun a b => before (key b) (key a) = false

variable {key before}

theorem Order.asymm (order : Order before) {a b : K} (first : before a b = true) : before b a = false := by
  cases second : before b a
  · rfl
  · have := order.trans first second
    rw [order.irrefl] at this
    cases this

@[simp] theorem insert_nil (x : α) : insert key before x [] = [x] := rfl

theorem insert_cons (x y : α) (rest : List α) :
    insert key before x (y :: rest) =
      if before (key x) (key y) then x :: y :: rest else y :: insert key before x rest := rfl

/-- Induction from the end of a list. -/
private theorem reverse_induction {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ l x, motive l → motive (l ++ [x])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = r
  induction r with
  | nil => exact nil
  | cons x rest ih => rw [List.reverse_cons]; exact append_singleton _ x ih

theorem sort_append_singleton (l : List α) (x : α) :
    sort key before (l ++ [x]) = insert key before x (sort key before l) := by
  simp [sort, List.foldl_append]

theorem perm_insert (x : α) : ∀ l : List α, (insert key before x l).Perm (x :: l)
  | [] => .refl _
  | y :: rest => by
    rw [insert_cons]
    split
    · exact .refl _
    · exact ((perm_insert x rest).cons y).trans (.swap x y rest)

theorem mem_insert {key : α → K} {before : K → K → Bool} {x y : α} {l : List α}
    (mem : y ∈ insert key before x l) : y = x ∨ y ∈ l :=
  List.mem_cons.mp ((perm_insert x l).mem_iff.mp mem)

theorem perm_sort (l : List α) : (sort key before l).Perm l := by
  induction l using reverse_induction with
  | nil => exact .refl _
  | append_singleton l x ih =>
    rw [sort_append_singleton]
    exact (perm_insert x _).trans ((ih.cons x).trans (List.perm_append_singleton x l).symm)

theorem mem_sort {l : List α} {x : α} : x ∈ sort key before l ↔ x ∈ l := (perm_sort l).mem_iff

/-- Where an element is inserted. -/
theorem insert_split (x : α) : ∀ l : List α, ∃ l₁ l₂, l = l₁ ++ l₂ ∧ insert key before x l = l₁ ++ x :: l₂
  | [] => ⟨[], [], rfl, rfl⟩
  | y :: rest => by
    rw [insert_cons]
    split
    · exact ⟨[], y :: rest, rfl, rfl⟩
    · obtain ⟨l₁, l₂, same, inserted⟩ := insert_split x rest
      exact ⟨y :: l₁, l₂, by rw [same]; rfl, by rw [inserted]; rfl⟩

/-- Inserting elements with different keys commutes. -/
theorem insert_comm' (order : Order before) {x y : α} (differ : key x ≠ key y) :
    ∀ l : List α, insert key before x (insert key before y l) = insert key before y (insert key before x l)
  | [] => by
    simp only [insert_nil, insert_cons]
    rcases order.total differ with less | more
    · simp [less, order.asymm less]
    · simp [more, order.asymm more]
  | z :: rest => by
    simp only [insert_cons]
    cases yz : before (key y) (key z) <;> cases xz : before (key x) (key z)
    · simp only [Bool.false_eq_true, ↓reduceIte, insert_cons, yz, xz, List.cons.injEq, true_and]
      exact insert_comm' order differ rest
    · -- x comes before z, y does not: y does not come before x either.
      have yx : before (key y) (key x) = false := by
        cases yx : before (key y) (key x)
        · rfl
        · rw [order.trans yx xz] at yz; cases yz
      simp [insert_cons, yz, xz, yx]
    · have xy : before (key x) (key y) = false := by
        cases xy : before (key x) (key y)
        · rfl
        · rw [order.trans xy yz] at xz; cases xz
      simp [insert_cons, yz, xz, xy]
    · simp only [insert_cons, yz, xz, ↓reduceIte]
      rcases order.total differ with less | more
      · simp [less, order.asymm less]
      · simp [more, order.asymm more]

/-- Inserting elements commutes, unless they differ with the same key. -/
theorem insert_comm (order : Order before) {x y : α} (differ : key x ≠ key y ∨ x = y) (l : List α) :
    insert key before x (insert key before y l) = insert key before y (insert key before x l) := by
  rcases differ with differ | rfl
  · exact insert_comm' order differ l
  · rfl

/-- Inserting an element commutes with inserting others, unless one differs
from it with the same key. -/
theorem foldl_insert (order : Order before) {x : α} :
    ∀ (l : List α) (sorted : List α), (∀ y ∈ l, key y ≠ key x ∨ y = x) →
      l.foldl (fun sorted y => insert key before y sorted) (insert key before x sorted) =
        insert key before x (l.foldl (fun sorted y => insert key before y sorted) sorted)
  | [], _, _ => rfl
  | y :: rest, sorted, fresh => by
    simp only [List.foldl_cons]
    rw [insert_comm order (fresh y List.mem_cons_self)]
    exact foldl_insert order rest _ fun z inside => fresh z (List.mem_cons_of_mem y inside)

/-- Sorting a list with an element inserted anywhere, which no element after
it differs from with the same key, inserts it in the sorted rest. -/
theorem sort_middle (order : Order before) {x : α} (l₁ l₂ : List α)
    (fresh : ∀ y ∈ l₂, key y ≠ key x ∨ y = x) :
    sort key before (l₁ ++ x :: l₂) = insert key before x (sort key before (l₁ ++ l₂)) := by
  simp only [sort, List.foldl_append, List.foldl_cons]
  exact foldl_insert order l₂ _ fresh

theorem Sorted.insert (order : Order before) (x : α) :
    ∀ {l : List α}, Sorted key before l → Sorted key before (insert key before x l)
  | [], _ => List.pairwise_singleton _ x
  | y :: rest, sorted => by
    rw [insert_cons]
    have head : ∀ z ∈ rest, before (key z) (key y) = false := fun _ inside => List.rel_of_pairwise_cons sorted inside
    have tail := sorted.of_cons
    split
    · rename_i less
      refine List.Pairwise.cons (fun z inside => ?_) sorted
      rcases List.mem_cons.mp inside with same | inside
      · subst same; exact order.asymm less
      · cases zx : before (key z) (key x)
        · rfl
        · have := head z inside; rw [order.trans zx less] at this; cases this
    · rename_i notLess
      refine List.Pairwise.cons (fun z inside => ?_) (Sorted.insert order x tail)
      rcases List.mem_cons.mp ((perm_insert x rest).mem_iff.mp inside) with same | inside
      · subst same; simpa using notLess
      · exact head z inside

theorem sorted_sort (order : Order before) (l : List α) : Sorted key before (sort key before l) := by
  induction l using reverse_induction with
  | nil => exact List.Pairwise.nil
  | append_singleton l x ih => rw [sort_append_singleton]; exact ih.insert order x

/-- An element of a sorted list comes after an element whose key comes before
its first one's. -/
private theorem before_of_sorted (order : Order before) {x y : α} {rest : List α}
    (sorted : Sorted key before (y :: rest)) (less : before (key x) (key y) = true) :
    ∀ z ∈ y :: rest, key z = key y ∨ before (key x) (key z) = true := by
  intro z inside
  rcases List.mem_cons.mp inside with same | inside
  · exact .inl (by rw [same])
  · have notBefore : before (key z) (key y) = false := List.rel_of_pairwise_cons sorted inside
    by_cases same : key z = key y
    · exact .inl same
    · rcases order.total same with zy | yz
      · rw [zy] at notBefore; cases notBefore
      · exact .inr (order.trans less yz)

/-- Where an element is inserted in a sorted list: before elements whose keys
all come after its own. -/
theorem insert_split_sorted (order : Order before) (x : α) :
    ∀ {l : List α}, Sorted key before l →
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ insert key before x l = l₁ ++ x :: l₂ ∧ ∀ y ∈ l₂, before (key x) (key y) = true
  | [], _ => ⟨[], [], rfl, rfl, by simp⟩
  | y :: rest, sorted => by
    rw [insert_cons]
    split
    · rename_i less
      refine ⟨[], y :: rest, rfl, rfl, fun z inside => ?_⟩
      rcases before_of_sorted order sorted less z inside with same | lt
      · rw [same]; exact less
      · exact lt
    · obtain ⟨l₁, l₂, same, inserted, after⟩ := insert_split_sorted order x sorted.of_cons
      exact ⟨y :: l₁, l₂, by rw [same]; rfl, by rw [inserted]; rfl, after⟩

theorem filter_insert (order : Order before) (keep : α → Bool) (x : α) :
    ∀ {l : List α}, Sorted key before l →
      (insert key before x l).filter keep =
        if keep x then insert key before x (l.filter keep) else l.filter keep
  | [], _ => by
    simp only [insert_nil, List.filter_cons, List.filter_nil]
  | y :: rest, sorted => by
    rw [insert_cons]
    split
    · rename_i less
      -- Every element kept comes after `x`.
      have after : ∀ z ∈ (y :: rest).filter keep, before (key x) (key z) = true := by
        intro z inside
        rcases before_of_sorted order sorted less z (List.mem_filter.mp inside).1 with same | lt
        · rw [same]; exact less
        · exact lt
      cases kx : keep x
      · simp [List.filter_cons, kx]
      · simp only [List.filter_cons_of_pos kx, ↓reduceIte]
        generalize (y :: rest).filter keep = kept at after
        cases kept with
        | nil => rfl
        | cons w others => simp only [insert_cons, after w List.mem_cons_self, ↓reduceIte]
    · rename_i notLess
      have ih := filter_insert order keep x sorted.of_cons
      cases ky : keep y
      · simp only [List.filter_cons, ky, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [List.filter_cons, ky, ↓reduceIte, ih]
        cases kx : keep x
        · rfl
        · simp [insert_cons, notLess]

/-- Sorting commutes with filtering. -/
theorem sort_filter (order : Order before) (keep : α → Bool) (l : List α) :
    sort key before (l.filter keep) = (sort key before l).filter keep := by
  induction l using reverse_induction with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.filter_append, sort_append_singleton, filter_insert order keep x (sorted_sort order l)]
    cases kx : keep x
    · simp [kx, ih]
    · simp [kx, sort_append_singleton, ih]

theorem map_insert {β : Type u} {key' : β → K} (change : α → β) (keys : ∀ a, key' (change a) = key a) (x : α) :
    ∀ l : List α, (insert key before x l).map change = insert key' before (change x) (l.map change)
  | [] => rfl
  | y :: rest => by
    simp only [List.map_cons, insert_cons, keys]
    split
    · rfl
    · simp [map_insert change keys x rest]

/-- Sorting commutes with changing elements but not their keys. -/
theorem sort_map {β : Type u} {key' : β → K} (change : α → β) (keys : ∀ a, key' (change a) = key a)
    (l : List α) : (sort key before l).map change = sort key' before (l.map change) := by
  induction l using reverse_induction with
  | nil => rfl
  | append_singleton l x ih =>
    rw [sort_append_singleton, map_insert change keys, ih, List.map_append, List.map_singleton,
      sort_append_singleton]

/-- Inserting an element a search rejects keeps what it finds. -/
theorem find?_insert_of_false {p : α → Bool} {x : α} (rejected : p x = false) :
    ∀ l : List α, (insert key before x l).find? p = l.find? p
  | [] => by simp [insert, rejected]
  | y :: rest => by
    rw [insert_cons]
    split
    · simp [List.find?_cons, rejected]
    · simp only [List.find?_cons]
      cases p y
      · exact find?_insert_of_false rejected rest
      · rfl

/-- Changing elements, but not whether a search accepts them, nor those it
accepts, keeps what it finds. -/
theorem find?_map_of_fixed {p : α → Bool} {change : α → α} (keeps : ∀ a, p (change a) = p a)
    (fixed : ∀ a, p a = true → change a = a) : ∀ l : List α, (l.map change).find? p = l.find? p
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, List.find?_cons, keeps]
    cases accepted : p a
    · exact find?_map_of_fixed keeps fixed rest
    · rw [fixed a accepted]

/-- The first element with a key, in a sorted list with one inserted. -/
theorem find?_insert (order : Order before) [BEq K] [LawfulBEq K] (k : K) (x : α) :
    ∀ {l : List α}, Sorted key before l →
      (insert key before x l).find? (key · == k) = (l.find? (key · == k)).or (if key x == k then some x else none)
  | [], _ => by cases h : key x == k <;> simp [h]
  | y :: rest, sorted => by
    rw [insert_cons]
    split
    · rename_i less
      by_cases xk : key x = k
      · -- No element of the list has the key, as each comes after `x`.
        have none : (y :: rest).find? (key · == k) = none := by
          rw [List.find?_eq_none]
          intro z inside
          rcases before_of_sorted order sorted less z inside with same | lt
          · have : key z ≠ k := by
              rw [same, ← xk]; intro equal; rw [equal, order.irrefl] at less; cases less
            simpa using this
          · have : key z ≠ k := by
              intro equal; rw [equal, ← xk, order.irrefl] at lt; cases lt
            simpa using this
        simp [xk, none]
      · have : (key x == k) = false := by simpa using xk
        simp [List.find?_cons, this]
    · simp only [List.find?_cons]
      cases yk : key y == k
      · exact find?_insert order k x sorted.of_cons
      · rfl

/-- Sorting keeps which element is first with each key. -/
theorem find?_sort (order : Order before) [BEq K] [LawfulBEq K] (k : K) (l : List α) :
    (sort key before l).find? (key · == k) = l.find? (key · == k) := by
  induction l using reverse_induction with
  | nil => rfl
  | append_singleton l x ih =>
    rw [sort_append_singleton, find?_insert order k x (sorted_sort order l), ih, List.find?_append]
    cases h : key x == k <;> simp [h]

/-- Renaming the keys of a sorted list one to one and sorting it again sorts
the renamed list. -/
theorem sort_map_sort (order : Order before) {β : Type u} {key' : β → K} (change : α → β)
    (keys : ∀ a b, key' (change a) = key' (change b) → key a = key b) (l : List α) :
    sort key' before ((sort key before l).map change) = sort key' before (l.map change) := by
  induction l using reverse_induction with
  | nil => rfl
  | append_singleton l x ih =>
    obtain ⟨first, second, same, inserted, after⟩ := insert_split_sorted order x (sorted_sort order l)
    rw [sort_append_singleton, inserted, List.map_append, List.map_cons,
      sort_middle order _ _ fun y inside => ?_, ← List.map_append, ← same, ih, List.map_append, List.map_singleton,
      sort_append_singleton]
    obtain ⟨original, member, rfl⟩ := List.mem_map.mp inside
    refine .inl fun equal => ?_
    have later := after original member
    rw [keys _ _ equal, order.irrefl] at later
    cases later

end Lynx.Concurrent.Kernel.SortBy
