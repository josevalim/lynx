module

public import Lynx.Term
public import Lynx.Term.Marked
public import Lynx.Term.Bitstring

@[expose] public section

/-! Stateless Erlang operators and their generated purity proofs. -/

namespace Erlang.erlang

open Lynx

def «and/2» : Term → Term → Except Exception Term
  | .atom "true", .atom "true" => .ok Term.true
  | .atom "true", .atom "false" | .atom "false", .atom "true"
  | .atom "false", .atom "false" => .ok Term.false
  | _, _ => .error (.error (.atom "badarg"))

def «or/2» : Term → Term → Except Exception Term
  | .atom "false", .atom "false" => .ok Term.false
  | .atom "true", .atom "true" | .atom "true", .atom "false"
  | .atom "false", .atom "true" => .ok Term.true
  | _, _ => .error (.error (.atom "badarg"))

def «not/1» : Term → Except Exception Term
  | .atom "true" => .ok Term.false
  | .atom "false" => .ok Term.true
  | _ => .error (.error (.atom "badarg"))

def «is_atom/1» : Term → Except Exception Term
  | .atom _ => .ok Term.true
  | _ => .ok Term.false

def «is_tuple/1» : Term → Except Exception Term
  | .tuple _ => .ok Term.true
  | _ => .ok Term.false

def «tuple_size/1» : Term → Except Exception Term
  | .tuple entries => .ok (.integer entries.size)
  | _ => throw (.error (.atom "badarg"))

/-- Erlang tuple positions start at one; invalid positions raise badarg. -/
def «element/2» : Term → Term → Except Exception Term
  | .integer index, .tuple entries =>
      match if 1 ≤ index then entries[index.toNat - 1]? else none with
      | some value => .ok value
      | none => throw (.error (.atom "badarg"))
  | _, _ => throw (.error (.atom "badarg"))

/-- Replace an existing entry using Erlang's one-based tuple positions. -/
def «setelement/3» (index input value : Term) : Except Exception Term :=
  match index, input with
  | .integer n, .tuple entries =>
    if valid : 1 ≤ n ∧ n ≤ entries.size then
      .ok (.tuple (entries.set (n.toNat - 1) value (h := by omega)))
    else throw (.error (.atom "badarg"))
  | _, _ => throw (.error (.atom "badarg"))

def «is_pid/1» : Term → Except Exception Term
  | .pid _ => .ok Term.true
  | _ => .ok Term.false

def «is_reference/1» : Term → Except Exception Term
  | .reference _ => .ok Term.true
  | _ => .ok Term.false

def «is_function/1» : Term → Except Exception Term
  | .function _ _ _ _ _ => .ok Term.true
  | _ => .ok Term.false

def «is_number/1» : Term → Except Exception Term
  | .integer _ | .float _ => .ok Term.true
  | _ => .ok Term.false

def «is_boolean/1» : Term → Except Exception Term
  | .atom "true" | .atom "false" => .ok Term.true
  | _ => .ok Term.false

def «is_integer/1» : Term → Except Exception Term
  | .integer _ => .ok Term.true
  | _ => .ok Term.false

/-- Inclusive integer bounds. Invalid bounds raise badarg, even for noninteger inputs. -/
def «is_integer/3» (input lower upper : Term) : Except Exception Term :=
  match lower, upper with
  | .integer lo, .integer hi =>
    .ok (match input with
      | .integer n => if lo ≤ n ∧ n ≤ hi then Term.true else Term.false
      | _ => Term.false)
  | _, _ => throw (.error (.atom "badarg"))

def «is_map/1» : Term → Except Exception Term
  | .map _ => .ok Term.true
  | _ => .ok Term.false

def «is_float/1» : Term → Except Exception Term
  | .float _ => .ok Term.true
  | _ => .ok Term.false

def «is_bitstring/1» : Term → Except Exception Term
  | .bitstring _ _ _ => .ok Term.true
  | _ => .ok Term.false

def «is_binary/1» : Term → Except Exception Term
  | .bitstring _ 0 _ => .ok Term.true
  | _ => .ok Term.false

def «bit_size/1» : Term → Except Exception Term
  | .bitstring bytes lastBits _ =>
      .ok (.integer (Term.Bitstring.bitSize bytes lastBits))
  | _ => throw (.error (.atom "badarg"))

/-- Partial final bytes count as one byte, as in Erlang's `byte_size/1`. -/
def «byte_size/1» : Term → Except Exception Term
  | .bitstring bytes _ _ => .ok (.integer bytes.size)
  | _ => throw (.error (.atom "badarg"))

def «is_list/1» : Term → Except Exception Term
  | .nil => .ok Term.true
  | .cons _ _ => .ok Term.true
  | _ => .ok Term.false

-- `simp` evaluates the type tests when their argument's constructor is known,
-- and leaves them folded otherwise, so that hypotheses such as
-- `is_list/1 xs = .ok true` still rewrite.
attribute [simp]
  «is_atom/1».eq_1 «is_atom/1».eq_2
  «is_tuple/1».eq_1 «is_tuple/1».eq_2
  «is_pid/1».eq_1 «is_pid/1».eq_2
  «is_reference/1».eq_1 «is_reference/1».eq_2
  «is_function/1».eq_1 «is_function/1».eq_2
  «is_number/1».eq_1 «is_number/1».eq_2 «is_number/1».eq_3
  «is_boolean/1».eq_1 «is_boolean/1».eq_2 «is_boolean/1».eq_3
  «is_integer/1».eq_1 «is_integer/1».eq_2
  «is_map/1».eq_1 «is_map/1».eq_2
  «is_float/1».eq_1 «is_float/1».eq_2
  «is_bitstring/1».eq_1 «is_bitstring/1».eq_2
  «is_binary/1».eq_1 «is_binary/1».eq_2
  «is_list/1».eq_1 «is_list/1».eq_2 «is_list/1».eq_3

-- Convert a successful binary64 operation or raise badarith.
private def floatResult (value : Option Term.FiniteFloat) : Except Exception Term :=
  value.elim (throw (.error (.atom "badarith"))) fun value => .ok (.float value)

-- A float operation never yields an integer, without unfolding the operation.
private theorem float_elim_ne_integer (value : Option Term.FiniteFloat) (sum : Int) :
    value.elim (.error (.error (.atom "badarith"))) (fun value => .ok (.float value)) ≠
      (.ok (.integer sum) : Except Exception Term) := by
  cases value <;> nofun

-- A float operation that returns yields a float, without unfolding the operation.
private theorem float_elim_ok {value : Option Term.FiniteFloat} {result : Term}
    (returned : value.elim (throw (.error (.atom "badarith"))) (fun value => .ok (.float value)) =
      (.ok result : Except Exception Term)) : ∃ float, result = .float float := by
  cases value with
  | none => cases returned
  | some value => cases returned; exact ⟨value, rfl⟩

def «+/2» : Term → Term → Except Exception Term
  | .integer x, .integer y => .ok (.integer (x + y))
  | .float x, .float y => (x.add y).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .integer x, .float y => (Term.FiniteFloat.ofInt x >>= (·.add y)).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .float x, .integer y => (Term.FiniteFloat.ofInt y >>= x.add).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | _, _ => throw (.error (.atom "badarith"))

@[simp↓, cbv_eval] theorem «+/2_integers» (left right : Int) :
    «+/2» (.integer left) (.integer right) = .ok (.integer (left + right)) := by rfl

/-- A sum that returns is the integer sum of two integers, or a float. -/
theorem «+/2_ok_cases» {left right result : Term} (returned : «+/2» left right = .ok result) :
    (∃ x y, left = .integer x ∧ right = .integer y ∧ result = .integer (x + y)) ∨
      ∃ float, result = .float float := by
  unfold «+/2» at returned
  split at returned
  · cases returned
    exact .inl ⟨_, _, rfl, rfl, rfl⟩
  all_goals first | exact .inr (float_elim_ok returned) | cases returned

/-- An integer sum can only come from two integer operands. -/
@[simp↓] theorem «+/2_integer_ok_iff» (left right : Term) (sum : Int) :
    «+/2» left right = .ok (.integer sum) ↔
      ∃ x y, left = .integer x ∧ right = .integer y ∧ x + y = sum := by
  cases left <;> cases right <;> simp [«+/2», float_elim_ne_integer]

@[simp] theorem «+/2_floats» (left right : Term.FiniteFloat) :
    «+/2» (.float left) (.float right) =
      (match left.add right with
      | some result => .ok (.float result)
      | none => .error (.error (.atom "badarith"))) := by
  simp only [«+/2»]
  cases left.add right <;> rfl

@[simp] theorem «+/2_integer_float» (left : Int) (right : Term.FiniteFloat) :
    «+/2» (.integer left) (.float right) =
      (match Term.FiniteFloat.ofInt left >>= (·.add right) with
      | some result => .ok (.float result)
      | none => .error (.error (.atom "badarith"))) := by
  simp only [«+/2»]
  cases Term.FiniteFloat.ofInt left >>= (·.add right) <;> rfl

@[simp] theorem «+/2_float_integer» (left : Term.FiniteFloat) (right : Int) :
    «+/2» (.float left) (.integer right) =
      (match Term.FiniteFloat.ofInt right >>= left.add with
      | some result => .ok (.float result)
      | none => .error (.error (.atom "badarith"))) := by
  simp only [«+/2»]
  cases Term.FiniteFloat.ofInt right >>= left.add <;> rfl

def «-/2» : Term → Term → Except Exception Term
  | .integer x, .integer y => .ok (.integer (x - y))
  | .float x, .float y => (x.sub y).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .integer x, .float y => (Term.FiniteFloat.ofInt x >>= (·.sub y)).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .float x, .integer y => (Term.FiniteFloat.ofInt y >>= x.sub).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | _, _ => throw (.error (.atom "badarith"))

@[simp↓, cbv_eval] theorem «-/2_integers» (left right : Int) :
    «-/2» (.integer left) (.integer right) = .ok (.integer (left - right)) := by rfl

/-- A difference that returns is the integer difference of two integers, or a float. -/
theorem «-/2_ok_cases» {left right result : Term} (returned : «-/2» left right = .ok result) :
    (∃ x y, left = .integer x ∧ right = .integer y ∧ result = .integer (x - y)) ∨
      ∃ float, result = .float float := by
  unfold «-/2» at returned
  split at returned
  · cases returned
    exact .inl ⟨_, _, rfl, rfl, rfl⟩
  all_goals first | exact .inr (float_elim_ok returned) | cases returned

/-- Integer subtraction results cannot originate from a float or another term kind. -/
@[simp] theorem «-/2_integer_result» (left : Term) (right value : Int) :
    «-/2» left (.integer right) = .ok (.integer value) ↔ left = .integer (value + right) := by
  cases left <;> simp [«-/2», float_elim_ne_integer]
  omega

def «//2» : Term → Term → Except Exception Term
  | .float x, .float y => (x.div y).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .integer x, .float y => (Term.FiniteFloat.ofInt x >>= (·.div y)).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .float x, .integer y => (Term.FiniteFloat.ofInt y >>= x.div).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .integer x, .integer y =>
    (Term.FiniteFloat.ofInt x >>= fun a => Term.FiniteFloat.ofInt y >>= a.div).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | _, _ => throw (.error (.atom "badarith"))

/-- A quotient that returns is a float, whatever the kinds of its operands. -/
theorem «//2_float_ok» {left right result : Term} (returned : «//2» left right = .ok result) :
    ∃ float, result = .float float := by
  unfold «//2» at returned
  split at returned <;> first | exact float_elim_ok returned | cases returned

def «*/2» : Term → Term → Except Exception Term
  | .integer x, .integer y => .ok (.integer (x * y))
  | .float x, .float y => (x.mul y).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .integer x, .float y => (Term.FiniteFloat.ofInt x >>= (·.mul y)).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | .float x, .integer y => (Term.FiniteFloat.ofInt y >>= x.mul).elim
    (throw (.error (.atom "badarith"))) fun value => .ok (.float value)
  | _, _ => throw (.error (.atom "badarith"))

@[simp↓, cbv_eval] theorem «*/2_integers» (left right : Int) :
    «*/2» (.integer left) (.integer right) = .ok (.integer (left * right)) := by rfl

/-- A product that returns is the integer product of two integers, or a float. -/
theorem «*/2_ok_cases» {left right result : Term} (returned : «*/2» left right = .ok result) :
    (∃ x y, left = .integer x ∧ right = .integer y ∧ result = .integer (x * y)) ∨
      ∃ float, result = .float float := by
  unfold «*/2» at returned
  split at returned
  · cases returned
    exact .inl ⟨_, _, rfl, rfl, rfl⟩
  all_goals first | exact .inr (float_elim_ok returned) | cases returned

private theorem «*/2_integer_float_eq» (n : Int) (value : Term.FiniteFloat) :
    «*/2» (.integer n) (.float value) = floatResult (Term.FiniteFloat.ofInt n >>= (·.mul value)) := by
  simp only [«*/2»]
  rfl

/-- An integer that converts to a float times a float below one in magnitude, that
is, with a biased exponent below 1023, is a float. -/
theorem «*/2_integer_float» (n : Int) (converted value : Term.FiniteFloat)
    (exact : Term.FiniteFloat.ofInt n = some converted) (small : value.exponent.val < 1023) :
    ∃ product, «*/2» (.integer n) (.float value) = .ok (.float product) := by
  have finite := Term.FiniteFloat.mul_isSome converted value small
  cases multiplied : converted.mul value with
  | none => rw [multiplied] at finite; cases finite
  | some product =>
    -- Rewriting, rather than reducing the bind, keeps external checkers from
    -- unfolding the float multiplication.
    refine ⟨product, ?_⟩
    rw [«*/2_integer_float_eq», exact, Option.bind_eq_bind, Option.bind_some, multiplied]
    rfl

/-- Erlang remainder uses division truncated toward zero, including negative operands. -/
def «rem/2» : Term → Term → Except Exception Term
  | .integer x, .integer y =>
      if y = 0 then throw (.error (.atom "badarith"))
      else .ok (.integer (x.tmod y))
  | _, _ => throw (.error (.atom "badarith"))

@[simp] theorem «rem/2_integers» (x y : Int) (nonzero : y ≠ 0) :
    «rem/2» (.integer x) (.integer y) = .ok (.integer (x.tmod y)) := by
  simp [«rem/2», nonzero]

/-- Truncation and Euclidean remainder agree on nonnegative dividends, where
`omega` and other arithmetic decision procedures understand the latter. -/
@[simp high] theorem «rem/2_nonneg» (x y : Int) (nonnegative : 0 ≤ x) (nonzero : y ≠ 0) :
    «rem/2» (.integer x) (.integer y) = .ok (.integer (x % y)) := by
  simp [«rem/2», nonzero, Int.tmod_eq_emod_of_nonneg nonnegative]

/-- Infinite two's complement AND. For mixed signs, clear the bits of the
nonnegative operand selected by the complement of the negative operand. -/
def «band/2» : Term → Term → Except Exception Term
  | .integer (.ofNat x), .integer (.ofNat y) => .ok (.integer (.ofNat (x &&& y)))
  | .integer (.ofNat x), .integer (.negSucc y) => .ok (.integer (.ofNat (x ^^^ (x &&& y))))
  | .integer (.negSucc x), .integer (.ofNat y) => .ok (.integer (.ofNat (y ^^^ (y &&& x))))
  | .integer (.negSucc x), .integer (.negSucc y) => .ok (.integer (.negSucc (x ||| y)))
  | _, _ => throw (.error (.atom "badarith"))

/-- A negative shift count reverses direction; right shifts preserve the sign. -/
def «bsr/2» : Term → Term → Except Exception Term
  | .integer x, .integer (.ofNat n) => .ok (.integer (x >>> n))
  | .integer x, .integer (.negSucc n) => .ok (.integer (x <<< (n + 1)))
  | _, _ => throw (.error (.atom "badarith"))

def «bsl/2» : Term → Term → Except Exception Term
  | .integer x, .integer (.ofNat n) => .ok (.integer (x <<< n))
  | .integer x, .integer (.negSucc n) => .ok (.integer (x >>> (n + 1)))
  | _, _ => throw (.error (.atom "badarith"))

/-- Masking a nonnegative integer to a word is Euclidean remainder. -/
theorem «band/2_mask» (value : Int) (bits : Nat) (nonnegative : 0 ≤ value) :
    «band/2» (.integer value) (.integer (2 ^ bits - 1)) =
      .ok (.integer (value % 2 ^ bits)) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le nonnegative
  have mask : (2 ^ bits - 1 : Int) = Int.ofNat (2 ^ bits - 1) := by
    have bound : 1 ≤ (2 : Nat) ^ bits := Nat.one_le_pow bits 2 (by decide)
    simp [Int.ofNat_eq_natCast, Int.natCast_sub bound]
  rw [mask]
  simp [«band/2», Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod]

def «==/2» (left right : Term) : Except Exception Term :=
  .ok (if Term.equal (Term.fuel left right) left right then Term.true else Term.false)

def «/=/2» (left right : Term) : Except Exception Term :=
  .ok (if Term.equal (Term.fuel left right) left right then Term.false else Term.true)

@[simp] theorem «==/2_integers» (x y : Int) :
    «==/2» (.integer x) (.integer y) = .ok (if x = y then Term.true else Term.false) := by
  simp [«==/2»]

@[simp] theorem «/=/2_integers» (x y : Int) :
    «/=/2» (.integer x) (.integer y) = .ok (if x = y then Term.false else Term.true) := by
  simp [«/=/2»]

def «=:=/2» (left right : Term) : Except Exception Term :=
  .ok (if Term.equalExact (Term.fuel left right) left right then Term.true else Term.false)

def «=/=/2» (left right : Term) : Except Exception Term :=
  .ok (if Term.equalExact (Term.fuel left right) left right then Term.false else Term.true)

@[simp] theorem «=:=/2_integers» (x y : Int) :
    «=:=/2» (.integer x) (.integer y) = .ok (if x = y then Term.true else Term.false) := by
  simp [«=:=/2»]

@[simp] theorem «=/=/2_integers» (x y : Int) :
    «=/=/2» (.integer x) (.integer y) = .ok (if x = y then Term.false else Term.true) := by
  simp [«=/=/2»]

def «</2» (left right : Term) : Except Exception Term :=
  .ok (if (Term.compare (Term.fuel left right) left right).isLT then Term.true else Term.false)

/-- `</2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «</2_marked» (left right : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [left, right] fun _ => «</2» left right

def «>/2» (left right : Term) : Except Exception Term :=
  .ok (if (Term.compare (Term.fuel left right) left right).isGT then Term.true else Term.false)

/-- `>/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «>/2_marked» (left right : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [left, right] fun _ => «>/2» left right

def «=</2» (left right : Term) : Except Exception Term :=
  .ok (if (Term.compare (Term.fuel left right) left right).isLE then Term.true else Term.false)

/-- `=</2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «=</2_marked» (left right : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [left, right] fun _ => «=</2» left right

def «>=/2» (left right : Term) : Except Exception Term :=
  .ok (if (Term.compare (Term.fuel left right) left right).isGE then Term.true else Term.false)

/-- `>=/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «>=/2_marked» (left right : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [left, right] fun _ => «>=/2» left right

@[simp] theorem «>=/2_integers» (x y : Int) :
    «>=/2» (.integer x) (.integer y) = .ok (if y ≤ x then Term.true else Term.false) := by
  simp [«>=/2», Int.isGE_compare]

@[simp] theorem «>/2_integers» (x y : Int) :
    «>/2» (.integer x) (.integer y) = .ok (if y < x then Term.true else Term.false) := by
  simp [«>/2», Ordering.isGT_iff_eq_gt, Int.compare_eq_gt]

@[simp] theorem «</2_integers» (x y : Int) :
    «</2» (.integer x) (.integer y) = .ok (if x < y then Term.true else Term.false) := by
  simp [«</2», Ordering.isLT_iff_eq_lt, Int.compare_eq_lt]

@[simp] theorem «=</2_integers» (x y : Int) :
    «=</2» (.integer x) (.integer y) = .ok (if x ≤ y then Term.true else Term.false) := by
  simp [«=</2», Int.isLE_compare]

/-! ### Order laws of the comparison operators -/

section Order

private theorem ite_true_iff {condition : Prop} [Decidable condition] :
    (Except.ok (if condition then Term.true else Term.false) : Except Exception Term) = .ok Term.true ↔
      condition := by
  by_cases holds : condition <;> simp [holds, Term.true, Term.false]

@[simp] theorem «==/2_self» (a : Term) : «==/2» a a = .ok Term.true := by
  simp [«==/2»]

@[simp] theorem «=:=/2_self» (a : Term) : «=:=/2» a a = .ok Term.true := by
  simp [«=:=/2»]

theorem «==/2_comm» (a b : Term) : «==/2» a b = «==/2» b a := by
  simp only [«==/2», Term.equal_eq_decide, decide_eq_true_eq]
  congr 2
  exact propext ⟨Term.compare_eq_symm, Term.compare_eq_symm⟩

theorem «=:=/2_comm» (a b : Term) : «=:=/2» a b = «=:=/2» b a := by
  simp only [«=:=/2», Term.equalExact_eq_decide, decide_eq_true_eq]
  congr 2
  exact propext ⟨Term.compareExact_eq_symm, Term.compareExact_eq_symm⟩

theorem «==/2_trans» {a b c : Term} (first : «==/2» a b = .ok Term.true)
    (second : «==/2» b c = .ok Term.true) : «==/2» a c = .ok Term.true := by
  simp only [«==/2», Term.equal_eq_decide, decide_eq_true_eq, ite_true_iff] at *
  exact Term.compare_eq_trans first second

theorem «=:=/2_trans» {a b c : Term} (first : «=:=/2» a b = .ok Term.true)
    (second : «=:=/2» b c = .ok Term.true) : «=:=/2» a c = .ok Term.true := by
  simp only [«=:=/2», Term.equalExact_eq_decide, decide_eq_true_eq, ite_true_iff] at *
  exact Term.compareExact_eq_trans first second

/-- Exactly equal terms are equal. -/
theorem «==/2_of_=:=/2» {a b : Term} (exact : «=:=/2» a b = .ok Term.true) :
    «==/2» a b = .ok Term.true := by
  simp only [«==/2», «=:=/2», Term.equal_eq_decide, Term.equalExact_eq_decide, decide_eq_true_eq,
    ite_true_iff] at *
  exact Term.compare_eq_of_compareExact_eq a b exact

theorem «/=/2_iff» (a b : Term) : «/=/2» a b = .ok Term.true ↔ «==/2» a b ≠ .ok Term.true := by
  simp only [«/=/2», «==/2», Term.equal_eq_decide, decide_eq_true_eq]
  by_cases equal : Term.compare (Term.fuel a b) a b = .eq <;> simp [equal, Term.true, Term.false]

theorem «=/=/2_iff» (a b : Term) : «=/=/2» a b = .ok Term.true ↔ «=:=/2» a b ≠ .ok Term.true := by
  simp only [«=/=/2», «=:=/2», Term.equalExact_eq_decide, decide_eq_true_eq]
  by_cases equal : Term.compareExact (Term.fuel a b) a b = .eq <;> simp [equal, Term.true, Term.false]

theorem «>/2_eq» (a b : Term) : «>/2» a b = «</2» b a := by
  simp only [«>/2», «</2»]
  rw [Term.compare_swap a b]
  cases Term.compare (Term.fuel b a) b a <;> rfl

theorem «>=/2_eq» (a b : Term) : «>=/2» a b = «=</2» b a := by
  simp only [«>=/2», «=</2»]
  rw [Term.compare_swap a b]
  cases Term.compare (Term.fuel b a) b a <;> rfl

theorem «=</2_iff» (a b : Term) :
    «=</2» a b = .ok Term.true ↔ «</2» a b = .ok Term.true ∨ «==/2» a b = .ok Term.true := by
  simp only [«=</2», «</2», «==/2», Term.equal_eq_decide, decide_eq_true_eq, ite_true_iff]
  cases Term.compare (Term.fuel a b) a b <;> simp

theorem «</2_irrefl» (a : Term) : «</2» a a = .ok Term.false := by
  simp [«</2»]

theorem «</2_trans» {a b c : Term} (first : «</2» a b = .ok Term.true)
    (second : «</2» b c = .ok Term.true) : «</2» a c = .ok Term.true := by
  simp only [«</2», ite_true_iff, Ordering.isLT_iff_eq_lt] at *
  exact Term.compare_lt_trans first second

theorem «</2_of_=</2_of_</2» {a b c : Term} (first : «=</2» a b = .ok Term.true)
    (second : «</2» b c = .ok Term.true) : «</2» a c = .ok Term.true := by
  simp only [«</2», «=</2», ite_true_iff, Ordering.isLT_iff_eq_lt] at *
  exact Term.compare_lt_of_isLE_of_lt first second

theorem «</2_of_</2_of_=</2» {a b c : Term} (first : «</2» a b = .ok Term.true)
    (second : «=</2» b c = .ok Term.true) : «</2» a c = .ok Term.true := by
  simp only [«</2», «=</2», ite_true_iff, Ordering.isLT_iff_eq_lt] at *
  exact Term.compare_lt_of_lt_of_isLE first second

/-- Any two terms are ordered one way or the other, or are equal. -/
theorem «</2_trichotomy» (a b : Term) :
    «</2» a b = .ok Term.true ∨ «==/2» a b = .ok Term.true ∨ «</2» b a = .ok Term.true := by
  simp only [«</2», «==/2», Term.equal_eq_decide, decide_eq_true_eq, ite_true_iff, Ordering.isLT_iff_eq_lt]
  rw [Term.compare_swap b a]
  cases Term.compare (Term.fuel a b) a b <;> simp

end Order

def «++/2» : Term → Term → Except Exception Term
  | .nil, right => .ok right
  | .cons head tail, right => do
      let rest ← «++/2» tail right
      .ok (.cons head rest)
  | _, _ => throw (.error (.atom "badarg"))

/-- Appending to a proper list puts its elements before the right operand,
which may be any term. -/
theorem «++/2_list» (elements : List Term) (right : Term) :
    «++/2» (Term.list elements) right = .ok (elements.foldr .cons right) := by
  induction elements <;> simp_all [«++/2»]

@[simp] theorem «++/2_lists» (left right : List Term) :
    «++/2» (Term.list left) (Term.list right) = .ok (Term.list (left ++ right)) := by
  rw [«++/2_list»]
  induction left <;> simp_all

@[simp] theorem «++/2_list_nil» (elements : List Term) :
    «++/2» (Term.list elements) .nil = .ok (Term.list elements) := by
  simpa using «++/2_lists» elements []

private theorem append_ok : (left right result : Term) → «++/2» left right = .ok result →
    ∃ elements, left = Term.list elements ∧ result = elements.foldr .cons right
  | .nil, _, _, returned => ⟨[], rfl, by simpa [«++/2»] using returned.symm⟩
  | .cons head tail, right, result, returned => by
    cases appended : «++/2» tail right with
    | error => simp [«++/2», appended] at returned
    | ok rest =>
      obtain ⟨elements, rfl, rfl⟩ := append_ok tail right rest appended
      simp [«++/2», appended] at returned
      exact ⟨head :: elements, rfl, returned.symm⟩
  | .integer _, _, _, returned | .float _, _, _, returned | .atom _, _, _, returned
  | .reference _, _, _, returned | .function .., _, _, returned | .pid _, _, _, returned
  | .tuple _, _, _, returned | .map _, _, _, returned | .bitstring .., _, _, returned => by
    simp [«++/2»] at returned

/-- Appending returns exactly when the left operand is a proper list. -/
theorem «++/2_eq_ok» {left right result : Term} :
    «++/2» left right = .ok result ↔
      ∃ elements, left = Term.list elements ∧ result = elements.foldr .cons right := by
  constructor
  · exact append_ok left right result
  · rintro ⟨elements, rfl, rfl⟩
    exact «++/2_list» elements right

/-- Removes, for each element of the right list, the first exactly equal element of the left one. -/
def «--/2» (left right : Term) : Except Exception Term :=
  match Term.properList? left, Term.properList? right with
  | some xs, some ys =>
    .ok (Term.list (ys.foldl (fun acc y => acc.eraseP fun x => Term.equalExact (Term.fuel x y) x y) xs))
  | _, _ => throw (.error (.atom "badarg"))

def «xor/2» : Term → Term → Except Exception Term
  | .atom "true", .atom "false" | .atom "false", .atom "true" => .ok Term.true
  | .atom "true", .atom "true" | .atom "false", .atom "false" => .ok Term.false
  | _, _ => throw (.error (.atom "badarg"))

/-- No port values are represented by the local runtime. -/
@[simp] def «is_port/1» (_ : Term) : Except Exception Term := .ok Term.false

def «is_function/2» (input arity : Term) : Except Exception Term :=
  match arity with
  | .integer n =>
    if n < 0 then throw (.error (.atom "badarg"))
    else .ok (match input with
      | .function _ _ _ a _ => if (a : Int) = n then Term.true else Term.false
      | _ => Term.false)
  | _ => throw (.error (.atom "badarg"))

/-- Whether a term is a record with a tag and size, as guards such as
`is_record(Term, Tag)` test for a record the module defines. A size that is an
atom names a native record, of which there are none here, and any other size
must be a small integer, as `is_record_3` in erl_bif_op.c checks. -/
def «is_record/3» (input tag size : Term) : Except Exception Term :=
  match tag, size with
  | .atom _, .atom _ => .ok Term.false
  | .atom name, .integer n =>
    if n < -2 ^ 59 ∨ 2 ^ 59 ≤ n then throw (.error (.atom "badarg"))
    else .ok (match input with
      | .tuple entries => match entries.toList with
        | .atom first :: _ => if (entries.size : Int) = n ∧ first = name then Term.true else Term.false
        | _ => Term.false
      | _ => Term.false)
  | _, _ => throw (.error (.atom "badarg"))

def «hd/1» : Term → Except Exception Term
  | .cons head _ => .ok head
  | _ => throw (.error (.atom "badarg"))

def «tl/1» : Term → Except Exception Term
  | .cons _ tail => .ok tail
  | _ => throw (.error (.atom "badarg"))

/-- Unlike is_list/1, length/1 requires a proper list. -/
def «length/1» : Term → Except Exception Term
  | .nil => .ok (.integer 0)
  | .cons _ tail => do
    let .integer n ← «length/1» tail | throw (.error (.atom "badarg"))
    .ok (.integer (n + 1))
  | _ => throw (.error (.atom "badarg"))

@[simp] theorem «length/1_list» (elements : List Term) :
    «length/1» (Term.list elements) = .ok (.integer elements.length) := by
  induction elements <;> simp_all [«length/1»]

private theorem length_ok : (list result : Term) → «length/1» list = .ok result →
    ∃ elements, list = Term.list elements ∧ result = .integer elements.length
  | .nil, _, returned => ⟨[], rfl, by simpa [«length/1»] using returned.symm⟩
  | .cons head tail, result, returned => by
    cases counted : «length/1» tail with
    | error => simp [«length/1», counted] at returned
    | ok count =>
      obtain ⟨elements, rfl, rfl⟩ := length_ok tail count counted
      simp [«length/1», counted] at returned
      exact ⟨head :: elements, rfl, by simp [← returned]⟩
  | .integer _, _, returned | .float _, _, returned | .atom _, _, returned
  | .reference _, _, returned | .function .., _, returned | .pid _, _, returned
  | .tuple _, _, returned | .map _, _, returned | .bitstring .., _, returned => by
    simp [«length/1»] at returned

/-- `length/1` returns exactly for proper lists, their number of elements. -/
theorem «length/1_eq_ok» {list result : Term} :
    «length/1» list = .ok result ↔
      ∃ elements, list = Term.list elements ∧ result = .integer elements.length := by
  constructor
  · exact length_ok list result
  · rintro ⟨elements, rfl, rfl⟩
    exact «length/1_list» elements

/-- Construct a tuple within the BEAM arity limit. -/
def «make_tuple/2» (size value : Term) : Except Exception Term :=
  match size with
  | .integer n =>
    if 0 ≤ n ∧ n ≤ 16777215 then .ok (.tuple (Array.replicate n.toNat value))
    else throw (.error (.atom "badarg"))
  | _ => throw (.error (.atom "badarg"))

/-- Tuple arity or the number of complete bytes in a bitstring. -/
def «size/1» : Term → Except Exception Term
  | .tuple entries => .ok (.integer entries.size)
  | .bitstring bytes lastBits _ =>
    .ok (.integer (Term.Bitstring.bitSize bytes lastBits / 8))
  | _ => throw (.error (.atom "badarg"))

def «map_get/2» (key input : Term) : Except Exception Term :=
  match input with
  | .map entries =>
    match entries.find? (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1) with
    | some entry => .ok entry.2
    | none => throw (.error (.tuple #[.atom "badkey", key]))
  | _ => throw (.error (.tuple #[.atom "badmap", input]))

/-- `map_get/2` returns the value a key looks up in a map. -/
theorem «map_get/2_found» {key value : Term} {entries : List (Term × Term)}
    (found : Term.mapLookup entries key = some value) : «map_get/2» key (.map entries) = .ok value := by
  simp only [Term.mapLookup, Option.map_eq_some_iff] at found
  obtain ⟨entry, hit, rfl⟩ := found
  simp only [«map_get/2», hit]

/-- `map_get/2` returns exactly for a map in which the key looks up the value. -/
theorem «map_get/2_eq_ok» {key input value : Term} :
    «map_get/2» key input = .ok value ↔
      ∃ entries, input = .map entries ∧ Term.mapLookup entries key = some value := by
  constructor
  · intro returned
    cases input with
    | map entries =>
      refine ⟨entries, rfl, ?_⟩
      simp only [«map_get/2»] at returned
      split at returned
      · rename_i entry hit
        cases returned
        simp only [Term.mapLookup, hit, Option.map_some]
      · cases returned
    | _ => cases returned
  · rintro ⟨entries, rfl, found⟩
    exact «map_get/2_found» found

def «is_map_key/2» (key input : Term) : Except Exception Term :=
  match input with
  | .map entries => .ok (if entries.any (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1)
    then Term.true else Term.false)
  | _ => throw (.error (.tuple #[.atom "badmap", input]))

/-- The map representation retains shadowed entries, which count only once. -/
def «map_size/1» : Term → Except Exception Term
  | .map entries => .ok (.integer
      ((entries.map Prod.fst).eraseDupsBy (fun a b => Term.equalExact (Term.fuel a b) a b)).length)
  | input => throw (.error (.tuple #[.atom "badmap", input]))

def «min/2» (left right : Term) : Except Exception Term :=
  .ok (if (Term.compare (Term.fuel left right) left right).isLE then left else right)

/-- `min/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «min/2_marked» (left right : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [left, right] fun _ => «min/2» left right

def «max/2» (left right : Term) : Except Exception Term :=
  .ok (if (Term.compare (Term.fuel left right) left right).isGE then left else right)

/-- `max/2`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «max/2_marked» (left right : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [left, right] fun _ => «max/2» left right

@[simp] theorem «min/2_integers» (x y : Int) :
    «min/2» (.integer x) (.integer y) = .ok (.integer (min x y)) := by
  by_cases le : x ≤ y <;> simp [«min/2», Int.isLE_compare, Int.min_def, le]

@[simp] theorem «max/2_integers» (x y : Int) :
    «max/2» (.integer x) (.integer y) = .ok (.integer (max x y)) := by
  by_cases le : y ≤ x <;> simp [«max/2», Int.isGE_compare, Int.max_def, le] <;> omega

/-- The runtime models a local node with distribution disabled. -/
def «node/0» : Except Exception Term := .ok (.atom "nonode@nohost")

def «node/1» : Term → Except Exception Term
  | .pid _ | .reference _ => «node/0»
  | _ => throw (.error (.atom "badarg"))

/-- Negative lengths select bytes preceding the supplied position. -/
def «binary_part/3» : Term → Term → Term → Except Exception Term
  | .bitstring bytes 0 _, .integer position, .integer length =>
    let start := if length < 0 then position + length else position
    let stop := if length < 0 then position else position + length
    if 0 ≤ start ∧ start ≤ stop ∧ stop ≤ (bytes.size : Int) then
      .ok (.bitstring (bytes.extract start.toNat stop.toNat) 0)
    else throw (.error (.atom "badarg"))
  | _, _, _ => throw (.error (.atom "badarg"))

/-- The part spanning a whole binary is the binary itself. -/
theorem binary_part_whole (bytes : ByteArray) :
    «binary_part/3» (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) (.integer 0) (.integer bytes.size) =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) := by
  have nonneg : ¬ ((bytes.size : Int) < 0) := by omega
  simp [«binary_part/3», nonneg, ByteArray.extract_zero_size]

def «binary_part/2» (input range : Term) : Except Exception Term :=
  match range with
  | .tuple entries =>
    match entries.toList with
    | [position, length] => «binary_part/3» input position length
    | _ => throw (.error (.atom "badarg"))
  | _ => throw (.error (.atom "badarg"))

def «+/1» : Term → Except Exception Term
  | .integer n => .ok (.integer n)
  | .float f => .ok (.float f)
  | _ => throw (.error (.atom "badarith"))

def «-/1» : Term → Except Exception Term
  | .integer n => .ok (.integer (-n))
  | .float f => .ok (.float { f with negative := !f.negative })
  | _ => throw (.error (.atom "badarith"))

@[simp] theorem «-/1_integer» (n : Int) : «-/1» (.integer n) = .ok (.integer (-n)) := rfl

def «abs/1» : Term → Except Exception Term
  | .integer n => .ok (.integer n.natAbs)
  | .float f => .ok (.float { f with negative := false })
  | _ => throw (.error (.atom "badarg"))

def «float/1» : Term → Except Exception Term
  | .float f => .ok (.float f)
  | .integer n => match Term.FiniteFloat.ofInt n with
    | some f => .ok (.float f)
    | none => throw (.error (.atom "badarg"))
  | _ => throw (.error (.atom "badarg"))

def «floor/1» : Term → Except Exception Term
  | .integer n => .ok (.integer n)
  | .float f => .ok (.integer f.toRat.floor)
  | _ => throw (.error (.atom "badarg"))

def «ceil/1» : Term → Except Exception Term
  | .integer n => .ok (.integer n)
  | .float f => .ok (.integer f.toRat.ceil)
  | _ => throw (.error (.atom "badarg"))

def «trunc/1» : Term → Except Exception Term
  | .integer n => .ok (.integer n)
  | .float f => .ok (.integer (f.toRat.num.tdiv f.toRat.den))
  | _ => throw (.error (.atom "badarg"))

/-- Round ties away from zero, rather than IEEE's ties to even. -/
def «round/1» : Term → Except Exception Term
  | .integer n => .ok (.integer n)
  | .float f =>
    let magnitude := (f.magnitude + (1 / 2 : Rat)).floor
    .ok (.integer (if f.negative then -magnitude else magnitude))
  | _ => throw (.error (.atom "badarg"))

def «div/2» : Term → Term → Except Exception Term
  | .integer x, .integer y =>
    if y = 0 then throw (.error (.atom "badarith"))
    else .ok (.integer (x.tdiv y))
  | _, _ => throw (.error (.atom "badarith"))

@[simp] theorem «div/2_integers» (x y : Int) (nonzero : y ≠ 0) :
    «div/2» (.integer x) (.integer y) = .ok (.integer (x.tdiv y)) := by
  simp [«div/2», nonzero]

/-- Truncation and Euclidean division agree on nonnegative dividends, where
`omega` and other arithmetic decision procedures understand the latter. -/
@[simp high] theorem «div/2_nonneg» (x y : Int) (nonnegative : 0 ≤ x) (nonzero : y ≠ 0) :
    «div/2» (.integer x) (.integer y) = .ok (.integer (x / y)) := by
  simp [«div/2», nonzero, Int.tdiv_eq_ediv_of_nonneg nonnegative]

def «bnot/1» : Term → Except Exception Term
  | .integer x => .ok (.integer (-x - 1))
  | _ => throw (.error (.atom "badarith"))

def «bor/2» : Term → Term → Except Exception Term
  | .integer (.ofNat x), .integer (.ofNat y) => .ok (.integer (.ofNat (x ||| y)))
  | .integer (.ofNat x), .integer (.negSucc y) => .ok (.integer (.negSucc (y ^^^ (y &&& x))))
  | .integer (.negSucc x), .integer (.ofNat y) => .ok (.integer (.negSucc (x ^^^ (x &&& y))))
  | .integer (.negSucc x), .integer (.negSucc y) => .ok (.integer (.negSucc (x &&& y)))
  | _, _ => throw (.error (.atom "badarith"))

def «bxor/2» : Term → Term → Except Exception Term
  | .integer (.ofNat x), .integer (.ofNat y) => .ok (.integer (.ofNat (x ^^^ y)))
  | .integer (.ofNat x), .integer (.negSucc y) => .ok (.integer (.negSucc (x ^^^ y)))
  | .integer (.negSucc x), .integer (.ofNat y) => .ok (.integer (.negSucc (x ^^^ y)))
  | .integer (.negSucc x), .integer (.negSucc y) => .ok (.integer (.ofNat (x ^^^ y)))
  | _, _ => throw (.error (.atom "badarith"))

end Erlang.erlang

end
