# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/otp/lists.exs
# Prove the installed OTP implementation, translated from BEAM debug information.
# Checked against Erlang/OTP 29.1.2 (stdlib 8.1.1).
# These proofs depend on implementation details; rerun after OTP upgrades.
ExUnit.start()

defmodule ListsProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  # The endpoint may be one step behind the start, producing an empty sequence.
  # A zero step is legal only for equal endpoints and produces a singleton.
  def sequence_contract(first, last, step, index) do
    values = :lists.seq(first, last, step)
    count = if step == 0, do: 1, else: div(last - first + step, step)

    length(values) === count and
      (index >= count or :lists.nth(index + 1, values) === first + index * step)
  end

  defp proper_list([]), do: true
  defp proper_list([_ | tail]), do: proper_list(tail)
  defp proper_list(_), do: false

  defp pair_list([]), do: true
  defp pair_list([{_, _} | tail]), do: pair_list(tail)
  defp pair_list(_), do: false

  def zip_unzip_contract(pairs) do
    {xs, ys} = :lists.unzip(pairs)
    :lists.zip(xs, ys) === pairs
  end

  laws "sequence length and elements" do
    termination_suffix &:lists.seq_loop/4, ~LEAN"""
    partial_fixpoint
    """

    law sequence_formula(first, last, step, index),
      requires:
        is_integer(first) and is_integer(last) and is_integer(step) and
          is_integer(index) and index >= 0 and
          ((step > 0 and first - step <= last) or
             (step < 0 and first - step >= last) or (step == 0 and first == last)),
      ensures: sequence_contract(first, last, step, index),
      proof: ~LEAN"""
      let encode (xs : List Int) : Lynx.Term :=
        xs.foldr (fun x tail => .cons (.integer x) tail) .nil
      let series (n : Nat) (a d : Int) := (List.range n).map (fun (i : Nat) => a + (i : Int) * d)
      have seriesZero (a d : Int) : series 0 a d = [] := rfl
      have seriesStep (n : Nat) (a d : Int) :
          series (n+1) a d = series n a d ++ [a + (n : Int) * d] := by
        simp [series, List.range_succ, List.map_append]
      have worker (n : Nat) (a d : Int) (tail : List Int) :
          Erlang.lists.«seq_loop/4» (.integer n) (.integer (a + ((n : Int)-1)*d))
            (.integer d) (encode tail) = .ok (encode (series n a d ++ tail)) := by
        induction n using Nat.strongRecOn generalizing tail with
        | ind n ih =>
          rw [Erlang.lists.«seq_loop/4».eq_def]
          by_cases four : 4 ≤ n
          · have returned :=  ih (n-4) (by omega)
                ([a + ((n : Int)-4)*d, a + ((n : Int)-3)*d,
                  a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] ++ tail)
            have nEq : n = (n-4)+1+1+1+1 := by omega
            have arith (k : Int) : a + k*d-d = a + (k-1)*d := by simp only [Int.sub_mul, Int.one_mul]; omega
            simp only [Erlang.erlang.«>=/2_integers», Erlang.erlang.«-/2_integers»,
              show (4 : Int) ≤ n by omega, ite_true,
              Lynx.Except.ok_bind]
            simp only [arith]
            have expanded : series n a d = series (n-4) a d ++
                [a + ((n : Int)-4)*d, a + ((n : Int)-3)*d,
                 a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] := by
              conv => lhs; rw [nEq]
              simp only [seriesStep, Int.natCast_add, Int.natCast_sub four,
                Int.cast_ofNat_Int, List.append_assoc,
                List.cons_append, List.nil_append]
              congr 10 <;> omega
            simpa [encode, expanded, Int.natCast_sub four, Int.sub_sub,
              List.append_assoc] using returned
          · by_cases two : 2 ≤ n
            · have returned :=  ih (n-2) (by omega)
                  ([a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] ++ tail)
              have nEq : n = (n-2)+1+1 := by omega
              have arith (k : Int) : a + k*d-d = a + (k-1)*d := by simp only [Int.sub_mul, Int.one_mul]; omega
              simp only [Erlang.erlang.«>=/2_integers», Erlang.erlang.«-/2_integers»,
                show ¬ (4 : Int) ≤ n by omega, show (2 : Int) ≤ n by omega,
                ite_true, ite_false,
                Lynx.Except.ok_bind]
              simp only [arith]
              have expanded : series n a d = series (n-2) a d ++
                  [a + ((n : Int)-2)*d, a + ((n : Int)-1)*d] := by
                conv => lhs; rw [nEq]
                simp only [seriesStep, Int.natCast_add, Int.natCast_sub two,
                  Int.cast_ofNat_Int, List.append_assoc,
                  List.cons_append, List.nil_append]
                congr 10 <;> omega
              simpa [encode, expanded, Int.natCast_sub two, Int.sub_sub,
                List.append_assoc] using returned
            · have small : n = 0 ∨ n = 1 := by omega
              rcases small with rfl | rfl <;>
                simp [↓Lynx.Except.withNext_eq, Erlang.erlang.«>=/2_integers», series, encode]
      have lengthModel (xs : List Int) :
          Erlang.erlang.«length/1» (encode xs) = .ok (.integer xs.length) := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [encode, Erlang.erlang.«length/1», ih, Int.natCast_add]
      have nthWorker (xs : List Int) (i : Nat) (bound : i < xs.length) :
          Erlang.lists.«nth_1/2» (.integer (i+1)) (encode xs) = .ok (.integer xs[i]) := by
        induction i generalizing xs with
        | zero =>
          cases xs with
          | nil => simp at bound
          | cons x xs => rfl
        | succ i ih =>
          cases xs with
          | nil => simp at bound
          | cons x xs =>
            have returned := ih xs (by simpa using bound)
            rw [Erlang.lists.«nth_1/2».eq_def]
            simp only [encode, List.foldr_cons]
            split <;> simp_all [Erlang.erlang.«-/2_integers», encode]
            omega
      have nthModel (xs : List Int) (i : Nat) (bound : i < xs.length) :
          Erlang.lists.«nth/2» (.integer (i+1)) (encode xs) = .ok (.integer xs[i]) := by
        cases xs with
        | nil => simp at bound
        | cons x xs =>
          cases i with
          | zero => rfl
          | succ i =>
            have returned := nthWorker (x :: xs) (i+1) bound
            rw [Erlang.lists.«nth/2».eq_def]
            simp only [encode, List.foldr_cons]
            split <;> simp_all [encode, Erlang.erlang.«>/2»,
              Ordering.isGT_iff_eq_gt, Int.compare_eq_gt, Erlang.erlang.«and/2»,
              show (1 : Int) < ↑i+1+1 by omega]
            omega
      cases first <;> simp [«sequence_formula:requires/4»] at requires
      rename_i a
      cases last <;> simp at requires
      rename_i b
      cases step <;> simp at requires
      rename_i d
      cases index <;> simp at requires
      rename_i i
      have nonnegative : 0 ≤ i := by
        by_cases h : 0 ≤ i <;> simp [h] at requires <;> omega
      have domain : (0 < d ∧ a-d ≤ b) ∨ (d < 0 ∧ b ≤ a-d) ∨ (d = 0 ∧ a = b) := by
        by_cases pos : 0 < d
        · by_cases lo : a-d ≤ b
          · exact .inl ⟨pos, lo⟩
          · simp [pos, lo, show ¬ d < 0 by omega, show d ≠ 0 by omega,
              nonnegative] at requires
        · by_cases neg : d < 0
          · by_cases hi : b ≤ a-d
            · exact .inr (.inl ⟨neg, hi⟩)
            · simp [pos, neg, hi, show d ≠ 0 by omega,
                nonnegative] at requires
          · have zero : d = 0 := by omega
            have same : a = b := by
              by_cases same : a = b
              · exact same
              · simp [zero, same, nonnegative] at requires
            exact .inr (.inr ⟨zero, same⟩)
      let count : Int := if d = 0 then 1 else (b-a+d).tdiv d
      have result : ∃ n : Nat, (n : Int) = count ∧
          Erlang.lists.«seq/3» (.integer a) (.integer b) (.integer d) =
            .ok (encode (series n a d)) := by
        by_cases zero : d = 0
        · have same : a = b := by omega
          subst d
          subst b
          refine ⟨1, rfl, ?_⟩
          simp [↓Lynx.Except.withNext_eq, Erlang.lists.«seq/3», Erlang.erlang.«>/2»,
            Erlang.erlang.«and/2»,
            Erlang.erlang.«=:=/2», series, encode]
        · have nonneg : 0 ≤ (b-a+d).tdiv d := by
            rcases domain with pos | neg | bad
            · exact Int.tdiv_nonneg (by omega) (by omega)
            · exact Int.tdiv_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
            · omega
          let n := ((b-a+d).tdiv d).toNat
          have cast : (n : Int) = (b-a+d).tdiv d := Int.toNat_of_nonneg nonneg
          refine ⟨n, by simp [count, zero, cast], ?_⟩
          have returned := worker n a d []
          simp only [List.append_nil, show encode [] = .nil from rfl, cast] at returned
          rw [Int.mul_comm ((b-a+d).tdiv d - 1) d]
            at returned
          rcases domain with pos | neg | bad
          · simp [↓Lynx.Except.withNext_eq, Erlang.lists.«seq/3», Erlang.erlang.«>/2»,
              Ordering.isGT_iff_eq_gt, Int.compare_eq_gt,
              Erlang.erlang.«and/2»,
              Erlang.erlang.«=:=/2», Erlang.erlang.«div/2», zero, pos.1, pos.2,
              show d * ((b-a+d).tdiv d-1) + a =
                a + d * ((b-a+d).tdiv d-1) by omega, returned]
          · simp [↓Lynx.Except.withNext_eq, Erlang.lists.«seq/3», Erlang.erlang.«>/2»,
              Ordering.isGT_iff_eq_gt, Int.compare_eq_gt,
              Erlang.erlang.«and/2»,
              Erlang.erlang.«=:=/2», Erlang.erlang.«div/2», zero, neg.1, neg.2,
              show ¬ 0 < d by omega,
              show d * ((b-a+d).tdiv d-1) + a =
                a + d * ((b-a+d).tdiv d-1) by omega, returned]
          · omega
      obtain ⟨n, size, returned⟩ := result
      have len : (series n a d).length = n := by simp [series]
      have counted : (if d = 0 then (1 : Int) else (b-a+d).tdiv d) = n := by
        simpa only [count] using size.symm
      simp only [«sequence_formula:ensures/4», «sequence_contract/4», returned,
        Lynx.Except.ok_bind]
      by_cases zero : d = 0
      · have one : n = 1 := by simp only [zero, ite_true] at counted; omega
        subst n
        subst d
        clear counted size count worker seriesStep nthWorker nthModel lengthModel len
        have either : i = 0 ∨ 1 ≤ i := by omega
        rcases either with rfl | outside <;>
          simp_all [Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»,
            series, encode, Erlang.lists.«nth/2»,
            Erlang.erlang.«length/1»]
      · simp only [zero, ite_false] at counted
        by_cases outside : (n : Int) ≤ i
        · simp [lengthModel, len, Erlang.erlang.«==/2», Erlang.erlang.«div/2»,
            Erlang.erlang.«=:=/2», counted, outside, zero]
        · have bound : i.toNat < (series n a d).length := by omega
          have indexed := nthModel (series n a d) i.toNat bound
          have value : (series n a d)[i.toNat] = a + i*d := by
            simp [series, Int.toNat_of_nonneg nonnegative]
          simp only [Int.toNat_of_nonneg nonnegative, value] at indexed
          simp [lengthModel, len, Erlang.erlang.«==/2», Erlang.erlang.«div/2»,
            Erlang.erlang.«=:=/2», counted, outside, indexed, zero]
      """
  end

  laws "zip and unzip round trip" do
    # Only lists of equal length zip; unzip accumulates in reverse and reverses at the end.
    law unzip_zip(xs, ys),
      requires: proper_list(xs) and proper_list(ys) and length(xs) === length(ys),
      ensures: :lists.unzip(:lists.zip(xs, ys)) === {xs, ys},
      proof: ~LEAN"""
      let pair (p : Lynx.Term × Lynx.Term) : Lynx.Term := .tuple #[p.1, p.2]
      have reverse2 (l tail : List Lynx.Term) :
          Erlang.lists.«reverse/2» (Lynx.Term.list l) (Lynx.Term.list tail) =
            .ok (Lynx.Term.list (l.reverse ++ tail)) := by
        induction l generalizing tail with
        | nil => simp [Erlang.lists.«reverse/2»]
        | cons x xs ih =>
          simp only [Erlang.lists.«reverse/2»]
          rw [show Lynx.Term.cons x (Lynx.Term.list tail) = Lynx.Term.list (x :: tail) from rfl, ih]
          simp
      have reverse1 (l : List Lynx.Term) :
          Erlang.lists.«reverse/1» (Lynx.Term.list l) = .ok (Lynx.Term.list l.reverse) := by
        match l with
        | [] => simp [Erlang.lists.«reverse/1»]
        | [a] => simp [Erlang.lists.«reverse/1»]
        | [a, b] => simp [Erlang.lists.«reverse/1»]
        | a :: b :: c :: rest =>
          unfold Erlang.lists.«reverse/1»
          have reversed := reverse2 (c :: rest) [b, a]
          simp only at reversed ⊢
          rw [reversed]
          simp
      have unzipModel (ps : List (Lynx.Term × Lynx.Term)) (xs ys : List Lynx.Term) :
          Erlang.lists.«unzip/3» (Lynx.Term.list (ps.map pair)) (Lynx.Term.list xs) (Lynx.Term.list ys) =
            .ok (.tuple #[Lynx.Term.list (xs.reverse ++ ps.map Prod.fst),
              Lynx.Term.list (ys.reverse ++ ps.map Prod.snd)]) := by
        induction ps generalizing xs ys with
        | nil => simp [Erlang.lists.«unzip/3», reverse1]
        | cons p ps ih =>
          have returned := ih (p.1 :: xs) (p.2 :: ys)
          simpa [Erlang.lists.«unzip/3», pair] using returned
      have zipModel (xs ys : List Lynx.Term) (same : xs.length = ys.length) :
          Erlang.lists.«zip/2» (Lynx.Term.list xs) (Lynx.Term.list ys) =
            .ok (Lynx.Term.list ((xs.zip ys).map pair)) := by
        unfold Erlang.lists.«zip/2»
        induction xs generalizing ys with
        | nil => cases ys <;> simp_all [Erlang.lists.«zip/3»]
        | cons x xs ih =>
          cases ys with
          | nil => simp at same
          | cons y ys => simp_all [Erlang.lists.«zip/3», pair]
      have properModel (term : Lynx.Term)
          (valid : «proper_list/1» term = .ok Lynx.Term.true) :
          ∃ l, term = Lynx.Term.list l := by
        induction term with
        | nil => exact ⟨[], rfl⟩
        | cons head tail _ ih =>
          obtain ⟨l, rfl⟩ := ih (by simpa [«proper_list/1»] using valid)
          exact ⟨head :: l, rfl⟩
        | _ => simp [«proper_list/1»] at valid
      have lengthModel (l : List Lynx.Term) :
          Erlang.erlang.«length/1» (Lynx.Term.list l) = .ok (.integer l.length) := by
        induction l with
        | nil => rfl
        | cons x xs ih => simp [Erlang.erlang.«length/1», ih, Int.natCast_add]
      simp only [«unzip_zip:requires/2», Lynx.Term.true, Lynx.Except.andAlso_eq_true] at requires
      obtain ⟨⟨validXs, validYs⟩, sameLength⟩ := requires
      obtain ⟨xs, rfl⟩ := properModel xs validXs
      obtain ⟨ys, rfl⟩ := properModel ys validYs
      replace sameLength : xs.length = ys.length := by
        simp [lengthModel, Erlang.erlang.«=:=/2»] at sameLength
        omega
      have zipped := zipModel xs ys sameLength
      have unzipped := unzipModel (xs.zip ys) [] []
      simp only [List.reverse_nil, List.nil_append, List.map_fst_zip (Nat.le_of_eq sameLength),
        List.map_snd_zip (Nat.le_of_eq sameLength.symm)] at unzipped
      simp [«unzip_zip:ensures/2», Erlang.lists.«unzip/1», zipped, unzipped, Erlang.erlang.«=:=/2»]
      """

    law zip_unzip(pairs),
      requires: pair_list(pairs),
      ensures: zip_unzip_contract(pairs),
      proof: ~LEAN"""
      let pair (p : Lynx.Term × Lynx.Term) : Lynx.Term := .tuple #[p.1, p.2]
      have reverse2 (l tail : List Lynx.Term) :
          Erlang.lists.«reverse/2» (Lynx.Term.list l) (Lynx.Term.list tail) =
            .ok (Lynx.Term.list (l.reverse ++ tail)) := by
        induction l generalizing tail with
        | nil => simp [Erlang.lists.«reverse/2»]
        | cons x xs ih =>
          simp only [Erlang.lists.«reverse/2»]
          rw [show Lynx.Term.cons x (Lynx.Term.list tail) = Lynx.Term.list (x :: tail) from rfl, ih]
          simp
      have reverse1 (l : List Lynx.Term) :
          Erlang.lists.«reverse/1» (Lynx.Term.list l) = .ok (Lynx.Term.list l.reverse) := by
        match l with
        | [] => simp [Erlang.lists.«reverse/1»]
        | [a] => simp [Erlang.lists.«reverse/1»]
        | [a, b] => simp [Erlang.lists.«reverse/1»]
        | a :: b :: c :: rest =>
          unfold Erlang.lists.«reverse/1»
          have reversed := reverse2 (c :: rest) [b, a]
          simp only at reversed ⊢
          rw [reversed]
          simp
      have unzipModel (ps : List (Lynx.Term × Lynx.Term)) (xs ys : List Lynx.Term) :
          Erlang.lists.«unzip/3» (Lynx.Term.list (ps.map pair)) (Lynx.Term.list xs) (Lynx.Term.list ys) =
            .ok (.tuple #[Lynx.Term.list (xs.reverse ++ ps.map Prod.fst),
              Lynx.Term.list (ys.reverse ++ ps.map Prod.snd)]) := by
        induction ps generalizing xs ys with
        | nil => simp [Erlang.lists.«unzip/3», reverse1]
        | cons p ps ih =>
          have returned := ih (p.1 :: xs) (p.2 :: ys)
          simpa [Erlang.lists.«unzip/3», pair] using returned
      have zipModel (xs ys : List Lynx.Term) (same : xs.length = ys.length) :
          Erlang.lists.«zip/2» (Lynx.Term.list xs) (Lynx.Term.list ys) =
            .ok (Lynx.Term.list ((xs.zip ys).map pair)) := by
        unfold Erlang.lists.«zip/2»
        induction xs generalizing ys with
        | nil => cases ys <;> simp_all [Erlang.lists.«zip/3»]
        | cons x xs ih =>
          cases ys with
          | nil => simp at same
          | cons y ys => simp_all [Erlang.lists.«zip/3», pair]
      have pairModel (term : Lynx.Term)
          (valid : «pair_list/1» term = .ok Lynx.Term.true) :
          ∃ ps : List (Lynx.Term × Lynx.Term), term = Lynx.Term.list (ps.map pair) := by
        induction term with
        | nil => exact ⟨[], rfl⟩
        | cons head tail _ ih =>
          cases head with
          | tuple elements =>
            rcases elements with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩⟩ <;>
              simp [«pair_list/1»] at valid
            obtain ⟨ps, rfl⟩ := ih valid
            exact ⟨(a, b) :: ps, rfl⟩
          | _ => simp [«pair_list/1»] at valid
        | _ => simp [«pair_list/1»] at valid
      obtain ⟨ps, rfl⟩ := pairModel pairs requires
      have rezip := List.zip_unzip ps
      simp only [List.unzip_fst, List.unzip_snd] at rezip
      have unzipped := unzipModel ps [] []
      simp only [List.reverse_nil, List.nil_append] at unzipped
      have zipped := zipModel (ps.map Prod.fst) (ps.map Prod.snd) (by simp)
      simp [«zip_unzip:ensures/1», «zip_unzip_contract/1», Erlang.lists.«unzip/1», unzipped,
        zipped, rezip, Erlang.erlang.«=:=/2»]
      """
  end
end
