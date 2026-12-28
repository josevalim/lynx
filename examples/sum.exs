# LYNX_DEBUG=lean mix run examples/sum.exs
ExUnit.start()

defmodule SumProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  def sum([]), do: 0
  def sum([x | xs]), do: x + sum(xs)

  laws "sum" do
    law sum_singleton(x),
      requires: is_integer(x),
      ensures: sum([x]) == x,
      proof: ~LEAN"""
      cases x <;> simp [«sum_singleton:requires/1», «sum_singleton:ensures/1»,
        «sum/1»] at requires ⊢
      """

    law sum_append(l, r),
      requires: is_integer_list(l) and is_integer_list(r),
      ensures: sum(l) + sum(r) == sum(l ++ r),
      proof: ~LEAN"""
      have integers (input : Lynx.Term)
          (valid : «is_integer_list/1» input = .ok Lynx.Term.true) :
          ∃ values : List Int, input = .list (values.map .integer) := by
        induction input using «sum/1».induct with
        | case1 => exact ⟨[], rfl⟩
        | case2 head tail ih =>
          cases head <;> simp [«is_integer_list/1»] at valid
          obtain ⟨values, rfl⟩ := ih valid
          exact ⟨_ :: values, rfl⟩
        | case3 => simp_all [«is_integer_list/1»]
      have sums (values : List Int) :
          «sum/1» (.list (values.map .integer)) = .ok (.integer values.sum) := by
        induction values <;> simp_all [«sum/1»]
      simp [«sum_append:requires/2»] at requires
      obtain ⟨left, rfl⟩ := integers l requires.1
      obtain ⟨right, rfl⟩ := integers r requires.2
      simp [«sum_append:ensures/2», ← List.map_append, sums]
      """
  end

  defp is_integer_list([h | t]), do: is_integer(h) and is_integer_list(t)
  defp is_integer_list([]), do: true
  defp is_integer_list(_), do: false
end
