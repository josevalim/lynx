module

import Lynx.Modules.Erlang.sets
meta import LynxTest.ProofAudit

namespace LynxTest.Modules.Sets
open Lynx

private def a : Term := .atom "a"
private def b : Term := .atom "b"
private def set (elements : List Term) : Term := .map (elements.map (·, .nil))

/-- Version 2 sets combine by membership. -/
theorem membership :
    Erlang.sets.«is_element/2» a (set [a, b]) = .ok Term.true ∧
    Erlang.sets.«is_element/2» a (set [b]) = .ok Term.false ∧
    Erlang.sets.«union/2» (set [a]) (set [b]) = .ok (.map [(a, .nil), (b, .nil)]) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [set, a, b, Erlang.sets.«is_element/2», Erlang.sets.«union/2»,
    Lynx.Sets.elements?, Term.mapLookup, Term.mapPutAll, Term.mapPut]

/-- Adding and deleting elements put and remove keys, so an added element is
deleted however many times it was added. -/
theorem add_and_delete :
    (Erlang.sets.«add_element/2» a (set [b]) >>= Erlang.sets.«is_element/2» a) = .ok Term.true ∧
    (Erlang.sets.«add_element/2» a (set [a, b]) >>= Erlang.sets.«del_element/2» a) = .ok (set [b]) ∧
    (Erlang.sets.«del_element/2» a (set [b])) = .ok (set [b]) ∧
    Erlang.sets.«add_element/2» a (.tuple #[.atom "set"]) = .error .exhausted := by
  refine ⟨?_, ?_, ?_, rfl⟩ <;> simp [set, a, b, Erlang.sets.«add_element/2», Erlang.sets.«del_element/2»,
    Erlang.sets.«is_element/2», Term.mapPut, Term.mapLookup]

/-- Sizes count shadowed elements once. -/
theorem size :
    Erlang.sets.«size/1» (set [.integer 1, .integer 2, .integer 1]) = .ok (.integer 2) := by
  simp [set, Erlang.sets.«size/1», List.eraseDupsBy, List.eraseDupsBy.loop]

/-- Sets are created as version 2 sets, whatever version the options ask for. -/
theorem creation :
    Erlang.sets.«new/1» (Term.list [.tuple #[.atom "version", .integer 1]]) = .ok (set []) ∧
    Erlang.sets.«from_list/2» (Term.list [a, b]) (Term.list [.tuple #[.atom "version", .integer 1]]) =
      .ok (set [a, b]) ∧
    Erlang.sets.«from_list/1» a = .error (.error (.atom "badarg")) := by
  refine ⟨rfl, ?_, rfl⟩
  simp only [Erlang.sets.«from_list/2», Erlang.sets.«from_list/1»]; rfl

/-- Version 1 sets and maps holding other values exhaust. -/
theorem unmodeled :
    Erlang.sets.«union/2» (.tuple #[.atom "set"]) (set []) = .error .exhausted ∧
    Erlang.sets.«subtract/2» (.map [(a, a)]) (set []) = .error .exhausted := by
  refine ⟨rfl, ?_⟩
  simp [Erlang.sets.«subtract/2», Lynx.Sets.elements?, set, a]

private def one : Term := .integer 1
private def oneFloat : Term := .float ⟨false, 1023, 0⟩

private theorem set_elements (elements : List Term) :
    Lynx.Sets.elements? (set elements) = some (elements.map (·, .nil)) := by
  rw [set, Erlang.sets.elements_iff]
  intro key value found
  simp only [Term.mapLookup, Option.map_eq_some_iff] at found
  obtain ⟨entry, hit, rfl⟩ := found
  have member := List.mem_of_find?_eq_some hit
  simp only [List.mem_map] at member
  obtain ⟨_, _, rfl⟩ := member
  rfl

private theorem one_oneFloat : Term.compareExact (Term.fuel one oneFloat) one oneFloat ≠ .eq := by
  simp [one, oneFloat]

/-- Set algebra goes by exact membership, through enumerations whose order is
unspecified: `1` and `1.0` are different elements, so a union holds both, an
intersection neither, and subtracting one leaves the other. -/
theorem exact_membership :
    (Erlang.sets.«union/2» (set [one]) (set [oneFloat]) >>= Erlang.sets.«is_element/2» oneFloat) =
      .ok Term.true ∧
    (Erlang.sets.«intersection/2» (set [one, a]) (set [oneFloat, a]) >>=
      Erlang.sets.«is_element/2» one) = .ok Term.false ∧
    (Erlang.sets.«intersection/2» (set [one, a]) (set [oneFloat, a]) >>=
      Erlang.sets.«is_element/2» a) = .ok Term.true ∧
    (Erlang.sets.«subtract/2» (set [one, a]) (set [oneFloat]) >>= Erlang.sets.«is_element/2» one) =
      .ok Term.true ∧
    (Erlang.sets.«subtract/2» (set [one, a]) (set [a]) >>= Erlang.sets.«is_element/2» a) =
      .ok Term.false := by
  obtain ⟨union, unionEq, -, unionMember⟩ :=
    Erlang.sets.union_member (set [one]) (set [oneFloat]) _ _
      (set_elements _) (set_elements _)
  obtain ⟨meet, meetEq, -, meetMember⟩ :=
    Erlang.sets.intersection_member (set [one, a]) (set [oneFloat, a]) _ _
      (set_elements _) (set_elements _)
  obtain ⟨rest, restEq, -, restMember⟩ :=
    Erlang.sets.subtract_member (set [one, a]) (set [oneFloat]) _ _
      (set_elements _) (set_elements _)
  obtain ⟨gone, goneEq, -, goneMember⟩ :=
    Erlang.sets.subtract_member (set [one, a]) (set [a]) _ _
      (set_elements _) (set_elements _)
  simp only [unionEq, meetEq, restEq, goneEq, Except.ok_bind, Erlang.sets.«is_element/2»,
    unionMember, meetMember, restMember, goneMember]
  simp [Term.mapLookup, a, one, oneFloat]

/-- A set from a list holds each listed element, however many times it is
listed, and only elements exactly equal to one: `1.0` is not in `[1]`. -/
theorem from_list_membership (x : Term) (elements : List Term) :
    (Erlang.sets.«from_list/1» (Term.list (x :: elements ++ [x])) >>= Erlang.sets.«is_element/2» x) =
      .ok Term.true ∧
    (Erlang.sets.«from_list/1» (Term.list [one, one]) >>= Erlang.sets.«is_element/2» oneFloat) =
      .ok Term.false := by
  obtain ⟨entries, eq, -, member⟩ := Erlang.sets.from_list_elements (x :: elements ++ [x])
  obtain ⟨ones, onesEq, -, onesMember⟩ := Erlang.sets.from_list_elements [one, one]
  rw [eq, onesEq]
  simp only [Except.ok_bind, Erlang.sets.«is_element/2»]
  have present : (Term.mapLookup entries x).isSome := (member x).mpr ⟨x, by simp, Term.compareExact_self x⟩
  have absent : (Term.mapLookup ones oneFloat).isSome = false := by
    rw [Bool.eq_false_iff]
    intro found
    obtain ⟨y, mem, same⟩ := (onesMember oneFloat).mp found
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
    subst mem
    exact one_oneFloat (Term.compareExact_eq_symm same)
  simp [present, absent]

/-- A set of size zero has no elements, while shadowed bindings of one element
count once. -/
theorem size_zero (entries : List (Term × Term)) (x : Term)
    (empty : Erlang.sets.«size/1» (.map entries) = .ok (.integer 0)) :
    Erlang.sets.«is_element/2» x (.map entries) = .ok Term.false ∧
    Erlang.sets.«size/1» (set [a, a]) = .ok (.integer 1) := by
  refine ⟨?_, ?_⟩
  · simp [Erlang.sets.«is_element/2», Erlang.sets.size_empty entries x empty]
  · simp [set, Erlang.sets.«size/1», List.eraseDupsBy, List.eraseDupsBy.loop, a]

end LynxTest.Modules.Sets

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.sets
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Sets
