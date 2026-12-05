module

public import Lynx.Runner.Equivariant
public import Lynx.Modules

/-! Equivariance of the built-ins translated code calls (`f.equivariant`),
proven by `lynx_internal_equivariant` from their definitions. Built-ins that order,
hash or enumerate pids or references have no lemma: code reaching them is
proven only through their marked variants (`Lynx.Term.Marked`). -/

namespace Lynx.Equivariance.Builtins

lynx_equivariant_lemmas
  Erlang.erlang.«is_map/1» Erlang.erlang.«is_atom/1» Erlang.erlang.«is_list/1» Erlang.erlang.«is_tuple/1»
  Erlang.erlang.«is_integer/1» Erlang.erlang.«is_pid/1» Erlang.erlang.«is_reference/1»
  Erlang.erlang.«==/2» Erlang.erlang.«/=/2» Erlang.erlang.«=:=/2» Erlang.erlang.«=/=/2»
  Erlang.erlang.«++/2» Erlang.erlang.«hd/1» Erlang.erlang.«tl/1» Erlang.erlang.«length/1»
  Erlang.erlang.«+/2» Erlang.erlang.«-/2» Erlang.erlang.«not/1» Erlang.erlang.«and/2» Erlang.erlang.«or/2»
  Erlang.elixir_erl_pass.«no_parens_remote/2»
  Erlang.maps.«get/2» Erlang.maps.«put/3» Erlang.maps.«update/3» Erlang.maps.«remove/2» Erlang.maps.«find/2»
  Erlang.maps.«is_key/2» Erlang.maps.«new/0» Erlang.maps.«merge/2»

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

/-- `make_ref/0` allocates the renamed reference in a renamed process. -/
public theorem _root_.Erlang.erlang.«make_ref/0».equivariant (ρ : Lynx.Concurrent.Renaming) (owner : Lynx.PID)
    (dispatcher : Lynx.Dispatcher) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Erlang.erlang.«make_ref/0» dispatcher) (Erlang.erlang.«make_ref/0» dispatcher) :=
  Lynx.Concurrent.ResultRenamed.make_ref owner dispatcher dispatcher

public theorem _root_.Lynx.Term.sendElsewhere.equivariant (ρ : Lynx.Concurrent.Renaming) (owner : Lynx.PID)
    (destination : Lynx.Term) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Lynx.Term.sendElsewhere (α := Lynx.Term) destination)
      (Lynx.Term.sendElsewhere (destination.rename ρ)) := by
  lynx_internal_equivariant

lynx_equivariant_lemmas
  Erlang.erlang.«self/0» Erlang.erlang.«send/2» Erlang.erlang.«monitor/2» Erlang.erlang.«demonitor/1»
  Erlang.erlang.«demonitor/2» Erlang.erlang.«spawn/1» Erlang.erlang.«spawn_link/1»

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

lynx_equivariant_lemmas
  Erlang.erlang.«map_get/2» Erlang.erlang.«tuple_size/1» Erlang.erlang.«is_float/1» Erlang.erlang.«is_number/1»
  Erlang.erlang.«is_binary/1» Erlang.erlang.«is_boolean/1» Erlang.erlang.«is_function/1»
  Erlang.erlang.«is_function/2» Erlang.erlang.«*/2» Erlang.erlang.«div/2» Erlang.erlang.«rem/2»
  Erlang.erlang.«abs/1» Erlang.erlang.«-/1» Erlang.erlang.«throw/1» Erlang.erlang.«error/2» Erlang.erlang.«error/3»
  Erlang.erlang.«exit/1»
  Erlang.erlang.«xor/2» Erlang.lists.«member/2» Erlang.erlang.«link/1» Erlang.erlang.«unlink/1»
  Erlang.erlang.«is_process_alive/1» Erlang.erlang.«exit/2» Erlang.erlang.«byte_size/1»
  Erlang.erlang.«bit_size/1» Lynx.ReceiveTimeout.ofTerm

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

open Lynx in
/-- Monitor options hold no names. -/
@[simp] public theorem monitorAlias_rename (ρ : Lynx.Concurrent.Renaming) : ∀ options : List Lynx.Term,
    Lynx.Term.monitorAlias (Lynx.Term.renameList ρ options) = Lynx.Term.monitorAlias options
  | [] => rfl
  | head :: rest => by
    have ih := monitorAlias_rename ρ rest
    rw [Lynx.Term.renameList_cons]
    cases head with
    | tuple elements =>
      rcases elements with ⟨_ | ⟨first, _ | ⟨second, _ | ⟨third, more⟩⟩⟩⟩
      · rfl
      · simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple]
      · cases first with
        | atom name =>
          by_cases tag : name = "tag"
          · subst tag; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple]
          by_cases alias : name = "alias"
          · subst alias
            cases second with
            | atom option =>
              by_cases demonitor : option = "demonitor"
              · subst demonitor; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, ih]
              by_cases unalias : option = "explicit_unalias"
              · subst unalias; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple]
              by_cases reply : option = "reply_demonitor"
              · subst reply; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple]
              simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, demonitor, unalias, reply]
            | _ => simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, Lynx.Term.rename, Lynx.Term.mapNames,
                Lynx.Term.mapNamesList]
          · simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, tag, alias]
        | _ => simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, Lynx.Term.rename, Lynx.Term.mapNames,
            Lynx.Term.mapNamesList]
      · simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple]
    | _ => simp [Lynx.Term.monitorAlias, Lynx.Term.rename, Lynx.Term.mapNames]

public theorem _root_.Erlang.erlang.«monitor/3».equivariant (ρ : Lynx.Concurrent.Renaming) (owner : Lynx.PID)
    (dispatcher : Lynx.Dispatcher) (kind target options : Lynx.Term) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Erlang.erlang.«monitor/3» dispatcher kind target options)
      (Erlang.erlang.«monitor/3» dispatcher (kind.rename ρ) (target.rename ρ) (options.rename ρ)) := by
  unfold Erlang.erlang.«monitor/3»
  have same : (Lynx.Term.properList? (options.rename ρ)).map Lynx.Term.monitorAlias =
      (Lynx.Term.properList? options).map Lynx.Term.monitorAlias := by
    rw [Lynx.Concurrent.Equivariant.properList?_rename]
    cases Lynx.Term.properList? options <;> simp [monitorAlias_rename]
  rw [same]
  generalize (Lynx.Term.properList? options).map Lynx.Term.monitorAlias = alias
  have atom : ∀ (term : Lynx.Term) (name : String), term.rename ρ = .atom name ↔ term = .atom name := by
    intro term name
    constructor
    · intro same
      rw [← Lynx.Term.rename_atom ρ name] at same
      exact Lynx.Term.rename_injective ρ same
    · intro same; subst same; rfl
  by_cases process : kind = .atom "process"
  · subst process
    cases target with
    | pid pid =>
      cases alias with
      | some result =>
        cases result with
        | ok alias =>
          exact Lynx.Concurrent.Equivariant.rel_request
            (Lynx.Concurrent.Renaming.requestRenamed_of_eq ρ (fun _ _ same => by cases same) rfl)
            fun _ => Lynx.Concurrent.Equivariant.rel_ok rfl
        | error exception => cases exception <;> exact Lynx.Concurrent.Equivariant.rel_error rfl
      | none => exact Lynx.Concurrent.Equivariant.rel_error rfl
    | atom name =>
      rcases alias with _ | ⟨exception | alias⟩
      · exact Lynx.Concurrent.Equivariant.rel_error rfl
      · cases exception <;> exact Lynx.Concurrent.Equivariant.rel_error rfl
      · exact Lynx.Concurrent.Equivariant.rel_error rfl
    | _ =>
      rcases alias with _ | ⟨exception | alias⟩
      all_goals first
        | exact Lynx.Concurrent.Equivariant.rel_error rfl
        | (cases exception <;> exact Lynx.Concurrent.Equivariant.rel_error rfl)
  · have renamed : kind.rename ρ ≠ .atom "process" := fun same => process ((atom _ _).mp same)
    rcases alias with _ | ⟨exception | alias⟩
    · split <;> rename_i same <;> (try simp_all) <;> exact Lynx.Concurrent.Equivariant.rel_error rfl
    · cases exception
      all_goals (split <;> rename_i same <;> (try simp_all) <;> exact Lynx.Concurrent.Equivariant.rel_error rfl)
    · split <;> rename_i same <;> (try simp_all) <;> exact Lynx.Concurrent.Equivariant.rel_error rfl

lynx_equivariant_lemmas
  Erlang.erlang.«process_info/2» Erlang.erlang.«element/2»

end Lynx.Equivariance.Builtins
