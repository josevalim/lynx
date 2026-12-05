module

public import Lynx.Runner.Equivariant
public import Lynx.Modules

/-! Equivariance of the built-ins translated code calls (`f.equivariant`),
proven by `lynx_internal_equivariant` from their definitions, and of calls by
name, which run in any monad, proven by hand for each monad translated code
runs them in (`f.equivariantResult` and `f.equivariantExcept`). Built-ins that order,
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
  Erlang.erlang.«bit_size/1» Lynx.ReceiveTimeout.ofTerm Erlang.erlang.«cancel_timer/2»
  Erlang.erlang.«cancel_timer/2_marked» Lynx.Term.sendAfter Erlang.erlang.«send_after/3»
  Erlang.erlang.«send_after/4»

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

/-! Calls by name, for each monad translated code runs them in. -/

namespace Lynx.Equivariance.Builtins

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant

public theorem _root_.Erlang.erlang.«apply/2».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (function arguments : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.erlang.«apply/2» (m := @Result) dispatcher function arguments)
      (Erlang.erlang.«apply/2» (m := @Result) dispatcher (function.rename ρ) (arguments.rename ρ)) := by
  unfold Erlang.erlang.«apply/2»
  simp only [dispatch_result, properList?_rename]
  cases Term.properList? arguments with
  | none => exact .error _
  | some decoded => exact Dispatcher.call.equivariant dispatching owner function decoded.toArray

public theorem _root_.Erlang.erlang.«apply/2».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (function arguments : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.erlang.«apply/2» (m := Except Exception) dispatcher function arguments)
      (Erlang.erlang.«apply/2» (m := Except Exception) dispatcher (function.rename ρ) (arguments.rename ρ)) := by
  unfold Erlang.erlang.«apply/2»
  simp only [dispatch_except, properList?_rename]
  cases Term.properList? arguments with
  | none => rfl
  | some decoded => exact Dispatcher.pure.equivariant dispatching function decoded.toArray

public theorem _root_.Erlang.erlang.«apply/3».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (module name arguments : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.erlang.«apply/3» (m := @Result) dispatcher module name arguments)
      (Erlang.erlang.«apply/3» (m := @Result) dispatcher (module.rename ρ) (name.rename ρ) (arguments.rename ρ)) := by
  unfold Erlang.erlang.«apply/3»
  simp only [dispatch_result, properList?_rename]
  split
  · rename_i moduleName functionName decoded found
    have length : (Term.renameList ρ decoded).length = decoded.length := by simp [Term.renameList_eq]
    simp only [Term.rename_atom, found, Option.map_some, length]
    have resolved := Dispatcher.resolve.equivariant dispatching (.atom moduleName) (.atom functionName) decoded.length
    simp only [Term.rename_atom] at resolved
    cases looked : dispatcher.resolve (.atom moduleName) (.atom functionName) decoded.length with
    | none => exact .error _
    | some function =>
      rw [looked, Option.map_some, Option.some.injEq] at resolved
      have related := Dispatcher.call.equivariant dispatching owner function decoded.toArray
      rw [← resolved] at related
      exact related
  · rename_i other
    split
    · rename_i moduleName functionName decoded atomModule atomName found
      rw [rename_eq_atom] at atomModule atomName
      subst atomModule atomName
      cases original : Term.properList? arguments with
      | none => rw [original] at found; cases found
      | some decoded' => exact absurd original (other _ _ _ rfl rfl)
    · exact .error _

public theorem _root_.Erlang.erlang.«apply/3».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (module name arguments : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.erlang.«apply/3» (m := Except Exception) dispatcher module name arguments)
      (Erlang.erlang.«apply/3» (m := Except Exception) dispatcher (module.rename ρ) (name.rename ρ)
        (arguments.rename ρ)) := by
  unfold Erlang.erlang.«apply/3»
  simp only [dispatch_except, properList?_rename]
  split
  · rename_i moduleName functionName decoded found
    have length : (Term.renameList ρ decoded).length = decoded.length := by simp [Term.renameList_eq]
    simp only [Term.rename_atom, found, Option.map_some, length]
    have resolved := Dispatcher.resolve.equivariant dispatching (.atom moduleName) (.atom functionName) decoded.length
    simp only [Term.rename_atom] at resolved
    cases looked : dispatcher.resolve (.atom moduleName) (.atom functionName) decoded.length with
    | none => rfl
    | some function =>
      rw [looked, Option.map_some, Option.some.injEq] at resolved
      have related := Dispatcher.pure.equivariant dispatching function decoded.toArray
      rw [← resolved] at related
      exact related
  · rename_i other
    split
    · rename_i moduleName functionName decoded atomModule atomName found
      rw [rename_eq_atom] at atomModule atomName
      subst atomModule atomName
      cases original : Term.properList? arguments with
      | none => rw [original] at found; cases found
      | some decoded' => exact absurd original (other _ _ _ rfl rfl)
    · rfl

public theorem _root_.Erlang.erlang.«make_fun/3».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (module name arity : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.erlang.«make_fun/3» (m := @Result) dispatcher module name arity)
      (Erlang.erlang.«make_fun/3» (m := @Result) dispatcher (module.rename ρ) (name.rename ρ) (arity.rename ρ)) := by
  unfold Erlang.erlang.«make_fun/3»
  split
  · rename_i moduleName functionName count
    simp only [Term.rename_atom, Term.rename_integer]
    have resolved := Dispatcher.resolve.equivariant dispatching (.atom moduleName) (.atom functionName) count
    simp only [Term.rename_atom] at resolved
    cases looked : dispatcher.resolve (.atom moduleName) (.atom functionName) count with
    | none => exact .error _
    | some function =>
      rw [looked, Option.map_some, Option.some.injEq] at resolved
      exact .ok resolved
  · rename_i other
    split
    · rename_i moduleName functionName count atomModule atomName integer
      rw [rename_eq_atom] at atomModule atomName
      rw [rename_eq_integer] at integer
      exact absurd integer (other _ _ _ atomModule atomName)
    · exact .error _

public theorem _root_.Erlang.erlang.«make_fun/3».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (module name arity : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.erlang.«make_fun/3» (m := Except Exception) dispatcher module name arity)
      (Erlang.erlang.«make_fun/3» (m := Except Exception) dispatcher (module.rename ρ) (name.rename ρ)
        (arity.rename ρ)) := by
  unfold Erlang.erlang.«make_fun/3»
  split
  · rename_i moduleName functionName count
    simp only [Term.rename_atom, Term.rename_integer]
    have resolved := Dispatcher.resolve.equivariant dispatching (.atom moduleName) (.atom functionName) count
    simp only [Term.rename_atom] at resolved
    cases looked : dispatcher.resolve (.atom moduleName) (.atom functionName) count with
    | none => rfl
    | some function =>
      rw [looked, Option.map_some, Option.some.injEq] at resolved
      exact x_pure resolved
  · rename_i other
    split
    · rename_i moduleName functionName count atomModule atomName integer
      rw [rename_eq_atom] at atomModule atomName
      rw [rename_eq_integer] at integer
      exact absurd integer (other _ _ _ atomModule atomName)
    · rfl

public theorem _root_.Erlang.erlang.«function_exported/3».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (module name arity : Term) :
    Rel ρ owner (Erlang.erlang.«function_exported/3» (m := @Result) dispatcher module name arity)
      (Erlang.erlang.«function_exported/3» (m := @Result) dispatcher (module.rename ρ) (name.rename ρ)
        (arity.rename ρ)) := by
  unfold Erlang.erlang.«function_exported/3»
  split
  · rename_i moduleName functionName count
    simp only [Term.rename_atom, Term.rename_integer]
    split
    · exact .error _
    · split
      · rename_i exported _
        exact .ok (by cases exported <;> simp [Term.true, Term.false])
      · exact .error _
  · rename_i other
    split
    · rename_i moduleName functionName count atomModule atomName integer
      rw [rename_eq_atom] at atomModule atomName
      rw [rename_eq_integer] at integer
      exact absurd integer (other _ _ _ atomModule atomName)
    · exact .error _

public theorem _root_.Erlang.erlang.«function_exported/3».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (module name arity : Term) :
    XRel ρ (Erlang.erlang.«function_exported/3» (m := Except Exception) dispatcher module name arity)
      (Erlang.erlang.«function_exported/3» (m := Except Exception) dispatcher (module.rename ρ) (name.rename ρ)
        (arity.rename ρ)) := by
  unfold Erlang.erlang.«function_exported/3»
  split
  · rename_i moduleName functionName count
    simp only [Term.rename_atom, Term.rename_integer]
    split
    · exact rfl
    · split
      · rename_i exported _
        exact x_pure (by cases exported <;> simp [Term.true, Term.false])
      · exact rfl
  · rename_i other
    split
    · rename_i moduleName functionName count atomModule atomName integer
      rw [rename_eq_atom] at atomModule atomName
      rw [rename_eq_integer] at integer
      exact absurd integer (other _ _ _ atomModule atomName)
    · exact rfl

public theorem _root_.Erlang.erlang.«module_loaded/1».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (module : Term) :
    Rel ρ owner (Erlang.erlang.«module_loaded/1» (m := @Result) dispatcher module)
      (Erlang.erlang.«module_loaded/1» (m := @Result) dispatcher (module.rename ρ)) := by
  unfold Erlang.erlang.«module_loaded/1»
  split
  · rename_i moduleName
    simp only [Term.rename_atom]
    split
    · exact .ok (by simp [Term.true])
    · exact .error _
  · rename_i other
    split
    · rename_i moduleName atomModule
      rw [rename_eq_atom] at atomModule
      exact absurd atomModule (other _)
    · exact .error _

public theorem _root_.Erlang.erlang.«module_loaded/1».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (module : Term) :
    XRel ρ (Erlang.erlang.«module_loaded/1» (m := Except Exception) dispatcher module)
      (Erlang.erlang.«module_loaded/1» (m := Except Exception) dispatcher (module.rename ρ)) := by
  unfold Erlang.erlang.«module_loaded/1»
  split
  · rename_i moduleName
    simp only [Term.rename_atom]
    split
    · exact x_pure (by simp [Term.true])
    · exact rfl
  · rename_i other
    split
    · rename_i moduleName atomModule
      rw [rename_eq_atom] at atomModule
      exact absurd atomModule (other _)
    · exact rfl

/-! Marked built-ins: when what they observe holds no pids or references,
renaming leaves their operands, and so their results, unchanged, and otherwise
both sides exhaust. -/

public theorem _root_.Erlang.erlang.«</2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erlang.«</2_marked» left right) (Erlang.erlang.«</2_marked» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erlang.«</2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  unfold Erlang.erlang.«</2»
  split <;> rfl

public theorem _root_.Erlang.erlang.«=</2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erlang.«=</2_marked» left right) (Erlang.erlang.«=</2_marked» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erlang.«=</2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  unfold Erlang.erlang.«=</2»
  split <;> rfl

public theorem _root_.Erlang.erlang.«>/2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erlang.«>/2_marked» left right) (Erlang.erlang.«>/2_marked» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erlang.«>/2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  unfold Erlang.erlang.«>/2»
  split <;> rfl

public theorem _root_.Erlang.erlang.«>=/2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erlang.«>=/2_marked» left right) (Erlang.erlang.«>=/2_marked» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erlang.«>=/2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  unfold Erlang.erlang.«>=/2»
  split <;> rfl

public theorem _root_.Erlang.erlang.«max/2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erlang.«max/2_marked» left right) (Erlang.erlang.«max/2_marked» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erlang.«max/2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  unfold Erlang.erlang.«max/2»
  split
  · exact x_ok (rename_of_unnamed clean.1).symm
  · exact x_ok (rename_of_unnamed clean.2).symm

public theorem _root_.Erlang.erlang.«min/2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erlang.«min/2_marked» left right) (Erlang.erlang.«min/2_marked» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erlang.«min/2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  unfold Erlang.erlang.«min/2»
  split
  · exact x_ok (rename_of_unnamed clean.1).symm
  · exact x_ok (rename_of_unnamed clean.2).symm

public theorem _root_.Erlang.erts_internal.«cmp_term/2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erts_internal.«cmp_term/2_marked» left right) (Erlang.erts_internal.«cmp_term/2_marked» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erts_internal.«cmp_term/2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  unfold Erlang.erts_internal.«cmp_term/2»
  exact x_ok (Term.rename_integer _ _).symm

public theorem _root_.Erlang.erlang.«phash2/1_marked».equivariant (ρ : Renaming) (term : Term) :
    XRel ρ (Erlang.erlang.«phash2/1_marked» term) (Erlang.erlang.«phash2/1_marked» (term.rename ρ)) := by
  unfold Erlang.erlang.«phash2/1_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false] at clean
  rw [rename_of_unnamed clean]
  obtain ⟨hash, hashed, -⟩ := Erlang.erlang.phash2_range term
  rw [hashed]
  exact x_ok (Term.rename_integer _ _).symm

private theorem entries_unnamed : ∀ {entries : List (Term × Term)}, Term.Marked.hasPidOrRefEntries entries = false →
    ∀ entry ∈ entries, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false
  | [], _, _, member => by cases member
  | (key, value) :: rest, unnamed, entry, member => by
    simp only [Term.Marked.hasPidOrRefEntries, Bool.or_eq_false_iff] at unnamed
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨unnamed.1.1, unnamed.1.2⟩
    · exact entries_unnamed unnamed.2 entry member

private theorem list_unnamed (ρ : Renaming) {terms : List Term}
    (unnamed : ∀ term ∈ terms, Term.Marked.hasPidOrRef term = false) :
    (Term.list terms).rename ρ = Term.list terms := by
  rw [← list_rename, Term.renameList_eq, List.map_congr_left fun term member => rename_of_unnamed (unnamed term member),
    List.map_id']

/-- A marked map function whose result lists what an unnamed map holds. -/
private theorem maps_marked (ρ : Renaming) (input : Term) (f : Term → Except Exception Term)
    (listed : ∀ entries, ∃ terms : List Term, f (.map entries) = .ok (Term.list terms) ∧
      ∀ term ∈ terms, Term.Marked.hasPidOrRefEntries entries = false → Term.Marked.hasPidOrRef term = false)
    (badmap : ∀ input, (∀ entries, input ≠ .map entries) → f input = .error (.error (.tuple #[.atom "badmap", input]))) :
    XRel ρ (Term.Marked.unobserved [input] fun _ => f input)
      (Term.Marked.unobserved [input.rename ρ] fun _ => f (input.rename ρ)) := by
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false] at clean
  rw [rename_of_unnamed clean]
  cases input with
  | map entries =>
    obtain ⟨terms, listedAs, unnamed⟩ := listed entries
    rw [listedAs]
    exact x_ok (list_unnamed ρ fun term member => unnamed term member clean).symm
  | _ =>
    rw [badmap _ (fun _ same => by cases same)]
    exact x_error (by simp [Renaming.exception, rename_of_unnamed clean])

public theorem _root_.Erlang.maps.«keys/1_marked».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.maps.«keys/1_marked» input) (Erlang.maps.«keys/1_marked» (input.rename ρ)) :=
  maps_marked ρ input Erlang.maps.«keys/1»
    (fun entries => ⟨_, rfl, fun term member unnamed => by
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
      exact (entries_unnamed unnamed entry (Term.mem_of_mem_mapEntries inside)).1⟩)
    (fun input other => by cases input <;> first | rfl | exact absurd rfl (other _))

public theorem _root_.Erlang.maps.«values/1_marked».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.maps.«values/1_marked» input) (Erlang.maps.«values/1_marked» (input.rename ρ)) :=
  maps_marked ρ input Erlang.maps.«values/1»
    (fun entries => ⟨_, rfl, fun term member unnamed => by
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
      exact (entries_unnamed unnamed entry (Term.mem_of_mem_mapEntries inside)).2⟩)
    (fun input other => by cases input <;> first | rfl | exact absurd rfl (other _))

public theorem _root_.Erlang.maps.«to_list/1_marked».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.maps.«to_list/1_marked» input) (Erlang.maps.«to_list/1_marked» (input.rename ρ)) :=
  maps_marked ρ input Erlang.maps.«to_list/1»
    (fun entries => ⟨_, rfl, fun term member unnamed => by
      obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp member
      have both := entries_unnamed unnamed entry (Term.mem_of_mem_mapEntries inside)
      simp [Term.Marked.hasPidOrRef, Term.Marked.hasPidOrRefList, both.1, both.2]⟩)
    (fun input other => by cases input <;> first | rfl | exact absurd rfl (other _))

end Lynx.Equivariance.Builtins
