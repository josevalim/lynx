module

public import Lynx.Runner.Equivariant
public import Lynx.Modules
public import Lynx.Term.Bitstring.Matching

/-! Equivariance of the built-ins translated code calls (`f.equivariant`),
proven by `lynx_injected_equivariant` from their definitions, and of calls by
name, which run in any monad, proven by hand for each monad translated code
runs them in (`f.equivariantResult` and `f.equivariantExcept`). Built-ins that order,
hash or enumerate pids or references have no lemma: code reaching them is
proven only through their marked variants (`Lynx.Term.Marked`). -/

namespace Lynx.Equivariance.Builtins

open Lynx Lynx.Concurrent.Kernel

mutual
public theorem _root_.Lynx.Ets.literal.equivariant (ρ : Renaming) :
    ∀ t : Term, Ets.literal (t.rename ρ) = Ets.literal t
  | .tuple ⟨fields⟩ => by
      simp only [Term.rename_tuple, Ets.literal]
      exact Ets.literals.equivariant ρ fields
  | .cons head tail => by
      simp only [Term.rename_cons, Ets.literal, Ets.literal.equivariant ρ head, Ets.literal.equivariant ρ tail]
  | .integer _ | .float _ | .atom _ | .reference .. | .function .. | .pid _ | .map _ | .nil | .bitstring .. => rfl

public theorem _root_.Lynx.Ets.literals.equivariant (ρ : Renaming) :
    ∀ fields : List Term, Ets.literals (Term.renameList ρ fields) = Ets.literals fields
  | [] => rfl
  | field :: rest => by
      simp only [Term.renameList_cons, Ets.literals, Ets.literal.equivariant ρ field, Ets.literals.equivariant ρ rest]
end

public theorem _root_.Lynx.Ets.exact.equivariant (ρ : Renaming) (key next : Term) :
    Ets.exact (key.rename ρ) (next.rename ρ) = Ets.exact key next := by
  simp only [Ets.exact, Term.fuel_rename, Term.equalExact_rename]

public theorem _root_.Lynx.Ets.bindField.equivariant (ρ : Renaming) (value : Term) :
    ∀ fields : List Term, Ets.bindField (value.rename ρ) (Term.renameList ρ fields) =
      (Ets.bindField value fields).map (Term.renameList ρ)
  | [] => rfl
  | field :: rest => by
    have variable_eq : Ets.exact (field.rename ρ) (.atom "$1") = Ets.exact field (.atom "$1") :=
      Ets.exact.equivariant ρ field (.atom "$1")
    simp only [Term.renameList_cons, Ets.bindField, variable_eq, Ets.literals.equivariant,
      Ets.literal.equivariant, Ets.bindField.equivariant ρ value rest]
    split
    · split <;> rfl
    · split
      · cases Ets.bindField value rest <;> rfl
      · rfl

/-- `Lynx.Unicode.convert` keeps what was left of the data at an invalid
character, which the automation cannot follow through its recursive calls. -/
public theorem _root_.Lynx.Unicode.convert.equivariant (ρ : Renaming) (latin1 : Bool) :
    ∀ (data : Term) (element : Bool) (chars : List Char) (pending : List UInt8),
      Unicode.convert latin1 (data.rename ρ) element chars pending =
        Concurrent.Equivariant.Renames.rename ρ (Unicode.convert latin1 data element chars pending)
  | .cons head tail, element, chars, pending => by
    rw [Term.rename_cons, Unicode.convert, Unicode.convert,
      Lynx.Unicode.convert.equivariant ρ latin1 head true chars pending]
    rcases Unicode.convert latin1 head true chars pending with ⟨chars, pending, _ | rest⟩
    · exact Lynx.Unicode.convert.equivariant ρ latin1 tail false chars pending
    · simp only [Concurrent.Equivariant.Renames.rename, Option.map_some, Term.rename_cons]
  | .bitstring bytes last valid, element, chars, pending => by
    rw [Term.rename_bitstring]
    unfold Unicode.convert
    split <;> (try split) <;>
      simp_all [Concurrent.Equivariant.Renames.rename, Option.map_map, Function.comp_def,
        Unicode.binary, Term.rename_bitstring]
  | .integer n, element, chars, pending => by
    rw [Term.rename_integer]
    cases element <;> cases pending <;> simp only [Unicode.convert] <;>
      cases Unicode.character latin1 n <;>
      simp [Concurrent.Equivariant.Renames.rename, Term.rename_integer]
  | .nil, _, _, _ => rfl
  | .float _, _, _, _ | .atom _, _, _, _ | .reference .., _, _, _ | .function .., _, _, _
  | .pid _, _, _, _ | .tuple _, _, _, _ | .map _, _, _, _ => by
    simp [Unicode.convert, Concurrent.Equivariant.Renames.rename]

-- Helpers built-ins call, and `cancel_timer/2`, which its marked variant calls
-- once it finds that the reply is not the time a timer had left.
lynx_internal_equivariant_lemmas
  Lynx.Binary.bytes? Lynx.Binary.patternList? Lynx.Binary.patterns? Lynx.ReceiveTimeout.ofTerm Lynx.Term.sendAfter Lynx.Term.integralFloat Lynx.Term.integralNumber
  Lynx.Term.mathFloat Lynx.Term.mathPow Lynx.Term.sqrtFloat Lynx.Term.sqrtNumber
  Erlang.erlang.«cancel_timer/2»
  Lynx.Atomics.signedOption Lynx.Atomics.word Lynx.Atomics.index Lynx.Atomics.increment
  Lynx.Atomics.operate
  Lynx.Ets.options Lynx.Ets.objectList Lynx.Ets.objects Lynx.Ets.answer Lynx.Ets.member Lynx.Ets.position
  Lynx.Ets.element Lynx.Ets.update Lynx.Ets.updateList Lynx.Ets.updates Lynx.Ets.setoptList
  Lynx.Ets.setopts Lynx.Ets.counter Lynx.Ets.counterList Lynx.Ets.counters Lynx.Ets.counterReply
  Lynx.Ets.expected Lynx.Ets.replace Lynx.Ets.replacement
  Lynx.Unicode.binary Lynx.Unicode.scan Lynx.Unicode.character
  Lynx.Unicode.encoding Lynx.Unicode.utf16or32 Lynx.Unicode.charList Lynx.Unicode.output
  Lynx.Unicode.reply Lynx.Unicode.characters

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

public theorem _root_.Erlang.erlang.«make_ref/0».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
    (dispatcher : Lynx.Dispatcher) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Erlang.erlang.«make_ref/0» dispatcher) (Erlang.erlang.«make_ref/0» dispatcher) :=
  Lynx.Concurrent.Kernel.ResultRenamed.make_ref owner dispatcher dispatcher

/-- `compile_pattern/1` allocates the renamed reference in a renamed process,
naming the same patterns, which hold no pids or references. -/
public theorem _root_.Erlang.binary.«compile_pattern/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming)
    (owner : Lynx.PID) (dispatcher : Lynx.Dispatcher) (pattern : Lynx.Term) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Erlang.binary.«compile_pattern/1» dispatcher pattern)
      (Erlang.binary.«compile_pattern/1» dispatcher (pattern.rename ρ)) := by
  unfold Erlang.binary.«compile_pattern/1»
  rw [Lynx.Binary.patterns?.equivariant]
  cases Lynx.Binary.patterns? pattern with
  | none => exact .error _
  | some patterns =>
    refine .get fun env fits => ?_
    have shift := fits.one
    have same := fits.owned
    subst same
    have renamedEnv : ({ ρ.envOf env.currentPid env with
        refCounter := (ρ.envOf env.currentPid env).refCounter + 1 } : Environment) =
        ρ.envOf env.currentPid { env with refCounter := env.refCounter + 1 } := by
      simp [Lynx.Concurrent.Kernel.Renaming.envOf, shift]
    show Lynx.Concurrent.Kernel.ResultRenamed ρ env.currentPid _ (Result.set _ _) (Result.set _ _)
    rw [renamedEnv]
    refine .set _ (.ok ?_)
    simp [Concurrent.Equivariant.Renames.rename, Lynx.Concurrent.Kernel.Renaming.envOf, shift]

public theorem _root_.Lynx.Term.sendElsewhere.equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
    (destination : Lynx.Term) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Lynx.Term.sendElsewhere (α := Lynx.Term) destination)
      (Lynx.Term.sendElsewhere (destination.rename ρ)) := by
  lynx_injected_equivariant

public theorem _root_.Lynx.Term.sendMessage.equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
    (destination message : Lynx.Term) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Lynx.Term.sendMessage destination message)
      (Lynx.Term.sendMessage (destination.rename ρ) (message.rename ρ)) := by
  lynx_injected_equivariant

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

open Lynx in
/-- Monitor options hold no names. -/
@[simp] public theorem monitorAlias_rename (ρ : Lynx.Concurrent.Kernel.Renaming) : ∀ options : List Lynx.Term,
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
          · subst tag; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, ih]
          by_cases alias : name = "alias"
          · subst alias
            cases second with
            | atom option =>
              by_cases demonitor : option = "demonitor"
              · subst demonitor; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, ih]
              by_cases unalias : option = "explicit_unalias"
              · subst unalias; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, ih]
              by_cases reply : option = "reply_demonitor"
              · subst reply; simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, ih]
              simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, demonitor, unalias, reply]
            | _ => simp [Lynx.Term.monitorAlias, Lynx.Term.rename, Lynx.Term.mapNames,
                Lynx.Term.mapNamesList]
          · simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple, tag, alias]
        | _ => simp [Lynx.Term.monitorAlias, Lynx.Term.rename, Lynx.Term.mapNames,
            Lynx.Term.mapNamesList]
      · simp [Lynx.Term.monitorAlias, Lynx.Term.rename_tuple]
    | atom name =>
      by_cases priority : name = "priority"
      · subst priority; simp [Lynx.Term.monitorAlias, ih]
      · simp [Lynx.Term.monitorAlias, priority]
    | _ => simp [Lynx.Term.monitorAlias, Lynx.Term.rename, Lynx.Term.mapNames]

public theorem _root_.Lynx.Term.monitorTarget.equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
    (kind target : Lynx.Term) (alias : Bool) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Lynx.Term.monitorTarget kind target alias)
      (Lynx.Term.monitorTarget (kind.rename ρ) (target.rename ρ) alias) := by
  lynx_injected_equivariant

public theorem _root_.Erlang.erlang.«monitor/3».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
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
  rcases alias with _ | ⟨exception | alias⟩
  · exact Lynx.Concurrent.Equivariant.rel_error rfl
  · cases exception <;> exact Lynx.Concurrent.Equivariant.rel_error rfl
  · exact Lynx.Term.monitorTarget.equivariant ρ owner kind target alias

end Lynx.Equivariance.Builtins

/-! Calls by name, for each monad translated code runs them in. -/

namespace Lynx.Equivariance.Builtins

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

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

/-- What a map without names binds holds none. -/
private theorem lookup_unnamed {entries : List (Term × Term)} {key value : Term}
    (unnamed : Term.Marked.hasPidOrRefEntries entries = false) (found : Term.mapLookup entries key = some value) :
    Term.Marked.hasPidOrRef value = false := by
  obtain ⟨entry, member, _, rfl⟩ := mapLookup_some found
  exact (entries_unnamed unnamed entry member).2

/-- The bindings of keys without names in a map without names hold none. -/
private theorem keyPairs_unnamed {entries : List (Term × Term)}
    (unnamed : Term.Marked.hasPidOrRefEntries entries = false) {keys : Term} {pairs : List (Term × Term)}
    (clean : Term.Marked.hasPidOrRef keys = false) (found : Lynx.Maps.keyPairs entries keys = some pairs) :
    ∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false := by
  fun_induction Lynx.Maps.keyPairs entries keys generalizing pairs with
  | case1 => simp at found; subst found; simp
  | case2 key rest ih =>
    simp only [Term.Marked.hasPidOrRef, Bool.or_eq_false_iff] at clean
    cases hv : Term.mapLookup entries key with
    | none => simp [hv] at found
    | some value =>
      cases hr : Lynx.Maps.keyPairs entries rest with
      | none => simp [hv, hr] at found
      | some tail =>
        simp [hv, hr] at found
        subst found
        intro pair member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨clean.1, lookup_unnamed unnamed hv⟩
        · exact ih clean.2 hr pair member
  | case3 => simp at found

/-- The bindings a path without names reaches in a map without names hold none. -/
private theorem pathPairs_unnamed {path : Term} {entries : List (Term × Term)} {pairs : List (Term × Term)}
    (clean : Term.Marked.hasPidOrRef path = false) (unnamed : Term.Marked.hasPidOrRefEntries entries = false)
    (found : Lynx.Maps.pathPairs path entries = some pairs) :
    ∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false := by
  unfold Lynx.Maps.pathPairs at found
  split at found
  · dsimp only at found
    split at found
    · simp only [Option.some.injEq] at found
      subst found
      exact fun pair member => entries_unnamed unnamed pair (Term.mem_of_mem_mapEntries member)
    · cases found
  · exact keyPairs_unnamed unnamed clean found
  · exact keyPairs_unnamed unnamed clean found
  · cases found

/-- The bindings an iterator without names yields hold none. -/
private theorem iteratorPairs_unnamed {input : Term} (clean : Term.Marked.hasPidOrRef input = false) :
    ∀ pair ∈ (Lynx.Maps.iteratorPairs input).1,
      Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false := by
  fun_induction Lynx.Maps.iteratorPairs input with
  | case2 key value next pairs valid walked ih =>
    simp only [Term.Marked.hasPidOrRef, Term.Marked.hasPidOrRefList, Bool.or_false,
      Bool.or_eq_false_iff] at clean
    intro pair member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨clean.1, clean.2.1⟩
    · exact ih clean.2.2 pair (by rw [walked]; exact member)
  | case3 path entries pairs found =>
    simp only [Term.Marked.hasPidOrRef, Bool.or_eq_false_iff] at clean
    exact pathPairs_unnamed clean.1 clean.2 found
  | _ => simp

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

/-- Pairs without names, listed as `{Key, Value}` tuples, hold none. -/
private theorem pairs_listed_unnamed (ρ : Renaming) {pairs : List (Term × Term)}
    (unnamed : ∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false) :
    (Term.list (pairs.map fun entry => .tuple #[entry.1, entry.2])).rename ρ =
      Term.list (pairs.map fun entry => .tuple #[entry.1, entry.2]) :=
  list_unnamed ρ fun term member => by
    obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp member
    have both := unnamed pair inside
    simp [Term.Marked.hasPidOrRef, Term.Marked.hasPidOrRefList, both.1, both.2]

public theorem _root_.Erlang.maps.«to_list/1_marked».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.maps.«to_list/1_marked» input) (Erlang.maps.«to_list/1_marked» (input.rename ρ)) := by
  unfold Erlang.maps.«to_list/1_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false] at clean
  rw [rename_of_unnamed clean]
  unfold Erlang.maps.«to_list/1»
  split
  · rename_i entries
    exact x_ok (pairs_listed_unnamed ρ fun pair member =>
      entries_unnamed clean pair (Term.mem_of_mem_mapEntries member)).symm
  · split
    · rename_i pairs walked
      have unnamed := iteratorPairs_unnamed clean
      rw [walked] at unnamed
      exact x_ok (pairs_listed_unnamed ρ unnamed).symm
    · exact x_error (by simp [Renaming.exception, rename_of_unnamed clean])

/-- The iterator of compiled comprehensions over bindings without names has none. -/
private theorem mcIterator_unnamed : ∀ entries : List (Term × Term),
    (∀ entry ∈ entries, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false) →
    Term.Marked.hasPidOrRef (entries.foldr (fun entry rest => .tuple #[entry.1, entry.2, rest]) (.atom "none")) = false
  | [], _ => rfl
  | entry :: rest, unnamed => by
    have both := unnamed entry (List.mem_cons_self ..)
    have tail := mcIterator_unnamed rest fun other member => unnamed other (List.mem_cons_of_mem _ member)
    simp [Term.Marked.hasPidOrRef, Term.Marked.hasPidOrRefList, both.1, both.2, tail]

public theorem _root_.Erlang.erts_internal.«mc_iterator/1_marked».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.erts_internal.«mc_iterator/1_marked» input)
      (Erlang.erts_internal.«mc_iterator/1_marked» (input.rename ρ)) := by
  unfold Erlang.erts_internal.«mc_iterator/1_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false] at clean
  rw [rename_of_unnamed clean]
  cases input with
  | map entries =>
    refine x_ok (rename_of_unnamed (mcIterator_unnamed _ fun entry member => ?_)).symm
    exact entries_unnamed clean entry (Term.mem_of_mem_mapEntries member)
  | _ => rfl

/-- Pairs without names, put before a list without names, hold none. -/
private theorem consPairs_unnamed : ∀ (pairs : List (Term × Term)) {accumulator : Term},
    (∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false) →
    Term.Marked.hasPidOrRef accumulator = false →
    Term.Marked.hasPidOrRef (pairs.foldr (fun entry rest => .cons (.tuple #[entry.1, entry.2]) rest) accumulator) = false
  | [], _, _, clean => clean
  | entry :: rest, _, unnamed, clean => by
    have both := unnamed entry (List.mem_cons_self ..)
    have tail := consPairs_unnamed rest (fun other member => unnamed other (List.mem_cons_of_mem _ member)) clean
    simp [Term.Marked.hasPidOrRef, Term.Marked.hasPidOrRefList, both.1, both.2, tail]

public theorem _root_.Erlang.erts_internal.«map_next/3_marked».equivariant (ρ : Renaming)
    (path input accumulator : Term) :
    XRel ρ (Erlang.erts_internal.«map_next/3_marked» path input accumulator)
      (Erlang.erts_internal.«map_next/3_marked» (path.rename ρ) (input.rename ρ) (accumulator.rename ρ)) := by
  unfold Erlang.erts_internal.«map_next/3_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  have cleanPath : Term.Marked.hasPidOrRef path = false := by simp_all
  have cleanInput : Term.Marked.hasPidOrRef input = false := by simp_all
  have cleanAccumulator : Term.Marked.hasPidOrRef accumulator = false := by simp_all
  rw [rename_of_unnamed cleanPath, rename_of_unnamed cleanInput, rename_of_unnamed cleanAccumulator]
  unfold Erlang.erts_internal.«map_next/3»
  split
  · rename_i entries _
    split
    · rename_i pairs found
      exact x_ok (rename_of_unnamed (mcIterator_unnamed _ (pathPairs_unnamed cleanPath cleanInput found))).symm
    · rfl
  · rename_i entries _
    split
    · rename_i pairs found
      exact x_ok (rename_of_unnamed
        (consPairs_unnamed _ (pathPairs_unnamed cleanPath cleanInput found) cleanAccumulator)).symm
    · rfl
  · rename_i entries _ _ _
    split
    · rename_i pairs found
      exact x_ok (rename_of_unnamed
        (consPairs_unnamed _ (pathPairs_unnamed cleanPath cleanInput found) cleanAccumulator)).symm
    · rfl
  · rfl

/-- A set holding no names, filtered, holds none. -/
private theorem setFilter_unnamed (ρ : Renaming) {l : List (Term × Term)} (keep : Term × Term → Bool)
    (unnamed : Term.Marked.hasPidOrRefEntries l = false) :
    XRel ρ (.ok (Term.map (((Term.mapEntries l).filter keep).map fun entry => (entry.1, Term.nil))) : Except Exception Term)
      (.ok (Term.map (((Term.mapEntries l).filter keep).map fun entry => (entry.1, Term.nil)))) := by
  refine x_ok (rename_of_unnamed ?_).symm
  show Term.Marked.hasPidOrRefEntries _ = false
  have each : ∀ entry ∈ (Term.mapEntries l).filter keep, Term.Marked.hasPidOrRef entry.1 = false :=
    fun entry member => (entries_unnamed unnamed entry (Term.mem_of_mem_mapEntries (List.mem_filter.mp member).1)).1
  generalize (Term.mapEntries l).filter keep = kept at each
  induction kept with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons, Term.Marked.hasPidOrRefEntries, each entry (List.mem_cons_self ..),
      Bool.false_or, Term.Marked.hasPidOrRef]
    exact ih fun other member => each other (List.mem_cons_of_mem _ member)

/-- `sets:intersection/2` and `sets:subtract/2`, whose sets hold no names. -/
private theorem sets_marked (ρ : Renaming) (left right : Term) (keep : List (Term × Term) → Term × Term → Bool) :
    XRel ρ (Term.Marked.unobserved [left, right] fun _ =>
        match Lynx.Sets.elements? left, Lynx.Sets.elements? right with
        | some l, some r => .ok (Term.map (((Term.mapEntries l).filter (keep r)).map fun entry => (entry.1, Term.nil)))
        | _, _ => .error (Exception.exhaustedBy "version 1 sets are not modeled"))
      (Term.Marked.unobserved [left.rename ρ, right.rename ρ] fun _ =>
        match Lynx.Sets.elements? (left.rename ρ), Lynx.Sets.elements? (right.rename ρ) with
        | some l, some r => .ok (Term.map (((Term.mapEntries l).filter (keep r)).map fun entry => (entry.1, Term.nil)))
        | _, _ => .error (Exception.exhaustedBy "version 1 sets are not modeled")) := by
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at clean
  rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
  cases leftSet : Lynx.Sets.elements? left with
  | none => rfl
  | some l =>
    cases rightSet : Lynx.Sets.elements? right with
    | none => rfl
    | some r =>
      dsimp only
      -- The elements are the map's bindings.
      cases left with
      | map entries =>
        have same : l = entries := by
          simp only [Lynx.Sets.elements?] at leftSet
          split at leftSet <;> simp_all
        subst same
        exact setFilter_unnamed ρ (keep r) clean.1
      | _ => simp [Lynx.Sets.elements?] at leftSet

public theorem _root_.Erlang.sets.«intersection/2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.sets.«intersection/2_marked» left right)
      (Erlang.sets.«intersection/2_marked» (left.rename ρ) (right.rename ρ)) :=
  sets_marked ρ left right fun r entry => (Term.mapLookup r entry.1).isSome

public theorem _root_.Erlang.sets.«subtract/2_marked».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.sets.«subtract/2_marked» left right)
      (Erlang.sets.«subtract/2_marked» (left.rename ρ) (right.rename ρ)) :=
  sets_marked ρ left right fun r entry => !(Term.mapLookup r entry.1).isSome

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

/-- The elements of a proper list without pids or references have none. -/
private theorem properList_unnamed : ∀ {term : Term} {terms : List Term},
    Term.Marked.hasPidOrRef term = false → Term.properList? term = some terms →
    ∀ element ∈ terms, Term.Marked.hasPidOrRef element = false
  | .nil, terms, _, listed, element, member => by
    simp only [Term.properList?, Option.some.injEq] at listed; subst listed; cases member
  | .cons head tail, terms, clean, listed, element, member => by
    simp only [Term.properList?] at listed
    cases tailed : Term.properList? tail with
    | none => rw [tailed] at listed; cases listed
    | some rest =>
      rw [tailed, Option.map_some, Option.some.injEq] at listed
      subst listed
      simp only [Term.Marked.hasPidOrRef, Bool.or_eq_false_iff] at clean
      rcases List.mem_cons.mp member with rfl | member
      · exact clean.1
      · exact properList_unnamed clean.2 tailed element member
  | .function .., _, _, listed, _, _ | .tuple _, _, _, listed, _, _ | .map _, _, _, listed, _, _
  | .reference .., _, _, listed, _, _ | .pid _, _, _, listed, _, _ | .atom _, _, _, listed, _, _
  | .integer _, _, _, listed, _, _ | .float _, _, _, listed, _, _ | .bitstring .., _, _, listed, _, _ => by
    simp [Term.properList?] at listed

/-- A marked list function whose result lists some of the elements of an
unnamed proper list, and that raises `function_clause` on anything else. -/
private theorem lists_marked (ρ : Renaming) (input : Term) (f : Term → Except Exception Term)
    (listed : ∀ terms, Term.properList? input = some terms →
      ∃ kept : List Term, f input = .ok (Term.list kept) ∧ ∀ term ∈ kept, term ∈ terms)
    (raises : Term.properList? input = none → f input = .error (.error (.atom "function_clause"))) :
    XRel ρ (Term.Marked.unobserved [input] fun _ => f input)
      (Term.Marked.unobserved [input.rename ρ] fun _ => f (input.rename ρ)) := by
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false] at clean
  rw [rename_of_unnamed clean]
  cases elements : Term.properList? input with
  | some terms =>
    obtain ⟨kept, listedAs, inside⟩ := listed terms elements
    rw [listedAs]
    exact x_ok (list_unnamed ρ fun term member =>
      properList_unnamed clean elements term (inside term member)).symm
  | none =>
    rw [raises elements]
    exact x_error (by simp [Renaming.exception])

public theorem _root_.Erlang.lists.«sort/1_marked».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.lists.«sort/1_marked» input) (Erlang.lists.«sort/1_marked» (input.rename ρ)) :=
  lists_marked ρ input Erlang.lists.«sort/1»
    (fun terms elements => ⟨_, by simp [Erlang.lists.«sort/1», elements], fun _ member => Term.mem_sort.mp member⟩)
    (fun elements => by simp [Erlang.lists.«sort/1», elements])

public theorem _root_.Erlang.lists.«usort/1_marked».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.lists.«usort/1_marked» input) (Erlang.lists.«usort/1_marked» (input.rename ρ)) :=
  lists_marked ρ input Erlang.lists.«usort/1»
    (fun terms elements => ⟨_, by simp [Erlang.lists.«usort/1», elements], fun _ member => Term.mem_of_mem_usort member⟩)
    (fun elements => by simp [Erlang.lists.«usort/1», elements])

/-- Reading the keys of renamed tuples reads the renamed keys. -/
private theorem keyed_rename (ρ : Renaming) (offset : Nat) (list : Term) :
    XRel ρ (Lynx.Lists.keyed offset list) (Lynx.Lists.keyed offset (list.rename ρ)) := by
  have get (elements : Array Term) : (⟨Term.renameList ρ elements.toList⟩ : Array Term)[offset]? =
      elements[offset]?.map (Term.rename ρ) := getElem?_renameArray elements _
  fun_induction Lynx.Lists.keyed offset list with
  | case1 => rfl
  | case2 tail elements key found rest restKeyed ih =>
    rw [restKeyed] at ih
    simp only [Term.rename_cons, Term.rename_tuple, Lynx.Lists.keyed, get, found, Option.map_some, ih]
    rfl
  | case3 tail elements key found error restKeyed ih =>
    rw [restKeyed] at ih
    simp only [Term.rename_cons, Term.rename_tuple, Lynx.Lists.keyed, get, found, Option.map_some, ih]
    rfl
  | case4 tail elements missing =>
    simp only [Term.rename_cons, Term.rename_tuple, Lynx.Lists.keyed, get, missing, Option.map_none]
    rfl
  | case5 head tail notTuple =>
    cases head with
    | tuple elements => exact absurd rfl (notTuple elements)
    | _ => rfl
  | case6 term nil cons =>
    cases term with
    | nil => exact absurd rfl nil
    | cons head tail => exact absurd rfl (cons head tail)
    | _ => rfl

/-- The keys `keysort/2` orders, of renamed tuples, are the renamed keys. -/
private theorem keys_rename (ρ : Renaming) (position list : Term) :
    Lynx.Lists.keys (position.rename ρ) (list.rename ρ) = (Lynx.Lists.keys position list).map (Term.rename ρ) := by
  cases position with
  | integer index =>
    cases list with
    | cons head tail =>
      cases tail with
      | cons second rest =>
        have keyed := keyed_rename ρ (index.toNat - 1) (.cons head (.cons second rest))
        simp only [Term.rename_cons, Term.rename_integer] at keyed ⊢
        simp only [Lynx.Lists.keys]
        split
        · rfl
        · rw [keyed]
          cases Lynx.Lists.keyed (index.toNat - 1) (.cons head (.cons second rest)) with
          | error => rfl
          | ok pairs =>
            simp only [rex, Renames.rename, Term.renameEntries_eq, List.map_map]
            rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

public theorem _root_.Erlang.lists.«keysort/2_marked».equivariant (ρ : Renaming) (position list : Term) :
    XRel ρ (Erlang.lists.«keysort/2_marked» position list)
      (Erlang.lists.«keysort/2_marked» (position.rename ρ) (list.rename ρ)) := by
  unfold Erlang.lists.«keysort/2_marked»
  refine unobserved_rel (keys_rename ρ position list) fun clean => ?_
  cases position with
  | integer index =>
    simp only [Term.rename_integer]
    by_cases negative : index < 1
    · simp only [Erlang.lists.«keysort/2», negative, ↓reduceIte]
      rfl
    cases list with
    | cons head tail =>
      cases tail with
      | nil => simp only [Erlang.lists.«keysort/2», negative, ↓reduceIte, Term.rename_cons, Term.rename_nil]; rfl
      | cons second rest =>
        have keyed := keyed_rename ρ (index.toNat - 1) (.cons head (.cons second rest))
        simp only [Term.rename_cons] at keyed ⊢
        simp only [Erlang.lists.«keysort/2», negative, ↓reduceIte, keyed]
        simp only [Lynx.Lists.keys, negative, ↓reduceIte] at clean
        cases found : Lynx.Lists.keyed (index.toNat - 1) (.cons head (.cons second rest)) with
        | error => rfl
        | ok pairs =>
          simp only [found, List.any_map, List.any_eq_false, Function.comp_apply] at clean
          have renamed : Term.renameEntries ρ pairs = pairs.map (Prod.map id (Term.rename ρ)) := by
            rw [Term.renameEntries_eq]
            refine List.map_congr_left fun pair member => ?_
            simp [Prod.map, rename_of_unnamed (by simpa using clean pair member)]
          simp only [rex, Renames.rename, renamed, Term.sortBy_eq]
          refine x_ok ?_
          rw [← List.map_mergeSort (f := Prod.map id (Term.rename ρ)) (fun _ _ _ _ => rfl), List.map_map]
          show _ = (Term.list _).rename ρ
          rw [← list_rename, Term.renameList_eq, List.map_map]
          rfl
      | _ =>
        simp only [Erlang.lists.«keysort/2», negative, ↓reduceIte, Term.rename_cons, Term.rename_tuple,
          Term.rename_map, Term.rename_function, Term.rename_pid, Term.rename_reference, Term.rename_integer,
          Term.rename_float, Term.rename_atom, Term.rename_bitstring]
        rfl
    | _ =>
      simp only [Erlang.lists.«keysort/2», negative, ↓reduceIte, Term.rename_tuple, Term.rename_map,
        Term.rename_function, Term.rename_pid, Term.rename_reference, Term.rename_integer, Term.rename_float,
        Term.rename_atom, Term.rename_bitstring, Term.rename_nil]
      rfl
  | _ => rfl

public theorem _root_.Erlang.lists.«keyfind/3».equivariant (ρ : Renaming) (key position : Term) :
    ∀ list : Term, XRel ρ (Erlang.lists.«keyfind/3» key position list)
      (Erlang.lists.«keyfind/3» (key.rename ρ) (position.rename ρ) (list.rename ρ))
  | .cons head tail => by
    have ih := Erlang.lists.«keyfind/3».equivariant ρ key position tail
    cases position with
    | integer index =>
      simp only [Term.rename_cons, Term.rename_integer, Erlang.lists.«keyfind/3»]
      split
      · rfl
      · cases head with
        | tuple elements =>
          have get : (⟨Term.renameList ρ elements.toList⟩ : Array Term)[index.toNat - 1]? =
              elements[index.toNat - 1]?.map (Term.rename ρ) := getElem?_renameArray elements _
          simp only [Term.rename_tuple, get]
          cases elements[index.toNat - 1]? with
          | none => exact ih
          | some element =>
            simp only [Option.map_some, Term.fuel_rename, Term.equal_rename]
            split
            · exact x_ok (Term.rename_tuple ρ elements).symm
            · exact ih
        | _ =>
          simp only [Term.rename_integer, Term.rename_atom, Term.rename_float, Term.rename_nil, Term.rename_cons,
            Term.rename_map, Term.rename_bitstring, Term.rename_function, Term.rename_pid, Term.rename_reference]
          exact ih
    | _ => rfl
  | .nil => by
    cases position with
    | integer index =>
      simp only [Term.rename_nil, Term.rename_integer, Erlang.lists.«keyfind/3»]
      split
      · rfl
      · rfl
    | _ => rfl
  | .function .. | .tuple _ | .map _ | .reference .. | .pid _ | .atom _ | .integer _ | .float _
  | .bitstring .. => rfl

public theorem _root_.Erlang.lists.«keymember/3».equivariant (ρ : Renaming) (key position list : Term) :
    XRel ρ (Erlang.lists.«keymember/3» key position list)
      (Erlang.lists.«keymember/3» (key.rename ρ) (position.rename ρ) (list.rename ρ)) := by
  unfold Erlang.lists.«keymember/3»
  rw [Erlang.lists.«keyfind/3».equivariant ρ key position list]
  cases Erlang.lists.«keyfind/3» key position list with
  | error => rfl
  | ok term => cases term <;> rfl

public theorem _root_.Erlang.erlang.«phash2/2_marked».equivariant (ρ : Renaming) (term range : Term) :
    XRel ρ (Erlang.erlang.«phash2/2_marked» term range)
      (Erlang.erlang.«phash2/2_marked» (term.rename ρ) (range.rename ρ)) := by
  unfold Erlang.erlang.«phash2/2_marked»
  refine unobserved_rel (by simp) fun clean => ?_
  simp only [List.any_cons, List.any_nil, Bool.or_false] at clean
  rw [rename_of_unnamed clean]
  cases range with
  | integer n =>
    simp only [Term.rename_integer]
    rcases Erlang.erlang.phash2_integer_or_badarg term (.integer n) with raised | ⟨hash, hashed⟩
    · rw [raised]; rfl
    · rw [hashed]; exact x_ok (Term.rename_integer _ _).symm
  | _ =>
    simp only [Term.rename_atom, Term.rename_float, Term.rename_nil, Term.rename_cons, Term.rename_map,
      Term.rename_bitstring, Term.rename_function, Term.rename_pid, Term.rename_reference, Term.rename_tuple]
    rw [Erlang.erlang.phash2_badarg_of_not_integer _ _ (fun _ same => by cases same)]
    -- The renamed range is the same term unless it holds names.
    try rw [Erlang.erlang.phash2_badarg_of_not_integer _ _ (fun _ same => by cases same)]
    rfl

/-! #### Callbacks over maps without names

When the maps hold no pids or references, renaming renames the callback
alone, so each call is the renamed call on the same arguments. -/

/-- A computation mapped over a list, related element by element. -/
private theorem rel_mapM {γ β : Type} [Renames β] {owner : PID} : ∀ (xs : List γ) {f f' : γ → Result β},
    (∀ x ∈ xs, Rel ρ owner (f x) (f' x)) →
    ResultRenamed ρ owner (fun ys ys' => ys' = ys.map (Renames.rename ρ)) (xs.mapM f) (xs.mapM f')
  | [], _, _, _ => by simp only [List.mapM_nil]; exact .ok rfl
  | x :: rest, f, f', each => by
    simp only [List.mapM_cons]
    exact ResultRenamed.bind (each x List.mem_cons_self) fun v v' same =>
      ResultRenamed.bind (rel_mapM rest fun y member => each y (List.mem_cons_of_mem _ member)) fun vs vs' rest =>
        .ok (by simp [same, rest])

/-- `rel_mapM` for computations without a process. -/
private theorem x_mapM {γ β : Type} [Renames β] : ∀ (xs : List γ) {f f' : γ → Except Exception β},
    (∀ x ∈ xs, XRel ρ (f x) (f' x)) →
    ExceptRenamed ρ (fun ys ys' => ys' = ys.map (Renames.rename ρ)) (xs.mapM f) (xs.mapM f')
  | [], _, _, _ => by simp only [List.mapM_nil]; exact .ok rfl
  | x :: rest, f, f', each => by
    simp only [List.mapM_cons]
    have first := each x List.mem_cons_self
    have tail := x_mapM rest fun y member => each y (List.mem_cons_of_mem _ member)
    unfold XRel at first
    rw [first]
    generalize f x = head
    generalize rest.mapM f = r at tail
    generalize rest.mapM f' = r' at tail
    cases head with
    | error e => exact .error e
    | ok v =>
      cases tail with
      | ok same => exact .ok (by simp [same])
      | error e => exact .error e

/-- Renaming three arguments without names keeps them. -/
private theorem renameArray_unnamed (ρ : Renaming) {a b c : Term} (ua : Term.Marked.hasPidOrRef a = false)
    (ub : Term.Marked.hasPidOrRef b = false) (uc : Term.Marked.hasPidOrRef c = false) :
    renameArray ρ #[a, b, c] = #[a, b, c] := by
  simp [renameArray, Term.renameList_cons, Term.renameList_nil, rename_of_unnamed ua, rename_of_unnamed ub,
    rename_of_unnamed uc]

/-- The bindings of a map without names, renamed, are the same. -/
private theorem renameEntries_unnamed (ρ : Renaming) {entries : List (Term × Term)}
    (unnamed : Term.Marked.hasPidOrRefEntries entries = false) : Term.renameEntries ρ entries = entries := by
  have same := rename_of_unnamed (ρ := ρ) (term := .map entries) unnamed
  simpa only [Term.rename_map, Term.map.injEq] using same

/-- `merge_with/3`'s result, from the renamed combined bindings. -/
private theorem merged_rename (ρ : Renaming) {l : List (Term × Term)} (unnamed : Term.Marked.hasPidOrRefEntries l = false)
    (combined : List (Term × Term)) :
    Term.map (Term.mapPutAll l (combined.map (Renames.rename ρ)).reverse) =
      Renames.rename ρ (Term.map (Term.mapPutAll l combined.reverse)) := by
  have kept := renameEntries_unnamed ρ unnamed
  simp only [Renames.rename, Term.rename_map]
  conv => rhs; rw [← mapPutAll_rename, ← renameEntries_reverse, kept]
  simp [Term.renameEntries_eq]

public theorem _root_.Erlang.maps.«merge_with/3_marked».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (combiner left right : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.maps.«merge_with/3_marked» (m := @Result) dispatcher combiner left right)
      (Erlang.maps.«merge_with/3_marked» (m := @Result) dispatcher (combiner.rename ρ) (left.rename ρ)
        (right.rename ρ)) := by
  unfold Erlang.maps.«merge_with/3_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact rel_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at clean
    rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
    unfold Erlang.maps.«merge_with/3»
    cases combiner with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases three : arity = 3
      · subst three
        cases left with
        | map l =>
          cases right with
          | map r =>
            simp only [dispatch_result]
            refine ResultRenamed.bind (rel_mapM _ fun entry member => ?_) fun cs cs' same => .ok ?_
            · have both := entries_unnamed clean.2 entry (Term.mem_of_mem_mapEntries member)
              cases found : Term.mapLookup l entry.1 with
              | some value =>
                have called := Dispatcher.call.equivariant dispatching owner
                  (.function external module name 3 captures) #[entry.1, value, entry.2]
                rw [renameArray_unnamed ρ both.1 (lookup_unnamed clean.1 found) both.2, Term.rename_function] at called
                simp only [map_eq_pure_bind]
                exact rel_bind called fun result => rel_pure (by simp [rename_of_unnamed both.1])
              | none => exact rel_pure (by simp [rename_of_unnamed both.1, rename_of_unnamed both.2])
            · subst same; exact merged_rename ρ clean.1 cs
          | _ => exact rel_error (by simp [Renaming.exception, rename_of_unnamed clean.2])
        | _ => cases right <;> exact rel_error (by simp [Renaming.exception, rename_of_unnamed clean.1])
      · split <;> split <;> first | exact rel_error rfl | (exfalso; simp_all)
    | _ => exact rel_error rfl

/-- Binding a related pure computation. -/
private theorem x_bind_related {γ : Type} {related : γ → γ → Prop} {c c' : Except Exception γ}
    (first : ExceptRenamed ρ related c c') {k k' : γ → Except Exception Term}
    (rest : ∀ v v', related v v' → XRel ρ (k v) (k' v')) : XRel ρ (c >>= k) (c' >>= k') := by
  cases first with
  | ok values => exact rest _ _ values
  | error e => rfl

/-- Renaming two arguments without names keeps them. -/
private theorem renameArray_unnamed_two (ρ : Renaming) {a b : Term} (ua : Term.Marked.hasPidOrRef a = false)
    (ub : Term.Marked.hasPidOrRef b = false) : renameArray ρ #[a, b] = #[a, b] := by
  simp [renameArray, Term.renameList_cons, Term.renameList_nil, rename_of_unnamed ua, rename_of_unnamed ub]

/-- The bindings kept, renamed. -/
private theorem reduceOption_rename (ρ : Renaming) : ∀ kept : List (Option (Term × Term)),
    (kept.map (Renames.rename ρ)).reduceOption = Term.renameEntries ρ kept.reduceOption
  | [] => rfl
  | none :: rest => by simpa [List.reduceOption] using reduceOption_rename ρ rest
  | some (key, value) :: rest => by
    have tail := reduceOption_rename ρ rest
    simp only [List.reduceOption, List.map_cons, List.filterMap_cons] at tail ⊢
    simp [tail]

public theorem _root_.Erlang.maps.«merge_with/3_marked».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (combiner left right : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.maps.«merge_with/3_marked» (m := Except Exception) dispatcher combiner left right)
      (Erlang.maps.«merge_with/3_marked» (m := Except Exception) dispatcher (combiner.rename ρ) (left.rename ρ)
        (right.rename ρ)) := by
  unfold Erlang.maps.«merge_with/3_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact x_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at clean
    rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
    unfold Erlang.maps.«merge_with/3»
    cases combiner with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases three : arity = 3
      · subst three
        cases left with
        | map l =>
          cases right with
          | map r =>
            simp only [dispatch_except]
            refine x_bind_related (x_mapM _ fun entry member => ?_) fun cs cs' same => x_pure ?_
            · have both := entries_unnamed clean.2 entry (Term.mem_of_mem_mapEntries member)
              cases found : Term.mapLookup l entry.1 with
              | some value =>
                have called := Dispatcher.pure.equivariant dispatching
                  (.function external module name 3 captures) #[entry.1, value, entry.2]
                rw [renameArray_unnamed ρ both.1 (lookup_unnamed clean.1 found) both.2, Term.rename_function] at called
                simp only [map_eq_pure_bind]
                exact x_bind called fun result => x_pure (by simp [rename_of_unnamed both.1])
              | none => exact x_pure (by simp [rename_of_unnamed both.1, rename_of_unnamed both.2])
            · subst same; exact merged_rename ρ clean.1 cs
          | _ => exact x_error (by simp [Renaming.exception, rename_of_unnamed clean.2])
        | _ => cases right <;> exact x_error (by simp [Renaming.exception, rename_of_unnamed clean.1])
      · split <;> split <;> first | exact x_error rfl | (exfalso; simp_all)
    | _ => exact x_error rfl

public theorem _root_.Erlang.maps.«intersect_with/3_marked».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (combiner left right : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.maps.«intersect_with/3_marked» (m := @Result) dispatcher combiner left right)
      (Erlang.maps.«intersect_with/3_marked» (m := @Result) dispatcher (combiner.rename ρ) (left.rename ρ)
        (right.rename ρ)) := by
  unfold Erlang.maps.«intersect_with/3_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact rel_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at clean
    rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
    unfold Erlang.maps.«intersect_with/3»
    cases combiner with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases three : arity = 3
      · subst three
        cases left with
        | map l =>
          cases right with
          | map r =>
            simp only [dispatch_result]
            refine ResultRenamed.bind (rel_mapM _ fun entry member => ?_) fun cs cs' same => .ok ?_
            · have both := entries_unnamed clean.1 entry (Term.mem_of_mem_mapEntries member)
              cases found : Term.mapLookup r entry.1 with
              | some value =>
                have called := Dispatcher.call.equivariant dispatching owner
                  (.function external module name 3 captures) #[entry.1, entry.2, value]
                rw [renameArray_unnamed ρ both.1 both.2 (lookup_unnamed clean.2 found), Term.rename_function] at called
                simp only [map_eq_pure_bind]
                exact rel_bind called fun result => rel_pure (by simp [rename_of_unnamed both.1])
              | none => exact rel_pure rfl
            · subst same
              show Term.map _ = Term.rename ρ _
              rw [Term.rename_map, reduceOption_rename]
          | _ => exact rel_error (by simp [Renaming.exception, rename_of_unnamed clean.2])
        | _ => cases right <;> exact rel_error (by simp [Renaming.exception, rename_of_unnamed clean.1])
      · split <;> split <;> first | exact rel_error rfl | (exfalso; simp_all)
    | _ => exact rel_error rfl

public theorem _root_.Erlang.maps.«intersect_with/3_marked».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (combiner left right : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.maps.«intersect_with/3_marked» (m := Except Exception) dispatcher combiner left right)
      (Erlang.maps.«intersect_with/3_marked» (m := Except Exception) dispatcher (combiner.rename ρ) (left.rename ρ)
        (right.rename ρ)) := by
  unfold Erlang.maps.«intersect_with/3_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact x_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at clean
    rw [rename_of_unnamed clean.1, rename_of_unnamed clean.2]
    unfold Erlang.maps.«intersect_with/3»
    cases combiner with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases three : arity = 3
      · subst three
        cases left with
        | map l =>
          cases right with
          | map r =>
            simp only [dispatch_except]
            refine x_bind_related (x_mapM _ fun entry member => ?_) fun cs cs' same => x_pure ?_
            · have both := entries_unnamed clean.1 entry (Term.mem_of_mem_mapEntries member)
              cases found : Term.mapLookup r entry.1 with
              | some value =>
                have called := Dispatcher.pure.equivariant dispatching
                  (.function external module name 3 captures) #[entry.1, entry.2, value]
                rw [renameArray_unnamed ρ both.1 both.2 (lookup_unnamed clean.2 found), Term.rename_function] at called
                simp only [map_eq_pure_bind]
                exact x_bind called fun result => x_pure (by simp [rename_of_unnamed both.1])
              | none => exact x_pure rfl
            · subst same
              show Term.map _ = Term.rename ρ _
              rw [Term.rename_map, reduceOption_rename]
          | _ => exact x_error (by simp [Renaming.exception, rename_of_unnamed clean.2])
        | _ => cases right <;> exact x_error (by simp [Renaming.exception, rename_of_unnamed clean.1])
      · split <;> split <;> first | exact x_error rfl | (exfalso; simp_all)
    | _ => exact x_error rfl

/-! #### Callbacks over the bindings of maps and iterators

`Lynx.Maps.foldBindings` and `Lynx.Maps.filterMap` call a step on each binding
of a map or iterator. When the input holds no pids or references, neither do
its bindings, so each step is related to the renamed step on the same binding. -/

/-- Renaming a callback's key, value and accumulator renames only the
accumulator when the key and value hold no pids or references. -/
private theorem renameArray_three {key value : Term} (ρ : Renaming) (acc : Term)
    (unnamed : Term.Marked.hasPidOrRef key = false ∧ Term.Marked.hasPidOrRef value = false) :
    renameArray ρ #[key, value, acc] = #[key, value, acc.rename ρ] := by
  simp [renameArray, Term.renameList_cons, Term.renameList_nil, rename_of_unnamed unnamed.1,
    rename_of_unnamed unnamed.2]

section Steps

variable {ρ : Renaming} {owner : PID}

/-- Folding related steps over bindings without names. -/
private theorem foldlM_rel {step step' : Term → Term × Term → Result Term}
    (steps : ∀ acc entry, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false →
      Rel ρ owner (step acc entry) (step' (acc.rename ρ) entry)) :
    ∀ (pairs : List (Term × Term)) (acc : Term),
      (∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false) →
      Rel ρ owner (pairs.foldlM step acc) (pairs.foldlM step' (acc.rename ρ))
  | [], _, _ => rel_pure rfl
  | entry :: rest, acc, clean => by
    simp only [List.foldlM_cons]
    exact rel_bind (steps acc entry (clean entry List.mem_cons_self)) fun next =>
      foldlM_rel steps rest next fun pair member => clean pair (List.mem_cons_of_mem _ member)

/-- `foldlM_rel` for steps without a process. -/
private theorem foldlM_x {step step' : Term → Term × Term → Except Exception Term}
    (steps : ∀ acc entry, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false →
      XRel ρ (step acc entry) (step' (acc.rename ρ) entry)) :
    ∀ (pairs : List (Term × Term)) (acc : Term),
      (∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false) →
      XRel ρ (pairs.foldlM step acc) (pairs.foldlM step' (acc.rename ρ))
  | [], _, _ => x_pure rfl
  | entry :: rest, acc, clean => by
    simp only [List.foldlM_cons]
    exact x_bind (steps acc entry (clean entry List.mem_cons_self)) fun next =>
      foldlM_x steps rest next fun pair member => clean pair (List.mem_cons_of_mem _ member)

private theorem foldBindings_rel {step step' : Term → Term × Term → Result Term} {init input : Term}
    (clean : Term.Marked.hasPidOrRef input = false)
    (steps : ∀ acc entry, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false →
      Rel ρ owner (step acc entry) (step' (acc.rename ρ) entry)) :
    Rel ρ owner (Lynx.Maps.foldBindings step init input) (Lynx.Maps.foldBindings step' (init.rename ρ) input) := by
  unfold Lynx.Maps.foldBindings
  split
  · exact foldlM_rel steps _ init fun pair member => entries_unnamed clean pair (Term.mem_of_mem_mapEntries member)
  · refine rel_bind (foldlM_rel steps _ init (iteratorPairs_unnamed clean)) fun acc => ?_
    split
    · exact rel_pure rfl
    · exact rel_error (by simp [Renaming.exception, rename_of_unnamed clean])

private theorem foldBindings_x {step step' : Term → Term × Term → Except Exception Term} {init input : Term}
    (clean : Term.Marked.hasPidOrRef input = false)
    (steps : ∀ acc entry, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false →
      XRel ρ (step acc entry) (step' (acc.rename ρ) entry)) :
    XRel ρ (Lynx.Maps.foldBindings step init input) (Lynx.Maps.foldBindings step' (init.rename ρ) input) := by
  unfold Lynx.Maps.foldBindings
  split
  · exact foldlM_x steps _ init fun pair member => entries_unnamed clean pair (Term.mem_of_mem_mapEntries member)
  · refine x_bind (foldlM_x steps _ init (iteratorPairs_unnamed clean)) fun acc => ?_
    split
    · exact x_pure rfl
    · exact x_error (by simp [Renaming.exception, rename_of_unnamed clean])

/-- A binding without names, kept with a renamed value, is the renamed binding. -/
private theorem keep_rename {entry : Term × Term} (unnamed : Term.Marked.hasPidOrRef entry.1 = false)
    (value : Option Term) :
    (Renames.rename ρ value).map (entry.1, ·) = Renames.rename ρ (value.map (entry.1, ·)) := by
  cases value <;> simp [Renames.rename, rename_of_unnamed unnamed]

private theorem filterMap_rel {step step' : Term × Term → Result (Option Term)} {input : Term}
    (clean : Term.Marked.hasPidOrRef input = false)
    (steps : ∀ entry, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false →
      Rel ρ owner (step entry) (step' entry)) :
    Rel ρ owner (Lynx.Maps.filterMap step input) (Lynx.Maps.filterMap step' input) := by
  have kept : ∀ pairs : List (Term × Term),
      (∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false) →
      ResultRenamed ρ owner (fun ys ys' => ys' = ys.map (Renames.rename ρ))
        (pairs.mapM fun entry => do pure ((← step entry).map (entry.1, ·)))
        (pairs.mapM fun entry => do pure ((← step' entry).map (entry.1, ·))) := fun pairs unnamed =>
    rel_mapM pairs fun entry member => rel_bind (steps entry (unnamed entry member)) fun value =>
      rel_pure (keep_rename (unnamed entry member).1 value)
  unfold Lynx.Maps.filterMap
  simp only [bind_assoc, pure_bind]
  split
  · refine ResultRenamed.bind (kept _ fun pair member => entries_unnamed clean pair
      (Term.mem_of_mem_mapEntries member)) fun ys ys' same => .ok ?_
    subst same
    show Term.map _ = Term.rename ρ _
    rw [Term.rename_map, reduceOption_rename]
  · refine ResultRenamed.bind (kept _ (iteratorPairs_unnamed clean)) fun ys ys' same => ?_
    subst same
    split
    · refine rel_pure ?_
      show Term.map _ = Term.rename ρ _
      rw [Term.rename_map, reduceOption_rename, ← mapPutAll_rename]
      rfl
    · exact rel_error (by simp [Renaming.exception, rename_of_unnamed clean])

private theorem filterMap_x {step step' : Term × Term → Except Exception (Option Term)} {input : Term}
    (clean : Term.Marked.hasPidOrRef input = false)
    (steps : ∀ entry, Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false →
      XRel ρ (step entry) (step' entry)) :
    XRel ρ (Lynx.Maps.filterMap step input) (Lynx.Maps.filterMap step' input) := by
  have kept : ∀ pairs : List (Term × Term),
      (∀ pair ∈ pairs, Term.Marked.hasPidOrRef pair.1 = false ∧ Term.Marked.hasPidOrRef pair.2 = false) →
      ExceptRenamed ρ (fun ys ys' => ys' = ys.map (Renames.rename ρ))
        (pairs.mapM fun entry => do pure ((← step entry).map (entry.1, ·)))
        (pairs.mapM fun entry => do pure ((← step' entry).map (entry.1, ·))) := fun pairs unnamed =>
    x_mapM pairs fun entry member => x_bind (steps entry (unnamed entry member)) fun value =>
      x_pure (keep_rename (unnamed entry member).1 value)
  unfold Lynx.Maps.filterMap
  simp only [bind_assoc, pure_bind]
  split
  · refine x_bind_related (kept _ fun pair member => entries_unnamed clean pair
      (Term.mem_of_mem_mapEntries member)) fun ys ys' same => x_pure ?_
    subst same
    show Term.map _ = Term.rename ρ _
    rw [Term.rename_map, reduceOption_rename]
  · refine x_bind_related (kept _ (iteratorPairs_unnamed clean)) fun ys ys' same => ?_
    subst same
    split
    · refine x_pure ?_
      show Term.map _ = Term.rename ρ _
      rw [Term.rename_map, reduceOption_rename, ← mapPutAll_rename]
      rfl
    · exact x_error (by simp [Renaming.exception, rename_of_unnamed clean])

end Steps

section Callbacks

variable {ρ : Renaming} {owner : PID} {dispatcher : Dispatcher}

/-- Calling a callback on a binding without names, then deciding by its result. -/
private theorem call_two_rel (dispatching : dispatcher.Equivariant ρ) (external : Bool) (module name : String)
    (captures : Array Term) {entry : Term × Term}
    (both : Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false)
    {α : Type} [Renames α] {decide decide' : Term → Result α}
    (decides : ∀ result, Rel ρ owner (decide result) (decide' (result.rename ρ))) :
    Rel ρ owner (dispatcher.call (.function external module name 2 captures) #[entry.1, entry.2] >>= decide)
      (dispatcher.call (.function external module name 2 ⟨Term.renameList ρ captures.toList⟩) #[entry.1, entry.2] >>=
        decide') := by
  have called := Dispatcher.call.equivariant dispatching owner (.function external module name 2 captures)
    #[entry.1, entry.2]
  rw [renameArray_unnamed_two ρ both.1 both.2, Term.rename_function] at called
  exact rel_bind called decides

/-- `call_two_rel` for calls without a process. -/
private theorem pure_two_x (dispatching : dispatcher.Equivariant ρ) (external : Bool) (module name : String)
    (captures : Array Term) {entry : Term × Term}
    (both : Term.Marked.hasPidOrRef entry.1 = false ∧ Term.Marked.hasPidOrRef entry.2 = false)
    {α : Type} [Renames α] {decide decide' : Term → Except Exception α}
    (decides : ∀ result, XRel ρ (decide result) (decide' (result.rename ρ))) :
    XRel ρ (dispatcher.pure (.function external module name 2 captures) #[entry.1, entry.2] >>= decide)
      (dispatcher.pure (.function external module name 2 ⟨Term.renameList ρ captures.toList⟩) #[entry.1, entry.2] >>=
        decide') := by
  have called := Dispatcher.pure.equivariant dispatching (.function external module name 2 captures)
    #[entry.1, entry.2]
  rw [renameArray_unnamed_two ρ both.1 both.2, Term.rename_function] at called
  exact x_bind called decides

end Callbacks

section Decisions

variable {ρ : Renaming} {owner : PID}

/-- What `filter/2` decides by its predicate's result, on a value without names. -/
private theorem filter_decides {value : Term} (unnamed : Term.Marked.hasPidOrRef value = false) (result : Term) :
    Rel ρ owner
      (match result with
        | .atom "true" => pure (some value)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other])) : Result (Option Term))
      (match result.rename ρ with
        | .atom "true" => pure (some value)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other]))) := by
  cases result with
  | atom text =>
    simp only [Term.rename_atom]
    split <;> first
      | exact rel_pure (by simp [Renames.rename, rename_of_unnamed unnamed])
      | exact rel_error (by simp [Renaming.exception])
      | (exfalso; simp_all)
  | _ => exact rel_error (by simp [Renaming.exception])

/-- `filter_decides` without a process. -/
private theorem filter_decides_x {value : Term} (unnamed : Term.Marked.hasPidOrRef value = false) (result : Term) :
    XRel ρ
      (match result with
        | .atom "true" => pure (some value)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other])) : Except Exception (Option Term))
      (match result.rename ρ with
        | .atom "true" => pure (some value)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other]))) := by
  cases result with
  | atom text =>
    simp only [Term.rename_atom]
    split <;> first
      | exact x_pure (by simp [Renames.rename, rename_of_unnamed unnamed])
      | exact x_error (by simp [Renaming.exception])
      | (exfalso; simp_all)
  | _ => exact x_error (by simp [Renaming.exception])

end Decisions

/-- What `filtermap/2` decides by its function's result, on a value without names. -/
private theorem filtermap_decides {ρ : Renaming} {owner : PID} {value : Term}
    (unnamed : Term.Marked.hasPidOrRef value = false) (result : Term) :
    Rel ρ owner
      (match result with
        | .atom "true" => pure (some value)
        | .tuple ⟨[.atom "true", replaced]⟩ => pure (some replaced)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other])) : Result (Option Term))
      (match result.rename ρ with
        | .atom "true" => pure (some value)
        | .tuple ⟨[.atom "true", replaced]⟩ => pure (some replaced)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other]))) := by
  cases result with
  | atom text =>
    simp only [Term.rename_atom]
    split <;> first
      | (exfalso; simp_all; done)
      | exact rel_pure (by simp [Renames.rename, rename_of_unnamed unnamed])
      | exact rel_error (α := Option Term) rfl
  | tuple elements =>
    rcases elements with ⟨_ | ⟨first, _ | ⟨second, _ | ⟨third, more⟩⟩⟩⟩
    · exact rel_error (α := Option Term) rfl
    · simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
      split <;> first
        | (exfalso; simp_all; done)
        | exact rel_error (by simp [Renaming.exception, Term.renameList_eq])
    · cases first with
      | atom text =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases yes : text = "true"
        · subst yes
          exact rel_pure (α := Option Term) rfl
        · split <;> first | (exfalso; simp_all; done) | (split <;> first | (exfalso; simp_all; done) | exact rel_error (α := Option Term) rfl)
      | _ => exact rel_error (α := Option Term) rfl
    · simp only [Term.rename_tuple, Term.renameList_cons]
      split <;> first
        | (exfalso; simp_all; done)
        | exact rel_error (by simp [Renaming.exception, Term.renameList_eq])
  | _ => exact rel_error (α := Option Term) rfl

/-- `filtermap_decides` without a process. -/
private theorem filtermap_decides_x {ρ : Renaming} {value : Term}
    (unnamed : Term.Marked.hasPidOrRef value = false) (result : Term) :
    XRel ρ
      (match result with
        | .atom "true" => pure (some value)
        | .tuple ⟨[.atom "true", replaced]⟩ => pure (some replaced)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other])) : Except Exception (Option Term))
      (match result.rename ρ with
        | .atom "true" => pure (some value)
        | .tuple ⟨[.atom "true", replaced]⟩ => pure (some replaced)
        | .atom "false" => pure none
        | other => throw (.error (.tuple #[.atom "case_clause", other]))) := by
  cases result with
  | atom text =>
    simp only [Term.rename_atom]
    split <;> first
      | (exfalso; simp_all; done)
      | exact x_pure (by simp [Renames.rename, rename_of_unnamed unnamed])
      | exact x_error (α := Option Term) rfl
  | tuple elements =>
    rcases elements with ⟨_ | ⟨first, _ | ⟨second, _ | ⟨third, more⟩⟩⟩⟩
    · exact x_error (α := Option Term) rfl
    · simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
      split <;> first
        | (exfalso; simp_all; done)
        | exact x_error (by simp [Renaming.exception, Term.renameList_eq])
    · cases first with
      | atom text =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases yes : text = "true"
        · subst yes
          exact x_pure (α := Option Term) rfl
        · split <;> first | (exfalso; simp_all; done) | (split <;> first | (exfalso; simp_all; done) | exact x_error (α := Option Term) rfl)
      | _ => exact x_error (α := Option Term) rfl
    · simp only [Term.rename_tuple, Term.renameList_cons]
      split <;> first
        | (exfalso; simp_all; done)
        | exact x_error (by simp [Renaming.exception, Term.renameList_eq])
  | _ => exact x_error (α := Option Term) rfl

public theorem _root_.Erlang.maps.«fold/3_marked».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (function init input : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.maps.«fold/3_marked» (m := @Result) dispatcher function init input)
      (Erlang.maps.«fold/3_marked» (m := @Result) dispatcher (function.rename ρ) (init.rename ρ)
        (input.rename ρ)) := by
  unfold Erlang.maps.«fold/3_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact rel_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«fold/3»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases three : arity = 3
      · subst three
        simp only [dispatch_result]
        refine foldBindings_rel clean fun acc entry both => ?_
        have called := Dispatcher.call.equivariant dispatching owner (.function external module name 3 captures)
          #[entry.1, entry.2, acc]
        rwa [renameArray_three ρ acc both, Term.rename_function] at called
      · split <;> split <;> first | exact rel_error rfl | (exfalso; simp_all)
    | _ => exact rel_error rfl

public theorem _root_.Erlang.maps.«fold/3_marked».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (function init input : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.maps.«fold/3_marked» (m := Except Exception) dispatcher function init input)
      (Erlang.maps.«fold/3_marked» (m := Except Exception) dispatcher (function.rename ρ) (init.rename ρ)
        (input.rename ρ)) := by
  unfold Erlang.maps.«fold/3_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact x_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«fold/3»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases three : arity = 3
      · subst three
        simp only [dispatch_except]
        refine foldBindings_x clean fun acc entry both => ?_
        have called := Dispatcher.pure.equivariant dispatching (.function external module name 3 captures)
          #[entry.1, entry.2, acc]
        rwa [renameArray_three ρ acc both, Term.rename_function] at called
      · split <;> split <;> first | exact x_error rfl | (exfalso; simp_all)
    | _ => exact x_error rfl

public theorem _root_.Erlang.maps.«foreach/2_marked».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (function input : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.maps.«foreach/2_marked» (m := @Result) dispatcher function input)
      (Erlang.maps.«foreach/2_marked» (m := @Result) dispatcher (function.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«foreach/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact rel_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«foreach/2»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_result]
        exact foldBindings_rel (init := .atom "ok") clean fun acc entry both =>
          call_two_rel dispatching external module name captures both fun _ => rel_pure rfl
      · split <;> split <;> first | exact rel_error rfl | (exfalso; simp_all)
    | _ => exact rel_error rfl

public theorem _root_.Erlang.maps.«foreach/2_marked».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (function input : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.maps.«foreach/2_marked» (m := Except Exception) dispatcher function input)
      (Erlang.maps.«foreach/2_marked» (m := Except Exception) dispatcher (function.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«foreach/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact x_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«foreach/2»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_except]
        exact foldBindings_x (init := .atom "ok") clean fun acc entry both =>
          pure_two_x dispatching external module name captures both fun _ => x_pure rfl
      · split <;> split <;> first | exact x_error rfl | (exfalso; simp_all)
    | _ => exact x_error rfl

public theorem _root_.Erlang.maps.«filter/2_marked».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (predicate input : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.maps.«filter/2_marked» (m := @Result) dispatcher predicate input)
      (Erlang.maps.«filter/2_marked» (m := @Result) dispatcher (predicate.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«filter/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact rel_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«filter/2»
    cases predicate with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_result]
        exact filterMap_rel clean fun entry both =>
          call_two_rel dispatching external module name captures both (filter_decides both.2)
      · split <;> split <;> first | exact rel_error rfl | (exfalso; simp_all)
    | _ => exact rel_error rfl

public theorem _root_.Erlang.maps.«filter/2_marked».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (predicate input : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.maps.«filter/2_marked» (m := Except Exception) dispatcher predicate input)
      (Erlang.maps.«filter/2_marked» (m := Except Exception) dispatcher (predicate.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«filter/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact x_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«filter/2»
    cases predicate with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_except]
        exact filterMap_x clean fun entry both =>
          pure_two_x dispatching external module name captures both (filter_decides_x both.2)
      · split <;> split <;> first | exact x_error rfl | (exfalso; simp_all)
    | _ => exact x_error rfl

public theorem _root_.Erlang.maps.«filtermap/2_marked».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (function input : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.maps.«filtermap/2_marked» (m := @Result) dispatcher function input)
      (Erlang.maps.«filtermap/2_marked» (m := @Result) dispatcher (function.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«filtermap/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact rel_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«filtermap/2»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_result]
        exact filterMap_rel clean fun entry both =>
          call_two_rel dispatching external module name captures both (filtermap_decides both.2)
      · split <;> split <;> first | exact rel_error rfl | (exfalso; simp_all)
    | _ => exact rel_error rfl

public theorem _root_.Erlang.maps.«filtermap/2_marked».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (function input : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.maps.«filtermap/2_marked» (m := Except Exception) dispatcher function input)
      (Erlang.maps.«filtermap/2_marked» (m := Except Exception) dispatcher (function.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«filtermap/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact x_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«filtermap/2»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_except]
        exact filterMap_x clean fun entry both =>
          pure_two_x dispatching external module name captures both (filtermap_decides_x both.2)
      · split <;> split <;> first | exact x_error rfl | (exfalso; simp_all)
    | _ => exact x_error rfl

public theorem _root_.Erlang.maps.«map/2_marked».equivariantResult (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (function input : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.maps.«map/2_marked» (m := @Result) dispatcher function input)
      (Erlang.maps.«map/2_marked» (m := @Result) dispatcher (function.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«map/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact rel_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«map/2»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_result, map_eq_pure_bind]
        exact filterMap_rel clean fun entry both =>
          call_two_rel dispatching external module name captures both fun _ => rel_pure rfl
      · split <;> split <;> first | exact rel_error rfl | (exfalso; simp_all)
    | _ => exact rel_error rfl

public theorem _root_.Erlang.maps.«map/2_marked».equivariantExcept (ρ : Renaming)
    (dispatcher : Dispatcher) (function input : Term) (dispatching : dispatcher.Equivariant ρ) :
    XRel ρ (Erlang.maps.«map/2_marked» (m := Except Exception) dispatcher function input)
      (Erlang.maps.«map/2_marked» (m := Except Exception) dispatcher (function.rename ρ) (input.rename ρ)) := by
  unfold Erlang.maps.«map/2_marked» Term.Marked.unobservedM
  simp only [List.any_cons, List.any_nil, Bool.or_false, hasPidOrRef_rename]
  split
  · exact x_error rfl
  · rename_i clean
    simp only [Bool.not_eq_true] at clean
    rw [rename_of_unnamed clean]
    unfold Erlang.maps.«map/2»
    cases function with
    | function external module name arity captures =>
      simp only [Term.rename_function]
      by_cases two : arity = 2
      · subst two
        simp only [dispatch_except, map_eq_pure_bind]
        exact filterMap_x clean fun entry both =>
          pure_two_x dispatching external module name captures both fun _ => x_pure rfl
      · split <;> split <;> first | exact x_error rfl | (exfalso; simp_all)
    | _ => exact x_error rfl

/-- Removing duplicates by a relation commutes with a map that keeps it. -/
private theorem eraseDupsBy_loop_map {α β : Type} {f : α → β} {r : α → α → Bool} {s : β → β → Bool}
    (keeps : ∀ a b, s (f a) (f b) = r a b) :
    ∀ (as bs : List α), List.eraseDupsBy.loop s (as.map f) (bs.map f) = (List.eraseDupsBy.loop r as bs).map f
  | [], bs => by simp [List.eraseDupsBy.loop, List.map_reverse]
  | a :: as, bs => by
    have any : (bs.map f).any (s (f a)) = bs.any (r a) := by simp [List.any_map, Function.comp_def, keeps]
    simp only [List.map_cons, List.eraseDupsBy.loop, any]
    cases bs.any (r a) with
    | true => exact eraseDupsBy_loop_map keeps as bs
    | false => exact eraseDupsBy_loop_map keeps as (a :: bs)

public theorem _root_.Erlang.erlang.«map_size/1».equivariant (ρ : Renaming) (input : Term) :
    XRel ρ (Erlang.erlang.«map_size/1» input) (Erlang.erlang.«map_size/1» (input.rename ρ)) := by
  cases input with
  | map entries =>
    simp only [Term.rename_map, Erlang.erlang.«map_size/1»]
    have keys : (Term.renameEntries ρ entries).map Prod.fst = (entries.map Prod.fst).map (Term.rename ρ) := by
      simp [Term.renameEntries_eq, Function.comp_def]
    have erased := eraseDupsBy_loop_map (f := Term.rename ρ)
      (r := fun a b => Term.equalExact (Term.fuel a b) a b) (s := fun a b => Term.equalExact (Term.fuel a b) a b)
      (fun a b => by simp only [Term.fuel_rename, Term.equalExact_rename]) (entries.map Prod.fst) []
    simp only [List.map_nil] at erased
    rw [keys, List.eraseDupsBy, List.eraseDupsBy, erased, List.length_map]
    exact x_ok (Term.rename_integer _ _).symm
  | _ => exact x_error (by simp [Renaming.exception])

public theorem _root_.Erlang.sets.«size/1».equivariant (ρ : Renaming) (set : Term) :
    XRel ρ (Erlang.sets.«size/1» set) (Erlang.sets.«size/1» (set.rename ρ)) := by
  cases set with
  | map entries =>
    have sized := Erlang.erlang.«map_size/1».equivariant ρ (.map entries)
    simp only [Erlang.erlang.«map_size/1»] at sized
    simp only [Erlang.sets.«size/1»]
    exact sized
  | _ => exact x_error rfl

public theorem _root_.Erlang.sets.«from_list/1».equivariant (ρ : Renaming) (list : Term) :
    XRel ρ (Erlang.sets.«from_list/1» list) (Erlang.sets.«from_list/1» (list.rename ρ)) := by
  unfold Erlang.sets.«from_list/1»
  rw [properList?_rename]
  cases Term.properList? list with
  | none => exact x_error rfl
  | some elements =>
    have pairs : (Term.renameList ρ elements).map (·, Term.nil) =
        Term.renameEntries ρ (elements.map (·, Term.nil)) := by
      simp [Term.renameList_eq, Term.renameEntries_eq, Function.comp_def]
    simp only [Option.map_some, pairs]
    have put := mapPutAll_rename (ρ := ρ) [] (elements.map (·, Term.nil))
    simp only [Term.renameEntries_nil] at put
    rw [put]
    exact x_ok (Term.rename_map _ _).symm

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

/-- Whether a term is a stack trace depends on no pid or reference. -/
private theorem isStacktrace_rename (ρ : Renaming) : ∀ term : Term, (term.rename ρ).isStacktrace = term.isStacktrace
  | .cons (.tuple ⟨entry⟩) rest => by
    simp only [Term.rename_cons, Term.rename_tuple, Term.isStacktrace, isStacktrace_rename ρ rest]
    congr 1
    match entry with
    | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ => simp [Term.renameList_cons]
    | [first, _] => cases first <;> simp [Term.renameList_cons]
    | [first, second, third] =>
      cases first with
      | function => cases third <;> simp [Term.renameList_cons]
      | atom => cases second <;> simp [Term.renameList_cons]
      | _ => simp [Term.renameList_cons]
    | [first, second, _, fourth] =>
      cases first with
      | function => simp [Term.renameList_cons]
      | atom => cases second with
        | atom => cases fourth <;> simp [Term.renameList_cons]
        | _ => simp [Term.renameList_cons]
      | _ => simp [Term.renameList_cons]
  | .cons (.reference ..) _ | .cons (.pid _) _ | .cons (.function ..) _ | .cons (.map _) _
  | .cons (.cons ..) _ | .cons (.atom _) _ | .cons (.integer _) _ | .cons (.float _) _
  | .cons (.bitstring ..) _ | .cons .nil _ | .nil | .reference .. | .pid _ | .function .. | .tuple _ | .map _
  | .atom _ | .integer _ | .float _ | .bitstring .. => by simp [Term.isStacktrace]

public theorem _root_.Erlang.erlang.«raise/3».equivariant (ρ : Renaming) (kind reason stacktrace : Term) :
    XRel ρ (Erlang.erlang.«raise/3» kind reason stacktrace)
      (Erlang.erlang.«raise/3» (kind.rename ρ) (reason.rename ρ) (stacktrace.rename ρ)) := by
  unfold Erlang.erlang.«raise/3»
  rw [isStacktrace_rename]
  split
  · rfl
  · cases kind <;> try rfl
    rename_i name
    simp only [Term.rename_atom]
    split <;> rfl

public theorem _root_.Erlang.erlang.«cancel_timer/1_marked».equivariant (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (reference : Term) :
    Rel ρ owner (Erlang.erlang.«cancel_timer/1_marked» dispatcher reference)
      (Erlang.erlang.«cancel_timer/1_marked» dispatcher (reference.rename ρ)) := by
  cases reference <;> exact rel_error rfl

/-- Character codes hold no pids or references. -/
public theorem _root_.Lynx.Conversions.charList.equivariant (ρ : Renaming) (bytes : List UInt8) :
    Lynx.Conversions.charList (Renames.rename ρ bytes) = Term.rename ρ (Lynx.Conversions.charList bytes) := by
  simp only [rename_bytes, Lynx.Conversions.charList, ← list_rename, Term.renameList_eq, List.map_map]
  congr 1

public theorem _root_.Erlang.erlang.«atom_to_list/1».equivariant (ρ : Renaming) (atom : Term) :
    XRel ρ (Erlang.erlang.«atom_to_list/1» atom) (Erlang.erlang.«atom_to_list/1» (atom.rename ρ)) := by
  cases atom <;> try rfl
  simp only [Term.rename_atom, Erlang.erlang.«atom_to_list/1»]
  refine x_ok ?_
  rw [rename_term, ← list_rename, Term.renameList_eq, List.map_map]
  rfl

/-! The process dictionary, which a renamed process holds renamed. -/

/-- A renamed process dictionary holds the renamed bindings. -/
private theorem pairs_eq (ρ : Renaming) (entries : List (Term × Term)) : ρ.pairs entries = Term.renameEntries ρ entries := by
  simp [Renaming.pairs, Term.renameEntries_eq]

/-- The value a renamed dictionary binds to a renamed key is the renamed value. -/
private theorem findSome?_rename (ρ : Renaming) (key : Term) (entries : List (Term × Term)) :
    (Term.renameEntries ρ entries).findSome? (fun (stored, value) =>
        if Term.equalExact (Term.fuel (key.rename ρ) stored) (key.rename ρ) stored then some value else none) =
      (entries.findSome? fun (stored, value) =>
        if Term.equalExact (Term.fuel key stored) key stored then some value else none).map (Term.rename ρ) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨stored, value⟩ := entry
    simp only [Term.renameEntries_cons, List.findSome?_cons, Term.fuel_rename, Term.equalExact_rename]
    split <;> simp_all

/-- A dictionary's bindings as a list of pairs, renamed. -/
private theorem bindings_rename (ρ : Renaming) (entries : List (Term × Term)) :
    ((Term.renameEntries ρ entries).map fun (key, value) => Term.tuple #[key, value]).foldr Term.cons Term.nil =
      ((entries.map fun (key, value) => Term.tuple #[key, value]).foldr Term.cons Term.nil).rename ρ := by
  rw [foldr_cons_rename, Term.renameList_eq, Term.renameEntries_eq, List.map_map, List.map_map]
  rfl

public theorem _root_.Erlang.erlang.«get/0».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) :
    Rel ρ owner (Erlang.erlang.«get/0» dispatcher) (Erlang.erlang.«get/0» dispatcher) := by
  unfold Erlang.erlang.«get/0»
  refine rel_bind_get fun env _ => rel_ok ?_
  simp [Renaming.envOf, pairs_eq, bindings_rename]

public theorem _root_.Erlang.erlang.«get/1».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (key : Term) :
    Rel ρ owner (Erlang.erlang.«get/1» dispatcher key) (Erlang.erlang.«get/1» dispatcher (key.rename ρ)) := by
  unfold Erlang.erlang.«get/1»
  refine rel_bind_get fun env _ => rel_ok ?_
  simp only [Renaming.envOf, pairs_eq, findSome?_rename]
  cases (env.pdict.findSome? _) <;> rfl

public theorem _root_.Erlang.erlang.«get_keys/0».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) :
    Rel ρ owner (Erlang.erlang.«get_keys/0» dispatcher) (Erlang.erlang.«get_keys/0» dispatcher) := by
  unfold Erlang.erlang.«get_keys/0»
  refine rel_bind_get fun env _ => rel_ok ?_
  simp only [Renaming.envOf, pairs_eq, rename_term, foldr_cons_rename, Term.renameEntries_eq, Term.renameList_eq,
    List.map_map]
  rfl

public theorem _root_.Erlang.erlang.«get_keys/1».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (value : Term) :
    Rel ρ owner (Erlang.erlang.«get_keys/1» dispatcher value)
      (Erlang.erlang.«get_keys/1» dispatcher (value.rename ρ)) := by
  unfold Erlang.erlang.«get_keys/1»
  refine rel_bind_get fun env _ => rel_ok ?_
  simp only [Renaming.envOf, pairs_eq, rename_term, foldr_cons_rename, Term.renameEntries_eq, Term.renameList_eq,
    List.filterMap_map, List.map_filterMap]
  congr 2
  funext entry
  simp only [Function.comp_def, Term.fuel_rename, Term.equalExact_rename]
  split <;> rfl

/-- Setting the renamed environment and returning the renamed value. -/
private theorem rel_set_ok {ρ : Renaming} {owner : PID} {env env' : Environment} {value value' : Term}
    (stored : env' = ρ.envOf owner env) (returned : value' = value.rename ρ) :
    Rel ρ owner (.set env (.ok value)) (.set env' (.ok value')) := by
  subst stored; exact .set _ (rel_ok returned)

public theorem _root_.Erlang.erlang.«put/2».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (key value : Term) :
    Rel ρ owner (Erlang.erlang.«put/2» dispatcher key value)
      (Erlang.erlang.«put/2» dispatcher (key.rename ρ) (value.rename ρ)) := by
  unfold Erlang.erlang.«put/2»
  refine rel_bind_get fun env _ => ?_
  refine rel_set_ok (by simp [Renaming.envOf, pairs_eq, mapPut_rename]) ?_
  simp only [Renaming.envOf, pairs_eq, findSome?_rename]
  cases (env.pdict.findSome? _) <;> rfl

public theorem _root_.Erlang.erlang.«erase/0».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) :
    Rel ρ owner (Erlang.erlang.«erase/0» dispatcher) (Erlang.erlang.«erase/0» dispatcher) := by
  unfold Erlang.erlang.«erase/0»
  refine rel_bind_get fun env _ => ?_
  refine rel_set_ok (by simp [Renaming.envOf, pairs_eq]) ?_
  simp [Renaming.envOf, pairs_eq, bindings_rename]

public theorem _root_.Erlang.erlang.«erase/1».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (key : Term) :
    Rel ρ owner (Erlang.erlang.«erase/1» dispatcher key) (Erlang.erlang.«erase/1» dispatcher (key.rename ρ)) := by
  unfold Erlang.erlang.«erase/1»
  refine rel_bind_get fun env _ => ?_
  refine rel_set_ok (by simp only [Renaming.envOf, pairs_eq, filter_renameEntries]) ?_
  simp only [Renaming.envOf, pairs_eq, findSome?_rename]
  cases (env.pdict.findSome? _) <;> rfl

/-! Lists, maps and processes. -/

/-- Removing the first element equal to a term commutes with renaming. -/
private theorem eraseP_rename (ρ : Renaming) (y : Term) (xs : List Term) :
    (Term.renameList ρ xs).eraseP (fun x => Term.equalExact (Term.fuel x (y.rename ρ)) x (y.rename ρ)) =
      Term.renameList ρ (xs.eraseP fun x => Term.equalExact (Term.fuel x y) x y) := by
  simp only [Term.renameList_eq, List.eraseP_map, Function.comp_def, Term.fuel_rename, Term.equalExact_rename]

/-- Removing renamed elements from a renamed list leaves the renamed rest. -/
private theorem subtract_rename (ρ : Renaming) : ∀ (xs ys : List Term),
    (Term.renameList ρ ys).foldl (fun acc y => acc.eraseP fun x => Term.equalExact (Term.fuel x y) x y)
        (Term.renameList ρ xs) =
      Term.renameList ρ (ys.foldl (fun acc y => acc.eraseP fun x => Term.equalExact (Term.fuel x y) x y) xs)
  | xs, [] => rfl
  | xs, y :: ys => by
    simp only [Term.renameList_cons, List.foldl_cons, eraseP_rename]
    exact subtract_rename ρ _ ys

public theorem _root_.Erlang.erlang.«--/2».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.erlang.«--/2» left right) (Erlang.erlang.«--/2» (left.rename ρ) (right.rename ρ)) := by
  unfold Erlang.erlang.«--/2»
  rw [properList?_rename, properList?_rename]
  cases Term.properList? left <;> cases Term.properList? right <;> try rfl
  exact x_ok (by rw [subtract_rename, rename_term, list_rename])

public theorem _root_.Erlang.maps.«from_keys/2».equivariant (ρ : Renaming) (keys value : Term) :
    XRel ρ (Erlang.maps.«from_keys/2» keys value) (Erlang.maps.«from_keys/2» (keys.rename ρ) (value.rename ρ)) := by
  unfold Erlang.maps.«from_keys/2»
  rw [properList?_rename]
  cases Term.properList? keys with
  | none => rfl
  | some keys =>
    refine x_ok ?_
    have pairs : (Term.renameList ρ keys).map (·, value.rename ρ) = Term.renameEntries ρ (keys.map (·, value)) := by
      simp [Term.renameList_eq, Term.renameEntries_eq]
    simp only [pairs, rename_term, Term.rename_map]
    rw [← mapPutAll_rename]
    rfl

/-- The pairs of a renamed list of 2-tuples are the renamed pairs. -/
private theorem pairList?_rename (ρ : Renaming) : ∀ term : Term,
    Term.pairList? (term.rename ρ) = (Term.pairList? term).map (Term.renameEntries ρ)
  | .nil => rfl
  | .cons (.tuple ⟨[key, value]⟩) tail => by
    simp [Term.pairList?, pairList?_rename ρ tail, Option.map_map, Function.comp_def, Term.renameList_cons]
  | .cons (.tuple ⟨[]⟩) _ | .cons (.tuple ⟨[_]⟩) _ | .cons (.tuple ⟨_ :: _ :: _ :: _⟩) _ => by
    simp [Term.pairList?, Term.renameList_cons]
  | .cons (.reference ..) _ | .cons (.pid _) _ | .cons (.function ..) _ | .cons (.map _) _
  | .cons (.cons ..) _ | .cons (.atom _) _ | .cons (.integer _) _ | .cons (.float _) _
  | .cons (.bitstring ..) _ | .cons .nil _ | .reference .. | .pid _ | .function .. | .tuple _ | .map _
  | .atom _ | .integer _ | .float _ | .bitstring .. => by simp [Term.pairList?]

public theorem _root_.Erlang.maps.«from_list/1».equivariant (ρ : Renaming) (list : Term) :
    XRel ρ (Erlang.maps.«from_list/1» list) (Erlang.maps.«from_list/1» (list.rename ρ)) := by
  unfold Erlang.maps.«from_list/1»
  rw [pairList?_rename]
  cases Term.pairList? list with
  | none => rfl
  | some entries =>
    refine x_ok ?_
    simp only [rename_term, Term.rename_map]
    rw [← mapPutAll_rename]
    rfl

/-- The exceptions `send/3`'s options raise hold no pids or references. -/
private theorem sendOptions_error (ρ : Renaming) (options : List Term) :
    ∀ {exception : Exception}, Term.sendOptions options = .error exception → ρ.exception exception = exception := by
  fun_induction Term.sendOptions options with
  | case1 => intro _ checked; cases checked
  | case2 _ ih | case3 _ ih => exact ih
  | case4 rest ih =>
    intro exception checked
    cases inner : Term.sendOptions rest with
    | ok _ => rw [inner] at checked; cases checked; rfl
    | error e => rw [inner] at checked; cases checked; exact ih inner
  | case5 => intro _ checked; cases checked; rfl

/-- Recording an event, as a server whose law keeps its history does, renamed
with the event. -/
public theorem _root_.Lynx.Term.recordEvent.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (event : Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (Term.recordEvent dispatcher event next) (Term.recordEvent dispatcher (event.rename ρ) next') := by
  unfold Term.recordEvent
  split
  · exact rest
  · refine rel_get fun env _ => ?_
    simp only [Renaming.envOf]
    cases recorded : env.recorded with
    | none => exact rest
    | some term =>
      simp only [Option.map_some]
      cases term with
      | tuple elements =>
        obtain ⟨elements⟩ := elements
        simp only [Term.rename_tuple]
        match elements with
        | [tag, state, history, fresh] =>
          simp only [Term.renameList_cons, Term.renameList_nil]
          by_cases server : tag = .atom "lynx_server"
          · subst server
            exact ResultRenamed.set (ρ := ρ) (owner := owner)
              (related := fun value value' => value' = Renames.rename ρ value)
              { env with recorded := some (.tuple #[.atom "lynx_server", state, history, .cons event fresh]) } rest
          · have renamed : tag.rename ρ ≠ .atom "lynx_server" := fun same =>
              server ((Lynx.Concurrent.Equivariant.rename_eq_atom tag _).1 same)
            split <;> rename_i found
            · simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at found
              exact absurd found.1 server
            · split <;> rename_i found'
              · simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at found'
                exact absurd found'.1 renamed
              · exact rest
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simpa [Term.renameList_cons, Term.renameList_nil] using rest
      | _ => simpa [Term.rename_integer, Term.rename_float, Term.rename_atom, Term.rename_bitstring,
          Term.rename_cons, Term.rename_map, Term.rename_function, Term.rename_pid, Term.rename_reference,
          Term.rename_nil] using rest

public theorem _root_.Erlang.erlang.«send/3».equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (destination message options : Term) :
    Rel ρ owner (Erlang.erlang.«send/3» dispatcher destination message options)
      (Erlang.erlang.«send/3» dispatcher (destination.rename ρ) (message.rename ρ) (options.rename ρ)) := by
  unfold Erlang.erlang.«send/3»
  rw [properList?_rename]
  cases listed : Term.properList? options with
  | none => exact rel_error rfl
  | some options =>
    simp only [Option.map_some, sendOptions_rename]
    cases checked : Term.sendOptions options with
    | error exception => exact rel_error (sendOptions_error ρ options checked).symm
    | ok _ =>
      cases destination with
      | pid pid => exact rel_send rfl rfl (Term.recordEvent.equivariant ρ owner dispatcher _ (rel_ok rfl))
      | reference alias =>
        exact rel_request rfl fun _ => Term.recordEvent.equivariant ρ owner dispatcher _ (rel_ok rfl)
      | _ => exact Term.sendElsewhere.equivariant ρ owner _

public theorem _root_.Erlang.erlang.«spawn_monitor/1».equivariant (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (child : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.erlang.«spawn_monitor/1» dispatcher child)
      (Erlang.erlang.«spawn_monitor/1» dispatcher (child.rename ρ)) := by
  unfold Erlang.erlang.«spawn_monitor/1»
  cases child with
  | function external module name arity captures =>
    cases arity with
    | zero =>
      refine rel_schedule (fun pid => Dispatcher.call.equivariant dispatching pid _ #[]) fun pid => ?_
      refine rel_bind_get fun env fits => ?_
      exact rel_ok (by simp [Renaming.envOf, Renaming.ref, fits.owned])
    | succ => exact rel_error rfl
  | _ => exact rel_error rfl

/-! Spawn options hold no names, so renaming them changes nothing they read. -/

private theorem spawnListOptions_rename (ρ : Renaming) {valid : Term → Bool}
    (renamed : ∀ option, valid (option.rename ρ) = valid option) (reason : String) :
    ∀ options : List Term,
      Term.spawnListOptions valid reason (Term.renameList ρ options) =
        Term.spawnListOptions valid reason options
  | [] => rfl
  | option :: rest => by
    simp only [Term.renameList_cons, Term.spawnListOptions, renamed,
      spawnListOptions_rename ρ renamed reason rest]

private theorem spawnNestedOptions_rename (ρ : Renaming) {valid : Term → Bool}
    (renamed : ∀ option, valid (option.rename ρ) = valid option) (reason : String) (value : Term) :
    Term.spawnNestedOptions valid reason (value.rename ρ) = Term.spawnNestedOptions valid reason value := by
  unfold Term.spawnNestedOptions
  rw [properList?_rename]
  cases Term.properList? value with
  | none => rfl
  | some options =>
    simp only [Option.map_some]
    exact spawnListOptions_rename ρ renamed reason options

private theorem spawnLinkOption_rename (ρ : Renaming) (option : Term) :
    Term.spawnLinkOption (option.rename ρ) = Term.spawnLinkOption option := by
  cases option with
  | atom name => rw [Term.rename_atom]
  | tuple elements => rcases elements with ⟨⟩; simp [Term.spawnLinkOption]
  | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.spawnLinkOption]
  | _ => simp [Term.spawnLinkOption]

private theorem spawnMonitorOption_rename (ρ : Renaming) (option : Term) :
    Term.spawnMonitorOption (option.rename ρ) = Term.spawnMonitorOption option := by
  cases option with
  | atom name => rw [Term.rename_atom]
  | tuple elements =>
    rcases elements with ⟨_ | ⟨first, _ | ⟨second, _ | ⟨third, more⟩⟩⟩⟩
    · rfl
    · simp [Term.spawnMonitorOption, Term.rename_tuple]
    · cases first with
      | atom name =>
        by_cases tag : name = "tag"
        · subst tag; simp [Term.spawnMonitorOption, Term.rename_tuple]
        by_cases alias : name = "alias"
        · subst alias
          cases second with
          | atom mode => simp [Term.rename_tuple]
          | _ => simp [Term.spawnMonitorOption, Term.rename, Term.mapNames, Term.mapNamesList]
        · simp [Term.spawnMonitorOption, Term.rename_tuple, tag, alias]
      | _ => simp [Term.spawnMonitorOption, Term.rename, Term.mapNames, Term.mapNamesList]
    · simp [Term.spawnMonitorOption, Term.rename_tuple]
  | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.spawnMonitorOption]
  | _ => simp [Term.spawnMonitorOption]

private theorem spawnAtomOption_rename (ρ : Renaming) (names : List String) (value : Term) :
    Term.spawnAtomOption names (value.rename ρ) = Term.spawnAtomOption names value := by
  cases value with
  | atom name => rw [Term.rename_atom]
  | tuple elements => rcases elements with ⟨⟩; simp [Term.spawnAtomOption]
  | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.spawnAtomOption]
  | _ => simp [Term.spawnAtomOption]

private theorem spawnSizeOption_rename (ρ : Renaming) (value : Term) :
    Term.spawnSizeOption (value.rename ρ) = Term.spawnSizeOption value := by
  cases value with
  | integer n => rw [Term.rename_integer]
  | tuple elements => rcases elements with ⟨⟩; simp [Term.spawnSizeOption]
  | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.spawnSizeOption]
  | _ => simp [Term.spawnSizeOption]

private theorem spawnTupleOption_rename (ρ : Renaming) (name : String) (value : Term) :
    Term.spawnTupleOption name (value.rename ρ) = Term.spawnTupleOption name value := by
  unfold Term.spawnTupleOption
  split <;> first
    | rfl
    | rw [spawnNestedOptions_rename ρ (spawnLinkOption_rename ρ)]
    | rw [spawnNestedOptions_rename ρ (spawnMonitorOption_rename ρ)]
    | rw [spawnAtomOption_rename]
    | rw [spawnSizeOption_rename]

private theorem spawnOption_rename (ρ : Renaming) (option : Term) :
    Term.spawnOption (option.rename ρ) = Term.spawnOption option := by
  cases option with
  | atom name => rw [Term.rename_atom]
  | tuple elements =>
    rcases elements with ⟨_ | ⟨first, _ | ⟨second, _ | ⟨third, more⟩⟩⟩⟩
    · rfl
    · simp [Term.spawnOption, Term.rename_tuple]
    · cases first with
      | atom name => simp [Term.spawnOption, Term.rename_tuple, spawnTupleOption_rename]
      | _ => simp [Term.spawnOption, Term.rename, Term.mapNames, Term.mapNamesList]
    · simp [Term.spawnOption, Term.rename_tuple]
  | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.spawnOption]
  | _ => simp [Term.spawnOption]

private theorem spawnOptions_rename (ρ : Renaming) : ∀ options : List Term,
    Term.spawnOptions (Term.renameList ρ options) = Term.spawnOptions options
  | [] => rfl
  | option :: rest => by
    simp only [Term.renameList_cons, Term.spawnOptions, spawnOption_rename, spawnOptions_rename ρ rest]

private theorem spawnable_rename (ρ : Renaming) (child : Term) :
    Term.spawnable (child.rename ρ) = Term.spawnable child := by
  cases child with
  | tuple elements =>
    rcases elements with ⟨_ | ⟨first, _ | ⟨second, _ | ⟨third, more⟩⟩⟩⟩
    · rfl
    · simp [Term.spawnable, Term.rename_tuple]
    · cases first <;> cases second <;>
        simp [Term.spawnable, Term.rename, Term.mapNames, Term.mapNamesList]
    · simp [Term.spawnable, Term.rename_tuple]
  | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.spawnable]
  | _ => simp [Term.spawnable]

public theorem _root_.Erlang.erlang.«spawn_opt/2».equivariant (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (child options : Term) (dispatching : dispatcher.Equivariant ρ) :
    Rel ρ owner (Erlang.erlang.«spawn_opt/2» dispatcher child options)
      (Erlang.erlang.«spawn_opt/2» dispatcher (child.rename ρ) (options.rename ρ)) := by
  have parsed : (Term.properList? (options.rename ρ)).map Term.spawnOptions =
      (Term.properList? options).map Term.spawnOptions := by
    rw [properList?_rename]
    cases Term.properList? options <;> simp [spawnOptions_rename]
  unfold Erlang.erlang.«spawn_opt/2»
  rw [spawnable_rename, parsed]
  by_cases spawnable : Term.spawnable child
  · simp only [spawnable, ↓reduceIte]
    generalize (Term.properList? options).map Term.spawnOptions = spawned
    rcases spawned with _ | ⟨(_ | _) | spawn⟩
    · exact rel_error rfl
    · exact rel_error rfl
    · exact rel_error rfl
    · refine rel_schedule (fun pid => Dispatcher.call.equivariant dispatching pid _ #[]) fun pid => ?_
      cases monitoring : spawn.monitor
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact rel_ok (by simp)
      · simp only [↓reduceIte]
        refine rel_bind_get fun env fits => ?_
        exact rel_ok (by simp [Renaming.envOf, Renaming.ref, fits.owned])
  · simp only [spawnable]
    exact rel_error rfl

/-- The errors decoding an atom name raises hold no names. -/
private theorem utf8AtomChars_raises (ρ : Renaming) :
    ∀ (fuel count : Nat) (bytes : List UInt8) (e : Exception),
      Lynx.Conversions.utf8AtomChars fuel count bytes = .error e → ρ.exception e = e
  | _, _, [], e, raised => by simp [Lynx.Conversions.utf8AtomChars] at raised
  | 0, _, _ :: _, e, raised => by
    simp only [Lynx.Conversions.utf8AtomChars, Except.error.injEq] at raised
    subst raised; rfl
  | fuel + 1, count, byte :: rest, e, raised => by
    simp only [Lynx.Conversions.utf8AtomChars] at raised
    cases decoded : Lynx.Conversions.utf8Char (byte :: rest) with
    | none => rw [decoded] at raised; cases raised; rfl
    | some pair =>
      obtain ⟨char, after⟩ := pair
      rw [decoded] at raised
      dsimp only at raised
      split at raised
      · cases raised; rfl
      · cases chars : Lynx.Conversions.utf8AtomChars fuel (count + 1) after with
        | ok _ => rw [chars] at raised; cases raised
        | error e' =>
          rw [chars] at raised
          cases raised
          exact utf8AtomChars_raises ρ fuel (count + 1) after _ chars

public theorem _root_.Erlang.erlang.«binary_to_atom/2».equivariant (ρ : Renaming) (binary encoding : Term) :
    XRel ρ (Erlang.erlang.«binary_to_atom/2» binary encoding)
      (Erlang.erlang.«binary_to_atom/2» (binary.rename ρ) (encoding.rename ρ)) := by
  -- Only a binary and an atom decode, and anything else raises badarg on both sides.
  cases binary with
  | bitstring bytes last valid =>
    cases encoding with
    | atom name =>
      simp only [Term.rename_bitstring, Term.rename_atom]
      unfold Erlang.erlang.«binary_to_atom/2»
      split <;> (try split) <;> try rfl
      all_goals
        cases chars : Lynx.Conversions.utf8AtomChars _ 0 _ with
        | ok _ => rfl
        | error e => exact congrArg Except.error (utf8AtomChars_raises ρ _ _ _ _ chars).symm
    | _ => cases last using Fin.cases <;> rfl
  | _ => rfl

/-- The elements of a set: its enumeration is read only to check that every
value is `[]`, which renaming keeps. -/
public theorem _root_.Lynx.Sets.elements?.equivariant (ρ : Renaming) (set : Term) :
    Lynx.Sets.elements? (set.rename ρ) = Renames.rename ρ (Lynx.Sets.elements? set) := by
  cases set with
  | map entries =>
    simp only [Term.rename_map, Lynx.Sets.elements?]
    rw [all_mapEntries_rename entries (p := fun entry => entry.2 matches .nil) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ value => by cases value <;> rfl)]
    -- The two conditions are the same predicate, written apart.
    split <;> split <;> first | rfl | next held unheld => exact absurd held unheld | next unheld held => exact absurd held unheld
  | _ => rfl

public theorem _root_.Erlang.sets.«is_subset/2».equivariant (ρ : Renaming) (left right : Term) :
    XRel ρ (Erlang.sets.«is_subset/2» left right)
      (Erlang.sets.«is_subset/2» (left.rename ρ) (right.rename ρ)) := by
  cases left with
  | map l =>
    cases right with
    | map r =>
      simp only [Term.rename_map, Erlang.sets.«is_subset/2»]
      rw [all_mapEntries_rename l (p := fun entry => (Term.mapLookup r entry.1).isSome)
        (fun _ _ _ same => by simp only [Term.mapLookup_congr same])
        (fun _ _ _ same => by simp only [Term.mapLookup_congr same])
        (fun key _ => by simp only [mapLookup_rename, Option.isSome_map])]
      split <;> rfl
    | _ => rfl
  | _ => cases right <;> rfl

/-- The options of `binary:split/3`, renamed by the scope they hold. -/
@[reducible] public instance : Lynx.Concurrent.Equivariant.Renames Lynx.Binary.SplitOptions :=
  ⟨fun ρ options => { options with scope := options.scope.map (Lynx.Term.rename ρ) }⟩

@[simp] public theorem rename_splitOptions (ρ : Lynx.Concurrent.Kernel.Renaming) (options : Lynx.Binary.SplitOptions) :
    Lynx.Concurrent.Equivariant.Renames.rename ρ options =
      { options with scope := options.scope.map (Lynx.Term.rename ρ) } := rfl

/-- A list of binaries, as `binary:split/3` returns, holds no names. -/
@[simp] public theorem rename_binaries (ρ : Lynx.Concurrent.Kernel.Renaming) :
    ∀ parts : List (List UInt8),
      (Lynx.Term.list (parts.map Lynx.Binary.binary)).rename ρ = Lynx.Term.list (parts.map Lynx.Binary.binary)
  | [] => rfl
  | part :: rest => by
    simp only [List.map_cons, Lynx.Term.list, Lynx.Term.rename_cons, rename_binaries ρ rest]
    rfl

/-- The definitions the functions translated code calls, or the concurrency
model's checks, reach whose bodies are hidden, so the kernel cannot evaluate
them:

* The orders of pids, references and functions, the enumeration of maps, and
  the identity hash of pids and references, opaque on purpose: only laws
  checked in compiled code (`trust: :native`) check code that observes them.
* Float arithmetic, and parsing decimals to floats, by the IEEE binary64
  model, `@[no_expose]` (`Lynx.Term.FiniteFloat`): exposed, checking proofs
  about floats unfolds the model until the kernel recurses too deep.
* Definitions of Lean's: the instances of String's order package are reached
  through its fields, but comparing strings does not use them.
* The hashes of memoization, which the kernel never computes, as it compares
  the configurations it stored by their content. -/
public meta def unexposed : Array Lean.Name :=
  #[`Lynx.Term.Compare.pidOrder, `Lynx.Term.Compare.referenceOrder, `Lynx.Term.Compare.functionOrder,
    `Lynx.Term.mapEnumeration, `Lynx.Hashing.hashIdentity,
    -- Float arithmetic.
    `Lynx.Term.FiniteFloat.add, `Lynx.Term.FiniteFloat.sub, `Lynx.Term.FiniteFloat.mul, `Lynx.Term.FiniteFloat.div,
    `Lynx.Term.FiniteFloat.sqrt, `Lynx.Term.FiniteFloat.ofScientific,
    -- Lean's.
    `Min.leftLeaningOfLE, `Max.leftLeaningOfLE, `ByteArray.decidableLT,
    -- Memoization.
    `mixHash, `Lynx.Term.hashTerm, `Lynx.Concurrent.Kernel.instHashableInput.hash,
    `Lynx.Concurrent.Kernel.instHashableStateKey.hash, `Lynx.Concurrent.Kernel.instHashableException.hash]

/-! The rest of the functions translated code calls, proven from their
definitions, but for the servers' (`Lynx.Equivariant.Servers`). -/

lynx_internal_equivariant_remaining later Elixir.GenServer Erlang.gen_server Elixir.Lynx.Client

end Lynx.Equivariance.Builtins
