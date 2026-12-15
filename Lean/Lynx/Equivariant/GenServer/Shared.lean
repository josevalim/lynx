module

public import Lynx.Servers.GenServer
public import Lynx.Equivariant.Builtins

public section

/-! Equivariance of the `GenServer` primitives shared by both `GenServer` and
`GenStatem` (collectors, history recording, invariant checking, replies,
`proc_lib` startup helpers, and timer option parsing). Keeping them in their
own module lets Lake build `Lynx.Equivariant.GenServer` and
`Lynx.Equivariant.GenStatem` in parallel. -/

namespace Lynx.Servers.GenServer

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

/-- A collector whose argument the renaming keeps, as a law's server's
(`Server.Fixed`), and whose callbacks, run on renamed arguments, events and
histories, take the renamed steps. -/
@[expose] def Collector.Equivariant (ρ : Renaming) (collector : Collector) : Prop :=
  collector.argument.rename ρ = collector.argument ∧
  (∀ init, collector.«init/1» = some init → ∀ owner argument,
    Rel ρ owner (init argument) (init (argument.rename ρ))) ∧
  (∀ collect, collector.«collect/2» = some collect → ∀ owner event history,
    Rel ρ owner (collect event history) (collect (event.rename ρ) (history.rename ρ)))

/-- Callbacks of a server related to themselves by a renaming. -/
@[expose] def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
  (∀ init, callbacks.«init/1» = some init → ∀ owner argument,
    Rel ρ owner (init argument) (init (argument.rename ρ))) ∧
  (∀ handle, callbacks.«handle_call/3» = some handle → ∀ owner request caller state,
    Rel ρ owner (handle request caller state) (handle (request.rename ρ) (caller.rename ρ) (state.rename ρ))) ∧
  (∀ handle, callbacks.«handle_cast/2» = some handle → ∀ owner request state,
    Rel ρ owner (handle request state) (handle (request.rename ρ) (state.rename ρ))) ∧
  (∀ handle, callbacks.«handle_info/2» = some handle → ∀ owner message state,
    Rel ρ owner (handle message state) (handle (message.rename ρ) (state.rename ρ))) ∧
  (∀ handle, callbacks.«handle_continue/2» = some handle → ∀ owner continuation state,
    Rel ρ owner (handle continuation state) (handle (continuation.rename ρ) (state.rename ρ))) ∧
  (∀ terminate, callbacks.«terminate/2» = some terminate → ∀ owner reason state,
    Rel ρ owner (terminate reason state) (terminate (reason.rename ρ) (state.rename ρ))) ∧
  (∀ invariant, callbacks.invariant = some invariant → ∀ owner state history,
    Rel ρ owner (invariant state history) (invariant (state.rename ρ) (history.rename ρ))) ∧
  (∀ settles, callbacks.settles = some settles → ∀ owner state history,
    Rel ρ owner (settles state history) (settles (state.rename ρ) (history.rename ρ))) ∧
  (∀ recurs ∈ callbacks.recurs, ∀ owner state history,
    Rel ρ owner (recurs state history) (recurs (state.rename ρ) (history.rename ρ))) ∧
  (∀ collector, callbacks.collector = some collector → collector.Equivariant ρ)

/-- Callbacks stay equivariant with another collector that is. -/
theorem Callbacks.Equivariant.collected {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (publishes histories : Bool) {collector : Option Collector}
    (collected : ∀ found, collector = some found → found.Equivariant ρ) :
    ({ callbacks with publishes, histories, collector } : Callbacks).Equivariant ρ :=
  ⟨equivariant.1, equivariant.2.1, equivariant.2.2.1, equivariant.2.2.2.1, equivariant.2.2.2.2.1,
    equivariant.2.2.2.2.2.1, equivariant.2.2.2.2.2.2.1, equivariant.2.2.2.2.2.2.2.1,
    equivariant.2.2.2.2.2.2.2.2.1, collected⟩

theorem observed.equivariant {ρ : Renaming} (callbacks : Callbacks) (owner : PID) (state : Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (observed callbacks state next) (observed callbacks (state.rename ρ) next') := by
  unfold observed
  split
  · exact rel_request rfl fun _ => rest
  · exact rest

theorem checked.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state history : Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (checked callbacks state history next) (checked callbacks (state.rename ρ) (history.rename ρ) next') := by
  unfold checked
  cases found : callbacks.invariant with
  | none => exact rest
  | some invariant =>
    refine rel_bind (equivariant.2.2.2.2.2.2.1 invariant found owner state history) fun value => ?_
    simp only [rename_term]
    cases value with
    | atom name =>
      simp only [Term.rename_atom]
      by_cases verdict : name = "true"
      · subst verdict; exact rest
      split <;> rename_i same
      · cases same; exact absurd rfl verdict
      · exact rel_error (by simp [Renaming.exception])
    | _ => exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])

/-- A record's history and fresh replies, renamed with it. -/
theorem historyOf_rename (ρ : Renaming) : ∀ recorded : Option Term,
    historyOf (recorded.map (Term.rename ρ)) = ((historyOf recorded).1.rename ρ, (historyOf recorded).2.rename ρ)
  | some (.tuple ⟨[_, _, _, _]⟩) => by
    simp [historyOf, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | some (.tuple ⟨[]⟩) | some (.tuple ⟨[_]⟩) | some (.tuple ⟨[_, _]⟩) | some (.tuple ⟨[_, _, _]⟩)
  | some (.tuple ⟨_ :: _ :: _ :: _ :: _ :: _⟩) => by
    simp [historyOf, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_nil]
  | none | some (.integer _) | some (.float _) | some (.atom _) | some (.bitstring ..) | some .nil
  | some (.cons ..) | some (.map _) | some (.function ..) | some (.pid _) | some (.reference _) => by
    simp [historyOf, Term.rename_integer, Term.rename_float, Term.rename_atom, Term.rename_bitstring,
      Term.rename_cons, Term.rename_map, Term.rename_function, Term.rename_pid, Term.rename_reference,
      Term.rename_nil]

theorem initialHistory.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) : Rel ρ owner (initialHistory callbacks) (initialHistory callbacks) := by
  unfold initialHistory
  cases found : callbacks.collector with
  | none => exact rel_ok rfl
  | some collector =>
    dsimp only
    unfold callback
    cases init : collector.«init/1» with
    | none => exact rel_error (by simp [Renaming.exception, Term.rename_atom])
    | some init' =>
      obtain ⟨fixed, inits, -⟩ := equivariant.2.2.2.2.2.2.2.2.2 collector found
      have related := inits init' init owner collector.argument
      rwa [fixed] at related

theorem collect.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (history event : Term) :
    Rel ρ owner (collect callbacks history event) (collect callbacks (history.rename ρ) (event.rename ρ)) := by
  unfold collect
  cases found : callbacks.collector with
  | none => exact rel_ok (by simp [Term.rename_cons])
  | some collector =>
    dsimp only
    unfold callback
    cases collect : collector.«collect/2» with
    | none => exact rel_error (by simp [Renaming.exception, Term.rename_atom])
    | some collect' => exact (equivariant.2.2.2.2.2.2.2.2.2 collector found).2.2 collect' collect owner event history

theorem collectFresh.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) : ∀ history fresh : Term,
    Rel ρ owner (collectFresh callbacks history fresh) (collectFresh callbacks (history.rename ρ) (fresh.rename ρ))
  | history, .cons reply rest => by
    simp only [Term.rename_cons, collectFresh]
    exact rel_bind (collectFresh.equivariant equivariant owner history rest) fun collected =>
      collect.equivariant equivariant owner collected reply
  | history, .nil | history, .integer _ | history, .float _ | history, .atom _ | history, .bitstring ..
  | history, .tuple _ | history, .map _ | history, .function .. | history, .pid _ | history, .reference _ => by
    simp only [Term.rename_integer, Term.rename_float, Term.rename_atom, Term.rename_bitstring,
      Term.rename_tuple, Term.rename_map, Term.rename_function, Term.rename_pid, Term.rename_reference,
      Term.rename_nil, collectFresh]
    exact rel_ok rfl

theorem holds.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) (event : Option Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (holds callbacks state event next)
      (holds callbacks (state.rename ρ) (event.map (Term.rename ρ)) next') := by
  unfold holds
  split
  · refine rel_get fun env _ => ?_
    simp only [Renaming.envOf, historyOf_rename]
    generalize historyOf env.recorded = found
    obtain ⟨history, fresh⟩ := found
    dsimp only
    have finish : ∀ {collected collected' : Result}, Rel ρ owner collected collected' →
        Rel ρ owner (do
            let history ← collected
            let history ← collectFresh callbacks history fresh
            checked callbacks state history (.set { env with recorded := some (serverRecord state history .nil) } next))
          (do
            let history ← collected'
            let history ← collectFresh callbacks history (fresh.rename ρ)
            checked callbacks (state.rename ρ) history
              (.set { ρ.envOf owner env with recorded := some (serverRecord (state.rename ρ) history .nil) } next')) :=
      fun first =>
        rel_bind first fun collected => rel_bind (collectFresh.equivariant equivariant owner collected fresh)
          fun history => checked.equivariant equivariant owner state history
            (ResultRenamed.set (ρ := ρ) (owner := owner) (related := fun value value' => value' = Renames.rename ρ value)
              { env with recorded := some (serverRecord state history .nil) } rest)
    cases event with
    | none => exact finish (initialHistory.equivariant equivariant owner)
    | some event => exact finish (collect.equivariant equivariant owner history event)
  · exact checked.equivariant equivariant owner state .nil (observed.equivariant (ρ := ρ) callbacks owner state rest)

@[simp] theorem list_rename (ρ : Renaming) : ∀ terms : List Term, list (Term.renameList ρ terms) = (list terms).rename ρ
  | [] => rfl
  | term :: rest => by simp [list, Term.renameList_cons, Term.rename_cons] at *; exact list_rename ρ rest

theorem list.equivariant (ρ : Renaming) (terms : List Term) :
    TRel ρ (list terms) (list (Term.renameList ρ terms)) := list_rename ρ terms

theorem reply.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ)
    (starter : PID) (tag : Term) (kind : String) (value : Term) :
    Rel ρ owner (reply dispatcher starter tag kind value)
      (reply dispatcher (ρ.name starter) (tag.rename ρ) kind (value.rename ρ)) := by
  lynx_injected_equivariant

theorem flushExit.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (child : PID) :
    Rel ρ owner (flushExit dispatcher child) (flushExit dispatcher (ρ.name child)) := by
  lynx_injected_equivariant

theorem awaitDown.equivariant (ρ : Renaming) (owner : PID) (monitor child : PID) :
    Rel ρ owner (awaitDown monitor child) (awaitDown (ρ.ref monitor) (ρ.name child)) := by
  lynx_injected_equivariant

theorem ancestors.equivariant (ρ : Renaming) (pdict : List (Term × Term)) :
    TRel ρ (ancestors pdict) (ancestors (Term.renameEntries ρ pdict)) := by
  lynx_injected_equivariant

/-- A server's answer to its starter, renamed. -/
@[expose, reducible] def Started.rename (ρ : Renaming) : Started → Started
  | .ack value => .ack (value.rename ρ)
  | .nack value => .nack (value.rename ρ)
  | .down reason => .down (reason.rename ρ)

@[reducible] instance : Renames Started := ⟨Started.rename⟩

theorem respond.respondAlias.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (alias : List Nat) (tag reply : Term) :
    Rel ρ owner (respond.respondAlias dispatcher alias tag reply)
      (respond.respondAlias dispatcher (ρ.ref alias) (tag.rename ρ) (reply.rename ρ)) := by
  lynx_injected_equivariant

theorem absolute_rename (ρ : Renaming) : ∀ (current : Bool) (options : Term),
    absolute current (options.rename ρ) = absolute current options
  | _, .nil => rfl
  | current, .cons head rest => by
    have ih := fun current => absolute_rename ρ current rest
    rw [Term.rename_cons]
    cases head with
    | tuple elements =>
      rcases elements with ⟨_ | ⟨first, _ | ⟨second, _ | ⟨third, more⟩⟩⟩⟩
      · rfl
      · simp [absolute, Term.rename_tuple]
      · cases first with
        | atom name =>
          by_cases abs : name = "abs"
          · subst abs
            cases second with
            | atom value =>
              by_cases yes : value = "true"
              · subst yes; simp [absolute, Term.rename_tuple, ih]
              by_cases no : value = "false"
              · subst no; simp [absolute, Term.rename_tuple, ih]
              simp [absolute, Term.rename_tuple, yes, no]
            | _ => simp [absolute, Term.rename, Term.mapNames, Term.mapNamesList]
          · simp [absolute, Term.rename_tuple, abs]
        | _ => simp [absolute, Term.rename, Term.mapNames, Term.mapNamesList]
      · simp [absolute, Term.rename_tuple]
    | _ => simp [absolute, Term.rename, Term.mapNames]
  | _, .integer _ | _, .float _ | _, .atom _ | _, .reference _ | _, .function .. | _, .pid _
  | _, .tuple _ | _, .map _ | _, .bitstring .. => by simp [absolute, Term.rename, Term.mapNames]

theorem respond.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (caller reply : Term) :
    Rel ρ owner (respond dispatcher caller reply) (respond dispatcher (caller.rename ρ) (reply.rename ρ)) := by
  lynx_injected_equivariant

theorem respondRecorded.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (caller reply : Term) :
    Rel ρ owner (respondRecorded dispatcher caller reply)
      (respondRecorded dispatcher (caller.rename ρ) (reply.rename ρ)) := by
  unfold respondRecorded
  split
  · exact respond.equivariant ρ owner dispatcher dispatching caller reply
  · refine rel_get fun env _ => ?_
    have responds := respond.equivariant ρ owner dispatcher dispatching caller reply
    simp only [Renaming.envOf]
    cases recorded : env.recorded with
    | none => exact responds
    | some term =>
      simp only [Option.map_some]
      cases term with
      | tuple elements =>
        obtain ⟨elements⟩ := elements
        simp only [Term.rename_tuple]
        match elements with
        | [tag, state, history, fresh] =>
          simp only [Term.renameList_cons, Term.renameList_nil]
          have set := ResultRenamed.set (ρ := ρ) (owner := owner)
            (related := fun value value' => value' = Renames.rename ρ value)
            { env with recorded := some (serverRecord state history
                (.cons (.tuple #[.atom "reply", caller, reply]) fresh)) } responds
          exact set
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simpa [Term.renameList_cons, Term.renameList_nil] using responds
      | _ => simpa [Term.rename_integer, Term.rename_float, Term.rename_atom, Term.rename_bitstring,
          Term.rename_cons, Term.rename_map, Term.rename_function, Term.rename_pid, Term.rename_reference,
          Term.rename_nil] using responds

/-- The event of a message from a renamed sender is the renamed event. -/
@[simp] theorem received.equivariant (ρ : Renaming) (sender : Sender) (message : Term) (tag : String)
    (payload : Term) :
    received (ρ.sender sender) (message.rename ρ) tag (payload.rename ρ) =
      (received sender message tag payload).rename ρ := by
  cases sender <;> rfl

@[simp] theorem castEvent.equivariant (ρ : Renaming) (sender : Sender) (request : Term) :
    castEvent (ρ.sender sender) (request.rename ρ) = (castEvent sender request).rename ρ := by
  cases sender <;> rfl

theorem verdicts.equivariant {ρ : Renaming} {owner : PID} (state history : Term) :
    ∀ {predicates : List (Term → Term → Result)},
    (∀ predicate ∈ predicates, ∀ owner state history,
      Rel ρ owner (predicate state history) (predicate (state.rename ρ) (history.rename ρ))) →
    ∀ {next next' : List Term → Result}, (∀ again, Rel ρ owner (next again) (next' (again.map (Term.rename ρ)))) →
    Rel ρ owner (verdicts state history predicates next)
      (verdicts (state.rename ρ) (history.rename ρ) predicates next')
  | [], _, _, _, rest => rest []
  | predicate :: _, related, _, _, rest =>
    rel_bind (related predicate List.mem_cons_self owner state history) fun verdict =>
      verdicts.equivariant state history (fun other inside => related other (List.mem_cons_of_mem _ inside))
        fun again => rest (verdict :: again)

end Lynx.Servers.GenServer

end
