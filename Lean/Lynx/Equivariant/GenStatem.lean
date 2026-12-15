module

public import Lynx.Servers.GenStatem
public import Lynx.Equivariant.GenServer.Shared

public section

/-! Equivariance of `Lynx.Servers.GenStatem`: renaming instances for its loop,
event, timer, and phase structures, `Callbacks.Equivariant`, client helper
lemmas, and full equivariance up through `GenStatem.server.equivariant` and
`GenStatem.start.equivariant`. -/

namespace Lynx.Servers.GenStatem

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

private theorem withHistories {ρ : Renaming} {dispatcher : Dispatcher}
    (equivariant : dispatcher.Equivariant ρ) (histories : Bool) :
    ({ dispatcher with histories } : Dispatcher).Equivariant ρ := by
  cases equivariant with
  | intro pure call resolve inner => exact .intro pure call resolve inner

/-! ### Renaming `gen_statem` structures -/

/-- A `gen_statem` server record renamed: its module and the processes it knows. -/
@[expose, reducible] def Server.rename (ρ : Renaming) (server : Server) : Server :=
  ⟨server.module.rename ρ, server.callbacks, ρ.name server.parent, ρ.name server.self, server.stateEnter⟩

@[simp] theorem Server.rename_module (ρ : Renaming) (server : Server) :
    (Server.rename ρ server).module = server.module.rename ρ := rfl

@[simp] theorem Server.rename_callbacks (ρ : Renaming) (server : Server) :
    (Server.rename ρ server).callbacks = server.callbacks := rfl

@[simp] theorem Server.rename_parent (ρ : Renaming) (server : Server) :
    (Server.rename ρ server).parent = ρ.name server.parent := rfl

@[simp] theorem Server.rename_self (ρ : Renaming) (server : Server) :
    (Server.rename ρ server).self = ρ.name server.self := rfl

@[simp] theorem Server.rename_stateEnter (ρ : Renaming) (server : Server) :
    (Server.rename ρ server).stateEnter = server.stateEnter := rfl

/-- A queued `gen_statem` event, renamed. -/
@[expose, reducible] def Event.rename (ρ : Renaming) (event : Event) : Event :=
  ⟨event.type.rename ρ, event.content.rename ρ, ρ.sender event.sender⟩

@[reducible] instance : Renames Event := ⟨Event.rename⟩
@[reducible] instance : Renames (List Event) := ⟨fun ρ events => events.map (Event.rename ρ)⟩

@[simp] theorem Event.rename_type (ρ : Renaming) (event : Event) :
    (Event.rename ρ event).type = event.type.rename ρ := rfl

@[simp] theorem Event.rename_content (ρ : Renaming) (event : Event) :
    (Event.rename ρ event).content = event.content.rename ρ := rfl

@[simp] theorem Event.rename_sender (ρ : Renaming) (event : Event) :
    (Event.rename ρ event).sender = ρ.sender event.sender := rfl

/-- An active timer entry, renamed. -/
@[expose, reducible] def ActiveTimer.rename (ρ : Renaming) (timer : ActiveTimer) : ActiveTimer :=
  ⟨timer.kind.rename ρ, ρ.ref timer.ref, timer.message.rename ρ, timer.isZero⟩

@[reducible] instance : Renames ActiveTimer := ⟨ActiveTimer.rename⟩
@[reducible] instance : Renames (List ActiveTimer) := ⟨fun ρ timers => timers.map (ActiveTimer.rename ρ)⟩

@[simp] theorem ActiveTimer.rename_kind (ρ : Renaming) (timer : ActiveTimer) :
    (ActiveTimer.rename ρ timer).kind = timer.kind.rename ρ := rfl

@[simp] theorem ActiveTimer.rename_ref (ρ : Renaming) (timer : ActiveTimer) :
    (ActiveTimer.rename ρ timer).ref = ρ.ref timer.ref := rfl

@[simp] theorem ActiveTimer.rename_message (ρ : Renaming) (timer : ActiveTimer) :
    (ActiveTimer.rename ρ timer).message = timer.message.rename ρ := rfl

@[simp] theorem ActiveTimer.rename_isZero (ρ : Renaming) (timer : ActiveTimer) :
    (ActiveTimer.rename ρ timer).isZero = timer.isZero := rfl

/-- A zero-duration timer queue entry, renamed. -/
@[expose, reducible] def ZeroEntry.rename (ρ : Renaming) (entry : ZeroEntry) : ZeroEntry :=
  ⟨entry.kind.rename ρ, ρ.ref entry.ref⟩

@[reducible] instance : Renames ZeroEntry := ⟨ZeroEntry.rename⟩
@[reducible] instance : Renames (List ZeroEntry) := ⟨fun ρ entries => entries.map (ZeroEntry.rename ρ)⟩

@[simp] theorem ZeroEntry.rename_kind (ρ : Renaming) (entry : ZeroEntry) :
    (ZeroEntry.rename ρ entry).kind = entry.kind.rename ρ := rfl

@[simp] theorem ZeroEntry.rename_ref (ρ : Renaming) (entry : ZeroEntry) :
    (ZeroEntry.rename ρ entry).ref = ρ.ref entry.ref := rfl

/-- A parsed timeout specification, renamed. -/
@[expose, reducible] def TimeoutSpec.rename (ρ : Renaming) : TimeoutSpec → TimeoutSpec
  | .cancel => .cancel
  | .update message => .update (message.rename ρ)
  | .relative duration message => .relative duration (message.rename ρ)
  | .absolute duration message => .absolute duration (message.rename ρ)

@[reducible] instance : Renames TimeoutSpec := ⟨TimeoutSpec.rename⟩

/-- A timeout action, renamed. -/
@[expose, reducible] def TimeoutAction.rename (ρ : Renaming) (action : TimeoutAction) : TimeoutAction :=
  ⟨action.kind.rename ρ, action.spec.rename ρ⟩

@[reducible] instance : Renames TimeoutAction := ⟨TimeoutAction.rename⟩
@[reducible] instance : Renames (List TimeoutAction) := ⟨fun ρ actions => actions.map (TimeoutAction.rename ρ)⟩

@[simp] theorem TimeoutAction.rename_kind (ρ : Renaming) (action : TimeoutAction) :
    (TimeoutAction.rename ρ action).kind = action.kind.rename ρ := rfl

@[simp] theorem TimeoutAction.rename_spec (ρ : Renaming) (action : TimeoutAction) :
    (TimeoutAction.rename ρ action).spec = action.spec.rename ρ := rfl

@[reducible] instance : Renames CallbackMode := ⟨fun _ mode => mode⟩

/-- A `gen_statem` loop phase, renamed. -/
@[expose, reducible] def Phase.rename (ρ : Renaming) : Phase → Phase
  | .ready queue postponed timers t0q cancelled =>
    .ready (queue.map (Event.rename ρ)) (postponed.map (Event.rename ρ))
      (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref)
  | .entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled =>
    .entering (prevState.rename ρ) (prevData.rename ρ) (current.rename ρ)
      (restEvents.map (Event.rename ρ)) (nextEventsR.map (Event.rename ρ))
      (timeoutsR.map (TimeoutAction.rename ρ)) postpone (postponed.map (Event.rename ρ))
      (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref)

@[reducible] instance : Renames Phase := ⟨Phase.rename⟩

/-! ### Equivariant `gen_statem` callbacks -/

/-- Callbacks of a `gen_statem` server related to themselves by a renaming. -/
@[expose] def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
  (∀ mode, callbacks.«callback_mode/0» = some mode → ∀ owner, Rel ρ owner mode mode) ∧
  (∀ init, callbacks.«init/1» = some init → ∀ owner argument,
    Rel ρ owner (init argument) (init (argument.rename ρ))) ∧
  (∀ handle, callbacks.«handle_event/4» = some handle → ∀ owner type content state data,
    Rel ρ owner (handle type content state data)
      (handle (type.rename ρ) (content.rename ρ) (state.rename ρ) (data.rename ρ))) ∧
  (∀ terminate, callbacks.«terminate/3» = some terminate → ∀ owner reason state data,
    Rel ρ owner (terminate reason state data)
      (terminate (reason.rename ρ) (state.rename ρ) (data.rename ρ))) ∧
  (∀ invariant, callbacks.invariant = some invariant → ∀ owner state history,
    Rel ρ owner (invariant state history) (invariant (state.rename ρ) (history.rename ρ))) ∧
  (∀ settles, callbacks.settles = some settles → ∀ owner state history,
    Rel ρ owner (settles state history) (settles (state.rename ρ) (history.rename ρ))) ∧
  (∀ recurs ∈ callbacks.recurs, ∀ owner state history,
    Rel ρ owner (recurs state history) (recurs (state.rename ρ) (history.rename ρ))) ∧
  (∀ collector, callbacks.collector = some collector → collector.Equivariant ρ)

/-- Callbacks stay equivariant with another collector that is. -/
theorem Callbacks.Equivariant.collected {ρ : Renaming} {callbacks : Callbacks}
    (equivariant : callbacks.Equivariant ρ) (publishes histories : Bool)
    {collector : Option GenServer.Collector}
    (collected : ∀ found, collector = some found → found.Equivariant ρ) :
    ({ callbacks with publishes, histories, collector } : Callbacks).Equivariant ρ :=
  ⟨equivariant.1, equivariant.2.1, equivariant.2.2.1, equivariant.2.2.2.1,
    equivariant.2.2.2.2.1, equivariant.2.2.2.2.2.1, equivariant.2.2.2.2.2.2.1, collected⟩

/-- The `GenServer.Callbacks` view of an equivariant `GenStatem.Callbacks`'s
instrumentation fields is equivariant. -/
theorem Callbacks.Equivariant.instrumentation {ρ : Renaming} {callbacks : Callbacks}
    (equivariant : callbacks.Equivariant ρ) :
    callbacks.instrumentation.Equivariant ρ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, equivariant.2.2.2.2.1, equivariant.2.2.2.2.2.1,
    equivariant.2.2.2.2.2.2.1, equivariant.2.2.2.2.2.2.2⟩ <;>
  (intro _ found; cases found)

theorem holds.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state data : Term) (event : Option Term) {next next' : Result}
    (rest : Rel ρ owner next next') :
    Rel ρ owner (holds callbacks state data event next)
      (holds callbacks (state.rename ρ) (data.rename ρ) (event.map (Term.rename ρ)) next') := by
  unfold holds
  simpa [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using
    GenServer.holds.equivariant equivariant.instrumentation owner (.tuple #[state, data]) event rest

/-! ### Encoding and decoding loop phases -/

@[simp] theorem senderToTerm.equivariant (ρ : Renaming) (sender : Sender) :
    senderToTerm (ρ.sender sender) = (senderToTerm sender).rename ρ := by
  cases sender <;> rfl

theorem senderOfTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (senderOfTerm term) (senderOfTerm (term.rename ρ)) := by
  lynx_injected_equivariant

@[simp] theorem Event.toTerm.equivariant (ρ : Renaming) (event : Event) :
    Event.toTerm (Event.rename ρ event) = (Event.toTerm event).rename ρ := by
  cases event with
  | mk type content sender =>
    simp [Event.toTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]

theorem Event.ofTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (Event.ofTerm term) (Event.ofTerm (term.rename ρ)) := by
  unfold TRel
  simp only [rename_option]
  cases term with
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [type, content, sender] =>
      simp only [Event.ofTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
      have h := senderOfTerm.equivariant ρ sender
      simp only [TRel, rename_option] at h
      rw [h]
      cases senderOfTerm sender <;> rfl
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
      simp [Event.ofTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | _ => simp [Event.ofTerm, Term.rename, Term.mapNames]

@[simp] theorem ActiveTimer.toTerm.equivariant (ρ : Renaming) (timer : ActiveTimer) :
    ActiveTimer.toTerm (ActiveTimer.rename ρ timer) = (ActiveTimer.toTerm timer).rename ρ := by
  cases timer with
  | mk kind ref message isZero =>
    cases isZero <;>
      simp [ActiveTimer.toTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]

theorem ActiveTimer.ofTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (ActiveTimer.ofTerm term) (ActiveTimer.ofTerm (term.rename ρ)) := by
  lynx_injected_equivariant

@[simp] theorem ZeroEntry.toTerm.equivariant (ρ : Renaming) (entry : ZeroEntry) :
    ZeroEntry.toTerm (ZeroEntry.rename ρ entry) = (ZeroEntry.toTerm entry).rename ρ := by
  cases entry with
  | mk kind ref =>
    simp [ZeroEntry.toTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]

theorem ZeroEntry.ofTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (ZeroEntry.ofTerm term) (ZeroEntry.ofTerm (term.rename ρ)) := by
  lynx_injected_equivariant

@[simp] theorem TimeoutAction.toTerm.equivariant (ρ : Renaming) (action : TimeoutAction) :
    TimeoutAction.toTerm (TimeoutAction.rename ρ action) = (TimeoutAction.toTerm action).rename ρ := by
  rcases action with ⟨kind, spec⟩
  cases spec <;>
    simp [TimeoutAction.toTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]

theorem TimeoutAction.ofTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (TimeoutAction.ofTerm term) (TimeoutAction.ofTerm (term.rename ρ)) := by
  lynx_injected_equivariant

theorem encodeList_rename {α : Type} (ρ : Renaming) (encode : α → Term) (ren : α → α)
    (comm : ∀ x, encode (ren x) = (encode x).rename ρ) :
    ∀ items : List α, encodeList encode (items.map ren) = (encodeList encode items).rename ρ
  | [] => rfl
  | head :: tail => by
    simp only [List.map_cons, encodeList, Term.rename_cons, comm head, encodeList_rename ρ encode ren comm tail]

theorem decodeList_rename {α : Type} (ρ : Renaming) (decode : Term → Option α) (ren : α → α)
    (comm : ∀ term, decode (term.rename ρ) = (decode term).map ren) :
    ∀ term : Term, decodeList decode (term.rename ρ) = (decodeList decode term).map (List.map ren)
  | .nil => rfl
  | .cons head tail => by
    simp only [Term.rename_cons, decodeList, comm head, decodeList_rename ρ decode ren comm tail]
    cases decode head <;> cases decodeList decode tail <;> rfl
  | .integer _ | .float _ | .atom _ | .bitstring .. | .tuple _ | .map _ | .function ..
  | .pid _ | .reference _ => by
    simp [decodeList, Term.rename, Term.mapNames]

theorem refOfTerm.equivariant (ρ : Renaming) (term : Term) :
    refOfTerm (term.rename ρ) = (refOfTerm term).map ρ.ref := by
  cases term <;> simp [refOfTerm, Term.rename, Term.mapNames]

@[simp] theorem Phase.toTerm.equivariant (ρ : Renaming) (phase : Phase) :
    Phase.toTerm (Phase.rename ρ phase) = (Phase.toTerm phase).rename ρ := by
  cases phase with
  | ready queue postponed timers t0q cancelled =>
    simp only [Phase.toTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
      Term.rename_atom]
    rw [encodeList_rename ρ Event.toTerm (Event.rename ρ) (Event.toTerm.equivariant ρ) queue,
      encodeList_rename ρ Event.toTerm (Event.rename ρ) (Event.toTerm.equivariant ρ) postponed,
      encodeList_rename ρ ActiveTimer.toTerm (ActiveTimer.rename ρ) (ActiveTimer.toTerm.equivariant ρ) timers,
      encodeList_rename ρ ZeroEntry.toTerm (ZeroEntry.rename ρ) (ZeroEntry.toTerm.equivariant ρ) t0q,
      encodeList_rename ρ Term.reference ρ.ref (fun _ => rfl) cancelled]
  | entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled =>
    simp only [Phase.toTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
      Term.rename_atom, Event.toTerm.equivariant]
    rw [encodeList_rename ρ Event.toTerm (Event.rename ρ) (Event.toTerm.equivariant ρ) restEvents,
      encodeList_rename ρ Event.toTerm (Event.rename ρ) (Event.toTerm.equivariant ρ) nextEventsR,
      encodeList_rename ρ TimeoutAction.toTerm (TimeoutAction.rename ρ) (TimeoutAction.toTerm.equivariant ρ) timeoutsR,
      encodeList_rename ρ Event.toTerm (Event.rename ρ) (Event.toTerm.equivariant ρ) postponed,
      encodeList_rename ρ ActiveTimer.toTerm (ActiveTimer.rename ρ) (ActiveTimer.toTerm.equivariant ρ) timers,
      encodeList_rename ρ ZeroEntry.toTerm (ZeroEntry.rename ρ) (ZeroEntry.toTerm.equivariant ρ) t0q,
      encodeList_rename ρ Term.reference ρ.ref (fun _ => rfl) cancelled]
    cases postpone <;> rfl

theorem Phase.ofTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (Phase.ofTerm term) (Phase.ofTerm (term.rename ρ)) := by
  have hEvent := decodeList_rename ρ Event.ofTerm (Event.rename ρ) (Event.ofTerm.equivariant ρ)
  have hTimer := decodeList_rename ρ ActiveTimer.ofTerm (ActiveTimer.rename ρ) (ActiveTimer.ofTerm.equivariant ρ)
  have hZero := decodeList_rename ρ ZeroEntry.ofTerm (ZeroEntry.rename ρ) (ZeroEntry.ofTerm.equivariant ρ)
  have hTimeout := decodeList_rename ρ TimeoutAction.ofTerm (TimeoutAction.rename ρ) (TimeoutAction.ofTerm.equivariant ρ)
  have hRef := decodeList_rename ρ refOfTerm ρ.ref (refOfTerm.equivariant ρ)
  unfold TRel
  simp only [rename_option]
  cases term with
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [tag, queue, postponed, timers, t0q, cancelled] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases ready : name = "ready"
        · subst ready
          simp only [Phase.ofTerm, hEvent, hTimer, hZero, hRef]
          cases decodeList Event.ofTerm queue with
          | none => rfl
          | some _ =>
            cases decodeList Event.ofTerm postponed with
            | none => rfl
            | some _ =>
              cases decodeList ActiveTimer.ofTerm timers with
              | none => rfl
              | some _ =>
                cases decodeList ZeroEntry.ofTerm t0q with
                | none => rfl
                | some _ =>
                  cases decodeList refOfTerm cancelled <;> rfl
        · simp [Phase.ofTerm, ready]
      | _ => simp [Phase.ofTerm, Term.rename, Term.mapNames, Term.mapNamesList]
    | [tag, prevState, prevData, current, restEvents, nextEventsR, timeoutsR, postpone, postponed, timers, t0q, cancelled] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases entering : name = "entering"
        · subst entering
          have hCur := Event.ofTerm.equivariant ρ current
          simp only [TRel, rename_option] at hCur
          simp only [Phase.ofTerm, hCur, hEvent, hTimer, hZero, hTimeout, hRef]
          cases Event.ofTerm current with
          | none => rfl
          | some _ =>
            cases decodeList Event.ofTerm restEvents with
            | none => rfl
            | some _ =>
              cases decodeList Event.ofTerm nextEventsR with
              | none => rfl
              | some _ =>
                cases decodeList TimeoutAction.ofTerm timeoutsR with
                | none => rfl
                | some _ =>
                  cases postpone with
                  | atom s =>
                    simp only [Term.rename_atom]
                    by_cases ht : s = "true"
                    · subst ht
                      dsimp only [Option.map_some, Bind.bind, Option.bind]
                      cases decodeList Event.ofTerm postponed with
                      | none => rfl
                      | some _ =>
                        cases decodeList ActiveTimer.ofTerm timers with
                        | none => rfl
                        | some _ =>
                          cases decodeList ZeroEntry.ofTerm t0q with
                          | none => rfl
                          | some _ =>
                            cases decodeList refOfTerm cancelled <;> rfl
                    · by_cases hf : s = "false"
                      · subst hf
                        dsimp only [Option.map_some, Bind.bind, Option.bind]
                        cases decodeList Event.ofTerm postponed with
                        | none => rfl
                        | some _ =>
                          cases decodeList ActiveTimer.ofTerm timers with
                          | none => rfl
                          | some _ =>
                            cases decodeList ZeroEntry.ofTerm t0q with
                            | none => rfl
                            | some _ =>
                              cases decodeList refOfTerm cancelled <;> rfl
                      · simp [ht, hf]
                  | _ => simp [Term.rename, Term.mapNames]
        · simp [Phase.ofTerm, entering]
      | _ => simp [Phase.ofTerm, Term.rename, Term.mapNames, Term.mapNamesList]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [Phase.ofTerm, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | _ => simp [Phase.ofTerm, Term.rename, Term.mapNames]

/-! ### Term predicates and callback mode parsing -/

@[simp] theorem exactEq_rename (ρ : Renaming) (left right : Term) :
    exactEq (left.rename ρ) (right.rename ρ) = exactEq left right := by
  unfold exactEq
  rw [Term.fuel_rename, Term.equalExact_rename]

@[simp] theorem isTimeoutEventType_rename (ρ : Renaming) (term : Term) :
    isTimeoutEventType (term.rename ρ) = isTimeoutEventType term := by
  cases term with
  | atom _ => rfl
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [first, _] =>
      cases first with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases h1 : name = "timeout"
        · subst h1; rfl
        · simp [isTimeoutEventType, h1]
      | _ => simp [isTimeoutEventType, Term.rename, Term.mapNames, Term.mapNamesList]
    | [] | [_] | _ :: _ :: _ :: _ =>
      simp [isTimeoutEventType, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | _ => simp [isTimeoutEventType, Term.rename, Term.mapNames]

@[simp] theorem isFrom_rename (ρ : Renaming) (term : Term) :
    isFrom (term.rename ρ) = isFrom term := by
  cases term with
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [first, _] =>
      cases first <;> simp [isFrom, Term.rename, Term.mapNames, Term.mapNamesList]
    | [] | [_] | _ :: _ :: _ :: _ =>
      simp [isFrom, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | _ => simp [isFrom, Term.rename, Term.mapNames]

@[simp] theorem isEventType_rename (ρ : Renaming) (term : Term) :
    isEventType (term.rename ρ) = isEventType term := by
  cases term with
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [first, second] =>
      cases first with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases hcall : name = "call"
        · subst hcall; simp [isEventType]
        · by_cases hto : name = "timeout"
          · subst hto; simp [isEventType, isTimeoutEventType]
          · simp [isEventType, isTimeoutEventType, hcall, hto]
      | _ => simp [isEventType, isTimeoutEventType, Term.rename, Term.mapNames, Term.mapNamesList]
    | [] | [_] | _ :: _ :: _ :: _ =>
      simp [isEventType, isTimeoutEventType, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | atom _ => rfl
  | _ => simp [isEventType, isTimeoutEventType, Term.rename, Term.mapNames]

theorem listify.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (listify term) (listify (term.rename ρ)) := by
  lynx_injected_equivariant

theorem appendProper.equivariant (ρ : Renaming) (tail : Term) :
    ∀ list : Term, TRel ρ (appendProper tail list) (appendProper (tail.rename ρ) (list.rename ρ))
  | .nil => rfl
  | .cons head rest => by
    have ih := appendProper.equivariant ρ tail rest
    simp only [TRel, rename_option] at ih ⊢
    simp only [Term.rename_cons, appendProper, ih]
    cases appendProper tail rest <;> rfl
  | .integer _ | .float _ | .atom _ | .bitstring .. | .tuple _ | .map _ | .function ..
  | .pid _ | .reference _ => by
    simp [TRel, appendProper, Term.rename, Term.mapNames]

theorem parseCallbackMode.go_rename (ρ : Renaming) :
    ∀ (term : Term) (mode : Option Bool) (stateEnter : Bool),
    parseCallbackMode.go (term.rename ρ) mode stateEnter = parseCallbackMode.go term mode stateEnter
  | .nil, mode, stateEnter => by cases mode <;> rfl
  | .cons head rest, mode, stateEnter => by
    simp only [Term.rename_cons]
    cases head with
    | atom name =>
      simp only [Term.rename_atom]
      by_cases h1 : name = "handle_event_function"
      · subst h1; exact parseCallbackMode.go_rename ρ rest (some true) stateEnter
      · by_cases h2 : name = "state_functions"
        · subst h2; exact parseCallbackMode.go_rename ρ rest (some false) stateEnter
        · by_cases h3 : name = "state_enter"
          · subst h3; exact parseCallbackMode.go_rename ρ rest mode true
          · simp [parseCallbackMode.go, h1, h2, h3]
    | _ => simp [parseCallbackMode.go, Term.rename, Term.mapNames]
  | .integer _, _, _ | .float _, _, _ | .atom _, _, _ | .bitstring .., _, _
  | .tuple _, _, _ | .map _, _, _ | .function .., _, _ | .pid _, _, _ | .reference _, _, _ => by
    simp [parseCallbackMode.go, Term.rename, Term.mapNames]

@[simp] theorem parseCallbackMode_rename (ρ : Renaming) (returned : Term) :
    parseCallbackMode (returned.rename ρ) = parseCallbackMode returned := by
  unfold parseCallbackMode
  have h := listify.equivariant ρ returned
  simp only [TRel, rename_term] at h
  rw [h, parseCallbackMode.go_rename]

/-! ### Timer table helpers -/

theorem findTimer_rename (ρ : Renaming) (kind : Term) :
    ∀ timers : List ActiveTimer,
    findTimer (kind.rename ρ) (timers.map (ActiveTimer.rename ρ)) =
      (findTimer kind timers).map (ActiveTimer.rename ρ)
  | [] => rfl
  | timer :: rest => by
    simp only [List.map_cons, findTimer, exactEq_rename]
    split
    · rfl
    · exact findTimer_rename ρ kind rest

theorem removeTimer_rename (ρ : Renaming) (kind : Term) :
    ∀ timers : List ActiveTimer,
    removeTimer (kind.rename ρ) (timers.map (ActiveTimer.rename ρ)) =
      (removeTimer kind timers).map (ActiveTimer.rename ρ)
  | [] => rfl
  | timer :: rest => by
    simp only [List.map_cons, removeTimer, exactEq_rename]
    split
    · exact removeTimer_rename ρ kind rest
    · simp [removeTimer_rename ρ kind rest]

theorem updateTimerMessage_rename (ρ : Renaming) (kind message : Term) :
    ∀ timers : List ActiveTimer,
    updateTimerMessage (kind.rename ρ) (message.rename ρ) (timers.map (ActiveTimer.rename ρ)) =
      (updateTimerMessage kind message timers).map (ActiveTimer.rename ρ)
  | [] => rfl
  | timer :: rest => by
    simp only [List.map_cons, updateTimerMessage, exactEq_rename]
    split
    · rfl
    · simp [updateTimerMessage_rename ρ kind message rest]

theorem removeZeroRef_rename (ρ : Renaming) (ref : List Nat) :
    ∀ t0q : List ZeroEntry,
    removeZeroRef (ρ.ref ref) (t0q.map (ZeroEntry.rename ρ)) =
      (removeZeroRef ref t0q).map (ZeroEntry.rename ρ)
  | [] => rfl
  | entry :: rest => by
    simp only [List.map_cons, removeZeroRef, Renaming.ref_pidEq]
    split
    · exact removeZeroRef_rename ρ ref rest
    · simp [removeZeroRef_rename ρ ref rest]

theorem seenContains_rename (ρ : Renaming) (kind : Term) :
    ∀ seen : List Term, seenContains (kind.rename ρ) (Term.renameList ρ seen) = seenContains kind seen
  | [] => rfl
  | head :: rest => by
    simp only [Term.renameList_cons, seenContains, exactEq_rename]
    split
    · rfl
    · exact seenContains_rename ρ kind rest

theorem containsRef_rename (ρ : Renaming) (ref : List Nat) :
    ∀ cancelled : List (List Nat), containsRef (ρ.ref ref) (cancelled.map ρ.ref) = containsRef ref cancelled
  | [] => rfl
  | head :: rest => by
    simp only [List.map_cons, containsRef, Renaming.ref_pidEq]
    split
    · rfl
    · exact containsRef_rename ρ ref rest

theorem removeRef_rename (ρ : Renaming) (ref : List Nat) :
    ∀ cancelled : List (List Nat),
    removeRef (ρ.ref ref) (cancelled.map ρ.ref) = (removeRef ref cancelled).map ρ.ref
  | [] => rfl
  | head :: rest => by
    simp only [List.map_cons, removeRef, Renaming.ref_pidEq]
    split
    · exact removeRef_rename ρ ref rest
    · simp [removeRef_rename ρ ref rest]

/-! ### Timer runtime operations -/

theorem cancelActive.equivariant {ρ : Renaming} (owner : PID) (timer : ActiveTimer)
    (timers : List ActiveTimer) (t0q : List ZeroEntry) (cancelled : List (List Nat))
    {next next' : List ActiveTimer → List ZeroEntry → List (List Nat) → Result}
    (nexts : ∀ timers t0q cancelled,
      Rel ρ owner (next timers t0q cancelled)
        (next' (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref))) :
    Rel ρ owner (cancelActive timer timers t0q cancelled next)
      (cancelActive (timer.rename ρ) (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ))
        (cancelled.map ρ.ref) next') := by
  unfold cancelActive
  simp only [removeTimer_rename, removeZeroRef_rename]
  cases timer.isZero with
  | true => exact nexts _ _ _
  | false =>
    refine rel_request rfl fun dropped => ?_
    cases dropped with
    | atom name =>
      simp only [Term.rename_atom]
      by_cases h : name = "true"
      · subst h; exact nexts _ _ _
      · split <;> rename_i same
        · cases same; exact absurd rfl h
        · simpa [List.map_cons] using nexts (removeTimer timer.kind timers) t0q (timer.ref :: cancelled)
    | _ =>
      simpa [Term.rename, Term.mapNames, List.map_cons] using
        nexts (removeTimer timer.kind timers) t0q (timer.ref :: cancelled)

theorem cancelKind.equivariant {ρ : Renaming} (owner : PID) (kind : Term)
    (timers : List ActiveTimer) (t0q : List ZeroEntry) (cancelled : List (List Nat))
    {next next' : List ActiveTimer → List ZeroEntry → List (List Nat) → Result}
    (nexts : ∀ timers t0q cancelled,
      Rel ρ owner (next timers t0q cancelled)
        (next' (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref))) :
    Rel ρ owner (cancelKind kind timers t0q cancelled next)
      (cancelKind (kind.rename ρ) (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ))
        (cancelled.map ρ.ref) next') := by
  unfold cancelKind
  rw [findTimer_rename]
  cases findTimer kind timers with
  | none => exact nexts timers t0q cancelled
  | some timer => exact cancelActive.equivariant owner timer timers t0q cancelled nexts

theorem registerTimer.equivariant {ρ : Renaming} (owner : PID) (timer : ActiveTimer)
    (timers : List ActiveTimer) (t0q : List ZeroEntry) (cancelled : List (List Nat))
    {next next' : List ActiveTimer → List ZeroEntry → List (List Nat) → Result}
    (nexts : ∀ timers t0q cancelled,
      Rel ρ owner (next timers t0q cancelled)
        (next' (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref))) :
    Rel ρ owner (registerTimer timer timers t0q cancelled next)
      (registerTimer (timer.rename ρ) (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ))
        (cancelled.map ρ.ref) next') := by
  unfold registerTimer
  simp only [findTimer_rename]
  cases findTimer timer.kind timers with
  | none => simpa [List.map_cons] using nexts (timer :: timers) t0q cancelled
  | some old =>
    exact cancelActive.equivariant owner old timers t0q cancelled fun timers' t0q' cancelled' => by
      simpa [List.map_cons] using nexts (timer :: timers') t0q' cancelled'

theorem applyTimeouts.equivariant {ρ : Renaming} (owner self : PID) :
    ∀ (actions : List TimeoutAction) (timers : List ActiveTimer) (t0q : List ZeroEntry)
      (cancelled : List (List Nat)) (seen : List Term) (t0Events : List ZeroEntry)
      {next next' : List ActiveTimer → List ZeroEntry → List (List Nat) → Result},
      (∀ timers t0q cancelled,
        Rel ρ owner (next timers t0q cancelled)
          (next' (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref))) →
      Rel ρ owner (applyTimeouts self timers t0q cancelled seen t0Events actions next)
        (applyTimeouts (ρ.name self) (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ))
          (cancelled.map ρ.ref) (Term.renameList ρ seen) (t0Events.map (ZeroEntry.rename ρ))
          (actions.map (TimeoutAction.rename ρ)) next')
  | [], timers, t0q, cancelled, _, t0Events, _, _, nexts => by
    simpa [applyTimeouts, List.map_append] using nexts timers (t0q ++ t0Events) cancelled
  | ⟨kind, spec⟩ :: rest, timers, t0q, cancelled, seen, t0Events, next, next', nexts => by
    simp only [List.map_cons, applyTimeouts, seenContains_rename]
    split
    · exact applyTimeouts.equivariant owner self rest timers t0q cancelled seen t0Events nexts
    · have ih := fun timers' t0q' cancelled' t0Events' =>
        applyTimeouts.equivariant owner self rest timers' t0q' cancelled' (kind :: seen) t0Events' nexts
      have hZeroTimer : ∀ message : Term, Rel ρ owner
          (.get fun env =>
            let ref := env.currentPid ++ [env.refCounter + 1]
            .set { env with refCounter := env.refCounter + 1 } <|
              registerTimer ⟨kind, ref, message, true⟩ timers t0q cancelled fun timers' t0q' cancelled' =>
                applyTimeouts self timers' t0q' cancelled' (kind :: seen) (⟨kind, ref⟩ :: t0Events) rest next)
          (.get fun env =>
            let ref := env.currentPid ++ [env.refCounter + 1]
            .set { env with refCounter := env.refCounter + 1 } <|
              registerTimer ⟨kind.rename ρ, ref, message.rename ρ, true⟩ (timers.map (ActiveTimer.rename ρ))
                (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref) fun timers' t0q' cancelled' =>
                applyTimeouts (ρ.name self) timers' t0q' cancelled' (kind.rename ρ :: Term.renameList ρ seen)
                  (⟨kind.rename ρ, ref⟩ :: t0Events.map (ZeroEntry.rename ρ))
                  (rest.map (TimeoutAction.rename ρ)) next') := fun message => by
        refine rel_get fun env fits => ?_
        have owned := fits.owned
        have one := fits.one
        have refEq : ρ.ref (env.currentPid ++ [env.refCounter + 1]) =
            (ρ.envOf owner env).currentPid ++ [(ρ.envOf owner env).refCounter + 1] := by
          simp [Renaming.ref, Renaming.envOf, owned, one]
        have envEq : ρ.envOf owner { env with refCounter := env.refCounter + 1 } =
            { ρ.envOf owner env with refCounter := (ρ.envOf owner env).refCounter + 1 } := by
          simp [Renaming.envOf, one]
        have reg := registerTimer.equivariant (ρ := ρ) owner
          ⟨kind, env.currentPid ++ [env.refCounter + 1], message, true⟩ timers t0q cancelled
          (next := fun timers' t0q' cancelled' =>
            applyTimeouts self timers' t0q' cancelled' (kind :: seen)
              (⟨kind, env.currentPid ++ [env.refCounter + 1]⟩ :: t0Events) rest next)
          (next' := fun timers' t0q' cancelled' =>
            applyTimeouts (ρ.name self) timers' t0q' cancelled' (Term.renameList ρ (kind :: seen))
              (List.map (ZeroEntry.rename ρ) (⟨kind, env.currentPid ++ [env.refCounter + 1]⟩ :: t0Events))
              (rest.map (TimeoutAction.rename ρ)) next')
          (fun timers' t0q' cancelled' =>
            ih timers' t0q' cancelled' (⟨kind, env.currentPid ++ [env.refCounter + 1]⟩ :: t0Events))
        have set := ResultRenamed.set (ρ := ρ) (owner := owner)
          (related := fun value value' => value' = Renames.rename ρ value)
          { env with refCounter := env.refCounter + 1 } reg
        simpa [Rel, envEq, refEq, List.map_cons, ActiveTimer.rename, ZeroEntry.rename, Term.renameList_cons] using set
      have hRelNonZero := fun (duration : Int) (message : Term) => by
        show Rel ρ owner
          (if duration < 0 || duration > 9223372036854775 then
            .error (.error (.atom "badarg"))
          else if duration > 4294967295 then
            .error (Exception.exhaustedBy "timers longer than 2^32 - 1 milliseconds are not modeled")
          else
            .get fun env =>
              let ref := env.currentPid ++ [env.refCounter + 1]
              let payload := Term.tuple #[.atom "timeout", .reference ref, kind]
              .request (.startTimer self payload duration.toNat) fun _ =>
                registerTimer ⟨kind, ref, message, false⟩ timers t0q cancelled fun timers' t0q' cancelled' =>
                  applyTimeouts self timers' t0q' cancelled' (kind :: seen) t0Events rest next)
          (if duration < 0 || duration > 9223372036854775 then
            .error (.error (.atom "badarg"))
          else if duration > 4294967295 then
            .error (Exception.exhaustedBy "timers longer than 2^32 - 1 milliseconds are not modeled")
          else
            .get fun env =>
              let ref := env.currentPid ++ [env.refCounter + 1]
              let payload := Term.tuple #[.atom "timeout", .reference ref, kind.rename ρ]
              .request (.startTimer (ρ.name self) payload duration.toNat) fun _ =>
                registerTimer ⟨kind.rename ρ, ref, message.rename ρ, false⟩ (timers.map (ActiveTimer.rename ρ))
                  (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref) fun timers' t0q' cancelled' =>
                  applyTimeouts (ρ.name self) timers' t0q' cancelled' (kind.rename ρ :: Term.renameList ρ seen)
                    (t0Events.map (ZeroEntry.rename ρ)) (rest.map (TimeoutAction.rename ρ)) next')
        split
        · exact rel_error rfl
        · split
          · exact rel_error rfl
          · refine rel_get fun env fits => ?_
            have owned := fits.owned
            have one := fits.one
            have refEq : ρ.ref (env.currentPid ++ [env.refCounter + 1]) =
                (ρ.envOf owner env).currentPid ++ [(ρ.envOf owner env).refCounter + 1] := by
              simp [Renaming.ref, Renaming.envOf, owned, one]
            refine rel_request (by
              simp [Renaming.request, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, refEq]) fun _ => ?_
            have reg := registerTimer.equivariant (ρ := ρ) owner
              ⟨kind, env.currentPid ++ [env.refCounter + 1], message, false⟩ timers t0q cancelled
              (next := fun timers' t0q' cancelled' =>
                applyTimeouts self timers' t0q' cancelled' (kind :: seen) t0Events rest next)
              (next' := fun timers' t0q' cancelled' =>
                applyTimeouts (ρ.name self) timers' t0q' cancelled' (Term.renameList ρ (kind :: seen))
                  (t0Events.map (ZeroEntry.rename ρ)) (rest.map (TimeoutAction.rename ρ)) next')
              (fun timers' t0q' cancelled' => ih timers' t0q' cancelled' t0Events)
            simpa [ActiveTimer.rename, refEq, Term.renameList_cons] using reg
      have hAbsNonZero : ∀ duration : Int, Rel ρ owner
          (if duration < -576460752303423 || duration > 9223372041148775 then
            (.error (.error (.atom "badarg")) : Result)
          else .error (Exception.exhaustedBy "gen_statem absolute timeouts are not modeled"))
          (if duration < -576460752303423 || duration > 9223372041148775 then
            (.error (.error (.atom "badarg")) : Result)
          else .error (Exception.exhaustedBy "gen_statem absolute timeouts are not modeled")) := fun duration => by
        split <;> exact rel_error rfl
      cases spec with
      | cancel =>
        exact cancelKind.equivariant owner kind timers t0q cancelled fun timers' t0q' cancelled' =>
          ih timers' t0q' cancelled' t0Events
      | update message =>
        simp only [findTimer_rename]
        cases findTimer kind timers with
        | some _ =>
          rw [updateTimerMessage_rename]
          exact ih (updateTimerMessage kind message timers) t0q cancelled t0Events
        | none =>
          refine rel_get fun env fits => ?_
          have owned := fits.owned
          have one := fits.one
          have refEq : ρ.ref (env.currentPid ++ [env.refCounter + 1]) =
              (ρ.envOf owner env).currentPid ++ [(ρ.envOf owner env).refCounter + 1] := by
            simp [Renaming.ref, Renaming.envOf, owned, one]
          have envEq : ρ.envOf owner { env with refCounter := env.refCounter + 1 } =
              { ρ.envOf owner env with refCounter := (ρ.envOf owner env).refCounter + 1 } := by
            simp [Renaming.envOf, one]
          have set := ResultRenamed.set (ρ := ρ) (owner := owner)
            (related := fun value value' => value' = Renames.rename ρ value)
            { env with refCounter := env.refCounter + 1 }
            (ih (⟨kind, env.currentPid ++ [env.refCounter + 1], message, true⟩ :: timers) t0q cancelled
              (⟨kind, env.currentPid ++ [env.refCounter + 1]⟩ :: t0Events))
          simpa [Rel, envEq, refEq, List.map_cons, ActiveTimer.rename, ZeroEntry.rename, Term.renameList_cons] using set
      | relative duration message =>
        cases duration with
        | ofNat n =>
          cases n with
          | zero => exact hZeroTimer message
          | succ n => exact hRelNonZero (Int.ofNat (n + 1)) message
        | negSucc n => exact hRelNonZero (Int.negSucc n) message
      | absolute duration message =>
        cases duration with
        | ofNat n =>
          cases n with
          | zero => exact hZeroTimer message
          | succ n => exact hAbsNonZero (Int.ofNat (n + 1))
        | negSucc n => exact hAbsNonZero (Int.negSucc n)

/-! ### Termination and history events -/

@[simp] theorem hasFormatStatus_rename (ρ : Renaming) (dispatcher : Dispatcher) (module : Term) :
    hasFormatStatus dispatcher (module.rename ρ) = hasFormatStatus dispatcher module := by
  cases module <;> simp [hasFormatStatus, Term.rename, Term.mapNames]

theorem terminate.finish.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (module : Term) (callbacks : Callbacks) (ex : Exception) (alwaysReport : Bool) :
    Rel ρ owner (terminate.finish dispatcher module callbacks ex alwaysReport)
      (terminate.finish dispatcher (module.rename ρ) callbacks (ρ.exception ex) alwaysReport) := by
  unfold terminate.finish
  cases ex with
  | exhausted => exact rel_error rfl
  | error reason | exit reason | throw reason =>
    dsimp only [Renaming.exception, Exception.reason]
    refine rel_ite ?_ (fun _ => rel_error rfl) (fun _ => rel_error rfl)
    rw [hasFormatStatus_rename]
    congr 3
    cases reason with
    | atom _ => rfl
    | tuple elements =>
      rcases elements with ⟨list⟩
      match list with
      | [first, _] =>
        cases first with
        | atom name =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
          by_cases h : name = "shutdown"
          · subst h; rfl
          · simp [h]
        | _ => simp [Term.rename, Term.mapNames, Term.mapNamesList]
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
    | _ => simp [Term.rename, Term.mapNames]

theorem terminate.callTerminate.equivariant {ρ : Renaming} {callbacks : Callbacks}
    (equivariant : callbacks.Equivariant ρ) (owner : PID) (dispatcher : Dispatcher)
    (module state data : Term) (exception : Exception) :
    Rel ρ owner (terminate.callTerminate dispatcher module callbacks state data exception)
      (terminate.callTerminate dispatcher (module.rename ρ) callbacks (state.rename ρ) (data.rename ρ)
        (ρ.exception exception)) := by
  unfold terminate.callTerminate
  cases found : callbacks.«terminate/3» with
  | none => exact terminate.finish.equivariant ρ owner dispatcher module callbacks exception false
  | some termFn =>
    have calls := equivariant.2.2.2.1 termFn found owner exception.reason state data
    rw [← reason_rename] at calls
    refine rel_tryWith calls
      (fun _ => terminate.finish.equivariant ρ owner dispatcher module callbacks exception false) fun raised => ?_
    cases raised with
    | throw _ => exact terminate.finish.equivariant ρ owner dispatcher module callbacks exception false
    | error _ => exact terminate.finish.equivariant ρ owner dispatcher module callbacks _ true
    | exit _ => exact terminate.finish.equivariant ρ owner dispatcher module callbacks _ true
    | exhausted => exact terminate.finish.equivariant ρ owner dispatcher module callbacks .exhausted true

theorem terminate.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data : Term) (exception : Exception) (stacktrace : Bool) :
    Rel ρ owner (terminate dispatcher server state data exception stacktrace)
      (terminate dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (ρ.exception exception) stacktrace) := by
  unfold terminate
  cases stacktrace with
  | false =>
    exact terminate.callTerminate.equivariant equivariant owner dispatcher server.module state data exception
  | true =>
    refine rel_bind (Erlang.erlang.«process_info/2».equivariant ρ owner dispatcher (.pid server.self)
      (.atom "registered_name") dispatching) fun _ => ?_
    exact terminate.callTerminate.equivariant equivariant owner dispatcher server.module state data exception

theorem replyThenTerminate.sendReplies.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data reason event : Term) :
    ∀ replies : Term,
    Rel ρ owner (replyThenTerminate.sendReplies dispatcher server state data reason event replies)
      (replyThenTerminate.sendReplies dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (reason.rename ρ) (event.rename ρ) (replies.rename ρ))
  | .nil => by
    unfold replyThenTerminate.sendReplies
    exact holds.equivariant equivariant owner state data (some event)
      (terminate.equivariant owner dispatcher dispatching server equivariant state data (.exit reason) true)
  | .cons head rest => by
    have hBad : Rel ρ owner
        (terminate dispatcher server state data
          (.error (.tuple #[.atom "bad_reply_action_from_state_function", head])) true)
        (terminate dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
          (.error (.tuple #[.atom "bad_reply_action_from_state_function", head.rename ρ])) true) := by
      simpa [Renaming.exception, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using
        terminate.equivariant owner dispatcher dispatching server equivariant state data
          (.error (.tuple #[.atom "bad_reply_action_from_state_function", head])) true
    simp only [Term.rename_cons]
    cases head with
    | tuple elements =>
      rcases elements with ⟨list⟩
      match list with
      | [tag, from', reply] =>
        cases tag with
        | atom name =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hBad ⊢
          by_cases hreply : name = "reply"
          · subst hreply
            simp only [replyThenTerminate.sendReplies, isFrom_rename]
            split
            · refine rel_bind (GenServer.respondRecorded.equivariant ρ owner
                { dispatcher with histories := server.callbacks.histories }
                (withHistories dispatching server.callbacks.histories) from' reply) fun _ => ?_
              exact replyThenTerminate.sendReplies.equivariant owner dispatcher dispatching server equivariant
                state data reason event rest
            · exact hBad
          · simpa [replyThenTerminate.sendReplies, hreply] using hBad
        | _ => simpa [replyThenTerminate.sendReplies, Term.rename, Term.mapNames, Term.mapNamesList] using hBad
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
        simpa [replyThenTerminate.sendReplies, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using hBad
    | _ => simpa [replyThenTerminate.sendReplies, Term.rename, Term.mapNames] using hBad
  | .integer _ | .float _ | .atom _ | .bitstring .. | .tuple _ | .map _ | .function ..
  | .pid _ | .reference _ => by
    simp only [Term.rename, Term.mapNames, replyThenTerminate.sendReplies]
    exact rel_error rfl

theorem replyThenTerminate.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data reason event replies : Term) :
    Rel ρ owner (replyThenTerminate dispatcher server state data reason event replies)
      (replyThenTerminate dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (reason.rename ρ) (event.rename ρ) (replies.rename ρ)) :=
  replyThenTerminate.sendReplies.equivariant owner dispatcher dispatching server equivariant
    state data reason event replies

@[simp] theorem historyEvent.equivariant (ρ : Renaming) (event : Event) :
    historyEvent (Event.rename ρ event) = (historyEvent event).rename ρ := by
  rcases event with ⟨type, content, sender⟩
  simp only [Event.rename]
  cases type with
  | atom name =>
    simp only [Term.rename_atom]
    by_cases h1 : name = "cast"
    · subst h1; simp [historyEvent]
    · by_cases h2 : name = "info"
      · subst h2; simp [historyEvent]
      · by_cases h3 : name = "enter"
        · subst h3; simp [historyEvent, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
        · by_cases h4 : name = "internal"
          · subst h4; simp [historyEvent, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
          · by_cases h5 : name = "timeout"
            · subst h5; simp [historyEvent, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
            · by_cases h6 : name = "state_timeout"
              · subst h6; simp [historyEvent, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
              · simp [historyEvent, h1, h2, h3, h4, h5, h6,
                  Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [first, second] =>
      cases first with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases h1 : name = "call"
        · subst h1; simp [historyEvent, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
        · by_cases h2 : name = "timeout"
          · subst h2; simp [historyEvent, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
          · simp [historyEvent, h1, h2, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
      | _ => simp [historyEvent, Term.rename, Term.mapNames, Term.mapNamesList]
    | [] | [_] | _ :: _ :: _ :: _ =>
      simp [historyEvent, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | _ => simp [historyEvent, Term.rename, Term.mapNames, Term.mapNamesList]

/-! ### Action processing and state transitions -/

private theorem foldl_cons_map (ρ : Renaming) (events : List Event) :
    ∀ extra : List Event,
    Concurrent.Kernel.foldl (fun acc event => event :: acc) (events.map (Event.rename ρ))
      (extra.map (Event.rename ρ)) =
      (Concurrent.Kernel.foldl (fun acc event => event :: acc) events extra).map (Event.rename ρ)
  | [] => rfl
  | event :: rest => by
    simpa [Concurrent.Kernel.foldl] using foldl_cons_map ρ (event :: events) rest

theorem finishTransition.equivariant {ρ : Renaming} (owner : PID) (server : Server)
    (prevState nextState newData : Term) (current : Event) (restEvents nextEventsR : List Event)
    (timeoutsR : List TimeoutAction) (postpone : Bool) (postponed : List Event)
    (timers : List ActiveTimer) (t0q : List ZeroEntry) (cancelled : List (List Nat))
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase))) :
    Rel ρ owner
      (finishTransition server prevState nextState newData current restEvents nextEventsR timeoutsR
        postpone postponed timers t0q cancelled next)
      (finishTransition (Server.rename ρ server) (prevState.rename ρ) (nextState.rename ρ) (newData.rename ρ)
        (current.rename ρ) (restEvents.map (Event.rename ρ)) (nextEventsR.map (Event.rename ρ))
        (timeoutsR.map (TimeoutAction.rename ρ)) postpone (postponed.map (Event.rename ρ))
        (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref) next') := by
  unfold finishTransition
  simp only [exactEq_rename]
  have hPost1 : (if postpone then current.rename ρ :: postponed.map (Event.rename ρ)
      else postponed.map (Event.rename ρ)) =
      (if postpone then current :: postponed else postponed).map (Event.rename ρ) := by
    cases postpone <;> rfl
  have hFinish : ∀ (events postponed2 : List Event) (timers2 : List ActiveTimer)
      (t0q2 : List ZeroEntry) (cancelled2 : List (List Nat)),
      Rel ρ owner
        (match timeoutsR with
          | [] => next nextState newData
              (.ready (Concurrent.Kernel.foldl (fun acc event => event :: acc) events nextEventsR)
                postponed2 timers2 t0q2 cancelled2)
          | _ => applyTimeouts server.self timers2 t0q2 cancelled2 [] [] timeoutsR
              fun timers3 t0q3 cancelled3 => next nextState newData
                (.ready (Concurrent.Kernel.foldl (fun acc event => event :: acc) events nextEventsR)
                  postponed2 timers3 t0q3 cancelled3))
        (match timeoutsR.map (TimeoutAction.rename ρ) with
          | [] => next' (nextState.rename ρ) (newData.rename ρ)
              (.ready (Concurrent.Kernel.foldl (fun acc event => event :: acc)
                  (events.map (Event.rename ρ)) (nextEventsR.map (Event.rename ρ)))
                (postponed2.map (Event.rename ρ)) (timers2.map (ActiveTimer.rename ρ))
                (t0q2.map (ZeroEntry.rename ρ)) (cancelled2.map ρ.ref))
          | _ => applyTimeouts (ρ.name server.self) (timers2.map (ActiveTimer.rename ρ))
              (t0q2.map (ZeroEntry.rename ρ)) (cancelled2.map ρ.ref) [] []
              (timeoutsR.map (TimeoutAction.rename ρ))
              fun timers3 t0q3 cancelled3 => next' (nextState.rename ρ) (newData.rename ρ)
                (.ready (Concurrent.Kernel.foldl (fun acc event => event :: acc)
                    (events.map (Event.rename ρ)) (nextEventsR.map (Event.rename ρ)))
                  (postponed2.map (Event.rename ρ)) timers3 t0q3 cancelled3)) := by
    intro events postponed2 timers2 t0q2 cancelled2
    rw [foldl_cons_map]
    cases timeoutsR with
    | nil => exact nexts nextState newData (.ready _ postponed2 timers2 t0q2 cancelled2)
    | cons first rest =>
      exact applyTimeouts.equivariant owner server.self (first :: rest) timers2 t0q2 cancelled2 [] []
        fun timers3 t0q3 cancelled3 => nexts nextState newData (.ready _ postponed2 timers3 t0q3 cancelled3)
  rw [hPost1]
  split
  · exact cancelKind.equivariant owner (.atom "timeout") timers t0q cancelled fun timers1 t0q1 cancelled1 =>
      hFinish restEvents _ timers1 t0q1 cancelled1
  · rw [foldl_cons_map]
    exact cancelKind.equivariant owner (.atom "state_timeout") timers t0q cancelled fun timers1 t0q1 cancelled1 =>
      cancelKind.equivariant owner (.atom "timeout") timers1 t0q1 cancelled1 fun timers2 t0q2 cancelled2 =>
        hFinish _ [] timers2 t0q2 cancelled2

theorem parseTimeoutAction.equivariant (ρ : Renaming) (action : Term) :
    TRel ρ (parseTimeoutAction action) (parseTimeoutAction (action.rename ρ)) := by
  unfold TRel
  simp only [rename_option]
  cases action with
  | atom name =>
    simp only [Term.rename_atom]
    by_cases h : name = "infinity"
    · subst h; rfl
    · simp [parseTimeoutAction, h]
  | integer duration =>
    simp only [Term.rename_integer, parseTimeoutAction]
    split <;> rfl
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [timeoutType, time, msg, opts] =>
      simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
        parseTimeoutAction, isTimeoutEventType_rename]
      have hList := listify.equivariant ρ opts
      simp only [TRel, rename_term] at hList
      rw [hList, GenServer.absolute_rename]
      split
      · rfl
      · cases GenServer.absolute false (listify opts) with
        | none => rfl
        | some abs =>
          cases abs with
          | true =>
            cases time with
            | atom name =>
              simp only [Term.rename_atom]
              by_cases h : name = "infinity"
              · subst h; rfl
              · simp [h]
            | integer duration => rfl
            | _ => simp [Term.rename, Term.mapNames]
          | false =>
            cases time with
            | atom name =>
              simp only [Term.rename_atom]
              by_cases h : name = "infinity"
              · subst h; rfl
              · simp [h]
            | integer duration =>
              simp only [Term.rename_integer]
              split <;> rfl
            | _ => simp [Term.rename, Term.mapNames]
    | [timeoutType, time, msg] =>
      simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
        parseTimeoutAction, isTimeoutEventType_rename]
      split
      · rfl
      · cases time with
        | atom name =>
          simp only [Term.rename_atom]
          by_cases h1 : name = "update"
          · subst h1; rfl
          · by_cases h2 : name = "infinity"
            · subst h2; rfl
            · simp [h1, h2]
        | integer duration =>
          simp only [Term.rename_integer]
          split <;> rfl
        | _ => simp [Term.rename, Term.mapNames]
    | [timeoutType, tag] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
        by_cases h : name = "cancel"
        · subst h
          simp only [parseTimeoutAction, isTimeoutEventType_rename]
          split <;> rfl
        · simp [parseTimeoutAction, h]
      | _ => simp [parseTimeoutAction, Term.rename, Term.mapNames, Term.mapNamesList]
    | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [parseTimeoutAction, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  | _ => simp [parseTimeoutAction, Term.rename, Term.mapNames]

theorem processActions.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (prevState prevData nextState newData : Term) (current : Event) (restEvents : List Event)
    (postponed : List Event) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat)) (callEnter stateCall : Bool) (recordEvent : Option Term)
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase))) :
    ∀ (actions : Term) (nextEventsR : List Event) (timeoutsR : List TimeoutAction) (postpone : Bool),
    Rel ρ owner
      (processActions dispatcher server prevState prevData nextState newData current restEvents
        nextEventsR timeoutsR postpone postponed timers t0q cancelled callEnter stateCall recordEvent next actions)
      (processActions dispatcher (Server.rename ρ server) (prevState.rename ρ) (prevData.rename ρ)
        (nextState.rename ρ) (newData.rename ρ) (current.rename ρ) (restEvents.map (Event.rename ρ))
        (nextEventsR.map (Event.rename ρ)) (timeoutsR.map (TimeoutAction.rename ρ)) postpone
        (postponed.map (Event.rename ρ)) (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ))
        (cancelled.map ρ.ref) callEnter stateCall (recordEvent.map (Term.rename ρ)) next' (actions.rename ρ))
  | .nil, nextEventsR, timeoutsR, postpone => by
    unfold processActions
    have hDone : Rel ρ owner
        (if callEnter && server.stateEnter then
          next nextState newData (.entering prevState prevData current restEvents nextEventsR
            timeoutsR postpone postponed timers t0q cancelled)
        else
          finishTransition server prevState nextState newData current restEvents nextEventsR
            timeoutsR postpone postponed timers t0q cancelled next)
        (if callEnter && server.stateEnter then
          next' (nextState.rename ρ) (newData.rename ρ)
            (.entering (prevState.rename ρ) (prevData.rename ρ) (current.rename ρ)
              (restEvents.map (Event.rename ρ)) (nextEventsR.map (Event.rename ρ))
              (timeoutsR.map (TimeoutAction.rename ρ)) postpone (postponed.map (Event.rename ρ))
              (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref))
        else
          finishTransition (Server.rename ρ server) (prevState.rename ρ) (nextState.rename ρ) (newData.rename ρ)
            (current.rename ρ) (restEvents.map (Event.rename ρ)) (nextEventsR.map (Event.rename ρ))
            (timeoutsR.map (TimeoutAction.rename ρ)) postpone (postponed.map (Event.rename ρ))
            (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref) next') := by
      cases h : callEnter && server.stateEnter with
      | true =>
        simp only [↓reduceIte]
        exact nexts nextState newData (.entering prevState prevData current restEvents nextEventsR
          timeoutsR postpone postponed timers t0q cancelled)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact finishTransition.equivariant owner server prevState nextState newData current restEvents
          nextEventsR timeoutsR postpone postponed timers t0q cancelled nexts
    cases recordEvent with
    | some event =>
      exact holds.equivariant equivariant owner nextState newData (some event) hDone
    | none =>
      dsimp only [Option.map_none]
      cases server.callbacks.histories with
      | false => exact hDone
      | true =>
        refine rel_get fun env _ => ?_
        simp only [Renaming.envOf]
        cases env.recorded with
        | none => exact hDone
        | some term =>
          simp only [Option.map_some]
          cases term with
          | tuple elements =>
            rcases elements with ⟨list⟩
            simp only [Term.rename_tuple]
            match list with
            | [tag, st, history, fresh] =>
              simp only [Term.renameList_cons, Term.renameList_nil]
              cases fresh with
              | cons head tail =>
                simp only [Term.rename_cons]
                refine rel_bind (GenServer.collectFresh.equivariant equivariant.instrumentation owner history
                  (.cons head tail)) fun collected => ?_
                have set := ResultRenamed.set (ρ := ρ) (owner := owner)
                  (related := fun value value' => value' = Renames.rename ρ value)
                  { env with recorded := some (GenServer.serverRecord (.tuple #[nextState, newData]) collected .nil) }
                  hDone
                simpa [Renaming.envOf, GenServer.serverRecord, Term.rename_tuple, Term.renameList_cons,
                  Term.renameList_nil] using
                  GenServer.checked.equivariant equivariant.instrumentation owner
                    (.tuple #[nextState, newData]) collected set
              | _ =>
                simpa [Term.rename_integer, Term.rename_float, Term.rename_atom, Term.rename_bitstring,
                  Term.rename_tuple, Term.rename_map, Term.rename_function, Term.rename_pid,
                  Term.rename_reference, Term.rename_nil] using hDone
            | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
              simpa [Term.renameList_cons, Term.renameList_nil] using hDone
          | _ =>
            simpa [Term.rename_integer, Term.rename_float, Term.rename_atom, Term.rename_bitstring,
              Term.rename_cons, Term.rename_map, Term.rename_function, Term.rename_pid,
              Term.rename_reference, Term.rename_nil] using hDone
  | .cons action rest, nextEventsR, timeoutsR, postpone => by
    simp only [Term.rename_cons, processActions]
    have hBad : ∀ tag : String, Rel ρ owner
        (terminate dispatcher server nextState newData (.error (.tuple #[.atom tag, action])) true)
        (terminate dispatcher (Server.rename ρ server) (nextState.rename ρ) (newData.rename ρ)
          (.error (.tuple #[.atom tag, action.rename ρ])) true) := fun tag => by
      simpa [Renaming.exception, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using
        terminate.equivariant owner dispatcher dispatching server equivariant nextState newData
          (.error (.tuple #[.atom tag, action])) true
    have hCont := fun nextEventsR' timeoutsR' postpone' =>
      processActions.equivariant owner dispatcher dispatching server equivariant prevState prevData
        nextState newData current restEvents postponed timers t0q cancelled callEnter stateCall
        recordEvent nexts rest nextEventsR' timeoutsR' postpone'
    have hParse : parseTimeoutAction (action.rename ρ) = (parseTimeoutAction action).map (TimeoutAction.rename ρ) :=
      parseTimeoutAction.equivariant ρ action
    cases action with
    | atom name =>
      simp only [Term.rename_atom] at hParse hBad ⊢
      by_cases h1 : name = "hibernate"
      · subst h1; exact hCont nextEventsR timeoutsR postpone
      · by_cases h2 : name = "postpone"
        · subst h2
          cases stateCall with
          | true => exact hCont nextEventsR timeoutsR true
          | false => exact hBad "bad_state_enter_action_from_state_function"
        · by_cases h3 : name = "infinity"
          · subst h3
            exact hCont nextEventsR (⟨.atom "timeout", .cancel⟩ :: timeoutsR) postpone
          · simp [h1, h2, h3, parseTimeoutAction]
            exact hBad "bad_action_from_state_function"
    | tuple elements =>
      rcases elements with ⟨list⟩
      match list with
      | [tag, from', reply] =>
        cases tag with
        | atom name =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hParse hBad ⊢
          by_cases h1 : name = "reply"
          · subst h1
            simp only [isFrom_rename]
            cases isFrom from' with
            | true =>
              simp only [↓reduceIte]
              refine rel_bind (GenServer.respondRecorded.equivariant ρ owner
                { dispatcher with histories := server.callbacks.histories }
                (withHistories dispatching server.callbacks.histories) from' reply) fun _ => ?_
              exact hCont nextEventsR timeoutsR postpone
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hBad "bad_action_from_state_function"
          · by_cases h2 : name = "next_event"
            · subst h2
              cases stateCall with
              | false => exact hBad "bad_state_enter_action_from_state_function"
              | true =>
                simp only [isEventType_rename]
                cases isEventType from' with
                | true =>
                  simp only [↓reduceIte]
                  simpa [Event.rename, Renaming.sender] using
                    hCont (⟨from', reply, .untracked⟩ :: nextEventsR) timeoutsR postpone
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact hBad "bad_action_from_state_function"
            · simp [h1, h2]
              rw [hParse]
              cases parseTimeoutAction (.tuple #[.atom name, from', reply]) with
              | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
              | none => exact hBad "bad_action_from_state_function"
        | _ =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at hParse hBad ⊢
          rw [hParse]
          cases parseTimeoutAction (.tuple ⟨[_, from', reply]⟩) with
          | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
          | none => exact hBad "bad_action_from_state_function"
      | [tag, arg] =>
        cases tag with
        | atom name =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hParse hBad ⊢
          by_cases h1 : name = "hibernate"
          · subst h1
            cases arg with
            | atom v =>
              simp only [Term.rename_atom] at hParse hBad ⊢
              by_cases ht : v = "true"
              · subst ht; exact hCont nextEventsR timeoutsR postpone
              · by_cases hf : v = "false"
                · subst hf; exact hCont nextEventsR timeoutsR postpone
                · by_cases hc : v = "cancel"
                  · subst hc
                    simp [parseTimeoutAction, isTimeoutEventType]
                    exact hBad "bad_action_from_state_function"
                  · simp [ht, hf, hc, parseTimeoutAction]
                    exact hBad "bad_action_from_state_function"
            | _ =>
              rw [hParse]
              cases parseTimeoutAction (.tuple ⟨[.atom "hibernate", _]⟩) with
              | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
              | none => exact hBad "bad_action_from_state_function"
          · by_cases h2 : name = "postpone"
            · subst h2
              cases arg with
              | atom v =>
                simp only [Term.rename_atom] at hParse hBad ⊢
                by_cases hf : v = "false"
                · subst hf; exact hCont nextEventsR timeoutsR false
                · by_cases ht : v = "true"
                  · subst ht
                    cases stateCall with
                    | true => exact hCont nextEventsR timeoutsR true
                    | false => exact hBad "bad_action_from_state_function"
                  · by_cases hc : v = "cancel"
                    · subst hc
                      simp [parseTimeoutAction, isTimeoutEventType]
                      exact hBad "bad_action_from_state_function"
                    · simp [hf, ht, hc, parseTimeoutAction]
                      exact hBad "bad_action_from_state_function"
              | _ =>
                rw [hParse]
                cases parseTimeoutAction (.tuple ⟨[.atom "postpone", _]⟩) with
                | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
                | none => exact hBad "bad_action_from_state_function"
            · by_cases h3 : name = "change_callback_module"
              · subst h3
                cases arg with
                | atom _ =>
                  cases stateCall with
                  | true => exact rel_error rfl
                  | false => exact hBad "bad_state_enter_action_from_state_function"
                | _ =>
                  rw [hParse]
                  cases parseTimeoutAction (.tuple ⟨[.atom "change_callback_module", _]⟩) with
                  | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
                  | none => exact hBad "bad_action_from_state_function"
              · by_cases h4 : name = "push_callback_module"
                · subst h4
                  cases arg with
                  | atom _ =>
                    cases stateCall with
                    | true => exact rel_error rfl
                    | false => exact hBad "bad_state_enter_action_from_state_function"
                  | _ =>
                    rw [hParse]
                    cases parseTimeoutAction (.tuple ⟨[.atom "push_callback_module", _]⟩) with
                    | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
                    | none => exact hBad "bad_action_from_state_function"
                · simp [h1, h2, h3, h4]
                  rw [hParse]
                  cases parseTimeoutAction (.tuple #[.atom name, arg]) with
                  | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
                  | none => exact hBad "bad_action_from_state_function"
        | _ =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at hParse hBad ⊢
          rw [hParse]
          cases parseTimeoutAction (.tuple ⟨[_, arg]⟩) with
          | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
          | none => exact hBad "bad_action_from_state_function"
      | [a, b, c, d] =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at hParse hBad ⊢
        simp only [hParse]
        split
        · rename_i parsed hp
          split
          all_goals first
            | (rename_i eq; simp at eq; done)
            | (rw [hp]; exact hCont nextEventsR (parsed :: timeoutsR) postpone)
        · rename_i hp
          split
          all_goals first
            | (rename_i eq; simp at eq; done)
            | (rw [hp]; exact hBad "bad_action_from_state_function")
      | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at hBad ⊢
        simpa [parseTimeoutAction] using hBad "bad_action_from_state_function"
    | _ =>
      rw [hParse]
      cases parseTimeoutAction _ with
      | some parsed => exact hCont nextEventsR (parsed :: timeoutsR) postpone
      | none => exact hBad "bad_action_from_state_function"
  | .integer _, _, _, _ | .float _, _, _, _ | .atom _, _, _, _ | .bitstring .., _, _, _
  | .tuple _, _, _, _ | .map _, _, _, _ | .function .., _, _, _ | .pid _, _, _, _
  | .reference _, _, _, _ => by
    simp only [Term.rename, Term.mapNames, processActions]
    exact rel_error rfl

theorem callbackResult.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (prevState prevData state data : Term) (current : Event) (restEvents nextEventsR : List Event)
    (timeoutsR : List TimeoutAction) (postpone : Bool) (postponed : List Event)
    (timers : List ActiveTimer) (t0q : List ZeroEntry) (cancelled : List (List Nat))
    (stateCall : Bool) (event : Term)
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase)))
    (returned : Term) :
    Rel ρ owner
      (callbackResult dispatcher server prevState prevData state data current restEvents nextEventsR
        timeoutsR postpone postponed timers t0q cancelled stateCall event next returned)
      (callbackResult dispatcher (Server.rename ρ server) (prevState.rename ρ) (prevData.rename ρ)
        (state.rename ρ) (data.rename ρ) (current.rename ρ) (restEvents.map (Event.rename ρ))
        (nextEventsR.map (Event.rename ρ)) (timeoutsR.map (TimeoutAction.rename ρ)) postpone
        (postponed.map (Event.rename ρ)) (timers.map (ActiveTimer.rename ρ))
        (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref) stateCall (event.rename ρ) next'
        (returned.rename ρ)) := by
  unfold callbackResult
  have hRun := fun (nextState newData : Term) (callEnter : Bool) (actions : Term) =>
    processActions.equivariant owner dispatcher dispatching server equivariant prevState prevData
      nextState newData current restEvents postponed timers t0q cancelled callEnter stateCall (some event)
      nexts actions nextEventsR timeoutsR postpone
  have hRunList : ∀ (nextState newData : Term) (callEnter : Bool) (actions : Term),
      Rel ρ owner
        (processActions dispatcher server prevState prevData nextState newData current restEvents
          nextEventsR timeoutsR postpone postponed timers t0q cancelled callEnter stateCall (some event) next
          (listify actions))
        (processActions dispatcher (Server.rename ρ server) (prevState.rename ρ) (prevData.rename ρ)
          (nextState.rename ρ) (newData.rename ρ) (current.rename ρ) (restEvents.map (Event.rename ρ))
          (nextEventsR.map (Event.rename ρ)) (timeoutsR.map (TimeoutAction.rename ρ)) postpone
          (postponed.map (Event.rename ρ)) (timers.map (ActiveTimer.rename ρ))
          (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref) callEnter stateCall
          (some (event.rename ρ)) next' (listify (actions.rename ρ))) := fun nextState newData callEnter actions => by
    have hl := listify.equivariant ρ actions
    simp only [TRel, rename_term] at hl
    rw [hl]
    exact hRun nextState newData callEnter (listify actions)
  have hTerm := fun (st d : Term) (ex : Exception) =>
    terminate.equivariant owner dispatcher dispatching server equivariant st d ex true
  have hBad : Rel ρ owner
      (terminate dispatcher server state data
        (.error (.tuple #[.atom "bad_return_from_state_function", returned])) true)
      (terminate dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (.error (.tuple #[.atom "bad_return_from_state_function", returned.rename ρ])) true) := by
    simpa [Renaming.exception, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using
      hTerm state data (.error (.tuple #[.atom "bad_return_from_state_function", returned]))
  have hBadEnter : Rel ρ owner
      (terminate dispatcher server state data
        (.error (.tuple #[.atom "bad_state_enter_return_from_state_function", returned])) true)
      (terminate dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (.error (.tuple #[.atom "bad_state_enter_return_from_state_function", returned.rename ρ])) true) := by
    simpa [Renaming.exception, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using
      hTerm state data (.error (.tuple #[.atom "bad_state_enter_return_from_state_function", returned]))
  cases returned with
  | atom name =>
    simp only [Term.rename_atom] at hBad ⊢
    by_cases h1 : name = "keep_state_and_data"
    · subst h1; exact hRun state data false .nil
    · by_cases h2 : name = "repeat_state_and_data"
      · subst h2; exact hRun state data true .nil
      · by_cases h3 : name = "stop"
        · subst h3
          exact holds.equivariant equivariant owner state data (some event) (hTerm state data (.exit (.atom "normal")))
        · simpa [h1, h2, h3] using hBad
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [tag, a] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hBad ⊢
        by_cases h1 : name = "keep_state"
        · subst h1; exact hRun state a false .nil
        · by_cases h2 : name = "keep_state_and_data"
          · subst h2; exact hRunList state data false a
          · by_cases h3 : name = "repeat_state"
            · subst h3; exact hRun state a true .nil
            · by_cases h4 : name = "repeat_state_and_data"
              · subst h4; exact hRunList state data true a
              · by_cases h5 : name = "stop"
                · subst h5
                  exact holds.equivariant equivariant owner state data (some event) (hTerm state data (.exit a))
                · simpa [h1, h2, h3, h4, h5] using hBad
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hBad
    | [tag, a, b] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hBad hBadEnter ⊢
        by_cases h1 : name = "next_state"
        · subst h1
          simp only [exactEq_rename]
          split
          · exact hRun state b false .nil
          · cases stateCall with
            | true => exact hRun a b true .nil
            | false => exact hBadEnter
        · by_cases h2 : name = "keep_state"
          · subst h2; exact hRunList state a false b
          · by_cases h3 : name = "repeat_state"
            · subst h3; exact hRunList state a true b
            · by_cases h4 : name = "stop"
              · subst h4
                exact holds.equivariant equivariant owner state b (some event) (hTerm state b (.exit a))
              · by_cases h5 : name = "stop_and_reply"
                · subst h5
                  have hl := listify.equivariant ρ b
                  simp only [TRel, rename_term] at hl
                  simpa [hl] using replyThenTerminate.equivariant owner dispatcher dispatching server equivariant
                    state data a event (listify b)
                · simpa [h1, h2, h3, h4, h5] using hBad
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hBad
    | [tag, a, b, c] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hBad hBadEnter ⊢
        by_cases h1 : name = "next_state"
        · subst h1
          simp only [exactEq_rename]
          split
          · exact hRunList state b false c
          · cases stateCall with
            | true => exact hRunList a b true c
            | false => exact hBadEnter
        · by_cases h2 : name = "stop_and_reply"
          · subst h2
            have hl := listify.equivariant ρ b
            simp only [TRel, rename_term] at hl
            simpa [hl] using replyThenTerminate.equivariant owner dispatcher dispatching server equivariant
              state c a event (listify b)
          · simpa [h1, h2] using hBad
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hBad
    | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ =>
      simpa [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using hBad
  | _ => simpa [Term.rename, Term.mapNames] using hBad

theorem callHandleEvent.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (prevState prevData state data : Term) (callbackEvent current : Event)
    (restEvents nextEventsR : List Event) (timeoutsR : List TimeoutAction) (postpone : Bool)
    (postponed : List Event) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat)) (stateCall : Bool)
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase))) :
    Rel ρ owner
      (callHandleEvent dispatcher server prevState prevData state data callbackEvent current restEvents
        nextEventsR timeoutsR postpone postponed timers t0q cancelled stateCall next)
      (callHandleEvent dispatcher (Server.rename ρ server) (prevState.rename ρ) (prevData.rename ρ)
        (state.rename ρ) (data.rename ρ) (callbackEvent.rename ρ) (current.rename ρ)
        (restEvents.map (Event.rename ρ)) (nextEventsR.map (Event.rename ρ))
        (timeoutsR.map (TimeoutAction.rename ρ)) postpone (postponed.map (Event.rename ρ))
        (timers.map (ActiveTimer.rename ρ)) (t0q.map (ZeroEntry.rename ρ)) (cancelled.map ρ.ref)
        stateCall next') := by
  unfold callHandleEvent
  simp only [historyEvent.equivariant]
  have hCall : Rel ρ owner
      (GenServer.callback server.callbacks.«handle_event/4» (· callbackEvent.type callbackEvent.content state data))
      (GenServer.callback server.callbacks.«handle_event/4»
        (· (callbackEvent.type.rename ρ) (callbackEvent.content.rename ρ) (state.rename ρ) (data.rename ρ))) := by
    unfold GenServer.callback
    cases found : server.callbacks.«handle_event/4» with
    | none => exact rel_error rfl
    | some handle => exact equivariant.2.2.1 handle found owner callbackEvent.type callbackEvent.content state data
  have hRet := fun returned =>
    callbackResult.equivariant owner dispatcher dispatching server equivariant prevState prevData state data
      current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled stateCall
      (historyEvent callbackEvent) nexts returned
  refine rel_tryWith hCall hRet fun exception => ?_
  cases exception with
  | throw returned => exact hRet returned
  | error reason =>
    exact terminate.equivariant owner dispatcher dispatching server equivariant prevState prevData (.error reason) false
  | exit reason =>
    exact terminate.equivariant owner dispatcher dispatching server equivariant prevState prevData (.exit reason) false
  | exhausted =>
    exact terminate.equivariant owner dispatcher dispatching server equivariant prevState prevData .exhausted false

/-! ### Message handling and server loop -/

theorem handleMessage.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data : Term) (postponed : List Event) (timers : List ActiveTimer)
    (cancelled : List (List Nat))
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase)))
    {discard discard' : List (List Nat) → Result}
    (discards : ∀ cancelled, Rel ρ owner (discard cancelled) (discard' (cancelled.map ρ.ref)))
    (sender : Sender) (message : Term) :
    Rel ρ owner
      (handleMessage dispatcher server state data postponed timers cancelled next discard sender message)
      (handleMessage dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (postponed.map (Event.rename ρ)) (timers.map (ActiveTimer.rename ρ)) (cancelled.map ρ.ref)
        next' discard' (ρ.sender sender) (message.rename ρ)) := by
  unfold handleMessage
  have hDispatch := fun (event : Event) (timers' : List ActiveTimer) =>
    callHandleEvent.equivariant owner dispatcher dispatching server equivariant state data state data
      event event [] [] [] false postponed timers' [] cancelled true nexts
  have hInfo : Rel ρ owner
      (callHandleEvent dispatcher server state data state data ⟨.atom "info", message, sender⟩
        ⟨.atom "info", message, sender⟩ [] [] [] false postponed timers [] cancelled true next)
      (callHandleEvent dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (state.rename ρ) (data.rename ρ) ⟨.atom "info", message.rename ρ, ρ.sender sender⟩
        ⟨.atom "info", message.rename ρ, ρ.sender sender⟩ [] [] [] false
        (postponed.map (Event.rename ρ)) (timers.map (ActiveTimer.rename ρ)) [] (cancelled.map ρ.ref)
        true next') :=
    hDispatch ⟨.atom "info", message, sender⟩ timers
  cases message with
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [tag, second] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hInfo ⊢
        by_cases hcast : name = "$gen_cast"
        · subst hcast; exact hDispatch ⟨.atom "cast", second, sender⟩ timers
        · simpa [hcast] using hInfo
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hInfo
    | [tag, second, third] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hInfo ⊢
        by_cases h1 : name = "system"
        · subst h1
          cases third with
          | tuple inner =>
            rcases inner with ⟨ilist⟩
            match ilist with
            | [itag, reason] =>
              cases itag with
              | atom iname =>
                simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
                by_cases hterm : iname = "terminate"
                · subst hterm
                  refine rel_bind (GenServer.respond.equivariant ρ owner dispatcher dispatching second (.atom "ok"))
                    fun _ => ?_
                  exact terminate.equivariant owner dispatcher dispatching server equivariant state data (.exit reason) true
                · simpa [hterm, Renaming.exception] using
                    (rel_error rfl : Rel ρ owner (.error (Exception.exhaustedBy "system messages are not modeled")) _)
              | _ => simp [Term.rename, Term.mapNames, Term.mapNamesList]; exact rel_error rfl
            | [] | [_] | _ :: _ :: _ :: _ =>
              simp [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]; exact rel_error rfl
          | _ => simp [Term.rename, Term.mapNames]; exact rel_error rfl
        · by_cases h2 : name = "EXIT"
          · subst h2
            cases second with
            | pid source =>
              simp only [Term.rename_pid, Renaming.name_pidEq] at hInfo ⊢
              split
              · exact terminate.equivariant owner dispatcher dispatching server equivariant state data (.exit third) true
              · exact hInfo
            | _ => simpa [Term.rename, Term.mapNames] using hInfo
          · by_cases h3 : name = "$gen_call"
            · subst h3
              simpa [Event.rename, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using
                hDispatch ⟨.tuple #[.atom "call", second], third, sender⟩ timers
            · by_cases h4 : name = "timeout"
              · subst h4
                cases second with
                | reference ref =>
                  simp only [Term.rename_reference, findTimer_rename, containsRef_rename, removeRef_rename] at hInfo ⊢
                  cases findTimer third timers with
                  | some timer =>
                    simp only [Option.map_some, Renaming.ref_pidEq, removeTimer_rename]
                    split
                    · exact hDispatch ⟨third, timer.message, .timer⟩ (removeTimer third timers)
                    · split
                      · exact discards (removeRef ref cancelled)
                      · exact hInfo
                  | none =>
                    simp only [Option.map_none]
                    split
                    · exact discards (removeRef ref cancelled)
                    · exact hInfo
                | _ => simpa [Term.rename, Term.mapNames] using hInfo
              · simpa [h1, h2, h3, h4] using hInfo
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hInfo
    | [] | [_] | _ :: _ :: _ :: _ :: _ =>
      simpa [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using hInfo
  | _ => simpa [Term.rename, Term.mapNames] using hInfo

theorem receiveMessage.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data : Term) (postponed : List Event) (timers : List ActiveTimer)
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase))) :
    ∀ (fuel : Nat) (cancelled : List (List Nat)),
    Rel ρ owner
      (receiveMessage dispatcher server state data postponed timers next fuel cancelled)
      (receiveMessage dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (postponed.map (Event.rename ρ)) (timers.map (ActiveTimer.rename ρ)) next' fuel (cancelled.map ρ.ref))
  | 0, _ => rel_error rfl
  | fuel + 1, cancelled => by
    unfold receiveMessage
    refine rel_receive (fun _ _ _ _ => rfl) fun found => ?_
    cases found with
    | none => exact rel_error rfl
    | some received =>
      rcases received with ⟨sender, message⟩
      exact handleMessage.equivariant owner dispatcher dispatching server equivariant state data postponed
        timers cancelled nexts
        (fun cancelled' => receiveMessage.equivariant owner dispatcher dispatching server equivariant
          state data postponed timers nexts fuel cancelled')
        sender message

theorem actT0q.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data : Term) (postponed : List Event) (timers : List ActiveTimer)
    (cancelled : List (List Nat))
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase))) :
    ∀ t0q : List ZeroEntry,
    Rel ρ owner
      (actT0q dispatcher server state data postponed timers cancelled next t0q)
      (actT0q dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ)
        (postponed.map (Event.rename ρ)) (timers.map (ActiveTimer.rename ρ)) (cancelled.map ρ.ref)
        next' (t0q.map (ZeroEntry.rename ρ)))
  | [] => by
    simp only [List.map_nil, actT0q, List.length_map]
    exact receiveMessage.equivariant owner dispatcher dispatching server equivariant state data postponed
      timers nexts (cancelled.length + 1) cancelled
  | entry :: restT0q => by
    simp only [List.map_cons, actT0q, findTimer_rename]
    cases findTimer entry.kind timers with
    | none =>
      exact actT0q.equivariant owner dispatcher dispatching server equivariant state data postponed
        timers cancelled nexts restT0q
    | some timer =>
      simp only [Option.map_some, Renaming.ref_pidEq, removeTimer_rename]
      split
      · exact callHandleEvent.equivariant owner dispatcher dispatching server equivariant state data state data
          ⟨entry.kind, timer.message, .timer⟩ ⟨entry.kind, timer.message, .timer⟩ [] [] [] false
          postponed (removeTimer entry.kind timers) restT0q cancelled true nexts
      · exact actT0q.equivariant owner dispatcher dispatching server equivariant state data postponed
          timers cancelled nexts restT0q

theorem act.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data : Term)
    {next next' : Term → Term → Phase → Result}
    (nexts : ∀ state data phase,
      Rel ρ owner (next state data phase) (next' (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase)))
    (phase : Phase) :
    Rel ρ owner
      (act dispatcher server state data next phase)
      (act dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ) next' (Phase.rename ρ phase)) := by
  cases phase with
  | ready queue postponed timers t0q cancelled =>
    cases queue with
    | nil =>
      exact actT0q.equivariant owner dispatcher dispatching server equivariant state data postponed
        timers cancelled nexts t0q
    | cons event restEvents =>
      exact callHandleEvent.equivariant owner dispatcher dispatching server equivariant state data state data
        event event restEvents [] [] false postponed timers t0q cancelled true nexts
  | entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled =>
    exact callHandleEvent.equivariant owner dispatcher dispatching server equivariant prevState prevData
      state data ⟨.atom "enter", prevState, .untracked⟩ current restEvents nextEventsR timeoutsR
      postpone postponed timers t0q cancelled false nexts

theorem iterating.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (fuel : Nat) (state data : Term) (phase : Phase) {next next' : Term → Result}
    (rest : ∀ argument, Rel ρ owner (next argument) (next' (argument.rename ρ))) :
    Rel ρ owner (iterating callbacks fuel state data phase next)
      (iterating callbacks fuel (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase) next') := by
  have related := equivariant.2.2.2.2.2.2.1
  unfold iterating
  have obsEq : Term.tuple #[state.rename ρ, data.rename ρ] = (Term.tuple #[state, data]).rename ρ := by
    simp [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
  have recurring : ∀ (verdict history : Term), Rel ρ owner
      (GenServer.verdicts (.tuple #[state, data]) history callbacks.recurs fun again =>
        .request (.iterate fuel (.tuple ⟨.tuple #[state, data] :: phase.toTerm :: verdict :: again⟩)) next)
      (GenServer.verdicts (.tuple #[state.rename ρ, data.rename ρ]) (history.rename ρ) callbacks.recurs fun again =>
        .request (.iterate fuel (.tuple ⟨.tuple #[state.rename ρ, data.rename ρ] :: (Phase.rename ρ phase).toTerm ::
          verdict.rename ρ :: again⟩)) next') := fun verdict history => by
    rw [obsEq]
    exact GenServer.verdicts.equivariant (.tuple #[state, data]) history related fun again =>
      rel_request (by simp [Renaming.request, Term.rename_tuple, Term.renameList_eq]) fun _ => rest _
  cases settled : callbacks.settles with
  | none =>
    cases recurs : callbacks.recurs with
    | nil =>
      exact rel_request (by simp [Renaming.request, Term.rename_tuple, Term.renameList_cons]) fun _ => rest _
    | cons first others =>
      rw [recurs] at recurring
      have start : ∀ history, Rel ρ owner
          (do
            let verdict ← Result.ok (Term.atom "true")
            GenServer.verdicts (.tuple #[state, data]) history (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨.tuple #[state, data] :: phase.toTerm :: verdict :: again⟩)) next)
          (do
            let verdict ← Result.ok (Term.atom "true")
            GenServer.verdicts (.tuple #[state.rename ρ, data.rename ρ]) (history.rename ρ) (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨.tuple #[state.rename ρ, data.rename ρ] ::
                (Phase.rename ρ phase).toTerm :: verdict :: again⟩)) next') :=
        fun history => rel_bind (rel_pure (by simp)) fun verdict => recurring verdict history
      dsimp only
      split
      · refine rel_get fun env _ => ?_
        simp only [Renaming.envOf, GenServer.historyOf_rename]
        exact start _
      · exact start .nil
  | some settles =>
    cases recurs : callbacks.recurs with
    | nil =>
      have start : ∀ history, Rel ρ owner
          (do
            let verdict ← settles (.tuple #[state, data]) history
            .request (.iterate fuel (.tuple #[.tuple #[state, data], phase.toTerm, verdict])) next)
          (do
            let verdict ← settles (.tuple #[state.rename ρ, data.rename ρ]) (history.rename ρ)
            .request (.iterate fuel (.tuple #[.tuple #[state.rename ρ, data.rename ρ],
              (Phase.rename ρ phase).toTerm, verdict])) next') := fun history => by
        rw [obsEq]
        exact rel_bind (equivariant.2.2.2.2.2.1 settles settled owner (.tuple #[state, data]) history) fun verdict =>
          rel_request (by simp [Renaming.request, Term.rename_tuple, Term.renameList_cons]) fun _ => rest _
      dsimp only
      split
      · refine rel_get fun env _ => ?_
        simp only [Renaming.envOf, GenServer.historyOf_rename]
        exact start _
      · exact start .nil
    | cons first others =>
      rw [recurs] at recurring
      have start : ∀ history, Rel ρ owner
          (do
            let verdict ← settles (.tuple #[state, data]) history
            GenServer.verdicts (.tuple #[state, data]) history (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨.tuple #[state, data] :: phase.toTerm :: verdict :: again⟩)) next)
          (do
            let verdict ← settles (.tuple #[state.rename ρ, data.rename ρ]) (history.rename ρ)
            GenServer.verdicts (.tuple #[state.rename ρ, data.rename ρ]) (history.rename ρ) (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨.tuple #[state.rename ρ, data.rename ρ] ::
                (Phase.rename ρ phase).toTerm :: verdict :: again⟩)) next') := fun history => by
        rw [obsEq]
        refine rel_bind (equivariant.2.2.2.2.2.1 settles settled owner (.tuple #[state, data]) history) fun verdict => ?_
        rw [← obsEq]
        exact recurring verdict history
      dsimp only
      split
      · refine rel_get fun env _ => ?_
        simp only [Renaming.envOf, GenServer.historyOf_rename]
        exact start _
      · exact start .nil

theorem turn.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ) :
    ∀ bound argument, Rel ρ owner (turn dispatcher server bound argument)
      (turn dispatcher (Server.rename ρ server) bound (argument.rename ρ))
  | 0, _ => rel_error rfl
  | bound + 1, argument => by
    cases argument with
    | tuple elements =>
      rcases elements with ⟨list⟩
      match list with
      | first :: phase :: rest =>
        cases first with
        | tuple inner =>
          rcases inner with ⟨ilist⟩
          match ilist with
          | [state, data] =>
            simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, turn]
            have hp := Phase.ofTerm.equivariant ρ phase
            simp only [TRel, rename_option] at hp
            rw [hp]
            cases Phase.ofTerm phase with
            | none => exact rel_error rfl
            | some decoded =>
              exact act.equivariant owner dispatcher dispatching server equivariant state data
                (fun state' data' phase' =>
                  iterating.equivariant equivariant owner 0 state' data' phase'
                    (turn.equivariant owner dispatcher dispatching server equivariant bound))
                decoded
          | [] | [_] | _ :: _ :: _ :: _ =>
            simp [turn, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
            exact rel_error rfl
        | _ =>
          simp [turn, Term.rename, Term.mapNames, Term.mapNamesList]
          exact rel_error rfl
      | [] | [_] =>
        simp [turn, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil]
        exact rel_error rfl
    | _ =>
      simp [turn, Term.rename, Term.mapNames]
      exact rel_error rfl

theorem serve.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state data : Term) (phase : Phase) :
    Rel ρ owner (serve dispatcher server state data phase)
      (serve dispatcher (Server.rename ρ server) (state.rename ρ) (data.rename ρ) (Phase.rename ρ phase)) := by
  unfold serve
  cases h : GenServer.depth dispatcher with
  | zero => exact rel_error rfl
  | succ fuel =>
    exact iterating.equivariant equivariant owner fuel state data phase
      (turn.equivariant owner dispatcher dispatching server equivariant (fuel + 1))

/-! ### Initialization and startup -/

theorem enter.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (parent self : PID) (state data actions : Term) :
    Rel ρ owner (enter dispatcher module callbacks parent self state data actions)
      (enter dispatcher (module.rename ρ) callbacks (ρ.name parent) (ρ.name self)
        (state.rename ρ) (data.rename ρ) (actions.rename ρ)) := by
  unfold enter
  have hList := listify.equivariant ρ actions
  simp only [TRel, rename_term] at hList
  have hApp := appendProper.equivariant ρ (.cons (.tuple #[.atom "postpone", .atom "false"]) .nil) (listify actions)
  simp only [TRel, rename_option, Term.rename_cons, Term.rename_tuple,
    Term.renameList_cons, Term.renameList_nil, Term.rename_atom, Term.rename_nil] at hApp
  rw [hList, hApp]
  cases appendProper (.cons (.tuple #[.atom "postpone", .atom "false"]) .nil) (listify actions) with
  | none => exact rel_error rfl
  | some actions1 =>
    simp only [Option.map_some]
    let fallbackServer : Server := ⟨module, callbacks, parent, self, false⟩
    have hOnMode : ∀ returned : Term, Rel ρ owner
        (match parseCallbackMode returned with
          | .handleEventFunction stateEnter =>
            let server : Server := ⟨module, callbacks, parent, self, stateEnter⟩
            let initEvent : Event := ⟨.atom "internal", .atom "init_state", .untracked⟩
            processActions dispatcher server state data state data initEvent [] [] [] false [] [] [] []
              true true none (serve dispatcher server) actions1
          | .stateFunctions _ =>
            .error (Exception.exhaustedBy "gen_statem state_functions callback mode is not modeled")
          | .invalid =>
            terminate dispatcher fallbackServer state data
              (.error (.tuple #[.atom "bad_return_from_callback_mode", returned])) true
          | .improper =>
            .error (.error (.atom "function_clause")))
        (match parseCallbackMode (returned.rename ρ) with
          | .handleEventFunction stateEnter =>
            let server : Server := ⟨module.rename ρ, callbacks, ρ.name parent, ρ.name self, stateEnter⟩
            let initEvent : Event := ⟨.atom "internal", .atom "init_state", .untracked⟩
            processActions dispatcher server (state.rename ρ) (data.rename ρ) (state.rename ρ) (data.rename ρ)
              initEvent [] [] [] false [] [] [] [] true true none (serve dispatcher server) (actions1.rename ρ)
          | .stateFunctions _ =>
            .error (Exception.exhaustedBy "gen_statem state_functions callback mode is not modeled")
          | .invalid =>
            terminate dispatcher (Server.rename ρ fallbackServer) (state.rename ρ) (data.rename ρ)
              (.error (.tuple #[.atom "bad_return_from_callback_mode", returned.rename ρ])) true
          | .improper =>
            .error (.error (.atom "function_clause"))) := fun returned => by
      rw [parseCallbackMode_rename]
      cases parseCallbackMode returned with
      | handleEventFunction stateEnter =>
        let server : Server := ⟨module, callbacks, parent, self, stateEnter⟩
        let initEvent : Event := ⟨.atom "internal", .atom "init_state", .untracked⟩
        simpa [server, initEvent, Server.rename, Event.rename, Renaming.sender] using
          processActions.equivariant owner dispatcher dispatching server equivariant state data state data
            initEvent [] [] [] [] [] true true none
            (serve.equivariant owner dispatcher dispatching server equivariant) actions1 [] [] false
      | stateFunctions _ => exact rel_error rfl
      | invalid =>
        simpa [Renaming.exception, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using
          terminate.equivariant owner dispatcher dispatching fallbackServer equivariant state data
            (.error (.tuple #[.atom "bad_return_from_callback_mode", returned])) true
      | improper => exact rel_error rfl
    have hMode : Rel ρ owner (GenServer.callback callbacks.«callback_mode/0» id)
        (GenServer.callback callbacks.«callback_mode/0» id) := by
      unfold GenServer.callback
      cases found : callbacks.«callback_mode/0» with
      | none => exact rel_error rfl
      | some mode => exact equivariant.1 mode found owner
    refine rel_tryWith hMode hOnMode fun exception => ?_
    cases exception with
    | throw returned => exact hOnMode returned
    | error reason =>
      exact terminate.equivariant owner dispatcher dispatching fallbackServer equivariant state data
        (.error reason) false
    | exit reason =>
      exact terminate.equivariant owner dispatcher dispatching fallbackServer equivariant state data
        (.exit reason) false
    | exhausted =>
      exact terminate.equivariant owner dispatcher dispatching fallbackServer equivariant state data
        .exhausted false

theorem initialized.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (starter self : PID) (returned : Term) :
    Rel ρ owner (initialized dispatcher module callbacks starter self returned)
      (initialized dispatcher (module.rename ρ) callbacks (ρ.name starter) (ρ.name self) (returned.rename ρ)) := by
  unfold initialized
  have hBad : Rel ρ owner
      (if callbacks.hasFormatStatus.getD (hasFormatStatus dispatcher module) then
        (.error (Exception.exhaustedBy "format_status callbacks are not modeled") : Result)
      else .error (.exit (.tuple #[.atom "bad_return_from_init", returned])))
      (if callbacks.hasFormatStatus.getD (hasFormatStatus dispatcher (module.rename ρ)) then
        (.error (Exception.exhaustedBy "format_status callbacks are not modeled") : Result)
      else .error (.exit (.tuple #[.atom "bad_return_from_init", returned.rename ρ]))) := by
    rw [hasFormatStatus_rename]
    split
    · exact rel_error rfl
    · exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil])
  cases returned with
  | atom name =>
    simp only [Term.rename_atom] at hBad ⊢
    by_cases h : name = "ignore"
    · subst h
      refine rel_bind (GenServer.reply.equivariant ρ owner dispatcher dispatching starter (.pid self) "nack"
        (.atom "ignore")) fun _ => rel_error rfl
    · simpa [h] using hBad
  | tuple elements =>
    rcases elements with ⟨list⟩
    match list with
    | [tag, arg] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hBad ⊢
        by_cases h1 : name = "stop"
        · subst h1; exact rel_error rfl
        · by_cases h2 : name = "error"
          · subst h2
            refine rel_bind (GenServer.reply.equivariant ρ owner dispatcher dispatching starter (.pid self) "nack"
              (.tuple #[.atom "error", arg])) fun _ => rel_error rfl
          · simpa [h1, h2] using hBad
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hBad
    | [tag, state, data] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hBad ⊢
        by_cases h : name = "ok"
        · subst h
          refine holds.equivariant equivariant owner state data none ?_
          refine rel_bind (GenServer.reply.equivariant ρ owner dispatcher dispatching starter (.pid self) "ack"
            (.tuple #[.atom "ok", .pid self])) fun _ => ?_
          exact enter.equivariant owner dispatcher dispatching module callbacks equivariant starter self state data .nil
        · simpa [h] using hBad
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hBad
    | [tag, state, data, actions] =>
      cases tag with
      | atom name =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at hBad ⊢
        by_cases h : name = "ok"
        · subst h
          refine holds.equivariant equivariant owner state data none ?_
          refine rel_bind (GenServer.reply.equivariant ρ owner dispatcher dispatching starter (.pid self) "ack"
            (.tuple #[.atom "ok", .pid self])) fun _ => ?_
          exact enter.equivariant owner dispatcher dispatching module callbacks equivariant starter self state data actions
        · simpa [h] using hBad
      | _ => simpa [Term.rename, Term.mapNames, Term.mapNamesList] using hBad
    | [] | [_] | _ :: _ :: _ :: _ :: _ :: _ =>
      simpa [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] using hBad
  | _ => simpa [Term.rename, Term.mapNames] using hBad

theorem server.initializing.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter self : PID) :
    Rel ρ owner (server.initializing dispatcher module callbacks argument starter self)
      (server.initializing dispatcher (module.rename ρ) callbacks (argument.rename ρ)
        (ρ.name starter) (ρ.name self)) := by
  unfold server.initializing
  have initializes : Rel ρ owner (GenServer.callback callbacks.«init/1» (· argument))
      (GenServer.callback callbacks.«init/1» (· (argument.rename ρ))) := by
    unfold GenServer.callback
    cases found : callbacks.«init/1» with
    | none => exact rel_error rfl
    | some init => exact equivariant.2.1 init found owner argument
  refine rel_tryWith initializes
    (fun returned => initialized.equivariant owner dispatcher dispatching module callbacks equivariant
      starter self returned) fun exception => ?_
  cases exception with
  | throw returned =>
    exact initialized.equivariant owner dispatcher dispatching module callbacks equivariant starter self returned
  | error reason =>
    dsimp only [Renaming.exception]
    rw [hasFormatStatus_rename]
    split
    · exact rel_error rfl
    · refine rel_bind (GenServer.reply.equivariant ρ owner dispatcher dispatching starter (.pid self) "nack"
        (.tuple #[.atom "error", reason])) fun _ => ?_
      exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil])
  | exit reason =>
    dsimp only [Renaming.exception]
    rw [hasFormatStatus_rename]
    split
    · exact rel_error rfl
    · refine rel_bind (GenServer.reply.equivariant ρ owner dispatcher dispatching starter (.pid self) "nack"
        (.tuple #[.atom "error", reason])) fun _ => ?_
      exact rel_error rfl
  | exhausted => exact rel_error rfl

theorem server.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter : PID) (parent ancestors : Term) :
    Rel ρ owner (server dispatcher module callbacks argument starter parent ancestors)
      (server dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter)
        (parent.rename ρ) (ancestors.rename ρ)) := by
  unfold server
  refine rel_get fun env _ => ?_
  have set := ResultRenamed.set (ρ := ρ) (owner := owner)
    (related := fun value value' => value' = Renames.rename ρ value)
    { env with pdict := [(.atom "$initial_call", GenServer.initialCall module),
        (.atom "$ancestors", .cons parent ancestors)] }
    (server.initializing.equivariant owner dispatcher dispatching module callbacks equivariant argument starter
      env.currentPid)
  have same : ρ.envOf owner { env with pdict := [(.atom "$initial_call", GenServer.initialCall module),
      (.atom "$ancestors", .cons parent ancestors)] } =
      { ρ.envOf owner env with pdict := [(.atom "$initial_call", GenServer.initialCall (module.rename ρ)),
        (.atom "$ancestors", .cons (parent.rename ρ) (ancestors.rename ρ))] } := by
    simp [Renaming.envOf, Renaming.pairs, GenServer.initialCall, Term.rename_tuple, Term.renameList_cons]
  rw [same] at set
  exact set

theorem answer.equivariant (ρ : Renaming) (monitor : List Nat) (child : PID) (message : Term) :
    TRel ρ (answer monitor child message) (answer (ρ.ref monitor) (ρ.name child) (message.rename ρ)) := by
  lynx_injected_equivariant

theorem start.spawned.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter monitor : PID)
    (parent ancestors : Term) :
    Rel ρ owner (start.spawned dispatcher module callbacks argument starter monitor parent ancestors)
      (start.spawned dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter)
        (ρ.ref monitor) (parent.rename ρ) (ancestors.rename ρ)) := by
  lynx_injected_equivariant

theorem start.spawning.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter monitor : PID) (ancestors : Term) :
    Rel ρ owner (start.spawning dispatcher module callbacks argument starter monitor ancestors)
      (start.spawning dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter)
        (ρ.ref monitor) (ancestors.rename ρ)) := by
  lynx_injected_equivariant

theorem start.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) :
    Rel ρ owner (start dispatcher module callbacks argument)
      (start dispatcher (module.rename ρ) callbacks (argument.rename ρ)) := by
  unfold start
  cases module with
  | atom name =>
    simp only [Term.rename_atom]
    refine rel_get fun env fits => ?_
    have owned := fits.owned
    have one := fits.one
    have monitor : ρ.ref (env.currentPid ++ [env.refCounter + 1]) =
        (ρ.envOf owner env).currentPid ++ [(ρ.envOf owner env).refCounter + 1] := by
      simp [Renaming.ref, Renaming.envOf, owned, one]
    have ancestry : (GenServer.ancestors env.pdict).rename ρ = GenServer.ancestors (ρ.envOf owner env).pdict := by
      have := GenServer.ancestors.equivariant ρ env.pdict
      simp only [TRel, rename_term] at this
      rw [← this]
      simp [Renaming.envOf, Renaming.pairs, Term.renameEntries_eq]
    have spawning := start.spawning.equivariant owner dispatcher dispatching (.atom name) callbacks equivariant
      argument env.currentPid (env.currentPid ++ [env.refCounter + 1]) (GenServer.ancestors env.pdict)
    simpa [Renaming.envOf, monitor, ancestry] using spawning
  | _ =>
    simp only [Term.rename, Term.mapNames]
    exact rel_error rfl

theorem startWithOptions.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument options : Term) :
    Rel ρ owner (startWithOptions dispatcher module callbacks argument options)
      (startWithOptions dispatcher (module.rename ρ) callbacks (argument.rename ρ) (options.rename ρ)) := by
  unfold startWithOptions
  cases module with
  | atom name =>
    simp only [Term.rename_atom]
    cases options with
    | nil =>
      exact start.equivariant owner dispatcher dispatching (.atom name) callbacks equivariant argument
    | cons _ _ =>
      simp only [Term.rename_cons]
      exact rel_error rfl
    | _ =>
      simp only [Term.rename, Term.mapNames]
      exact rel_error rfl
  | _ =>
    simp only [Term.rename, Term.mapNames]
    exact rel_error rfl

/-! ### Client helpers (`Erlang.gen_statem`) -/

theorem doForProc.equivariant (ρ : Renaming) (process : Term) :
    XRel ρ (doForProc process) (doForProc (process.rename ρ)) := by
  lynx_injected_equivariant

theorem callTimeout.equivariant (ρ : Renaming) (timeout : Term) :
    TRel ρ (callTimeout timeout) (callTimeout (timeout.rename ρ)) := by
  lynx_injected_equivariant

theorem statemCallCaught.equivariant (ρ : Renaming) (owner : PID)
    {call call' : Result} (arguments : List Term) (calls : Rel ρ owner call call') :
    Rel ρ owner (statemCallCaught call arguments)
      (statemCallCaught call' (Term.renameList ρ arguments)) := by
  lynx_injected_equivariant

theorem replyActions.equivariant (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ) (replies : Term) :
    Rel ρ owner (replyActions dispatcher replies)
      (replyActions dispatcher (replies.rename ρ)) := by
  lynx_injected_equivariant

end Lynx.Servers.GenStatem

end
