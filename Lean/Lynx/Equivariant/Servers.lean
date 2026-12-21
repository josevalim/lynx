module

public import Lynx.Servers
public import Lynx.Equivariant.Builtins

public section

/-! The library a law's root runs, related to itself by every renaming
(`Lynx.Concurrent.Equivariant.Rel`) when the callbacks it is given are: the
closure search needs it of the root (`Lynx.Servers.safely_of_closed`). -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

namespace Client

/-- Callbacks of a client related to themselves by a renaming. -/
@[expose] def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
  (∀ init, callbacks.«init/2» = some init → ∀ owner servers argument,
    Rel ρ owner (init servers argument) (init (servers.rename ρ) (argument.rename ρ))) ∧
  (∀ callback, callbacks.«turn/1» = some callback → ∀ owner state, Rel ρ owner (callback state) (callback (state.rename ρ)))

theorem domainOf.elements.equivariant (ρ : Renaming) (list : Term) :
    XRel ρ (domainOf.elements list) (domainOf.elements (list.rename ρ)) := by
  lynx_injected_equivariant

theorem domainOf.integers.equivariant (ρ : Renaming) (first : Int) :
    ∀ count, domainOf.integers first count = Term.renameList ρ (domainOf.integers first count)
  | 0 => rfl
  | count + 1 => by
    simp only [domainOf.integers, Term.renameList_cons, Term.rename_integer]
    rw [← domainOf.integers.equivariant ρ (first + 1) count]

theorem domainOf.equivariant (ρ : Renaming) (enumerable : Term) :
    XRel ρ (domainOf enumerable) (domainOf (enumerable.rename ρ)) := by
  lynx_injected_equivariant

theorem choose.equivariant (ρ : Renaming) (owner : PID) (enumerable : Term) :
    Rel ρ owner (choose enumerable) (choose (enumerable.rename ρ)) := by
  lynx_injected_equivariant

theorem choices.available.equivariant (ρ : Renaming) (clauses : Term) :
    XRel ρ (choices.available clauses) (choices.available (clauses.rename ρ)) := by
  lynx_injected_equivariant

theorem choices.equivariant (ρ : Renaming) (owner : PID) (clauses : Term) :
    Rel ρ owner (choices clauses) (choices (clauses.rename ρ)) := by
  lynx_injected_equivariant

theorem update.equivariant (ρ : Renaming) (owner : PID) (state : Term) :
    Rel ρ owner (update state) (update (state.rename ρ)) := by
  lynx_injected_equivariant

theorem exit.equivariant (ρ : Renaming) (owner : PID) (state reason : Term) :
    Rel ρ owner (exit state reason) (exit (state.rename ρ) (reason.rename ρ)) := by
  lynx_injected_equivariant

theorem takeTurn.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) :
    Rel ρ owner (takeTurn callbacks state) (takeTurn callbacks (state.rename ρ)) := by
  unfold takeTurn
  cases found : callbacks.«turn/1» with
  | none => exact rel_error rfl
  | some callback => exact equivariant.2 callback found owner state

theorem init.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) :
    Rel ρ owner (init callbacks servers argument) (init callbacks (servers.rename ρ) (argument.rename ρ)) := by
  unfold init
  cases found : callbacks.«init/2» with
  | none => exact rel_error rfl
  | some init => exact equivariant.1 init found owner servers argument

theorem turn.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) :
    ∀ bound argument, Rel ρ owner (turn callbacks bound argument)
      (turn callbacks bound (argument.rename ρ))
  | bound, argument => by
    lynx_injected_equivariant

theorem loop.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) (turns : Nat) :
    Rel ρ owner (loop callbacks state turns) (loop callbacks (state.rename ρ) turns) := by
  lynx_injected_equivariant

theorem loopForever.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) (fuel : Nat) :
    Rel ρ owner (loopForever callbacks state fuel)
      (loopForever callbacks (state.rename ρ) fuel) := by
  lynx_injected_equivariant

theorem run.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) (turns : Nat) (unlimited : Bool) :
    Rel ρ owner (run callbacks servers argument turns unlimited)
      (run callbacks (servers.rename ρ) (argument.rename ρ) turns unlimited) := by
  lynx_injected_equivariant

end Client

namespace GenServer

/-- A server renamed: its module, the processes it knows, and its state. -/
@[expose, reducible] def Server.rename (ρ : Renaming) (server : Server) : Server :=
  ⟨server.module.rename ρ, server.callbacks, ρ.name server.parent, ρ.name server.self, server.state.rename ρ⟩

@[simp] theorem Server.rename_state (ρ : Renaming) (server : Server) :
    (Server.rename ρ server).state = server.state.rename ρ := rfl

@[simp] theorem Server.rename_callbacks (ρ : Renaming) (server : Server) :
    (Server.rename ρ server).callbacks = server.callbacks := rfl

/-- An action renamed: the terms it holds. -/
@[expose, reducible] def Action.rename (ρ : Renaming) : Action → Action
  | .infinity => .infinity
  | .timeout duration => .timeout (duration.rename ρ)
  | .continue continuation => .continue (continuation.rename ρ)
  | .message received => .message (received.rename ρ)

@[reducible] instance : Renames Action := ⟨Action.rename⟩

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
    (owner : PID) (state history : Term) {next next' : Result} (rest : Rel ρ owner next next')
    {rejected rejected' : Result → Result}
    (rejects : ∀ {failed failed'}, Rel ρ owner failed failed' → Rel ρ owner (rejected failed) (rejected' failed')) :
    Rel ρ owner (checked callbacks state history next rejected)
      (checked callbacks (state.rename ρ) (history.rename ρ) next' rejected') := by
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
      · exact rejects (rel_error (by simp [Renaming.exception]))
    | _ => exact rejects (rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons]))

/-- Replies put oldest first, renamed with them. -/
theorem oldestFirst_rename (ρ : Renaming) (fresh collected : Term) :
    oldestFirst (fresh.rename ρ) (collected.rename ρ) = (oldestFirst fresh collected).rename ρ := by
  fun_induction oldestFirst fresh collected with
  | case1 reply rest collected ih => rw [Term.rename_cons, oldestFirst, ← Term.rename_cons, ih]
  | case2 fresh collected notCons =>
    cases fresh <;> simp_all [oldestFirst, Term.rename_integer, Term.rename_float, Term.rename_atom,
      Term.rename_bitstring, Term.rename_tuple, Term.rename_map, Term.rename_function, Term.rename_pid,
      Term.rename_reference, Term.rename_nil]

/-- The events a callback collected, renamed with them. -/
theorem collectedEvents_rename (ρ : Renaming) (event : Option Term) (fresh : Term) :
    collectedEvents (event.map (Term.rename ρ)) (fresh.rename ρ) = (collectedEvents event fresh).rename ρ := by
  have empty : oldestFirst (fresh.rename ρ) .nil = (oldestFirst fresh .nil).rename ρ := by
    rw [← oldestFirst_rename, Term.rename_nil]
  cases event <;> simp only [collectedEvents, Option.map, empty, Term.rename_cons]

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
            checked callbacks state history (.set { env with recorded := some (serverRecord state history .nil) } next)
              (.set { env with recorded := some (rejectedRecord state history (collectedEvents event fresh)) }))
          (do
            let history ← collected'
            let history ← collectFresh callbacks history (fresh.rename ρ)
            checked callbacks (state.rename ρ) history
              (.set { ρ.envOf owner env with recorded := some (serverRecord (state.rename ρ) history .nil) } next')
              (.set { ρ.envOf owner env with recorded := some (rejectedRecord (state.rename ρ) history
                (collectedEvents (event.map (Term.rename ρ)) (fresh.rename ρ))) })) :=
      fun first =>
        rel_bind first fun collected => rel_bind (collectFresh.equivariant equivariant owner collected fresh)
          fun history => checked.equivariant equivariant owner state history
            (ResultRenamed.set (ρ := ρ) (owner := owner) (related := fun value value' => value' = Renames.rename ρ value)
              { env with recorded := some (serverRecord state history .nil) } rest)
            fun failed => by
              have set := ResultRenamed.set (ρ := ρ) (owner := owner)
                (related := fun value value' => value' = Renames.rename ρ value)
                { env with recorded := some (rejectedRecord state history (collectedEvents event fresh)) } failed
              rw [collectedEvents_rename]
              exact set
    cases event with
    | none => exact finish (initialHistory.equivariant equivariant owner)
    | some event => exact finish (collect.equivariant equivariant owner history event)
  · exact checked.equivariant equivariant owner state .nil (observed.equivariant (ρ := ρ) callbacks owner state rest) id

theorem timer.equivariant (ρ : Renaming) (time message : Term) (absolute : Bool) :
    TRel ρ (timer time message absolute) (timer (time.rename ρ) (message.rename ρ) absolute) := by
  lynx_injected_equivariant

theorem caught.equivariant (ρ : Renaming) (exception : Exception) :
    TRel ρ (caught exception) (caught (ρ.exception exception)) := by
  lynx_injected_equivariant

@[simp] theorem list_rename (ρ : Renaming) : ∀ terms : List Term, list (Term.renameList ρ terms) = (list terms).rename ρ
  | [] => rfl
  | term :: rest => by simp [list, Term.renameList_cons, Term.rename_cons] at *; exact list_rename ρ rest

theorem list.equivariant (ρ : Renaming) (terms : List Term) :
    TRel ρ (list terms) (list (Term.renameList ρ terms)) := list_rename ρ terms

theorem callCaught.equivariant (ρ : Renaming) (owner : PID) {call call' : Result} (arguments : List Term)
    (calls : Rel ρ owner call call') :
    Rel ρ owner (callCaught call arguments) (callCaught call' (Term.renameList ρ arguments)) := by
  lynx_injected_equivariant

theorem cast.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ)
    (server request : Term) :
    Rel ρ owner (cast dispatcher server request) (cast dispatcher (server.rename ρ) (request.rename ρ)) := by
  lynx_injected_equivariant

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

/-- A call's answer, renamed. -/
@[expose, reducible] def Answer.rename (ρ : Renaming) : Answer → Answer
  | .reply value => .reply (value.rename ρ)
  | .down reason => .down (reason.rename ρ)

@[reducible] instance : Renames Answer := ⟨Answer.rename⟩

theorem doForProc.equivariant (ρ : Renaming) (process : Term) :
    XRel ρ (doForProc process) (doForProc (process.rename ρ)) := by
  lynx_injected_equivariant

theorem answer.equivariant (ρ : Renaming) (tag monitor child : PID) (message : Term) :
    TRel ρ (answer tag monitor child message) (answer (ρ.ref tag) (ρ.ref monitor) (ρ.name child) (message.rename ρ)) := by
  lynx_injected_equivariant

theorem callAnswer.equivariant (ρ : Renaming) (tag : Term) (monitor : PID) (message : Term) :
    TRel ρ (callAnswer tag monitor message) (callAnswer (tag.rename ρ) (ρ.ref monitor) (message.rename ρ)) := by
  lynx_injected_equivariant

theorem doCall.awaitReply.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : PID) (label request caller monitor : Term)
    (reference : List Nat) :
    Rel ρ owner (doCall.awaitReply dispatcher server label request caller monitor reference)
      (doCall.awaitReply dispatcher (ρ.name server) (label.rename ρ) (request.rename ρ) (caller.rename ρ)
        (monitor.rename ρ) (ρ.ref reference)) := by
  lynx_injected_equivariant

theorem doCall.awaitReplyFor.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : PID) (label request timeout caller monitor : Term)
    (reference : List Nat) :
    Rel ρ owner (doCall.awaitReplyFor dispatcher server label request timeout caller monitor reference)
      (doCall.awaitReplyFor dispatcher (ρ.name server) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)
        (caller.rename ρ) (monitor.rename ρ) (ρ.ref reference)) := by
  lynx_injected_equivariant

theorem doCall.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : PID) (label request timeout : Term) :
    Rel ρ owner (doCall dispatcher server label request timeout)
      (doCall dispatcher (ρ.name server) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_injected_equivariant

theorem genCall.callProcess.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (process label request timeout : Term) :
    Rel ρ owner (genCall.callProcess dispatcher process label request timeout)
      (genCall.callProcess dispatcher (process.rename ρ) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_injected_equivariant

theorem genCall.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (process label request timeout : Term) :
    Rel ρ owner (genCall dispatcher process label request timeout)
      (genCall dispatcher (process.rename ρ) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_injected_equivariant

theorem procStop.stopWith.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (process : PID) (reason monitor : Term) (reference : List Nat) :
    Rel ρ owner (procStop.stopWith dispatcher process reason monitor reference)
      (procStop.stopWith dispatcher (ρ.name process) (reason.rename ρ) (monitor.rename ρ) (ρ.ref reference)) := by
  lynx_injected_equivariant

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

theorem action.listify.equivariant (ρ : Renaming) (options : Term) :
    TRel ρ (action.listify options) (action.listify (options.rename ρ)) := by
  lynx_injected_equivariant

theorem action.absoluteTimer.equivariant (ρ : Renaming) (time message options : Term) :
    TRel ρ (action.absoluteTimer time message options)
      (action.absoluteTimer (time.rename ρ) (message.rename ρ) (options.rename ρ)) := by
  unfold action.absoluteTimer
  rw [action.listify.equivariant ρ options, rename_term, absolute_rename]
  cases absolute false (action.listify options) with
  | none => rfl
  | some abs => exact timer.equivariant ρ time message abs

theorem procStop.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (process : PID) (reason : Term) :
    Rel ρ owner (procStop dispatcher process reason) (procStop dispatcher (ρ.name process) (reason.rename ρ)) := by
  lynx_injected_equivariant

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
          by_cases server : tag = .atom "lynx_server"
          · subst server
            have set := ResultRenamed.set (ρ := ρ) (owner := owner)
              (related := fun value value' => value' = Renames.rename ρ value)
              { env with recorded := some (serverRecord state history
                  (.cons (.tuple #[.atom "reply", caller, reply]) fresh)) } responds
            exact set
          · have renamed : tag.rename ρ ≠ .atom "lynx_server" := fun same => server ((rename_eq_atom tag _).1 same)
            split <;> rename_i found
            · simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at found
              exact absurd found.1 server
            · split <;> rename_i found'
              · simp only [Option.some.injEq, Term.tuple.injEq, Array.mk.injEq, List.cons.injEq] at found'
                exact absurd found'.1 renamed
              · exact responds
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simpa [Term.renameList_cons, Term.renameList_nil] using responds
      | _ => simpa [Term.rename_integer, Term.rename_float, Term.rename_atom, Term.rename_bitstring,
          Term.rename_cons, Term.rename_map, Term.rename_function, Term.rename_pid, Term.rename_reference,
          Term.rename_nil] using responds

theorem action.equivariant (ρ : Renaming) (returned : Term) :
    TRel ρ (action returned) (action (returned.rename ρ)) := by
  lynx_injected_equivariant

theorem terminate.callTerminate.equivariant {ρ : Renaming} {callbacks : Callbacks}
    (equivariant : callbacks.Equivariant ρ) (owner : PID) (state : Term) (exception : Exception) :
    Rel ρ owner (terminate.callTerminate callbacks state exception)
      (terminate.callTerminate callbacks (state.rename ρ) (ρ.exception exception)) := by
  unfold terminate.callTerminate
  cases found : callbacks.«terminate/2» with
  | none => exact rel_error rfl
  | some terminate =>
    have handles : ∀ (exception' : Exception), Rel ρ owner
        ((match exception' with
          | .throw _ => .error exception
          | raised => .error raised) : Result)
        ((match ρ.exception exception' with
          | .throw _ => .error (ρ.exception exception)
          | raised => .error raised) : Result) := by
      intro raised; cases raised <;> exact rel_error rfl
    have calls := equivariant.2.2.2.2.2.1 terminate found owner
    cases exception with
    | error reason =>
      exact rel_tryWith (calls (Term.tuple #[reason, .nil]) state) (fun _ => rel_error rfl) handles
    | throw reason => exact rel_tryWith (calls _ state) (fun _ => rel_error rfl) handles
    | exit reason => exact rel_tryWith (calls _ state) (fun _ => rel_error rfl) handles
    | exhausted => exact rel_tryWith (calls _ state) (fun _ => rel_error rfl) handles

theorem terminate.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (state : Term) (exception : Exception) (stacktrace : Bool) :
    Rel ρ owner (terminate dispatcher server state exception stacktrace)
      (terminate dispatcher (Server.rename ρ server) (state.rename ρ) (ρ.exception exception) stacktrace) := by
  lynx_injected_equivariant

theorem handleCall.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (request caller state : Term) :
    Rel ρ owner (handleCall callbacks request caller state)
      (handleCall callbacks (request.rename ρ) (caller.rename ρ) (state.rename ρ)) := by
  unfold handleCall callback
  cases found : callbacks.«handle_call/3» with
  | none => exact rel_error rfl
  | some handle => exact equivariant.2.1 handle found owner request caller state

theorem handleCast.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (request state : Term) :
    Rel ρ owner (handleCast callbacks request state) (handleCast callbacks (request.rename ρ) (state.rename ρ)) := by
  unfold handleCast callback
  cases found : callbacks.«handle_cast/2» with
  | none => exact rel_error rfl
  | some handle => exact equivariant.2.2.1 handle found owner request state

theorem handleContinue.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (continuation state : Term) :
    Rel ρ owner (handleContinue callbacks continuation state)
      (handleContinue callbacks (continuation.rename ρ) (state.rename ρ)) := by
  unfold handleContinue callback
  cases found : callbacks.«handle_continue/2» with
  | none => exact rel_error rfl
  | some handle => exact equivariant.2.2.2.2.1 handle found owner continuation state

theorem replied.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (event event' : Term) (events : event' = event.rename ρ) (returned : Term) :
    Rel ρ owner (replied dispatcher server next event returned)
      (replied dispatcher (Server.rename ρ server) next' event' (returned.rename ρ)) := by
  subst events
  lynx_injected_equivariant

theorem called.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (caller request returned : Term) :
    Rel ρ owner (called dispatcher server next caller request returned)
      (called dispatcher (Server.rename ρ server) next' (caller.rename ρ) (request.rename ρ) (returned.rename ρ)) := by
  lynx_injected_equivariant

theorem run.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {call call' : Result} (calls : Rel ρ owner call call') {next next' : Term → Result}
    (nexts : ∀ returned, Rel ρ owner (next returned) (next' (returned.rename ρ))) :
    Rel ρ owner (run dispatcher server call next) (run dispatcher (Server.rename ρ server) call' next') := by
  lynx_injected_equivariant

/-- The event of a message from a renamed sender is the renamed event. -/
@[simp] theorem received.equivariant (ρ : Renaming) (sender : Sender) (message : Term) (tag : String)
    (payload : Term) :
    received (ρ.sender sender) (message.rename ρ) tag (payload.rename ρ) =
      (received sender message tag payload).rename ρ := by
  cases sender <;> rfl

@[simp] theorem castEvent.equivariant (ρ : Renaming) (sender : Sender) (request : Term) :
    castEvent (ρ.sender sender) (request.rename ρ) = (castEvent sender request).rename ρ := by
  cases sender <;> rfl

theorem info.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (sender : Sender) (message : Term) :
    Rel ρ owner (info dispatcher server next sender message)
      (info dispatcher (Server.rename ρ server) next' (Renames.rename ρ sender) (message.rename ρ)) := by
  have event := received.equivariant ρ sender message "info" message
  rw [Concurrent.Equivariant.rename_sender]
  unfold info
  cases found : server.callbacks.«handle_info/2» with
  | none =>
    dsimp only
    split
    · rw [event]
      exact holds.equivariant equivariant owner server.state
        (some (received sender message "info" message))
        (nexts server.state .infinity)
    · exact nexts server.state .infinity
  | some handle =>
    exact run.equivariant owner dispatcher dispatching server equivariant
      (equivariant.2.2.2.1 handle found owner message server.state)
      (replied.equivariant owner dispatcher dispatching server equivariant nexts
        (received sender message "info" message) _ event)

theorem handle.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (sender : Sender) (message : Term) :
    Rel ρ owner (handle dispatcher server next sender message)
      (handle dispatcher (Server.rename ρ server) next' (Renames.rename ρ sender) (message.rename ρ)) := by
  lynx_injected_equivariant

theorem act.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (action : Action) :
    Rel ρ owner (act dispatcher server next action)
      (act dispatcher (Server.rename ρ server) next' (Renames.rename ρ action)) := by
  lynx_injected_equivariant

@[simp] theorem Action.toTerm.equivariant (ρ : Renaming) (action : Action) :
    Action.toTerm (Renames.rename ρ action) = (Action.toTerm action).rename ρ := by
  cases action <;> rfl

theorem Action.ofTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (Action.ofTerm term) (Action.ofTerm (term.rename ρ)) := by
  lynx_injected_equivariant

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

theorem conjoin.equivariant {ρ : Renaming} {owner : PID} {first first' second second' : Result}
    (firsts : Rel ρ owner first first') (seconds : Rel ρ owner second second') :
    Rel ρ owner (conjoin first second) (conjoin first' second') := by
  unfold conjoin
  refine rel_bind firsts fun verdict => ?_
  simp only [rename_term]
  cases verdict with
  | atom name =>
    simp only [Term.rename_atom]
    by_cases accepted : name = "true"
    · subst accepted; exact seconds
    split <;> rename_i same
    · cases same; exact absurd rfl accepted
    · exact rel_ok (by simp [Renames.rename, Term.rename_atom])
  | _ => exact rel_ok rfl

theorem iterating.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (fuel : Nat) (state : Term) (action : Action) {next next' : Term → Result}
    (rest : ∀ argument, Rel ρ owner (next argument) (next' (argument.rename ρ))) :
    Rel ρ owner (iterating callbacks fuel state action next)
      (iterating callbacks fuel (state.rename ρ) (Renames.rename ρ action) next') := by
  have related := equivariant.2.2.2.2.2.2.2.2.1
  unfold iterating
  -- A turn that starts with what each `infinitely_often` predicate returns.
  have recurring : ∀ (verdict : Term) (history : Term), Rel ρ owner
      (verdicts state history callbacks.recurs fun again =>
        .request (.iterate fuel (.tuple ⟨state :: action.toTerm :: verdict :: again⟩)) next)
      (verdicts (state.rename ρ) (history.rename ρ) callbacks.recurs fun again =>
        .request (.iterate fuel (.tuple ⟨state.rename ρ :: (Renames.rename ρ action).toTerm ::
          verdict.rename ρ :: again⟩)) next') := fun verdict history =>
    verdicts.equivariant state history related fun again =>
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
            verdicts state history (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨state :: action.toTerm :: verdict :: again⟩)) next)
          (do
            let verdict ← Result.ok (Term.atom "true")
            verdicts (state.rename ρ) (history.rename ρ) (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨state.rename ρ :: (Renames.rename ρ action).toTerm ::
                verdict :: again⟩)) next') :=
        fun history => rel_bind (rel_pure (by simp)) fun verdict => recurring verdict history
      dsimp only
      split
      · refine rel_get fun env _ => ?_
        simp only [Renaming.envOf, historyOf_rename]
        exact start _
      · exact start .nil
  | some settles =>
    cases recurs : callbacks.recurs with
    | nil =>
      have start : ∀ history, Rel ρ owner
          (do
            let verdict ← settles state history
            .request (.iterate fuel (.tuple #[state, action.toTerm, verdict])) next)
          (do
            let verdict ← settles (state.rename ρ) (history.rename ρ)
            .request (.iterate fuel (.tuple #[state.rename ρ, (Renames.rename ρ action).toTerm, verdict])) next') :=
        fun history => rel_bind (equivariant.2.2.2.2.2.2.2.1 settles settled owner state history) fun verdict =>
          rel_request (by simp [Renaming.request, Term.rename_tuple, Term.renameList_cons]) fun _ => rest _
      dsimp only
      split
      · refine rel_get fun env _ => ?_
        simp only [Renaming.envOf, historyOf_rename]
        exact start _
      · exact start .nil
    | cons first others =>
      rw [recurs] at recurring
      have start : ∀ history, Rel ρ owner
          (do
            let verdict ← settles state history
            verdicts state history (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨state :: action.toTerm :: verdict :: again⟩)) next)
          (do
            let verdict ← settles (state.rename ρ) (history.rename ρ)
            verdicts (state.rename ρ) (history.rename ρ) (first :: others) fun again =>
              .request (.iterate fuel (.tuple ⟨state.rename ρ :: (Renames.rename ρ action).toTerm ::
                verdict :: again⟩)) next') :=
        fun history => rel_bind (equivariant.2.2.2.2.2.2.2.1 settles settled owner state history) fun verdict =>
          recurring verdict history
      dsimp only
      split
      · refine rel_get fun env _ => ?_
        simp only [Renaming.envOf, historyOf_rename]
        exact start _
      · exact start .nil

theorem turn.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ) :
    ∀ bound argument, Rel ρ owner (turn dispatcher server bound argument)
      (turn dispatcher (Server.rename ρ server) bound (argument.rename ρ))
  | bound, argument => by
    lynx_injected_equivariant

theorem serve.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (action : Action) :
    Rel ρ owner (serve dispatcher server action) (serve dispatcher (Server.rename ρ server) (Renames.rename ρ action)) := by
  lynx_injected_equivariant

theorem initialized.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (starter self : PID) (tag returned : Term) :
    Rel ρ owner (initialized dispatcher module callbacks starter self tag returned)
      (initialized dispatcher (module.rename ρ) callbacks (ρ.name starter) (ρ.name self) (tag.rename ρ)
        (returned.rename ρ)) := by
  lynx_injected_equivariant

theorem server.initializing.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter self : PID) (tag : Term) :
    Rel ρ owner (server.initializing dispatcher module callbacks argument starter self tag)
      (server.initializing dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter)
        (ρ.name self) (tag.rename ρ)) := by
  unfold server.initializing
  have initializes : Rel ρ owner (callback callbacks.«init/1» (· argument))
      (callback callbacks.«init/1» (· (argument.rename ρ))) := by
    unfold callback
    cases found : callbacks.«init/1» with
    | none => exact rel_error rfl
    | some init => exact equivariant.1 init found owner argument
  refine rel_tryWith initializes
    (fun returned => initialized.equivariant owner dispatcher dispatching module callbacks equivariant
      starter self tag returned) fun exception => ?_
  cases exception with
  | throw returned =>
    exact initialized.equivariant owner dispatcher dispatching module callbacks equivariant starter self tag returned
  | error reason => exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])
  | exit reason => exact rel_error rfl
  | exhausted => exact rel_error rfl

theorem server.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter : PID) (tag parent ancestors : Term) :
    Rel ρ owner (server dispatcher module callbacks argument starter tag parent ancestors)
      (server dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter) (tag.rename ρ)
        (parent.rename ρ) (ancestors.rename ρ)) := by
  unfold server
  refine rel_get fun env _ => ?_
  have set := ResultRenamed.set (ρ := ρ) (owner := owner)
    (related := fun value value' => value' = Renames.rename ρ value)
    { env with pdict := [(.atom "$initial_call", initialCall module), (.atom "$ancestors", .cons parent ancestors)] }
    (server.initializing.equivariant owner dispatcher dispatching module callbacks equivariant argument starter
      env.currentPid tag)
  have same : ρ.envOf owner { env with pdict := [(.atom "$initial_call", initialCall module),
      (.atom "$ancestors", .cons parent ancestors)] } =
      { ρ.envOf owner env with pdict := [(.atom "$initial_call", initialCall (module.rename ρ)),
        (.atom "$ancestors", .cons (parent.rename ρ) (ancestors.rename ρ))] } := by
    simp [Renaming.envOf, Renaming.pairs, initialCall, Term.rename_tuple, Term.renameList_cons]
  rw [same] at set
  exact set

theorem start.spawned.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter tagId monitor : PID)
    (parent ancestors : Term) :
    Rel ρ owner (start.spawned dispatcher module callbacks argument starter tagId monitor parent ancestors)
      (start.spawned dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter) (ρ.ref tagId)
        (ρ.ref monitor) (parent.rename ρ) (ancestors.rename ρ)) := by
  lynx_injected_equivariant

theorem start.spawning.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter tagId monitor : PID) (ancestors : Term) :
    Rel ρ owner (start.spawning dispatcher module callbacks argument starter tagId monitor ancestors)
      (start.spawning dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter) (ρ.ref tagId)
        (ρ.ref monitor) (ancestors.rename ρ)) := by
  lynx_injected_equivariant

theorem start.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) :
    Rel ρ owner (start dispatcher module callbacks argument)
      (start dispatcher (module.rename ρ) callbacks (argument.rename ρ)) := by
  unfold start
  refine rel_get fun env fits => ?_
  have owned := fits.owned
  have one := fits.one
  have two := fits.two
  have set := ResultRenamed.set (ρ := ρ) (owner := owner)
    (related := fun value value' => value' = Renames.rename ρ value)
    { env with refCounter := env.refCounter + 1 }
    (start.spawning.equivariant owner dispatcher dispatching module callbacks equivariant argument env.currentPid
      (env.currentPid ++ [env.refCounter + 1]) (env.currentPid ++ [env.refCounter + 2]) (ancestors env.pdict))
  have envs : ρ.envOf owner { env with refCounter := env.refCounter + 1 } =
      { ρ.envOf owner env with refCounter := (ρ.envOf owner env).refCounter + 1 } := by
    simp [Renaming.envOf, one]
  have tag : ρ.ref (env.currentPid ++ [env.refCounter + 1]) =
      (ρ.envOf owner env).currentPid ++ [(ρ.envOf owner env).refCounter + 1] := by
    simp [Renaming.ref, Renaming.envOf, owned, one]
  have monitor : ρ.ref (env.currentPid ++ [env.refCounter + 2]) =
      (ρ.envOf owner env).currentPid ++ [(ρ.envOf owner env).refCounter + 2] := by
    simp [Renaming.ref, Renaming.envOf, owned, two]
  have ancestry : (ancestors env.pdict).rename ρ = ancestors (ρ.envOf owner env).pdict := by
    have := ancestors.equivariant ρ env.pdict
    simp only [TRel, rename_term] at this
    rw [← this]
    simp [Renaming.envOf, Renaming.pairs, Term.renameEntries_eq]
  rw [envs, tag, monitor, ancestry] at set
  exact set

end GenServer

/-! ### The law's root -/

/-- The pids of the root's children, which renamings that keep them keep. -/
@[expose] def RootChildren (roles : List (Term × List PID)) : Prop :=
  ∀ role ∈ roles, ∀ pid ∈ role.2, ∃ index, pid = [index]

/-- A server of a law that renaming keeps: its name, module and argument, and
its callbacks equivariant. -/
@[expose] def Server.Fixed (ρ : Renaming) (server : Server) : Prop :=
  server.name.rename ρ = server.name ∧ server.module.rename ρ = server.module ∧
    server.argument.rename ρ = server.argument ∧ server.callbacks.Equivariant ρ

theorem startServers.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) :
    ∀ servers : List Server, (∀ server ∈ servers, server.Fixed ρ) →
      ResultRenamed ρ owner (fun started started' => started' = Term.renameEntries ρ started)
        (startServers dispatcher servers) (startServers dispatcher servers)
  | [], _ => .ok rfl
  | server :: rest, fixed => by
    obtain ⟨named, moduled, argued, equivariant⟩ := fixed server List.mem_cons_self
    have ih := startServers.equivariant owner dispatcher dispatching rest
      fun server inside => fixed server (List.mem_cons_of_mem _ inside)
    unfold startServers
    have starts := GenServer.start.equivariant owner dispatcher dispatching server.module server.callbacks equivariant
      server.argument
    rw [moduled, argued] at starts
    refine ResultRenamed.bind starts fun returned returned' same => ?_
    subst same
    simp only [rename_term]
    have bad : ResultRenamed ρ owner (fun started started' => started' = Term.renameEntries ρ started)
        (.error (.error (.tuple #[.atom "badmatch", returned])))
        (.error (.error (.tuple #[.atom "badmatch", returned.rename ρ]))) :=
      ResultRenamed.error (ρ := ρ) (owner := owner) (.error (.tuple #[.atom "badmatch", returned]))
    cases returned with
    | tuple elements =>
      obtain ⟨list⟩ := elements
      match list with
      | [first, pid] =>
        cases first with
        | atom name =>
          by_cases ok : name = "ok"
          · subst ok
            simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom]
            refine ResultRenamed.bind ih fun started started' same => .ok ?_
            simp [same, Term.renameEntries_cons, named]
          · simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil, Term.rename_atom] at bad ⊢
            split
            · simp_all
            · split
              · simp_all
              · exact bad
        | _ =>
          simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at bad ⊢
          first
            | exact bad
            | (split
               · rename_i same; simp_all [Term.rename, Term.mapNames]
               · exact bad)
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil] at bad ⊢
        first
          | exact bad
          | (split
             · rename_i same; simp_all
             · exact bad)
    | _ =>
      first
        | exact bad
        | (split
           · rename_i same; simp_all [Term.rename, Term.mapNames]
           · exact bad)

/-- A role of a law that renaming keeps: its name and argument, and its
callbacks equivariant. -/
@[expose] def Role.Fixed (ρ : Renaming) (role : Role) : Prop :=
  role.name.rename ρ = role.name ∧ role.argument.rename ρ = role.argument ∧ role.callbacks.Equivariant ρ

theorem spawnRole.equivariant {ρ : Renaming} (owner : PID) (role : Role) (fixed : role.Fixed ρ) (servers : Term)
    (turns : Nat) (unlimited : Bool) :
    ∀ count, ResultRenamed ρ owner (fun pids pids' => pids' = pids.map ρ.name)
      (spawnRole role servers turns unlimited count)
      (spawnRole role (servers.rename ρ) turns unlimited count)
  | 0 => .ok rfl
  | count + 1 => by
    obtain ⟨named, argued, equivariant⟩ := fixed
    unfold spawnRole
    refine .schedule {} (fun child => ?_) fun pid => ?_
    · have := Client.run.equivariant equivariant child servers role.argument turns unlimited
      rw [argued] at this
      exact this
    · exact ResultRenamed.bind (spawnRole.equivariant owner role ⟨named, argued, equivariant⟩ servers turns
        unlimited count) fun pids pids' same => .ok (by simp [same])

theorem spawnRoles.equivariant {ρ : Renaming} (owner : PID) (servers : Term) (turns instances : Nat)
    (unlimited : Bool) :
    ∀ roles : List Role, (∀ role ∈ roles, role.Fixed ρ) →
      ResultRenamed ρ owner (fun spawned spawned' => spawned' = spawned.map fun entry => (entry.1, entry.2.map ρ.name))
        (spawnRoles servers turns instances unlimited roles)
        (spawnRoles (servers.rename ρ) turns instances unlimited roles)
  | [], _ => .ok rfl
  | role :: rest, fixed => by
    unfold spawnRoles
    have named := (fixed role List.mem_cons_self).1
    refine ResultRenamed.bind (spawnRole.equivariant owner role (fixed role List.mem_cons_self) servers turns
      unlimited instances) fun pids pids' same => ?_
    refine ResultRenamed.bind (spawnRoles.equivariant owner servers turns instances unlimited rest
      fun role inside => fixed role (List.mem_cons_of_mem _ inside)) fun spawned spawned' same' => .ok ?_
    simp [same, same']

theorem serverPids_rooted (names : List Term) : RootChildren (serverPids names) := by
  intro role inside pid member
  simp only [serverPids, List.mem_map] at inside
  obtain ⟨⟨name, index⟩, -, rfl⟩ := inside
  simp only [List.mem_singleton] at member
  exact ⟨index, member⟩

theorem clientPids_rooted (count : Nat) (roles : List Term) (instances : Nat) :
    RootChildren (clientPids count roles instances) := by
  intro role inside pid member
  simp only [clientPids, List.mem_map] at inside
  obtain ⟨⟨name, index⟩, -, rfl⟩ := inside
  simp only [List.mem_map] at member
  obtain ⟨copy, -, rfl⟩ := member
  exact ⟨_, rfl⟩

theorem pidList_rename (ρ : Renaming) (pids : List (Term × List PID)) :
    (pidList pids).rename ρ = pidList (pids.map fun entry => (entry.1, entry.2.map ρ.name)) := by
  simp only [pidList, Concurrent.Kernel.flatMap_eq, Concurrent.Kernel.map_eq, ← GenServer.list_rename,
    Term.renameList_eq, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, Term.rename_pid]

theorem pidList_fixed {ρ : Renaming} (children : ∀ n, ρ.number [] n = n) {pids : List (Term × List PID)}
    (rooted : RootChildren pids) : (pidList pids).rename ρ = pidList pids := by
  rw [pidList_rename]
  congr 1
  conv => rhs; rw [← List.map_id pids]
  refine List.map_congr_left fun entry inside => ?_
  refine Prod.ext rfl ?_
  show List.map ρ.name entry.2 = entry.2
  conv => rhs; rw [← List.map_id entry.2]
  refine List.map_congr_left fun pid member => ?_
  obtain ⟨index, rfl⟩ := rooted entry inside pid member
  show [ρ.number [] index] = [index]
  rw [children]

theorem idle.equivariant (ρ : Renaming) (owner : PID) : Rel ρ owner idle idle := by
  lynx_injected_equivariant

/-- A law's root is related to itself by every renaming that keeps the root's
children, when its servers and roles, and its collector, if any, are kept by
it, and by every renaming when it does not publish, as it then checks no pid
it spawned. -/
theorem root.equivariant {ρ : Renaming} {publishes : Bool} (rootFixed : publishes = false ∨ ∀ n, ρ.number [] n = n)
    (owner : PID)
    (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ) (servers : List Server) (roles : List Role)
    (serversFixed : ∀ server ∈ servers, server.Fixed ρ) (rolesFixed : ∀ role ∈ roles, role.Fixed ρ)
    (turns instances : Nat) (unlimited : Bool) (histories : Bool := false)
    (collector : Option GenServer.Collector := none)
    (collected : ∀ found, collector = some found → GenServer.Collector.Equivariant ρ found := by
      intro _ found; cases found) :
    Rel ρ owner (root dispatcher servers roles turns instances publishes unlimited histories collector)
      (root dispatcher servers roles turns instances publishes unlimited histories collector) := by
  unfold root
  simp only [Concurrent.Kernel.map_eq]
  -- The servers that record their states keep what the law's servers keep.
  have checked : ∀ server ∈ servers.map (fun server : Server => { server with callbacks := { server.callbacks with
      publishes, histories, collector } }), server.Fixed ρ := by
    intro server inside
    simp only [List.mem_map] at inside
    obtain ⟨original, member, rfl⟩ := inside
    obtain ⟨name, module, argument, equivariant⟩ := serversFixed original member
    exact ⟨name, module, argument, equivariant.collected publishes histories collected⟩
  refine ResultRenamed.bind (startServers.equivariant owner dispatcher dispatching _ checked)
    fun started started' same => ?_
  subst same
  have spawns := spawnRoles.equivariant owner (.map started) turns instances unlimited roles rolesFixed
  rw [Term.rename_map] at spawns
  refine ResultRenamed.bind spawns fun spawned spawned' same => ?_
  subst same
  have actualRenamed : Term.tuple #[GenServer.list ((Term.renameEntries ρ started).map (·.2)),
      pidList (spawned.map fun entry => (entry.1, entry.2.map ρ.name))] =
      (Term.tuple #[GenServer.list (started.map (·.2)), pidList spawned]).rename ρ := by
    rw [Term.rename_tuple]
    simp only [Term.renameList_eq, List.map_cons, List.map_nil, ← GenServer.list_rename,
      pidList_rename, Term.renameEntries_eq, List.map_map, Function.comp_def]
  rw [actualRenamed]
  generalize Term.tuple #[GenServer.list (started.map (·.2)), pidList spawned] = actual
  -- Without publishing, the root checks no pids, so any renaming relates it.
  rcases rootFixed with off | children
  · subst off
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact idle.equivariant ρ owner
  have expectedFixed : (Term.tuple #[pidList (serverPids (servers.map fun server : Server => server.name)),
      pidList (clientPids servers.length (roles.map fun role : Role => role.name) instances)]).rename ρ =
      Term.tuple #[pidList (serverPids (servers.map fun server : Server => server.name)),
        pidList (clientPids servers.length (roles.map fun role : Role => role.name) instances)] := by
    simp only [Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
      pidList_fixed children (serverPids_rooted _), pidList_fixed children (clientPids_rooted _ _ _)]
  generalize Term.tuple #[pidList (serverPids (servers.map fun server : Server => server.name)),
      pidList (clientPids servers.length (roles.map fun role : Role => role.name) instances)] = expected
    at expectedFixed ⊢
  have condition : Term.equalExact (Term.fuel (actual.rename ρ) expected) (actual.rename ρ) expected =
      Term.equalExact (Term.fuel actual expected) actual expected := by
    conv => lhs; rw [← expectedFixed]
    rw [Term.fuel_rename, Term.equalExact_rename]
  rw [condition]
  split
  · exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])
  · exact idle.equivariant ρ owner

/-- A definition applied to an argument, as a law's root is to the law's
arguments, runs as the definition given the argument. -/
theorem apply_argument {β : Type 1} (definition : Dispatcher → Term → β) (table : Term.FunTable) (depth : Nat)
    (argument : Term) :
    Lynx.apply definition table depth argument = Lynx.apply (fun dispatcher => definition dispatcher argument) table depth :=
  rfl

theorem applyRecording_argument {β : Type 1} (definition : Dispatcher → Term → β) (table : Term.FunTable)
    (depth : Nat) (argument : Term) :
    Lynx.applyRecording definition table depth argument =
      Lynx.applyRecording (fun dispatcher => definition dispatcher argument) table depth :=
  rfl

/-- A definition related to itself under every equivariant dispatcher, run
with a program whose function table's entries are related to their renamings. -/
theorem apply_equivariant {ρ : Renaming} (definition : Dispatcher → Result) (table : Term.FunTable)
    (entries : table.Equivariant ρ)
    (relates : ∀ dispatcher : Dispatcher, dispatcher.Equivariant ρ → Rel ρ [] (definition dispatcher) (definition dispatcher))
    (depth : Nat) : Rel ρ [] (Lynx.apply definition table depth) (Lynx.apply definition table depth) :=
  relates _ (Dispatcher.ofTable_equivariant entries depth)

/-- `apply_equivariant` for a law whose servers keep their histories. -/
theorem applyRecording_equivariant {ρ : Renaming} (definition : Dispatcher → Result) (table : Term.FunTable)
    (entries : table.Equivariant ρ)
    (relates : ∀ dispatcher : Dispatcher, dispatcher.Equivariant ρ → Rel ρ [] (definition dispatcher) (definition dispatcher))
    (depth : Nat) :
    Rel ρ [] (Lynx.applyRecording definition table depth) (Lynx.applyRecording definition table depth) :=
  relates _ (Dispatcher.ofTable_equivariant entries depth)

end Lynx.Servers

/-! ### What translated code calls -/

namespace Lynx.Equivariance.Library

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

public theorem _root_.Lynx.Servers.GenServer.elixirCall.equivariant (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ) (server request timeout : Term) :
    Rel ρ owner (Lynx.Servers.GenServer.elixirCall dispatcher server request timeout)
      (Lynx.Servers.GenServer.elixirCall dispatcher (server.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_injected_equivariant

/-! The servers' functions translated code calls, proven from their
definitions. After this, every function translated code calls has a lemma,
and the kernel can evaluate them but where
`Lynx.Equivariance.Builtins.unexposed` says. -/

lynx_internal_equivariant_remaining unexposed Lynx.Equivariance.Builtins.unexposed

end Lynx.Equivariance.Library

/-- How `lynx_injected_root_equivariant` proves a law's root equivariant (`Lynx.Servers.safely_of_closed`). -/
macro_rules
  | `(tactic| lynx_injected_root_equivariant) => `(tactic| (
  intro ρ children
  -- A law's arguments, which its proof gave values, go into its root.
  try simp only [Lynx.Servers.apply_argument, Lynx.Servers.applyRecording_argument]
  first
    | refine Lynx.Servers.apply_equivariant _ _ ?entries (fun dispatcher dispatching => ?_) _
    | refine Lynx.Servers.applyRecording_equivariant _ _ ?entries (fun dispatcher dispatching => ?_) _
    | fail "lynx_injected_root_equivariant expects the law's computation to be `Lynx.apply f table depth` \
        or `Lynx.applyRecording f table depth`"
  case entries =>
    -- Each entry of the program's function table, related to its renamings.
    repeat' first | exact True.intro | refine ⟨?_, ?_⟩
    all_goals (dsimp only [Lynx.Term.FunEntry.Equivariant]; lynx_injected_equivariant)
  refine Lynx.Servers.root.equivariant ?rootFixed [] dispatcher dispatching _ _ ?_ ?_ _ _ _ _ _ ?collected
  case collected =>
    -- The law's collector, if any: its argument is data, and its callbacks
    -- are walked as the servers' are.
    intro found same
    first
      | (cases same; done)
      | (simp only [Option.some.injEq] at same
         subst same
         dsimp only [Lynx.Servers.GenServer.Collector.Equivariant]
         refine ⟨by
             first
               | rfl
               | (simp; done)
               | fail "lynx_injected_root_equivariant: the collector's argument must be data every \
                   renaming keeps: take the law's arguments case by case", ?_, ?_⟩ <;>
           (intro callback found
            first
              | (cases found; done)
              | (simp only [Option.some.injEq] at found
                 subst found
                 intros
                 lynx_injected_equivariant)))
  case rootFixed =>
    -- A root that publishes checks the pids it spawned, so only renamings that
    -- keep every child relate it.
    first
      | exact Or.inr children
      | (refine Or.inr fun n => children n ?_; simp [Lynx.Servers.roleGroups]; done)
      | exact Or.inl rfl
      | fail "lynx_injected_root_equivariant: a root that publishes checks the pids it spawned against those \
          it predicted, so renamings that permute the instances of a role do not relate it"
  all_goals try
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Lynx.Servers.Server.Fixed, Lynx.Servers.Role.Fixed]
  repeat' apply And.intro
  all_goals first
    | rfl
    | (simp; done)
    | (intro callback found
       first
         | (cases found; done)
         | (simp only [Option.some.injEq] at found
            subst found
            intros
            lynx_injected_equivariant))
    -- The callbacks a record gives as a list, each walked apart.
    | (simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
       repeat' apply And.intro
       all_goals (intros; lynx_injected_equivariant))))

end

