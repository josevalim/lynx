module

public import Lynx.Servers
public import Lynx.Runner.Equivariant.Builtins

public section

/-! The library a law's root runs, related to itself by every renaming
(`Lynx.Concurrent.Equivariant.Rel`) when the callbacks it is given are: the
closure search needs it of the root (`Lynx.Servers.safely_of_closed`). -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant

namespace Client

/-- Callbacks of a client related to themselves by a renaming. -/
def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
  (∀ init, callbacks.«init/2» = some init → ∀ owner servers argument,
    Rel ρ owner (init servers argument) (init (servers.rename ρ) (argument.rename ρ))) ∧
  (∀ step, callbacks.«step/1» = some step → ∀ owner state, Rel ρ owner (step state) (step (state.rename ρ)))

theorem domainOf.elements.equivariant (ρ : Renaming) (list : Term) :
    XRel ρ (domainOf.elements list) (domainOf.elements (list.rename ρ)) := by
  lynx_equivariant

theorem domainOf.integers.equivariant (ρ : Renaming) (first : Int) :
    ∀ count, domainOf.integers first count = Term.renameList ρ (domainOf.integers first count)
  | 0 => rfl
  | count + 1 => by
    simp only [domainOf.integers, Term.renameList_cons, Term.rename_integer]
    rw [← domainOf.integers.equivariant ρ (first + 1) count]

theorem domainOf.equivariant (ρ : Renaming) (enumerable : Term) :
    XRel ρ (domainOf enumerable) (domainOf (enumerable.rename ρ)) := by
  lynx_equivariant

theorem choose.equivariant (ρ : Renaming) (owner : PID) (enumerable : Term) :
    Rel ρ owner (choose enumerable) (choose (enumerable.rename ρ)) := by
  lynx_equivariant

theorem choices.available.equivariant (ρ : Renaming) (clauses : Term) :
    XRel ρ (choices.available clauses) (choices.available (clauses.rename ρ)) := by
  lynx_equivariant

theorem choices.equivariant (ρ : Renaming) (owner : PID) (clauses : Term) :
    Rel ρ owner (choices clauses) (choices (clauses.rename ρ)) := by
  lynx_equivariant

theorem exit.equivariant (ρ : Renaming) (owner : PID) (state reason : Term) :
    Rel ρ owner (exit state reason) (exit (state.rename ρ) (reason.rename ρ)) := by
  lynx_equivariant

theorem publishChanged.equivariant (ρ : Renaming) (owner : PID) (published : Term)
    {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (publishChanged published next) (publishChanged (published.rename ρ) next') := by
  unfold publishChanged
  refine rel_get fun env _ => ?_
  have fresh : Rel ρ owner (.set { env with recorded := some published } (.request (.publish published none) fun _ => next))
      (.set { ρ.envOf owner env with recorded := some (published.rename ρ) }
        (.request (.publish (published.rename ρ) none) fun _ => next')) :=
    ResultRenamed.set (ρ := ρ) (owner := owner) { env with recorded := some published }
      (rel_request (ρ.requestRenamed_publish published) (k := fun _ => next) (k' := fun _ => next') fun _ => rest)
  simp only [Renaming.envOf]
  cases env.recorded with
  | none => exact fresh
  | some last =>
    simp only [Option.map_some, Term.fuel_rename, Term.equalExact_rename]
    split
    · exact rest
    · exact fresh

theorem update.equivariant (ρ : Renaming) (owner : PID) (state : Term) :
    Rel ρ owner (update state) (update (state.rename ρ)) := by
  lynx_equivariant

theorem publish.equivariant (ρ : Renaming) (owner : PID) (publishing : Publishing) (state : Term)
    {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (publish publishing state next) (publish publishing (state.rename ρ) next') := by
  lynx_equivariant

theorem step.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) :
    Rel ρ owner (step callbacks state) (step callbacks (state.rename ρ)) := by
  unfold step
  cases found : callbacks.«step/1» with
  | none => exact rel_error rfl
  | some step => exact equivariant.2 step found owner state

theorem init.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) :
    Rel ρ owner (init callbacks servers argument) (init callbacks (servers.rename ρ) (argument.rename ρ)) := by
  unfold init
  cases found : callbacks.«init/2» with
  | none => exact rel_error rfl
  | some init => exact equivariant.1 init found owner servers argument

theorem turn.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (publishing : Publishing) :
    ∀ bound argument, Rel ρ owner (turn callbacks publishing bound argument)
      (turn callbacks publishing bound (argument.rename ρ))
  | bound, argument => by
    lynx_equivariant

theorem loop.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (publishing : Publishing) (state : Term) (moves : Nat) :
    Rel ρ owner (loop callbacks publishing state moves) (loop callbacks publishing (state.rename ρ) moves) := by
  lynx_equivariant

theorem loopForever.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (publishing : Publishing) (state : Term) (fuel : Nat) :
    Rel ρ owner (loopForever callbacks publishing state fuel)
      (loopForever callbacks publishing (state.rename ρ) fuel) := by
  lynx_equivariant

theorem run.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) (moves : Nat) (publishing : Publishing) (unlimited : Bool) :
    Rel ρ owner (run callbacks servers argument moves publishing unlimited)
      (run callbacks (servers.rename ρ) (argument.rename ρ) moves publishing unlimited) := by
  lynx_equivariant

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

/-- Callbacks of a server related to themselves by a renaming. A law's
`always` property is checked of the published states as they are, so it must
give the renamed verdict for renamed states. -/
def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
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
  (∀ invariant, callbacks.invariant = some invariant → ∀ owner state,
    Rel ρ owner (invariant state) (invariant (state.rename ρ))) ∧
  (∀ always, callbacks.always = some always → ρ.CheckRenamed ⟨always⟩ ⟨always⟩)

theorem observed.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (observed callbacks state next) (observed callbacks (state.rename ρ) next') := by
  unfold observed
  cases found : callbacks.always with
  | none =>
    simp only
    split
    · exact rel_request (ρ.requestRenamed_record state) fun _ => rest
    · exact rest
  | some always =>
    simp only
    refine rel_request (ρ.requestRenamed_publish_check state (.some (equivariant.2.2.2.2.2.2.2 always found)))
      fun value => ?_
    cases value with
    | atom name =>
      simp only [Term.rename_atom]
      by_cases verdict : name = "true"
      · subst verdict; exact rest
      by_cases exhausted : name = "lynx_exhausted"
      · subst exhausted; exact rel_error rfl
      split <;> rename_i same
      · cases same; exact absurd rfl verdict
      · cases same; exact absurd rfl exhausted
      · exact rel_error (by simp [Renaming.exception])
    | _ => exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])

theorem holds.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (holds callbacks state next) (holds callbacks (state.rename ρ) next') := by
  unfold holds
  cases found : callbacks.invariant with
  | none => exact observed.equivariant equivariant owner state rest
  | some invariant =>
    refine rel_bind (equivariant.2.2.2.2.2.2.1 invariant found owner state) fun value => ?_
    simp only [rename_term]
    cases value with
    | atom name =>
      simp only [Term.rename_atom]
      by_cases verdict : name = "true"
      · subst verdict; exact observed.equivariant equivariant owner state rest
      split <;> rename_i same
      · cases same; exact absurd rfl verdict
      · exact rel_error (by simp [Renaming.exception])
    | _ => exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])

theorem timer.equivariant (ρ : Renaming) (time message : Term) (absolute : Bool) :
    TRel ρ (timer time message absolute) (timer (time.rename ρ) (message.rename ρ) absolute) := by
  lynx_equivariant

theorem caught.equivariant (ρ : Renaming) (exception : Exception) :
    TRel ρ (caught exception) (caught (ρ.exception exception)) := by
  lynx_equivariant

@[simp] theorem list_rename (ρ : Renaming) : ∀ terms : List Term, list (Term.renameList ρ terms) = (list terms).rename ρ
  | [] => rfl
  | term :: rest => by simp [list, Term.renameList_cons, Term.rename_cons] at *; exact list_rename ρ rest

theorem list.equivariant (ρ : Renaming) (terms : List Term) :
    TRel ρ (list terms) (list (Term.renameList ρ terms)) := list_rename ρ terms

theorem callCaught.equivariant (ρ : Renaming) (owner : PID) {call call' : Result} (arguments : List Term)
    (calls : Rel ρ owner call call') :
    Rel ρ owner (callCaught call arguments) (callCaught call' (Term.renameList ρ arguments)) := by
  lynx_equivariant

theorem cast.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ)
    (server request : Term) :
    Rel ρ owner (cast dispatcher server request) (cast dispatcher (server.rename ρ) (request.rename ρ)) := by
  lynx_equivariant

theorem reply.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ)
    (starter : PID) (tag : Term) (kind : String) (value : Term) :
    Rel ρ owner (reply dispatcher starter tag kind value)
      (reply dispatcher (ρ.name starter) (tag.rename ρ) kind (value.rename ρ)) := by
  lynx_equivariant

theorem flushExit.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (child : PID) :
    Rel ρ owner (flushExit dispatcher child) (flushExit dispatcher (ρ.name child)) := by
  lynx_equivariant

theorem awaitDown.equivariant (ρ : Renaming) (owner : PID) (monitor child : PID) :
    Rel ρ owner (awaitDown monitor child) (awaitDown (ρ.ref monitor) (ρ.name child)) := by
  lynx_equivariant

theorem ancestors.equivariant (ρ : Renaming) (pdict : List (Term × Term)) :
    TRel ρ (ancestors pdict) (ancestors (Term.renameEntries ρ pdict)) := by
  lynx_equivariant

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
  lynx_equivariant

theorem answer.equivariant (ρ : Renaming) (tag monitor child : PID) (message : Term) :
    TRel ρ (answer tag monitor child message) (answer (ρ.ref tag) (ρ.ref monitor) (ρ.name child) (message.rename ρ)) := by
  lynx_equivariant

theorem callAnswer.equivariant (ρ : Renaming) (tag : Term) (monitor : PID) (message : Term) :
    TRel ρ (callAnswer tag monitor message) (callAnswer (tag.rename ρ) (ρ.ref monitor) (message.rename ρ)) := by
  lynx_equivariant

theorem doCall.awaitReply.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : PID) (label request caller monitor : Term)
    (reference : List Nat) :
    Rel ρ owner (doCall.awaitReply dispatcher server label request caller monitor reference)
      (doCall.awaitReply dispatcher (ρ.name server) (label.rename ρ) (request.rename ρ) (caller.rename ρ)
        (monitor.rename ρ) (ρ.ref reference)) := by
  lynx_equivariant

theorem doCall.awaitReplyFor.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : PID) (label request timeout caller monitor : Term)
    (reference : List Nat) :
    Rel ρ owner (doCall.awaitReplyFor dispatcher server label request timeout caller monitor reference)
      (doCall.awaitReplyFor dispatcher (ρ.name server) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)
        (caller.rename ρ) (monitor.rename ρ) (ρ.ref reference)) := by
  lynx_equivariant

theorem doCall.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : PID) (label request timeout : Term) :
    Rel ρ owner (doCall dispatcher server label request timeout)
      (doCall dispatcher (ρ.name server) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_equivariant

theorem genCall.callProcess.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (process label request timeout : Term) :
    Rel ρ owner (genCall.callProcess dispatcher process label request timeout)
      (genCall.callProcess dispatcher (process.rename ρ) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_equivariant

theorem genCall.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (process label request timeout : Term) :
    Rel ρ owner (genCall dispatcher process label request timeout)
      (genCall dispatcher (process.rename ρ) (label.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_equivariant

theorem procStop.stopWith.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (process : PID) (reason monitor : Term) (reference : List Nat) :
    Rel ρ owner (procStop.stopWith dispatcher process reason monitor reference)
      (procStop.stopWith dispatcher (ρ.name process) (reason.rename ρ) (monitor.rename ρ) (ρ.ref reference)) := by
  lynx_equivariant

theorem respond.respondAlias.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (alias : List Nat) (tag reply : Term) :
    Rel ρ owner (respond.respondAlias dispatcher alias tag reply)
      (respond.respondAlias dispatcher (ρ.ref alias) (tag.rename ρ) (reply.rename ρ)) := by
  lynx_equivariant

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
            | _ => simp [absolute, Term.rename_tuple, Term.rename, Term.mapNames, Term.mapNamesList]
          · simp [absolute, Term.rename_tuple, abs]
        | _ => simp [absolute, Term.rename_tuple, Term.rename, Term.mapNames, Term.mapNamesList]
      · simp [absolute, Term.rename_tuple]
    | _ => simp [absolute, Term.rename, Term.mapNames]
  | _, .integer _ | _, .float _ | _, .atom _ | _, .reference _ | _, .function .. | _, .pid _
  | _, .tuple _ | _, .map _ | _, .bitstring .. => by simp [absolute, Term.rename, Term.mapNames]

theorem action.listify.equivariant (ρ : Renaming) (options : Term) :
    TRel ρ (action.listify options) (action.listify (options.rename ρ)) := by
  lynx_equivariant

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
  lynx_equivariant

theorem respond.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (caller reply : Term) :
    Rel ρ owner (respond dispatcher caller reply) (respond dispatcher (caller.rename ρ) (reply.rename ρ)) := by
  lynx_equivariant

theorem action.equivariant (ρ : Renaming) (returned : Term) :
    TRel ρ (action returned) (action (returned.rename ρ)) := by
  lynx_equivariant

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
  lynx_equivariant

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
    (returned : Term) :
    Rel ρ owner (replied dispatcher server next returned)
      (replied dispatcher (Server.rename ρ server) next' (returned.rename ρ)) := by
  lynx_equivariant

theorem called.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (caller returned : Term) :
    Rel ρ owner (called dispatcher server next caller returned)
      (called dispatcher (Server.rename ρ server) next' (caller.rename ρ) (returned.rename ρ)) := by
  lynx_equivariant

theorem run.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {call call' : Result} (calls : Rel ρ owner call call') {next next' : Term → Result}
    (nexts : ∀ returned, Rel ρ owner (next returned) (next' (returned.rename ρ))) :
    Rel ρ owner (run dispatcher server call next) (run dispatcher (Server.rename ρ server) call' next') := by
  lynx_equivariant

theorem info.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (message : Term) :
    Rel ρ owner (info dispatcher server next message) (info dispatcher (Server.rename ρ server) next' (message.rename ρ)) := by
  unfold info
  cases found : server.callbacks.«handle_info/2» with
  | none => exact nexts server.state .infinity
  | some handle =>
    exact run.equivariant owner dispatcher dispatching server equivariant
      (equivariant.2.2.2.1 handle found owner message server.state)
      (replied.equivariant owner dispatcher dispatching server equivariant nexts)

theorem handle.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (message : Term) :
    Rel ρ owner (handle dispatcher server next message)
      (handle dispatcher (Server.rename ρ server) next' (message.rename ρ)) := by
  lynx_equivariant

theorem act.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    {next next' : Term → Action → Result}
    (nexts : ∀ state action, Rel ρ owner (next state action) (next' (state.rename ρ) (Renames.rename ρ action)))
    (action : Action) :
    Rel ρ owner (act dispatcher server next action)
      (act dispatcher (Server.rename ρ server) next' (Renames.rename ρ action)) := by
  lynx_equivariant

@[simp] theorem Action.toTerm.equivariant (ρ : Renaming) (action : Action) :
    Action.toTerm (Renames.rename ρ action) = (Action.toTerm action).rename ρ := by
  cases action <;> rfl

theorem Action.ofTerm.equivariant (ρ : Renaming) (term : Term) :
    TRel ρ (Action.ofTerm term) (Action.ofTerm (term.rename ρ)) := by
  lynx_equivariant

theorem turn.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ) :
    ∀ bound argument, Rel ρ owner (turn dispatcher server bound argument)
      (turn dispatcher (Server.rename ρ server) bound (argument.rename ρ))
  | bound, argument => by
    lynx_equivariant

theorem serve.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (server : Server) (equivariant : server.callbacks.Equivariant ρ)
    (action : Action) :
    Rel ρ owner (serve dispatcher server action) (serve dispatcher (Server.rename ρ server) (Renames.rename ρ action)) := by
  lynx_equivariant

theorem initialized.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (starter self : PID) (tag returned : Term) :
    Rel ρ owner (initialized dispatcher module callbacks starter self tag returned)
      (initialized dispatcher (module.rename ρ) callbacks (ρ.name starter) (ρ.name self) (tag.rename ρ)
        (returned.rename ρ)) := by
  lynx_equivariant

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
  lynx_equivariant

theorem start.spawning.equivariant {ρ : Renaming} (owner : PID) (dispatcher : Dispatcher)
    (dispatching : dispatcher.Equivariant ρ) (module : Term) (callbacks : Callbacks)
    (equivariant : callbacks.Equivariant ρ) (argument : Term) (starter tagId monitor : PID) (ancestors : Term) :
    Rel ρ owner (start.spawning dispatcher module callbacks argument starter tagId monitor ancestors)
      (start.spawning dispatcher (module.rename ρ) callbacks (argument.rename ρ) (ρ.name starter) (ρ.ref tagId)
        (ρ.ref monitor) (ancestors.rename ρ)) := by
  lynx_equivariant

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

end Lynx.Servers

end
