module

public import Lynx.Equivariant.GenServer.Shared

public section

/-! Equivariance of `Lynx.Servers.GenServer`: client calls, casts, stops, loop
turns, initialization, and `GenServer.start`. -/

namespace Lynx.Servers.GenServer

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant Lynx.Concurrent.Kernel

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

theorem timer.equivariant (ρ : Renaming) (time message : Term) (absolute : Bool) :
    TRel ρ (timer time message absolute) (timer (time.rename ρ) (message.rename ρ) absolute) := by
  lynx_injected_equivariant

theorem caught.equivariant (ρ : Renaming) (exception : Exception) :
    TRel ρ (caught exception) (caught (ρ.exception exception)) := by
  lynx_injected_equivariant

theorem callCaught.equivariant (ρ : Renaming) (owner : PID) {call call' : Result} (arguments : List Term)
    (calls : Rel ρ owner call call') :
    Rel ρ owner (callCaught call arguments) (callCaught call' (Term.renameList ρ arguments)) := by
  lynx_injected_equivariant

theorem cast.equivariant (ρ : Renaming) (owner : PID) (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ)
    (server request : Term) :
    Rel ρ owner (cast dispatcher server request) (cast dispatcher (server.rename ρ) (request.rename ρ)) := by
  lynx_injected_equivariant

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

theorem elixirCall.equivariant (ρ : Renaming) (owner : PID)
    (dispatcher : Dispatcher) (dispatching : dispatcher.Equivariant ρ) (server request timeout : Term) :
    Rel ρ owner (elixirCall dispatcher server request timeout)
      (elixirCall dispatcher (server.rename ρ) (request.rename ρ) (timeout.rename ρ)) := by
  lynx_injected_equivariant

end Lynx.Servers.GenServer

end
