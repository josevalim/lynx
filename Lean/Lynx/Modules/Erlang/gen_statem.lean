module

public import Lynx.Servers.GenStatem
public import Lynx.Servers.UnboundedStatem

@[expose] public section

/-! Calls, casts, replies, and stops of generic state machines, as OTP 28's
`gen_statem` implements them. -/

namespace Erlang.gen_statem

open Lynx Lynx.Servers

/-- Call a state machine and wait for its reply, as `gen_statem:call/3` does.
Accepts `Timeout`, `{clean_timeout, T}`, or `{dirty_timeout, T}`; any other
2-tuple timeout raises `badarg`. Exits from `gen:call/4` are wrapped as
`{Reason, {gen_statem, call, [ServerRef, Request, Timeout]}}`. -/
def «call/3» (dispatcher : Dispatcher) (server request timeout : Term) : Result :=
  match GenStatem.callTimeout timeout with
  | some inner =>
    match inner with
    | .atom "infinity" =>
      match GenStatem.doForProc server with
      | .ok (.pid _) =>
        GenStatem.statemCallCaught
          (GenServer.genCall dispatcher server (.atom "$gen_call") request inner)
          [server, request, timeout]
      | .ok _ => .error .exhausted
      | .error exception => .error exception
    | .integer duration =>
      if duration ≥ 0 then
        match GenStatem.doForProc server with
        | .ok (.pid _) =>
          GenStatem.statemCallCaught
            (GenServer.genCall dispatcher server (.atom "$gen_call") request inner)
            [server, request, timeout]
        | .ok _ => .error .exhausted
        | .error exception => .error exception
      else .error (.error (.atom "function_clause"))
    | _ => .error (.error (.atom "function_clause"))
  | none => .error (.error (.atom "badarg"))

/-- Call a state machine with the default timeout of `infinity`, as
`gen_statem:call/2` does. -/
def «call/2» (dispatcher : Dispatcher) (server request : Term) : Result :=
  «call/3» dispatcher server request (.atom "infinity")

/-- Send a cast event to a state machine without waiting, as
`gen_statem:cast/2` does, returning `ok`. -/
def «cast/2» (dispatcher : Dispatcher) (server request : Term) : Result :=
  match server with
  | .tuple ⟨[.atom "via", .atom _, _]⟩ =>
    .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom "via", _, _]⟩ => pure (.atom "ok")
  | _ => GenServer.cast dispatcher server request

/-- Send one or more call replies, as `gen_statem:reply/1` does, returning
`ok`. Accepts a single `{reply, From, Reply}` action or a proper list of them. -/
def «reply/1» (dispatcher : Dispatcher) (replies : Term) : Result :=
  match replies with
  | .tuple ⟨[.atom "reply", .tuple ⟨[to, tag]⟩, reply]⟩ =>
    GenServer.respondRecorded dispatcher (.tuple #[to, tag]) reply
  | .nil | .cons _ _ => GenStatem.replyActions dispatcher replies
  | _ => .error (.error (.atom "function_clause"))

/-- Reply to a caller, as `gen_statem:reply/2` does through `gen:reply/2`
(`Lynx.Servers.GenServer.respondRecorded`), returning `ok`. Validates `From`
before recording the reply in a server's history. -/
def «reply/2» (dispatcher : Dispatcher) (client reply : Term) : Result :=
  match client with
  | .tuple ⟨[to, tag]⟩ => GenServer.respondRecorded dispatcher (.tuple #[to, tag]) reply
  | _ => .error (.error (.atom "function_clause"))

/-- Stop a state machine and wait for it to end, as `gen_statem:stop/3` does
through `gen:stop/3`, returning `ok`. Invalid timeouts or server references
raise `function_clause`. -/
def «stop/3» (dispatcher : Dispatcher) (server reason timeout : Term) : Result :=
  match timeout with
  | .atom "infinity" =>
    match GenStatem.doForProc server with
    | .ok (.pid pid) => GenServer.procStop dispatcher pid reason
    | .ok _ => .error .exhausted
    | .error exception => .error exception
  | .integer duration =>
    if duration ≥ 0 then
      match GenStatem.doForProc server with
      | .ok (.pid _) => .error (Exception.exhaustedBy "stop timeouts other than infinity are not modeled")
      | .ok _ => .error .exhausted
      | .error exception => .error exception
    else .error (.error (.atom "function_clause"))
  | _ => .error (.error (.atom "function_clause"))

/-- Stop a state machine with reason `normal` and timeout `infinity`, as
`gen_statem:stop/1` does. -/
def «stop/1» (dispatcher : Dispatcher) (server : Term) : Result :=
  «stop/3» dispatcher server (.atom "normal") (.atom "infinity")

end Erlang.gen_statem

namespace Lynx.Servers.GenStatem

open Lynx Lynx.Concurrent Lynx.Concurrent.Invariably

variable {ok : Allowed} {self : PID}

/-- A call via `gen_statem:call/3` publishes only what `ok` allows, when `ok`
allows the target process (`GenStatem.doForProc`) to receive the call. -/
theorem call_publishes (dispatcher : Dispatcher) (server request timeout : Term)
    (allowed : ∀ pid tag, GenStatem.doForProc server = .ok (.pid pid) → GenServer.CallTag tag →
      ok.receives pid (.tuple #[.atom "$gen_call", .tuple #[.pid self, tag], request])) :
    Result.Publishes ok self none (Erlang.gen_statem.«call/3» dispatcher server request timeout) := by
  unfold Erlang.gen_statem.«call/3»
  split
  · split
    · split
      · exact statemCallCaught_publishes (genCall_publishes dispatcher server (.atom "$gen_call") request _ allowed) _
      · exact .error
      · exact .error
    · split
      · split
        · exact statemCallCaught_publishes (genCall_publishes dispatcher server (.atom "$gen_call") request _ allowed) _
        · exact .error
        · exact .error
      · exact .error
    · exact .error
  · exact .error

/-- A call via `gen_statem:call/2` publishes only what `ok` allows, when `ok`
allows the target process (`GenStatem.doForProc`) to receive the call. -/
theorem call2_publishes (dispatcher : Dispatcher) (server request : Term)
    (allowed : ∀ pid tag, GenStatem.doForProc server = .ok (.pid pid) → GenServer.CallTag tag →
      ok.receives pid (.tuple #[.atom "$gen_call", .tuple #[.pid self, tag], request])) :
    Result.Publishes ok self none (Erlang.gen_statem.«call/2» dispatcher server request) :=
  call_publishes dispatcher server request (.atom "infinity") allowed

/-- A cast via `gen_statem:cast/2` publishes only what `ok` allows, when `ok`
allows the server's pid to receive `{'$gen_cast', Request}`. -/
theorem cast_publishes (dispatcher : Dispatcher) (server request : Term)
    (allowed : ∀ pid, server = .pid pid → ok.receives pid (.tuple #[.atom "$gen_cast", request])) :
    Result.Publishes ok self none (Erlang.gen_statem.«cast/2» dispatcher server request) := by
  unfold Erlang.gen_statem.«cast/2»
  split
  · exact .error
  · exact .ok
  · exact Invariably.cast_publishes dispatcher server request allowed

/-- Replying via `gen_statem:reply/2` (without histories) publishes only what
`ok` allows. -/
theorem reply_publishes (dispatcher : Dispatcher) (plain : dispatcher.histories = false)
    (client reply : Term)
    (replies : ∀ to tag, client = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply])) :
    Result.Publishes ok self none (Erlang.gen_statem.«reply/2» dispatcher client reply) := by
  unfold Erlang.gen_statem.«reply/2»
  split
  · rename_i to tag
    exact (Invariably.respondRecorded_yields (throwing := fun _ => True) dispatcher plain
      (.tuple #[to, tag]) reply fun to' tag' eq => by
        cases eq; exact replies to tag rfl).publishes
  · exact .error

/-- Sending one or more replies via `gen_statem:reply/1` (without histories)
publishes only what `ok` allows. -/
theorem reply1_publishes (dispatcher : Dispatcher) (plain : dispatcher.histories = false)
    (replies : Term) (allowed : ReplyActionsOk ok (listify replies)) :
    Result.Publishes ok self none (Erlang.gen_statem.«reply/1» dispatcher replies) := by
  unfold Erlang.gen_statem.«reply/1»
  split
  · rename_i to tag reply
    simp only [listify] at allowed
    cases allowed with
    | reply okReply _ =>
      exact (Invariably.respondRecorded_yields (throwing := fun _ => True) dispatcher plain
        (.tuple #[to, tag]) reply okReply).publishes
    | bad notReply => exact absurd rfl (notReply (.tuple #[to, tag]) reply)
    | improper _ notCons => exact absurd rfl (notCons _ _)
  · simp only [listify] at allowed
    exact replyActions_publishes dispatcher plain allowed
  · simp only [listify] at allowed
    exact replyActions_publishes dispatcher plain allowed
  · exact .error

/-- Stopping a state machine via `gen_statem:stop/3` publishes only what `ok`
allows, when `ok` allows the target process to receive
`{system, {self, Tag}, {terminate, Reason}}`. -/
theorem stop_publishes (dispatcher : Dispatcher) (server reason timeout : Term)
    (allowed : ∀ pid tag, GenStatem.doForProc server = .ok (.pid pid) → GenServer.CallTag tag →
      ok.receives pid (.tuple #[.atom "system", .tuple #[.pid self, tag],
        .tuple #[.atom "terminate", reason]])) :
    Result.Publishes ok self none (Erlang.gen_statem.«stop/3» dispatcher server reason timeout) := by
  unfold Erlang.gen_statem.«stop/3»
  split
  · split
    · rename_i pid found
      exact procStop_publishes dispatcher pid reason fun tag called => allowed pid tag found called
    · exact .error
    · exact .error
  · split
    · split <;> exact .error
    · exact .error
  · exact .error

/-- Stopping a state machine via `gen_statem:stop/1` publishes only what `ok`
allows, when `ok` allows the target process to receive
`{system, {self, Tag}, {terminate, normal}}`. -/
theorem stop1_publishes (dispatcher : Dispatcher) (server : Term)
    (allowed : ∀ pid tag, GenStatem.doForProc server = .ok (.pid pid) → GenServer.CallTag tag →
      ok.receives pid (.tuple #[.atom "system", .tuple #[.pid self, tag],
        .tuple #[.atom "terminate", .atom "normal"]])) :
    Result.Publishes ok self none (Erlang.gen_statem.«stop/1» dispatcher server) :=
  stop_publishes dispatcher server (.atom "normal") (.atom "infinity") allowed

end Lynx.Servers.GenStatem

end
