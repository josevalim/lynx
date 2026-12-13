module

import LynxTest.Concurrent.Progress.Common
import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.persistent_term
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import LynxTest.Concurrent.Progress.Common
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.persistent_term

/-! An executable audit of the forced-step reduction for the progress check:
taking forced steps alone (`Lynx.Concurrent.Closure.Fixed.reduce`), as the
proven check does, and exploring every step of every key reach the same
verdict on small laws, starving or progressing. The proof covers the verdicts
that every client progresses, and this audit that the reduction finds starving
clients alike. -/

namespace LynxTest.Concurrent.Progress.Reduction
open Lynx Lynx.Concurrent Lynx.Servers Lynx.Concurrent.Closure Erlang.erlang LynxTest.Concurrent.Progress

/-- Whether two verdicts agree on whether every client progresses. -/
private def agree : Verdict → Verdict → Bool
  | .progresses _, .progresses _ | .starves .., .starves .. => true
  | _, _ => false

/-- A server that defers its reply to every call and retries it forever,
sending itself `{retry, From}`, without ever replying, while it still handles
other messages. -/
private def retrying : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok .nil)
    «handle_call/3» := some fun _ caller state => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me (.tuple #[.atom "retry", caller])
      pure (.tuple #[.atom "noreply", state])
    «handle_info/2» := some fun message state => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me message
      pure (.tuple #[.atom "noreply", state]) }

/-- Callers that call the server on each turn. -/
private def callers : Role :=
  ⟨.atom "callers",
    { «init/2» := some fun servers _ => pure servers
      «turn/1» := some fun servers => do
        match servers with
        | .map [(_, server)] =>
          let _ ← Erlang.gen_server.«call/3» deep server (.atom "request") (.atom "infinity")
          pure (ok servers)
        | _ => pure (ok servers) }, .nil⟩

-- The caller waits forever while the server keeps retrying, in a fair path.

/-- Clients that wait on each turn for a message that never comes, until their
receive times out: timing out stays able until they take it. -/
private def waiters : Role :=
  ⟨.atom "waiters",
    { «init/2» := some fun _ _ => pure .nil
      «turn/1» := some fun state => .receive .finite (fun _ _ _ => (none : Option Unit)) fun _ => pure (ok state) },
    .nil⟩

/-- Clients that start a timer to themselves on each turn and wait for its
message. -/
private def sleepers : Role :=
  ⟨.atom "sleepers",
    { «init/2» := some fun _ _ => pure .nil
      «turn/1» := some fun state => do
        let me ← «self/0» deep
        let _ ← «send_after/3» deep (.integer 10) me (.atom "wake")
        .receive .infinity (fun _ _ message => if message == .atom "wake" then some () else none) fun _ =>
          pure (ok state) },
    .nil⟩

/-- Clients that spawn a process as they start, monitoring it, and wait on
their first turn for its `DOWN`, doing nothing on later turns. -/
private def watchers : Role :=
  ⟨.atom "watchers",
    { «init/2» := some fun _ _ => .schedule { monitor := true } (pure .nil) fun _ => pure (.atom "false")
      «turn/1» := some fun watched =>
        if watched == .atom "true" then pure (ok watched) else
        .receive .infinity (fun _ _ message => match message with
          | .tuple ⟨[.atom "DOWN", _, _, _, _]⟩ => some ()
          | _ => none) fun _ => pure (ok (.atom "true")) },
    .nil⟩

/-- Whether a message is a `DOWN`. -/
private def isDown : Term → Bool
  | .tuple ⟨[.atom "DOWN", _, _, _, _]⟩ => true
  | _ => false

/-- Clients that spawn a process that ends at once, and on their first turn
monitor it and wait for its `DOWN`, doing nothing on later turns. -/
private def monitors : Role :=
  ⟨.atom "monitors",
    { «init/2» := some fun _ _ => .schedule {} (pure .nil) fun pid => pure (.pid pid)
      «turn/1» := some fun watched =>
        if watched == .atom "true" then pure (ok watched) else do
        let _ ← «monitor/2» deep (.atom "process") watched
        .receive .infinity (fun _ _ message => if isDown message then some () else none) fun _ =>
          pure (ok (.atom "true")) },
    .nil⟩

/-- A server that monitors a process that ended on each call and replies once
it handles its `DOWN`, but keeps sending itself a `tick`, so it may never send
its parked monitor signal. -/
private def watching : GenServer.Callbacks :=
  { «init/1» := some fun _ => .schedule {} (pure .nil) fun watched => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me (.atom "tick")
      pure (ok (.tuple #[.pid watched, .atom "nil"]))
    «handle_call/3» := some fun _ caller state => match state with
      | .tuple ⟨[watched, _]⟩ => do
        let _ ← «monitor/2» deep (.atom "process") watched
        pure (.tuple #[.atom "noreply", .tuple #[watched, caller]])
      | _ => pure (.tuple #[.atom "noreply", state])
    «handle_info/2» := some fun message state => match state with
      | .tuple ⟨[watched, caller]⟩ =>
        if isDown message then do
          let _ ← GenServer.respond deep caller (.atom "ok")
          pure (.tuple #[.atom "noreply", .tuple #[watched, .atom "nil"]])
        else do
          let me ← «self/0» deep
          let _ ← «send/2» deep me message
          Result.receive .immediate (fun _ _ _ => (none : Option Unit)) fun _ =>
            pure (.tuple #[.atom "noreply", state])
      | _ => pure (.tuple #[.atom "noreply", state]) }

/-- Clients that store their pid as a persistent term on their first turn,
which waits until the update is visible, and do nothing on later ones. -/
private def publishers : Role :=
  ⟨.atom "publishers",
    { «init/2» := some fun _ _ => pure (.atom "false")
      «turn/1» := some fun published => do
        if published == .atom "true" then pure (ok published) else
        let me ← «self/0» deep
        let _ ← Erlang.persistent_term.«put/2» deep (.atom "key") me
        pure (ok (.atom "true")) },
    .nil⟩

/-- Clients whose turns do nothing: one can take turns forever while the other
is never scheduled, but no fair path does. -/
private def idlers : Role :=
  ⟨.atom "idlers", { «init/2» := some fun _ _ => pure .nil, «turn/1» := some fun state => pure (ok state) }, .nil⟩

#guard agree (progress [⟨.atom "retrying", .atom "retrying", retrying, .nil⟩] callers 1)
  (progress [⟨.atom "retrying", .atom "retrying", retrying, .nil⟩] callers 1 (reduce := false))
#guard agree (progress [] waiters 2) (progress [] waiters 2 (reduce := false))
#guard agree (progress [] sleepers 2) (progress [] sleepers 2 (reduce := false))
#guard agree (progress [] watchers 2) (progress [] watchers 2 (reduce := false))
#guard agree (progress [] monitors 2) (progress [] monitors 2 (reduce := false))
#guard agree (progress [⟨.atom "watching", .atom "watching", watching, .nil⟩] callers 1)
  (progress [⟨.atom "watching", .atom "watching", watching, .nil⟩] callers 1 (reduce := false))
#guard agree (progress [] publishers 2) (progress [] publishers 2 (reduce := false))
#guard agree (progress [] idlers 2) (progress [] idlers 2 (reduce := false))

end LynxTest.Concurrent.Progress.Reduction
