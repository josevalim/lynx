module

public import Lynx.Term.DataTypes
public import Lynx.Term.Except
public import Lynx.Term.Result
public import Lynx.Term.Compare
public import Lynx.Term.Maps
public import Lynx.Term.Runner
public import Lynx.Term.Induction
public import Lynx.Term.Order
public import Lynx.Concurrent

@[expose] public section

/-! Erlang process identity, local messaging, and process-dictionary operations.
Like every computation that is not pure, they receive the program's dispatcher,
which only spawning uses. -/

namespace Lynx.Term

/-- Whether monitor options create an alias, with `demonitor`. An invalid
option raises `badarg` first, as OTP rejects it first. -/
def monitorAlias : List Term → Except Exception Bool
  | [] => .ok Bool.false
  | .tuple ⟨[.atom "alias", .atom "demonitor"]⟩ :: rest => (monitorAlias rest).map fun _ => Bool.true
  | .tuple ⟨[.atom "alias", .atom "explicit_unalias"]⟩ :: rest =>
    (monitorAlias rest).bind fun _ =>
      .error (Exception.exhaustedBy "monitor aliases other than demonitor are not modeled")
  | .tuple ⟨[.atom "alias", .atom "reply_demonitor"]⟩ :: rest =>
    (monitorAlias rest).bind fun _ =>
      .error (Exception.exhaustedBy "monitor aliases other than demonitor are not modeled")
  | .tuple ⟨[.atom "tag", _]⟩ :: rest =>
    (monitorAlias rest).bind fun _ => .error (Exception.exhaustedBy "monitor tags are not modeled")
  | .atom "priority" :: rest =>
    (monitorAlias rest).bind fun _ => .error (Exception.exhaustedBy "priority monitors are not modeled")
  | _ :: _ => .error (.error (.atom "badarg"))

/-- Checks `send/3` options. `noconnect` and `nosuspend` only change sends to
other nodes and to busy ports, so they change nothing. An invalid option raises
`badarg` first, as OTP rejects it first. -/
def sendOptions : List Term → Except Exception Unit
  | [] => .ok ()
  | .atom "noconnect" :: rest => sendOptions rest
  | .atom "nosuspend" :: rest => sendOptions rest
  | .atom "priority" :: rest =>
    (sendOptions rest).bind fun _ => .error
      (Exception.exhaustedBy
        "priority messages are not modeled")
  | _ :: _ => .error (.error (.atom "badarg"))

/-! Spawn options, as OTP's `erts_parse_spawn_opts` reads them. An option
fails with `none` when OTP rejects it, which raises `badarg` even after another
option fails otherwise, as OTP rejects those after reading every option. -/

/-- Checks the elements of a list an option holds: `ok` when it is empty, the
reason when each is `valid`, and `none` otherwise. -/
def spawnListOptions (valid : Term → Bool) (reason : String) : List Term → Except (Option String) Unit
  | [] => .ok ()
  | option :: rest =>
    if valid option then (spawnListOptions valid reason rest).bind fun _ => .error (some reason)
    else .error none

/-- The options `erts_monitor_opts` accepts. -/
def spawnMonitorOption : Term → Bool
  | .atom "priority" => true
  | .tuple ⟨[.atom "alias", .atom "explicit_unalias"]⟩ => true
  | .tuple ⟨[.atom "alias", .atom "demonitor"]⟩ => true
  | .tuple ⟨[.atom "alias", .atom "reply_demonitor"]⟩ => true
  | .tuple ⟨[.atom "tag", _]⟩ => true
  | _ => false

/-- The options `erts_link_opts` accepts. -/
def spawnLinkOption : Term → Bool
  | .atom "priority" => true
  | _ => false

/-- The value of an option that must be a proper list of options. -/
def spawnNestedOptions (valid : Term → Bool) (reason : String) (value : Term) :
    Except (Option String) Unit :=
  match properList? value with
  | some options => spawnListOptions valid reason options
  | none => .error none

/-- The value of an option that must be one of the given atoms. -/
def spawnAtomOption (names : List String) : Term → Except (Option String) (SpawnOptions → SpawnOptions)
  | .atom name => if names.contains name then .ok id else .error none
  | _ => .error none

/-- The value of `fullsweep_after`, a non-negative small integer, below
`2 ^ 59` on 64-bit OTP. -/
def spawnSizeOption : Term → Except (Option String) (SpawnOptions → SpawnOptions)
  | .integer n => if 0 ≤ n ∧ n < 2 ^ 59 then .ok id else .error none
  | _ => .error none

/-- A `{Name, Value}` spawn option. Scheduling priorities, message queue
placement, distribution, and full sweeps change no reply the model gives, so
they change nothing. -/
def spawnTupleOption (name : String) (value : Term) :
    Except (Option String) (SpawnOptions → SpawnOptions) :=
  match name with
  | "link" => (spawnNestedOptions spawnLinkOption "priority links are not modeled" value).map
    fun _ options => { options with link := true }
  | "monitor" => (spawnNestedOptions spawnMonitorOption
      "priority monitors, aliases, and tags of spawned processes are not modeled" value).map
    fun _ options => { options with monitor := true }
  | "priority" => spawnAtomOption ["low", "normal", "high", "max"] value
  | "message_queue_data" => spawnAtomOption ["on_heap", "off_heap"] value
  | "async_dist" => spawnAtomOption ["true", "false"] value
  | "fullsweep_after" => spawnSizeOption value
  | "min_heap_size" | "max_heap_size" | "min_bin_vheap_size" =>
    .error (some "process heap sizes are not modeled")
  | "scheduler" => .error (some "binding processes to schedulers is not modeled")
  | _ => .error none

/-- A spawn option. -/
def spawnOption : Term → Except (Option String) (SpawnOptions → SpawnOptions)
  | .atom "link" => .ok fun options => { options with link := true }
  | .atom "monitor" => .ok fun options => { options with monitor := true }
  | .tuple ⟨[.atom name, value]⟩ => spawnTupleOption name value
  | _ => .error none

/-- What `spawn/1` and `spawn_opt/2` spawn: a function value, or a
`{Module, Function}` tuple. -/
def spawnable : Term → Bool
  | .function .. => true
  | .tuple ⟨[.atom _, .atom _]⟩ => true
  | _ => false

/-- The options of `spawn_opt/2`, failing with `none` when one is invalid. -/
def spawnOptions : List Term → Except (Option String) SpawnOptions
  | [] => .ok {}
  | option :: rest =>
    match spawnOption option, spawnOptions rest with
    | _, .error none => .error none
    | .error none, _ => .error none
    | .error reason, _ => .error reason
    | .ok update, spawned => spawned.map update

/-- Monitor a process, with an alias or not, as `monitor/2` and `monitor/3` do
once their options are checked. Other nodes raise `badarg`, as distribution is
disabled. -/
def monitorTarget (kind target : Term) (alias : Bool) : Result :=
  match kind, target with
  | .atom "process", .pid processId => .request (.monitor processId alias) .ok
  | .atom "process", .atom _ | .atom "process", .tuple ⟨[.atom _, .atom "nonode@nohost"]⟩ => .error
    (Exception.exhaustedBy
      "processes registered by name are not modeled")
  | .atom "port", .atom _ | .atom "port", .tuple ⟨[.atom _, .atom "nonode@nohost"]⟩ => .error
    (Exception.exhaustedBy "ports are not modeled")
  | .atom "time_offset", .atom "clock_service" => .error
    (Exception.exhaustedBy "time offset monitors are not modeled")
  | _, _ => .error (.error (.atom "badarg"))

/-- Sending to a destination other than a pid or an alias. -/
def sendElsewhere {α : Type} : Term → Result α
  | .atom _ => .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom _, .atom _]⟩ => .error
    (Exception.exhaustedBy
      "processes registered by name are not modeled")
  | _ => .error (.error (.atom "badarg"))

/-- Send a message to a pid or an alias, as `send/2` does, without recording
it (`recordEvent`), returning `message`: the messages of OTP's own protocols,
such as a server's replies, which its history records as replies, if at all. -/
def sendMessage (destination message : Term) : Result :=
  match destination with
  | .pid processId => .send processId message (.ok message)
  | .reference alias _ => .request (.sendAlias alias message) .ok
  | _ => sendElsewhere destination

/-- In a law whose servers keep their histories (`Dispatcher.histories`), a
server adds an event, such as a message it sends, to those of its current
callback, which its history takes in once the callback ends
(`Lynx.Servers.GenServer.holds`), and continues with `next`. Other processes,
such as clients, record states of their own, so only a record tagged as a
server's (`Lynx.Servers.GenServer.serverRecord`) takes it in. Atoms named
`lynx_*` are Lynx's, so no state of theirs has this shape. -/
@[inline] def recordEvent (dispatcher : Dispatcher) (event : Term) (next : Result) : Result :=
  if !dispatcher.histories then next else
  .get fun env =>
    match env.recorded with
    | some (.tuple ⟨[.atom "lynx_server", state, history, fresh]⟩) =>
      .set { env with recorded := some (.tuple #[.atom "lynx_server", state, history, .cons event fresh]) } next
    | _ => next

/-- Without histories, recording an event does nothing (`recordEvent`). -/
theorem recordEvent_of_plain {dispatcher : Dispatcher} (plain : dispatcher.histories = false)
    (event : Term) (next : Result) : recordEvent dispatcher event next = next := by
  simp [recordEvent, plain]

/-- What follows recording an event follows what it continues with. -/
@[simp] theorem recordEvent_bind (dispatcher : Dispatcher) (event : Term) (next : Result)
    (rest : Term → Result) :
    (recordEvent dispatcher event next >>= rest) = recordEvent dispatcher event (next >>= rest) := by
  unfold recordEvent
  split
  · rfl
  · simp only [Result.get_bind]
    congr
    funext env
    split <;> simp only [Result.set_bind]

/-- What a server sends, as its history records it: `{send, Destination, Message}`. -/
def sentEvent (destination message : Term) : Term :=
  .tuple #[.atom "send", destination, message]

/-- Whether to flush a `DOWN` message and whether to report if the monitor was
found. -/
def demonitorOptions : List Term → Option (Bool × Bool)
  | [] => some (Bool.false, Bool.false)
  | .atom "flush" :: rest => (demonitorOptions rest).map fun (_, info) => (Bool.true, info)
  | .atom "info" :: rest => (demonitorOptions rest).map fun (flush, _) => (flush, Bool.true)
  | _ :: _ => none

/-- Whether `send_after/4` options request an absolute time. The last `abs`
option wins, as in OTP. -/
def timerAbsolute (absolute : Bool := Bool.false) : List Term → Option Bool
  | [] => some absolute
  | .tuple ⟨[.atom "abs", .atom "false"]⟩ :: rest => timerAbsolute Bool.false rest
  | .tuple ⟨[.atom "abs", .atom "true"]⟩ :: rest => timerAbsolute Bool.true rest
  | _ :: _ => none

/-- The `async` and `info` options of `cancel_timer/2`, by default `false` and
`true`. The last of each wins, and any other option is rejected, as
`parse_bif_timer_options` in OTP's `erl_hl_timer.c` reads them. -/
def cancelOptions (async : Bool := Bool.false) (info : Bool := Bool.true) :
    List Term → Option (Bool × Bool)
  | [] => some (async, info)
  | .tuple ⟨[.atom "async", .atom "false"]⟩ :: rest => cancelOptions Bool.false info rest
  | .tuple ⟨[.atom "async", .atom "true"]⟩ :: rest => cancelOptions Bool.true info rest
  | .tuple ⟨[.atom "info", .atom "false"]⟩ :: rest => cancelOptions async Bool.false rest
  | .tuple ⟨[.atom "info", .atom "true"]⟩ :: rest => cancelOptions async Bool.true rest
  | _ :: _ => none

/-- Start a timer sending `message` to a local PID, replying its reference.
OTP rejects negative times and those outside 64 bits, and accepts others while
they end before its monotonic clock does, centuries after it starts. Times up
to 2^32 - 1 milliseconds are modeled as accepted; longer ones and registered
names do not return. -/
def sendAfter (time destination message : Term) : Result :=
  match time with
  | .integer duration =>
      if duration < 0 || duration ≥ 2 ^ 63 then .error (.error (.atom "badarg")) else
      match destination with
      | .pid target =>
          if duration > 4294967295 then
            .error
              (Exception.exhaustedBy
                "timers longer than 2^32 - 1 milliseconds are not modeled") else
          .request (.startTimer target message duration.toNat) .ok
      | .atom _ => .error (Exception.exhaustedBy "processes registered by name are not modeled")
      | _ => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

end Lynx.Term

namespace Erlang.erlang

open Lynx

/-- Allocate a reference unique within this runtime: the process's PID extended
with its own allocation count. Allocation preserves process state and does not
introduce a scheduler boundary. -/
def «make_ref/0» (_ : Dispatcher) : Result := do
  let env ← get
  let id := env.refCounter + 1
  set { env with refCounter := id }
  .ok (.reference (env.currentPid ++ [id]))

@[simp] theorem make_ref_apply (dispatcher : Dispatcher) (env : Environment) :
    «make_ref/0» dispatcher env =
      (.ok (.reference (env.currentPid ++ [env.refCounter + 1])), { env with refCounter := env.refCounter + 1 }) := by
  change (Result.get fun initial => Result.set
    { initial with refCounter := initial.refCounter + 1 }
    (.ok (Term.reference (initial.currentPid ++ [initial.refCounter + 1])))) env = _
  simp

@[simp] theorem make_ref_bind_apply (dispatcher : Dispatcher) (next : Term → Result α)
    (env : Environment) :
    («make_ref/0» dispatcher >>= next) env =
      next (.reference (env.currentPid ++ [env.refCounter + 1])) { env with refCounter := env.refCounter + 1 } := by
  change (Result.get fun initial => Result.set
    { initial with refCounter := initial.refCounter + 1 }
    (next (.reference (initial.currentPid ++ [initial.refCounter + 1])))) env = _
  simp

/-- Spawn a function value, or a `{Module, Function}` tuple, applied to no
arguments, as OTP's `spawn/1` does through `erlang:apply/2`. Its body executes
in the child's process, which exits with `badarity` for a function value of
another arity, `badfun` for a tuple, and reports calling a function value the
table does not contain. -/
def «spawn/1» (dispatcher : Dispatcher) (child : Term) : Result :=
  match child with
  | .function .. | .tuple ⟨[.atom _, .atom _]⟩ =>
    .schedule {} (dispatcher.call child #[]) fun pid => .ok (.pid pid)
  | _ => .error (.error (.atom "badarg"))

/-- Return the PID of the process running the current computation. -/
def «self/0» (_ : Dispatcher) : Result := do
  let env ← get
  .ok (.pid env.currentPid)

@[simp] theorem self_readOnly (dispatcher : Dispatcher) :
    Result.IsReadOnly («self/0» dispatcher) := by
  change ∀ env : Environment, Result.IsReadOnly (.ok (Term.pid env.currentPid))
  intro env
  trivial

/-- Send to a local PID or an alias and return the message. A nonexistent or
terminated PID, or an inactive alias, silently discards the message. Sending is
a scheduler boundary, even to self or a dead PID. A server whose law keeps its
history records what it sent right after it (`Lynx.Term.recordEvent`), so that
a monitor taken right before the send is taken with it (`State.fusedSend`). -/
def «send/2» (dispatcher : Dispatcher) (destination message : Term) : Result :=
  match destination with
  | .pid pid => .send pid message (Term.recordEvent dispatcher (Term.sentEvent destination message) (.ok message))
  | .reference alias _ => .request (.sendAlias alias message) fun reply =>
      Term.recordEvent dispatcher (Term.sentEvent destination message) (.ok reply)
  | _ => Term.sendElsewhere destination

/-- Send as `send/2` does, replying `ok`, after checking the options with
`Lynx.Term.sendOptions`. -/
def «send/3» (dispatcher : Dispatcher) (destination message options : Term) : Result :=
  match (Term.properList? options).map Term.sendOptions with
  | none => .error (.error (.atom "badarg"))
  | some (.error exception) => .error exception
  | some (.ok _) =>
    match destination with
    | .pid pid => .send pid message
        (Term.recordEvent dispatcher (Term.sentEvent destination message) (.ok (.atom "ok")))
    | .reference alias _ => .request (.sendAlias alias message) fun _ =>
        Term.recordEvent dispatcher (Term.sentEvent destination message) (.ok (.atom "ok"))
    | _ => Term.sendElsewhere destination

/-- Spawn a zero-arity function value linked to the caller, in the same step. -/
def «spawn_link/1» (dispatcher : Dispatcher) (child : Term) : Result :=
  match child with
  | .function _ _ _ 0 _ =>
      .schedule { link := true } (dispatcher.call child #[]) fun pid => .ok (.pid pid)
  | _ => .error (.error (.atom "badarg"))

/-- Spawn a zero-arity function value monitored by the caller, in the same step.
The monitor's reference is the caller's next one. -/
def «spawn_monitor/1» (dispatcher : Dispatcher) (child : Term) : Result :=
  match child with
  | .function _ _ _ 0 _ =>
      .schedule { monitor := true } (dispatcher.call child #[]) fun pid => do
        let env ← get
        .ok (.tuple #[.pid pid, .reference (env.currentPid ++ [env.refCounter])])
  | _ => .error (.error (.atom "badarg"))

/-- Spawn a function value, or a `{Module, Function}` tuple, applied to no
arguments, as `spawn/1` does, linking or monitoring it in the same step as the
options say (`Lynx.Term.spawnOptions`). With `monitor`, replies the child's
PID and the monitor's reference, the caller's next one, and otherwise the PID.
OTP checks the function before the options, and an invalid option raises
`badarg`. -/
def «spawn_opt/2» (dispatcher : Dispatcher) (child options : Term) : Result :=
  if Term.spawnable child then
    match (Term.properList? options).map Term.spawnOptions with
    | some (.ok spawn) =>
      .schedule spawn (dispatcher.call child #[]) fun pid =>
        if spawn.monitor then do
          let env ← get
          .ok (.tuple #[.pid pid, .reference (env.currentPid ++ [env.refCounter])])
        else .ok (.pid pid)
    | some (.error (some reason)) => .error (Exception.exhaustedBy reason)
    | _ => .error (.error (.atom "badarg"))
  else .error (.error (.atom "badarg"))

/-- Monitor a process. Monitoring a process that does not exist gets its
`DOWN` message, with reason `noproc`, once the monitor signal is sent, which
waits until the process is scheduled out or signals the same target again.
Targets other than a pid are as in `Lynx.Term.monitorTarget`. -/
def «monitor/2» (_ : Dispatcher) (kind target : Term) : Result :=
  Term.monitorTarget kind target false

/-- Monitor a process with options, which OTP checks before the target. With
`{alias, demonitor}`, the reference also receives messages for the caller until
the monitor ends. -/
def «monitor/3» (_ : Dispatcher) (kind target options : Term) : Result :=
  match (Term.properList? options).map Term.monitorAlias with
  | some (.ok alias) => Term.monitorTarget kind target alias
  | some (.error .exhausted) => .error .exhausted
  | _ => .error (.error (.atom "badarg"))

/-- End a monitor and its alias. -/
def «demonitor/1» (_ : Dispatcher) (reference : Term) : Result :=
  match reference with
  | .reference id _ => .request (.demonitor id false false) .ok
  | _ => .error (.error (.atom "badarg"))

/-- End a monitor and its alias. When the monitor was no longer active, `flush`
removes the oldest `{_, Reference, _, _, _}` message from the mailbox, usually
its `DOWN` message. `info` returns whether the monitor was still active. -/
def «demonitor/2» (_ : Dispatcher) (reference options : Term) : Result :=
  match reference, (Term.properList? options).bind Term.demonitorOptions with
  | .reference id _, some (flush, info) =>
      .request (.demonitor id flush info) .ok
  | _, _ => .error (.error (.atom "badarg"))

/-- Send `message` once a timer of `time` milliseconds fires, replying the
timer's reference. When it fires, and when its message is then handled, are the
scheduler's choices. -/
def «send_after/3» (_ : Dispatcher) (time destination message : Term) : Result :=
  Term.sendAfter time destination message

/-- Like `send_after/3`. -/
def «send_after/4» (_ : Dispatcher) (time destination message options : Term) : Result :=
  match (Term.properList? options).bind (Term.timerAbsolute Bool.false) with
  | some false => Term.sendAfter time destination message
  | some true => .error (Exception.exhaustedBy "absolute timers are not modeled")
  | none => .error (.error (.atom "badarg"))

/-- Cancel a timer as `cancel_timer/1` does, or with `{info, false}` reply
`ok` whether or not the timer was yet to fire, which reads no time elapsed.
Options are checked before the reference, as in OTP's `cancel_timer_2`.
Every reference Lynx makes is local, so
none replies `false` with `{info, false}`, as OTP's references from other
nodes do. -/
def «cancel_timer/2» (_ : Dispatcher) (reference options : Term) : Result :=
  match (Term.properList? options).bind (Term.cancelOptions Bool.false Bool.true) with
  | none => .error (.error (.atom "badarg"))
  | some (async, info) =>
    match reference with
    | .reference id _ =>
      if async then .error (Exception.exhaustedBy "asynchronous timer cancels are not modeled")
      else if info then .request (.cancelTimer id) .ok
      else .request (.dropTimer id) .ok
    | _ => .error (.error (.atom "badarg"))

/-- Cancel a timer, replying the milliseconds left, any number up to its
duration, or `false` once it expired, was canceled, or its destination exited.
An expired timer's message may still be on its way. -/
def «cancel_timer/1» (_ : Dispatcher) (reference : Term) : Result :=
  match reference with
  | .reference id _ => .request (.cancelTimer id) .ok
  | _ => .error (.error (.atom "badarg"))

/-- `cancel_timer/1` for laws over any number of turns (`Lynx.Term.Marked`), which
exhausts instead of canceling. Its reply is the only reader of elapsed time,
and canceling grows the count of canceled timers, which renaming cannot shift. -/
def «cancel_timer/1_marked» (dispatcher : Dispatcher) (reference : Term) : Result :=
  match reference with
  | .reference _ _ => .error (Exception.exhaustedBy
      "a law over any number of turns cannot read the time a timer had left: cancel it with info: false")
  | _ => «cancel_timer/1» dispatcher reference

/-- `cancel_timer/2` for laws over any number of turns, which exhausts when it
would reply the time a timer had left, as `cancel_timer/1_marked` does, and
otherwise cancels it. -/
def «cancel_timer/2_marked» (dispatcher : Dispatcher) (reference options : Term) : Result :=
  match reference, (Term.properList? options).bind (Term.cancelOptions Bool.false Bool.true) with
  | .reference _ _, some (false, true) => .error (Exception.exhaustedBy
      "a law over any number of turns cannot read the time a timer had left: cancel it with info: false")
  | _, _ => «cancel_timer/2» dispatcher reference options

/-- Link to a process. Linking to a process that does not exist raises
`noproc`, unless the caller traps exits and receives an `EXIT` message. -/
def «link/1» (_ : Dispatcher) (target : Term) : Result :=
  match target with
  | .pid pid => .request (.link pid) fun reply =>
      match reply with
      | .atom "noproc" => .error (.error (.atom "noproc"))
      | reply => .ok reply
  | _ => .error (.error (.atom "badarg"))

def «unlink/1» (_ : Dispatcher) (target : Term) : Result :=
  match target with
  | .pid pid => .request (.unlink pid) .ok
  | _ => .error (.error (.atom "badarg"))

/-- Send an exit signal. `kill` cannot be trapped, and `normal` is ignored
unless the target traps exits or is the caller. The target acts on the signal
when it handles it. A caller sending itself `kill`, or any reason while not
trapping exits, first handles the signals queued before it and ends. -/
def «exit/2» (_ : Dispatcher) (target reason : Term) : Result :=
  match target with
  | .pid pid => .request (.exit pid reason true) .ok
  | .reference _ _ => .error (Exception.exhaustedBy "exit signals to aliases are not modeled")
  | _ => .error (.error (.atom "badarg"))

/-- Send an exit signal, as `exit/2` does, except that a process sending itself
one handles it later, against its flags by then. -/
def «exit_signal/2» (_ : Dispatcher) (target reason : Term) : Result :=
  match target with
  | .pid pid => .request (.exit pid reason false) .ok
  | .reference _ _ => .error (Exception.exhaustedBy "exit signals to aliases are not modeled")
  | _ => .error (.error (.atom "badarg"))

/-- Set whether exit signals arrive as `EXIT` messages, returning the previous
value. -/
def «process_flag/2» (_ : Dispatcher) (flag value : Term) : Result :=
  match flag, value with
  | .atom "trap_exit", .atom "true" => .request (.trapExit true) .ok
  | .atom "trap_exit", .atom "false" => .request (.trapExit false) .ok
  | .atom "trap_exit", _ => .error (.error (.atom "badarg"))
  | _, _ => .error (Exception.exhaustedBy "process flags other than trap_exit are not modeled")

def «is_process_alive/1» (_ : Dispatcher) (target : Term) : Result :=
  match target with
  | .pid pid => .request (.alive pid) .ok
  | _ => .error (.error (.atom "badarg"))

/-- Process information. Only `registered_name` is modeled: processes have no
registered names, so it is `[]` for live processes. Other items do not return. -/
def «process_info/2» (_ : Dispatcher) (target item : Term) : Result :=
  match target, item with
  | .pid pid, .atom "registered_name" => .request (.processInfo pid) fun alive =>
      .ok (match alive with
        | .atom "true" => .nil
        | _ => .atom "undefined")
  | .pid _, _ =>
    .error (Exception.exhaustedBy "process_info/2 items other than registered_name are not modeled")
  | _, _ => .error (.error (.atom "badarg"))

/-- Return all process-dictionary bindings. Their order is unspecified by Erlang.erlang. -/
def «get/0» (_ : Dispatcher) : Result := do
  let env ← get
  .ok ((env.pdict.map fun (key, value) => Term.tuple #[key, value]).foldr Term.cons Term.nil)

/-- Return the value stored under `key`, or `undefined`. -/
def «get/1» (_ : Dispatcher) (key : Term) : Result := do
  let env ← get
  .ok ((env.pdict.findSome? fun (stored, value) =>
    if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD (.atom "undefined"))

/-- Return all process-dictionary keys. Their order is unspecified by Erlang.erlang. -/
def «get_keys/0» (_ : Dispatcher) : Result := do
  let env ← get
  .ok ((env.pdict.map Prod.fst).foldr Term.cons Term.nil)

/-- Return all keys associated with a semantically equal value. -/
def «get_keys/1» (_ : Dispatcher) (value : Term) : Result := do
  let env ← get
  .ok ((env.pdict.filterMap fun entry =>
    if Term.equalExact (Term.fuel value entry.2) value entry.2 then some entry.1 else none).foldr Term.cons Term.nil)

/-- Store a binding and return its previous value, or `undefined`. -/
def «put/2» (_ : Dispatcher) (key value : Term) : Result := do
  let env ← get
  let previous := (env.pdict.findSome? fun (stored, value) =>
    if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD (.atom "undefined")
  set { env with pdict := Term.mapPut key value env.pdict }
  .ok previous

/-- Return all process-dictionary bindings and clear the dictionary. -/
def «erase/0» (_ : Dispatcher) : Result := do
  let env ← get
  set { env with pdict := [] }
  .ok ((env.pdict.map fun (key, value) => Term.tuple #[key, value]).foldr Term.cons Term.nil)

/-- Delete `key` and return its previous value. -/
def «erase/1» (_ : Dispatcher) (key : Term) : Result := do
  let env ← get
  let previous := (env.pdict.findSome? fun (stored, value) =>
    if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD (.atom "undefined")
  set { env with pdict := env.pdict.filter fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1 }
  .ok previous

end Erlang.erlang

end
