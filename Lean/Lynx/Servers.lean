module

public import Lynx.Servers.GenServer
public import Lynx.Servers.GenStatem
public import Lynx.Servers.Client
public import Lynx.Concurrent.Reduction

public section

/-! The root process of a law over servers. It starts the servers and the
clients against them, then waits forever, linked to the servers, so that a run
holds only the servers' and the clients' own steps. The law holds of a run that
ends with the root waiting and every server, and only them, left (`settled`). The translator
passes each server's and client's callbacks as Lean functions. -/

namespace Lynx.Servers

open Lynx Erlang.erlang

/-- A server of the law: its name, its module and callbacks, and the argument
of its `init/1`. -/
structure Server where
  name : Term
  module : Term
  callbacks : GenServer.Callbacks
  argument : Term

/-- A member of a law's servers: either a `GenServer` (`Server`) or a
`gen_statem` (`GenStatem.Spec`). -/
inductive Member where
  | genServer (server : Server)
  | genStatem (server : GenStatem.Spec)

/-- A role of the law's clients: its name, the callbacks of its module, and the
argument of each instance's `init/2`. -/
structure Role where
  name : Term
  callbacks : Client.Callbacks
  argument : Term

/-! The steps of the root are public and exposed, as are those of servers, so
that proofs about laws can evaluate them. -/

/-- The name of a server member. -/
@[expose] def Member.name : Member → Term
  | .genServer server => server.name
  | .genStatem server => server.name

/-- Apply a law's publishing and history settings to a member's callbacks. -/
@[expose] def Member.configure (publishes histories : Bool)
    (collector : Option GenServer.Collector) : Member → Member
  | .genServer server =>
    .genServer { server with callbacks := { server.callbacks with publishes, histories, collector } }
  | .genStatem server =>
    .genStatem { server with callbacks := { server.callbacks with publishes, histories, collector } }

/-- Start the servers in order, linked to the root, as `GenServer.start_link/2`
does, returning each name with its pid. A server that does not start fails the
run with `{badmatch, Return}`. -/
@[expose] def startServers (dispatcher : Dispatcher) : List Server →
    Result (List (Term × Term))
  | [] => .ok []
  | server :: servers => do
    match ← GenServer.start dispatcher server.module server.callbacks server.argument with
    | .tuple ⟨[.atom "ok", pid]⟩ => do
      let started ← startServers dispatcher servers
      .ok ((server.name, pid) :: started)
    | returned => .error (.error (.tuple #[.atom "badmatch", returned]))

/-- Start the server members in order, linked to the root, returning each name
with its pid. A member that does not start fails the run with
`{badmatch, Return}`. -/
@[expose] def startMembers (dispatcher : Dispatcher) : List Member →
    Result (List (Term × Term))
  | [] => .ok []
  | member :: members =>
    let starting := match member with
      | .genServer server =>
        GenServer.start dispatcher server.module server.callbacks server.argument
      | .genStatem server =>
        GenStatem.start dispatcher server.module server.callbacks server.argument
    do
      match ← starting with
      | .tuple ⟨[.atom "ok", pid]⟩ => do
        let started ← startMembers dispatcher members
        .ok ((member.name, pid) :: started)
      | returned => .error (.error (.tuple #[.atom "badmatch", returned]))

/-- Spawn `count` instances of a role, not linked to the root, returning their
pids. They take `unlimited` turns or not (`Client.run`). -/
@[expose] def spawnRole (role : Role) (servers : Term) (turns : Nat) (unlimited : Bool) :
    Nat → Result (List PID)
  | 0 => .ok []
  | count + 1 =>
    .schedule {} (Client.run role.callbacks servers role.argument turns unlimited)
      fun pid => do
        let pids ← spawnRole role servers turns unlimited count
        .ok (pid :: pids)

/-- Spawn the instances of every role, returning each role's name with its
pids. -/
@[expose] def spawnRoles (servers : Term) (turns instances : Nat) (unlimited : Bool) :
    List Role →
    Result (List (Term × List PID))
  | [] => .ok []
  | role :: roles => do
    let pids ← spawnRole role servers turns unlimited instances
    let spawned ← spawnRoles servers turns instances unlimited roles
    .ok ((role.name, pids) :: spawned)

/-! A law's checks read the states the servers and clients end with, with their
pids. -/

/-- The state a process published. -/
@[expose] def publishedOf (process : PID) (published : List (PID × Term)) : Option Term :=
  (Concurrent.Kernel.find? (fun entry => Concurrent.Kernel.pidEq entry.1 process) published).map (·.2)

/-- A client's entry for a law's checks, `#{pid => Pid, state => State}`. -/
@[expose] def clientEntry (pid : PID) (state : Term) : Term :=
  .map [(.atom "pid", .pid pid), (.atom "state", state)]

/-- A server's entry for a law's checks, `#{pid => Pid, state => State}`,
with `history => History` when it kept its history (`GenServer.serverRecord`).
A server that settled waits in its loop, so its record has no replies left to
take in. Atoms named `lynx_*` are Lynx's, so no state of the law's has this
shape. -/
@[expose] def entryOf (pid : PID) : Term → Term
  | .tuple ⟨[.atom "lynx_server", state, history, _]⟩ =>
    .map [(.atom "history", history), (.atom "pid", .pid pid), (.atom "state", state)]
  | state => clientEntry pid state

/-- The states of the processes of a list of pids, as a list of their
entries (`entry`), or `none` while some has none. -/
@[expose] def stateEntries (entry : PID → Term → Term) (stateOf : PID → Option Term) (pids : List PID) :
    Option Term :=
  let found := Concurrent.Kernel.map (fun pid => (pid, stateOf pid)) pids
  if Concurrent.Kernel.all found (·.2.isSome) then
    some (Concurrent.Kernel.foldr (fun (pid, state) pairs =>
      Term.cons (entry pid (state.getD .nil)) pairs) .nil found)
  else none

/-- The states of each server or role's processes, by name. -/
@[expose] def roleStates (entry : PID → Term → Term) (stateOf : PID → Option Term)
    (roles : List (Term × List PID)) : Option (List (Term × Term)) :=
  let found := Concurrent.Kernel.map (fun (name, pids) => (name, stateEntries entry stateOf pids)) roles
  if Concurrent.Kernel.all found (·.2.isSome) then
    some (Concurrent.Kernel.map (fun (name, pairs) => (name, pairs.getD .nil)) found)
  else none

/-- The state a client published, unmarked: the one it recorded as it ended
without failing (`Client.done`). -/
@[expose] def clientState : Term → Term
  | .tuple ⟨[.atom "lynx_done", state]⟩ => state
  | state => state

/-- Whether a client ended without failing (`Client.done`), by what it
published as it ended, the state it recorded. -/
@[expose] def ended : Option Term → Bool
  | some (.tuple ⟨[.atom "lynx_done", _]⟩) => true
  | _ => false

/-- The states of the servers and of the clients, as
`#{Name => [#{pid => Pid, state => State}]}` each, given their pids by name and
the state of each process, or `none` while some has none. -/
@[expose] def statesOf (stateOf : PID → Option Term) (servers clients : List (Term × List PID)) :
    Option (Term × Term) := do
  let servers ← roleStates entryOf stateOf servers
  let clients ← roleStates clientEntry (fun pid => (stateOf pid).map clientState) clients
  some (.map servers, .map clients)

/-- What a law's check gives, as a term: its value, `{lynx_raised, Reason}`
when it raises, with the reason the exception would exit with, or
`lynx_exhausted` when it does not return. A check only returns or raises at
once, unless a function value it applies needs a process, which gives
`lynx_impure`. -/
@[expose] def verdict : Result → Term
  | .ok value => value
  | .error .exhausted => .atom "lynx_exhausted"
  | .error exception => .tuple #[.atom "lynx_raised", Concurrent.Kernel.exitReason exception]
  | _ => .atom "lynx_impure"

/-- The pids of the servers the root will start, its first children, in
order, keyed by name. -/
@[expose] def serverPids (servers : List Term) : List (Term × List PID) :=
  (servers.zipIdx 1).map fun (name, index) => (name, [[index]])

/-- The pids of the clients the root will start after `count` servers, role by
role, keyed by name. -/
@[expose] def clientPids (count : Nat) (roles : List Term) (instances : Nat) :
    List (Term × List PID) :=
  (roles.zipIdx 0).map fun (name, index) => (name,
    (List.range instances).map fun copy => [count + index * instances + copy + 1])

/-- The state of a process at the end of a run: the one it recorded, if it is
still running, as a server is (`GenServer.observed`, or `GenServer.holds` with
its history), or otherwise the one it
published as it ended, as a client does (`Client.exit`). -/
@[expose] def finalState (state : Concurrent.Kernel.State) (process : PID) : Option Term :=
  match (state.process process).recorded with
  | some recorded => some recorded
  | none => publishedOf process state.published

/-- Whether a run that settled meets a law's checks, of the states of the
servers and of the clients at its end (`finalState`), given the names of its
servers and roles, or of `[]` and `[]` for a law whose checks do not read them
(`publishes`). A check is met when it returns `true`. -/
@[expose] def meets (servers roles : List Term) (instances : Nat) (publishes : Bool)
    (checks : List (Term → Term → Except Exception Term)) (stateOf : PID → Option Term) : Bool :=
  let states := if publishes then
      statesOf stateOf (serverPids servers) (clientPids servers.length roles instances)
    else some (.nil, .nil)
  match states with
  | some (serverStates, clientStates) =>
    Concurrent.Kernel.all checks fun check => match check serverStates clientStates with
    | .ok (.atom "true") => true
    | _ => false
  | none => false

/-- Every pid of a list by name, as an Erlang list. -/
@[expose] def pidList (pids : List (Term × List PID)) : Term :=
  GenServer.list (Concurrent.Kernel.flatMap (fun (_, pids) => Concurrent.Kernel.map Term.pid pids) pids)

/-- Wait for nothing, forever. -/
@[expose] def idle : Result :=
  .receive .infinity (fun _ _ _ => (none : Option Unit)) fun _ => .ok .nil

/-- Run a law's servers and clients: start the servers, then `instances`
clients of each role, each taking up to `turns` turns. The root then waits
forever while the servers and clients run. With `unlimited`, each client takes
any number of turns, `turns` or as many as the run sets
(`Lynx.Concurrent.Kernel.Loop.top`), and may stop before any of them (`Client.turn`). It is linked to every server, so a
server that crashes kills it. It is not linked to the clients: every client
records the state it ends with as it ends without failing (`Client.exit`),
which it publishes as it ends, so a run whose client failed does not settle,
and the processes linked to a client or monitoring it see how it ended.

When `publishes`, every server records its states (`GenServer.observed`), for
the law's checks to read at the end (`meets`), with the clients'. With
`histories`, every server keeps its history (`GenServer.holds`), collected
by the law's `collector`, if any, and recorded with its state, which its
invariant and the law's checks read. Checks are given the pids the root will
start (`serverPids`, `clientPids`), which the root checks once it started
them, failing with `{lynx_pids, Pids}`. -/
@[expose] def root (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) (unlimited : Bool := false) (histories : Bool := false)
    (collector : Option GenServer.Collector := none) : Result := do
  let serverPids := serverPids (Concurrent.Kernel.map (·.name) servers)
  let clientPids := clientPids servers.length (Concurrent.Kernel.map (·.name) roles) instances
  let servers := Concurrent.Kernel.map (fun server =>
      { server with callbacks := { server.callbacks with publishes, histories, collector } }) servers
  let started ← startServers dispatcher servers
  -- Clients record the state they end with.
  let spawned ← spawnRoles (.map started) turns instances unlimited roles
  -- The checks were given the pids the root predicted.
  let actual := Term.tuple #[GenServer.list (Concurrent.Kernel.map (·.2) started), pidList spawned]
  let expected := Term.tuple #[pidList serverPids, pidList clientPids]
  if publishes && !Term.equalExact (Term.fuel actual expected) actual expected then
    .error (.error (.tuple #[.atom "lynx_pids", actual]))
  else idle

/-- Run a law's server members (`GenServer` and/or `gen_statem`) and clients,
mirroring `root` with `Member` entries so every bounded and unbounded law check
applies uniformly to both behaviours. -/
@[expose] def rootOf (dispatcher : Dispatcher) (members : List Member) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) (unlimited : Bool := false) (histories : Bool := false)
    (collector : Option GenServer.Collector := none) : Result := do
  let serverPids := serverPids (Concurrent.Kernel.map Member.name members)
  let clientPids := clientPids members.length (Concurrent.Kernel.map (·.name) roles) instances
  let members := Concurrent.Kernel.map (Member.configure publishes histories collector) members
  let started ← startMembers dispatcher members
  -- Clients record the state they end with.
  let spawned ← spawnRoles (.map started) turns instances unlimited roles
  -- The checks were given the pids the root predicted.
  let actual := Term.tuple #[GenServer.list (Concurrent.Kernel.map (·.2) started), pidList spawned]
  let expected := Term.tuple #[pidList serverPids, pidList clientPids]
  if publishes && !Term.equalExact (Term.fuel actual expected) actual expected then
    .error (.error (.tuple #[.atom "lynx_pids", actual]))
  else idle

/-- Whether a run of a law with `servers` servers and `clients` clients ended
as the law states: its root spawned them all and is still waiting, and the
other processes left are exactly the servers, the root's first children, and
`accept` holds of each process's final state (`finalState`, as `meets`
reads it), every client ended without failing, as it recorded
(`Client.done`), no process waits forever because its loop ran out of turns
(`Lynx.Concurrent.Kernel.Task.idle`), as a server does once it handled as many
messages as the call depth allows, and every server waits in its loop for its
next message (`Lynx.Concurrent.Kernel.Task.inLoop`), not stuck in a callback. So every
server started and is still running, whether or not it stayed linked to the
root, no client failed, and the law's checks held at the end. -/
@[expose] def settled (servers clients : Nat) (accept : (PID → Option Term) → Bool) :
    Concurrent.Kernel.Config Term → Bool
  | .running state tasks none false =>
      (state.process []).children == servers + clients && accept (finalState state) &&
      Concurrent.Kernel.foldl (fun count _ => count + 1) 0 tasks == servers + 1 &&
      Concurrent.Kernel.all tasks (fun
        | ([], _) => true
        | ([index], _) => 1 ≤ index && index ≤ servers
        | _ => false) &&
      -- A loop out of turns would have gone on in OTP.
      Concurrent.Kernel.all tasks (fun entry => !entry.2.idle) &&
      -- Every server waits in its loop for its next message, not in a callback.
      Concurrent.Kernel.all tasks (fun
        | ([_], task) => task.inLoop
        | _ => true) &&
      -- Every client ended without failing, as it recorded.
      Concurrent.Kernel.all (List.range clients) fun client =>
        ended (publishedOf [servers + client + 1] state.published)
  | _ => false

/-- Every run of a law over `servers` servers and `clients` clients, from a
fresh runtime, ends settled (`Lynx.Servers.settled`), as `Lynx.concurrent`
states it of outcomes. -/
def concurrent (servers clients : Nat) (accept : (PID → Option Term) → Bool) (computation : Result) :
    Prop :=
  ∀ elapsed events last, Concurrent.Kernel.Run (.start {} computation elapsed) events last →
    last.successors = [] → settled servers clients accept last = true

/-- Some run of a law over `servers` servers and `clients` clients, from a
fresh runtime, ends settled (`Lynx.Servers.settled`), for some time elapsed
before timers are canceled, as `Lynx.reachable` states it of outcomes. -/
def reachable (servers clients : Nat) (accept : (PID → Option Term) → Bool) (computation : Result) :
    Prop :=
  ∃ elapsed events last, Concurrent.Kernel.Run (.start {} computation elapsed) events last ∧
    last.successors = [] ∧ settled servers clients accept last = true

/-- Exploring every run of a law establishes that each ends settled, as
`Lynx.concurrent_of_check` does for outcomes. Prove `checked` by evaluation,
with a depth bounding the steps of each run (`Concurrent.Kernel.Checked`). -/
theorem concurrent_of_check (computation : Result) (servers clients depth : Nat)
    {accept : (PID → Option Term) → Bool} (checked : Concurrent.Kernel.Checked (settled servers clients accept) depth computation) :
    concurrent servers clients accept computation :=
  fun _ _ _ run stuck => checked.sound (fun config => by
      cases config with
      | start => rfl
      | running state tasks finished exhausted => cases finished <;> cases exhausted <;> rfl)
    run stuck

/-- A run that follows a schedule ends settled, as `Lynx.reachable_of_schedule`
does for outcomes. Prove `found` with `lynx_concurrent_reaches`. -/
theorem reachable_of_schedule (computation : Result) (servers clients : Nat)
    (elapsed : PID → Nat → Nat) {accept : (PID → Option Term) → Bool} {schedule : List Nat}
    (found : (Concurrent.Kernel.Config.start {} computation elapsed).reaches (settled servers clients accept)
      schedule = true) :
    reachable servers clients accept computation := by
  unfold Concurrent.Kernel.Config.reaches at found
  split at found
  · rename_i last followed
    obtain ⟨events, run⟩ := Concurrent.Kernel.Config.run_of_follow followed
    simp only [Bool.and_eq_true, List.isEmpty_iff] at found
    exact ⟨elapsed, events, last, run, found.1, found.2⟩
  · cases found

end Lynx.Servers
