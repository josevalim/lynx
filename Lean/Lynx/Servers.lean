module

public import Lynx.Servers.GenServer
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

/-- A role of the law's clients: its name, the callbacks of its module, and the
argument of each instance's `init/2`. -/
structure Role where
  name : Term
  callbacks : Client.Callbacks
  argument : Term

/-! The steps of the root are public and exposed, as are those of servers, so
that proofs about laws can evaluate them. -/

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

/-- Spawn `count` instances of a role, not linked to the root, returning their
pids. They publish their states as `publishing` says, and take `unlimited`
moves or not (`Client.run`). -/
@[expose] def spawnRole (role : Role) (servers : Term) (moves : Nat)
    (publishing : Client.Publishing) (unlimited : Bool) :
    Nat → Result (List PID)
  | 0 => .ok []
  | count + 1 =>
    .schedule {} (Client.run role.callbacks servers role.argument moves publishing unlimited)
      fun pid => do
        let pids ← spawnRole role servers moves publishing unlimited count
        .ok (pid :: pids)

/-- Spawn the instances of every role, returning each role's name with its
pids. -/
@[expose] def spawnRoles (servers : Term) (moves instances : Nat) (publishing : Client.Publishing)
    (unlimited : Bool) :
    List Role →
    Result (List (Term × List PID))
  | [] => .ok []
  | role :: roles => do
    let pids ← spawnRole role servers moves publishing unlimited instances
    let spawned ← spawnRoles servers moves instances publishing unlimited roles
    .ok ((role.name, pids) :: spawned)

/-! An `always` property reads the states the servers and clients published
last, with their pids. -/

/-- The state a process published. -/
@[expose] def publishedOf (process : PID) (published : List (PID × Term)) : Option Term :=
  (Concurrent.Kernel.find? (fun entry => Concurrent.Kernel.pidEq entry.1 process) published).map (·.2)

/-- The states of the processes of a list of pids, as a list of
`{Pid, State}`, or `none` while some has none. -/
@[expose] def statePairs (stateOf : PID → Option Term) (pids : List PID) : Option Term :=
  let found := Concurrent.Kernel.map (fun pid => (pid, stateOf pid)) pids
  if Concurrent.Kernel.all found (·.2.isSome) then
    some (Concurrent.Kernel.foldr (fun (pid, state) pairs =>
      Term.cons (.tuple #[.pid pid, state.getD .nil]) pairs) .nil found)
  else none

/-- The states of each server or role's processes, by name. -/
@[expose] def roleStates (stateOf : PID → Option Term) (roles : List (Term × List PID)) :
    Option (List (Term × Term)) :=
  let found := Concurrent.Kernel.map (fun (name, pids) => (name, statePairs stateOf pids)) roles
  if Concurrent.Kernel.all found (·.2.isSome) then
    some (Concurrent.Kernel.map (fun (name, pairs) => (name, pairs.getD .nil)) found)
  else none

/-- The state a client published, unmarked: the one it recorded as it ended
without failing (`Client.done`), or one it published as it ran
(`Client.running`). -/
@[expose] def clientState : Term → Term
  | .tuple ⟨[.atom "lynx_done", state]⟩ => state
  | .tuple ⟨[.atom "lynx_running", state]⟩ => state
  | state => state

/-- Whether a client ended without failing (`Client.done`), by what it
published last, the state it recorded as it ended. -/
@[expose] def ended : Option Term → Bool
  | some (.tuple ⟨[.atom "lynx_done", _]⟩) => true
  | _ => false

/-- The states of the servers and clients, as
`#{servers => #{Name => [{Pid, State}]}, clients => #{Role => [{Pid, State}]}}`,
given their pids by name and the state of each process, or `none` while some
has none. -/
@[expose] def statesOf (stateOf : PID → Option Term) (servers clients : List (Term × List PID)) :
    Option Term := do
  let servers ← roleStates stateOf servers
  let clients ← roleStates (fun pid => (stateOf pid).map clientState) clients
  some (.map [(.atom "servers", .map servers), (.atom "clients", .map clients)])

/-- The states the servers and clients published (`statesOf`), or `none`
while some client has not published. In a law with an `always` property,
servers publish when they start, before any client is spawned. -/
@[expose] def publishedStates (servers clients : List (Term × List PID))
    (published : List (PID × Term)) : Option Term :=
  statesOf (publishedOf · published) servers clients

/-- What a property gives, as a term: its value, `{lynx_raised, Reason}` when
it raises, with the reason the exception would exit with, or `lynx_exhausted`
when it does not return. A property only returns or raises at once, unless a
function value it applies needs a process, which gives `lynx_impure`. -/
@[expose] def verdict : Result → Term
  | .ok value => value
  | .error .exhausted => .atom "lynx_exhausted"
  | .error exception => .tuple #[.atom "lynx_raised", Concurrent.exitReason exception]
  | _ => .atom "lynx_impure"

/-- A server's check of an `always` property of the published states: it holds
until every client published. -/
@[expose] def always (property : Term → Result) (servers clients : List (Term × List PID))
    (published : List (PID × Term)) : Term :=
  match publishedStates servers clients published with
  | some states => verdict (property states)
  | none => .atom "true"

/-- The pids of the servers the root will start, its first children, in
order, by name. -/
@[expose] def serverPids (servers : List Term) : List (Term × List PID) :=
  (servers.zipIdx 1).map fun (name, index) => (name, [[index]])

/-- The pids of the clients the root will start after `count` servers, role by
role, by name. -/
@[expose] def clientPids (count : Nat) (roles : List Term) (instances : Nat) :
    List (Term × List PID) :=
  (roles.zipIdx 0).map fun (name, index) => (name,
    (List.range instances).map fun copy => [count + index * instances + copy + 1])

/-- The state of a process at the end of a run: the one it recorded, as a
server of a law without an `always` property does (`GenServer.observed`), or
otherwise the one it published last, which for a process that returned or
raised is the one it recorded, as a client does (`Client.exit`). -/
@[expose] def finalState (state : Concurrent.State) (process : PID) : Option Term :=
  match (state.process process).recorded with
  | some recorded => some recorded
  | none => publishedOf process state.published

/-- Whether a run that settled meets a law's checks, each of the states of the
servers and clients at its end (`finalState`), given the names of its servers
and roles, or of `[]` for a law whose checks do not read them, which neither
records nor publishes them. A check is met when it returns `true`. -/
@[expose] def meets (servers roles : List Term) (instances : Nat) (publishes : Bool)
    (checks : List (Term → Except Exception Term)) (state : Concurrent.State) : Bool :=
  let states := if publishes then
      statesOf (finalState state) (serverPids servers) (clientPids servers.length roles instances)
    else some .nil
  match states with
  | some states => Concurrent.Kernel.all checks fun check => match check states with
    | .ok (.atom "true") => true
    | _ => false
  | none => false

/-- Every pid of a list by name, as an Erlang list. -/
@[expose] def pidList (pids : List (Term × List PID)) : Term :=
  GenServer.list (Concurrent.Kernel.flatMap (fun (_, pids) => Concurrent.Kernel.map Term.pid pids) pids)

/-- Wait for nothing, forever. -/
@[expose] def idle : Result :=
  .receive .infinity (fun _ _ => (none : Option Unit)) fun _ => .ok .nil

/-- Run a law's servers and clients: start the servers, then `instances`
clients of each role, each taking up to `moves` steps. The root then waits
forever while the servers and clients run. With `unlimited` moves, each
client takes as many as its loop has turns, `moves` or as many as the run sets
(`Lynx.Concurrent.Loop.top`). It is linked to every server, so a
server that crashes kills it. It is not linked to the clients: every client
records the state it ends with as it ends without failing (`Client.exit`),
which it publishes as it ends, so a run whose client failed does not settle,
and the processes linked to a client or monitoring it see how it ended.

When `publishes`, every server records its states (`GenServer.observed`), for
the law's checks to read at the end (`meets`), with the clients'.
With an `always` property of the published states (`publishedStates`), every
client also publishes each of its states, and each server publishes the
state its callbacks return, which the scheduler checks as it answers the
publish, once every client published (`verdict`); the server ends with
`{lynx_always, Value}` when it is not `true` (`GenServer.observed`). Checks
are given the pids the root will start (`serverPids`, `clientPids`), which the
root checks once it started them, failing with `{lynx_pids, Pids}`. -/
@[expose] def root (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (moves instances : Nat) (publishes : Bool)
    (property : Option (Term → Result) := none) (unlimited : Bool := false) : Result := do
  let publishes := publishes || property.isSome
  let serverPids := serverPids (Concurrent.Kernel.map (·.name) servers)
  let clientPids := clientPids servers.length (Concurrent.Kernel.map (·.name) roles) instances
  let servers := Concurrent.Kernel.map (fun server =>
      { server with callbacks := { server.callbacks with
          always := property.map fun property => always property serverPids clientPids
          publishes } }) servers
  let started ← startServers dispatcher servers
  -- Clients record the state they end with, and publish each one for an
  -- `always` property.
  let publishing := if property.isSome then .each else .none
  let spawned ← spawnRoles (.map started) moves instances publishing unlimited roles
  -- The checks were given the pids the root predicted.
  let actual := Term.tuple #[GenServer.list (Concurrent.Kernel.map (·.2) started), pidList spawned]
  let expected := Term.tuple #[pidList serverPids, pidList clientPids]
  if publishes && !Term.equalExact (Term.fuel actual expected) actual expected then
    .error (.error (.tuple #[.atom "lynx_pids", actual]))
  else idle

/-- Whether a run of a law with `servers` servers and `clients` clients ended
as the law states: its root spawned them all and is still waiting, and the
other processes left are exactly the servers, the root's first children, and
`accept` holds of the final state (`meets`), whose time elapsed it does
not read, every client ended without failing, as it recorded
(`Client.done`), no process waits forever because its loop ran out of turns
(`Lynx.Concurrent.Task.idle`), as a server does once it handled as many
messages as the call depth allows, and every server waits in its loop for its
next message (`Lynx.Concurrent.Task.inLoop`), not stuck in a callback. So every
server started and is still running, whether or not it stayed linked to the
root, no client failed, and the law's checks held at the end. -/
@[expose] def settled (servers clients : Nat) (accept : Concurrent.State → Bool) :
    Concurrent.Config Term → Bool
  | .running state tasks none false =>
      (state.process []).children == servers + clients && accept { state with elapsed := fun _ _ => 0 } &&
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
def concurrent (servers clients : Nat) (accept : Concurrent.State → Bool) (computation : Result) :
    Prop :=
  ∀ elapsed events last, Concurrent.Run (.start {} computation elapsed) events last →
    last.successors = [] → settled servers clients accept last = true

/-- Some run of a law over `servers` servers and `clients` clients, from a
fresh runtime, ends settled (`Lynx.Servers.settled`), for some time elapsed
before timers are canceled, as `Lynx.reachable` states it of outcomes. -/
def reachable (servers clients : Nat) (accept : Concurrent.State → Bool) (computation : Result) :
    Prop :=
  ∃ elapsed events last, Concurrent.Run (.start {} computation elapsed) events last ∧
    last.successors = [] ∧ settled servers clients accept last = true

/-- Exploring every run of a law establishes that each ends settled, as
`Lynx.concurrent_of_check` does for outcomes. Prove `checked` by evaluation,
with a depth bounding the steps of each run (`Concurrent.Checked`). -/
theorem concurrent_of_check (computation : Result) (servers clients depth : Nat)
    {accept : Concurrent.State → Bool} (checked : Concurrent.Checked (settled servers clients accept) depth computation) :
    concurrent servers clients accept computation :=
  fun _ _ _ run stuck => checked.sound (fun config => by
      cases config with
      | start => rfl
      | running state tasks finished exhausted => cases finished <;> cases exhausted <;> rfl)
    run stuck

/-- A run that follows a schedule ends settled, as `Lynx.reachable_of_schedule`
does for outcomes. Prove `found` with `lynx_witness`. -/
theorem reachable_of_schedule (computation : Result) (servers clients : Nat)
    (elapsed : PID → Nat → Nat) {accept : Concurrent.State → Bool} {schedule : List Nat}
    (found : (Concurrent.Config.start {} computation elapsed).reaches (settled servers clients accept)
      schedule = true) :
    reachable servers clients accept computation := by
  unfold Concurrent.Config.reaches at found
  split at found
  · rename_i last followed
    obtain ⟨events, run⟩ := Concurrent.Config.run_of_follow followed
    simp only [Bool.and_eq_true, List.isEmpty_iff] at found
    exact ⟨elapsed, events, last, run, found.1, found.2⟩
  · cases found

end Lynx.Servers
