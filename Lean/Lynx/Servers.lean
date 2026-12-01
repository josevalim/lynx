module

public import Lynx.Servers.GenServer
public import Lynx.Servers.Client
public import Lynx.Concurrent.Reduction

public section

/-! The root process of a law over servers. It starts the servers and the
clients against them, then waits forever, linked to all of them, so that a run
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

/-- Spawn `count` instances of a role, linked to the root, returning their
pids. They publish their states when `publishes`. -/
@[expose] def spawnRole (role : Role) (servers : Term) (moves : Nat) (publishes : Bool) :
    Nat → Result (List PID)
  | 0 => .ok []
  | count + 1 =>
    .schedule { link := true } (Client.run role.callbacks servers role.argument moves publishes)
      fun pid => do
        let pids ← spawnRole role servers moves publishes count
        .ok (pid :: pids)

/-- Spawn the instances of every role, returning each role's name with its
pids. -/
@[expose] def spawnRoles (servers : Term) (moves instances : Nat) (publishes : Bool) : List Role →
    Result (List (Term × List PID))
  | [] => .ok []
  | role :: roles => do
    let pids ← spawnRole role servers moves publishes instances
    let spawned ← spawnRoles servers moves instances publishes roles
    .ok ((role.name, pids) :: spawned)

/-! An `always` property reads the states the servers and clients published
last, with their pids. -/

/-- The state a process published, from a list of `{Pid, State}`. -/
@[expose] def publishedOf (process : PID) : Term → Option Term
  | .cons (.tuple ⟨[.pid found, state]⟩) rest =>
    if Concurrent.Kernel.pidEq found process then some state else publishedOf process rest
  | _ => none

/-- The states the processes of a list of pids published, as a list of
`{Pid, State}`. -/
@[expose] def publishedPairs (published : Term) : List PID → Option Term
  | [] => some .nil
  | process :: rest => do
    let state ← publishedOf process published
    let pairs ← publishedPairs published rest
    some (.cons (.tuple #[.pid process, state]) pairs)

/-- The states each server or role's processes published, by name. -/
@[expose] def publishedRoles (published : Term) : List (Term × List PID) →
    Option (List (Term × Term))
  | [] => some []
  | (name, pids) :: rest => do
    let pairs ← publishedPairs published pids
    let roles ← publishedRoles published rest
    some ((name, pairs) :: roles)

/-- The states the servers and clients published, as
`#{servers => #{Name => [{Pid, State}]}, clients => #{Role => [{Pid, State}]}}`,
given their pids by name, or `none` while some client has not published.
Servers publish when they start, before any client is spawned. -/
@[expose] def publishedStates (servers clients : List (Term × List PID)) (published : Term) :
    Option Term := do
  let servers ← publishedRoles published servers
  let clients ← publishedRoles published clients
  some (.map [(.atom "servers", .map servers), (.atom "clients", .map clients)])

/-- A server's check of an `always` property of the published states: it holds
until every client published. -/
@[expose] def always (property : Term → Result) (servers clients : List (Term × List PID))
    (published : Term) : Result :=
  match publishedStates servers clients published with
  | some states => property states
  | none => .ok (.atom "true")

/-- The pids of the servers the root will start, its first children, in
order, by name. -/
@[expose] def serverPids (servers : List Server) : List (Term × List PID) :=
  (servers.zipIdx 1).map fun (server, index) => (server.name, [[index]])

/-- The pids of the clients the root will start after `count` servers, role by
role, by name. -/
@[expose] def clientPids (count : Nat) (roles : List Role) (instances : Nat) :
    List (Term × List PID) :=
  (roles.zipIdx 0).map fun (role, index) => (role.name,
    (List.range instances).map fun copy => [count + index * instances + copy + 1])

/-- Every pid of a list by name, as an Erlang list. -/
@[expose] def pidList (pids : List (Term × List PID)) : Term :=
  GenServer.list (Concurrent.Kernel.flatMap (fun (_, pids) => Concurrent.Kernel.map Term.pid pids) pids)

/-- Wait for nothing, forever. -/
@[expose] def idle : Result :=
  .receive .infinity (fun _ _ => (none : Option Unit)) fun _ => .ok .nil

/-- Run a law's servers and clients: start the servers, then `instances`
clients of each role, each taking up to `moves` steps, and check the law's
expectation, if any, of the pids of the servers, keyed by name, and of each
role's clients, given as `#{servers => #{Name => Pid}, clients => #{Role =>
[Pid]}}`. The root then waits forever while the servers and clients run,
unless the expectation does not hold, which it returns instead. It is linked to every
server and client, so a server that crashes, or a client that ends with any
reason other than `normal`, kills it.

With an `always` property of the published states (`publishedStates`), every
server and client publishes its states. Each server publishes the state its
callbacks return, then evaluates the property, ending with
`{lynx_always, Value}` when it is not `true` (`GenServer.observed`), once every
client published. The property is given the pids the root will start
(`serverPids`, `clientPids`), which the root checks once it started them. -/
@[expose] def root (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (moves instances : Nat) (expects : Option (Term → Result))
    (property : Option (Term → Result) := none) : Result := do
  let serverPids := serverPids servers
  let clientPids := clientPids servers.length roles instances
  let servers := match property with
    | some property => Concurrent.Kernel.map (fun server =>
        { server with callbacks := { server.callbacks with
            always := some (always property serverPids clientPids) } })
        servers
    | none => servers
  let started ← startServers dispatcher servers
  let serverMap : Term := .map started
  let spawned ← spawnRoles serverMap moves instances property.isSome roles
  let config : Term := .map [(.atom "servers", serverMap),
    (.atom "clients", .map (Concurrent.Kernel.map (fun (name, pids) =>
      (name, GenServer.list (Concurrent.Kernel.map Term.pid pids))) spawned))]
  -- The property was given the pids the root predicted.
  let started := GenServer.list (Concurrent.Kernel.map (·.2) started)
  let expected := Term.tuple #[pidList serverPids, pidList clientPids]
  let actual := Term.tuple #[started, pidList spawned]
  if property.isSome && !Term.equalExact (Term.fuel actual expected) actual expected then
    .error (.error (.tuple #[.atom "lynx_pids", config]))
  else
  match expects with
  | none => idle
  | some expects =>
    match ← expects config with
    | .atom "true" => idle
    | result => .ok result

/-- Whether a run of a law with `servers` servers and `clients` clients ended
as the law expects: its root spawned them all and is still waiting, and the
other processes left are exactly the servers, the root's first children. So
every server started and is still running, whether or not it stayed linked to
the root, the expectation held, and every client ended with reason `normal`. -/
@[expose] def settled (servers clients : Nat) : Concurrent.Config Term → Bool
  | .running state tasks none false =>
      (state.process []).children == servers + clients &&
      Concurrent.Kernel.foldl (fun count _ => count + 1) 0 tasks == servers + 1 &&
      Concurrent.Kernel.all tasks fun
        | ([], _) => true
        | ([index], _) => 1 ≤ index && index ≤ servers
        | _ => false
  | _ => false

/-- Every run of a law over `servers` servers and `clients` clients, from a
fresh runtime, ends settled (`Lynx.Servers.settled`), as `Lynx.concurrent`
states it of outcomes. -/
def concurrent (servers clients : Nat) (computation : Result) : Prop :=
  ∀ elapsed events last, Concurrent.Run (.start {} computation elapsed) events last →
    last.successors = [] → settled servers clients last = true

/-- Some run of a law over `servers` servers and `clients` clients, from a
fresh runtime, ends settled (`Lynx.Servers.settled`), for some time elapsed
before timers are canceled, as `Lynx.reachable` states it of outcomes. -/
def reachable (servers clients : Nat) (computation : Result) : Prop :=
  ∃ elapsed events last, Concurrent.Run (.start {} computation elapsed) events last ∧
    last.successors = [] ∧ settled servers clients last = true

/-- Exploring every run of a law establishes that each ends settled, as
`Lynx.concurrent_of_check` does for outcomes. Prove `checked` by evaluation,
with a depth bounding the steps of each run (`Concurrent.Checked`). -/
theorem concurrent_of_check (computation : Result) (servers clients depth : Nat)
    (checked : Concurrent.Checked (settled servers clients) depth computation) :
    concurrent servers clients computation :=
  fun _ _ _ run stuck => checked.sound (fun config => by
      cases config with
      | start => rfl
      | running state tasks finished exhausted => cases finished <;> cases exhausted <;> rfl)
    run stuck

/-- A run that follows a schedule ends settled, as `Lynx.reachable_of_schedule`
does for outcomes. Prove `found` with `lynx_witness`. -/
theorem reachable_of_schedule (computation : Result) (servers clients : Nat)
    (elapsed : PID → Nat → Nat) {schedule : List Nat}
    (found : (Concurrent.Config.start {} computation elapsed).reaches (settled servers clients)
      schedule = true) :
    reachable servers clients computation := by
  unfold Concurrent.Config.reaches at found
  split at found
  · rename_i last followed
    obtain ⟨events, run⟩ := Concurrent.Config.run_of_follow followed
    simp only [Bool.and_eq_true, List.isEmpty_iff] at found
    exact ⟨elapsed, events, last, run, found.1, found.2⟩
  · cases found

end Lynx.Servers
