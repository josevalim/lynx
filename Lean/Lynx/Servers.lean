module

public import Lynx.Servers.GenServer
public import Lynx.Servers.Client
public import Lynx.Concurrent.Reduction

public section

/-! The root process of a law over servers. It starts the servers and the
clients against them, then waits forever, linked to all of them, so that a run
holds only the servers' and the clients' own steps. The law holds of a run that
ends with the root waiting and only servers left (`settled`). The translator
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
pids. -/
@[expose] def spawnRole (role : Role) (servers : Term) (moves : Nat) :
    Nat → Result (List PID)
  | 0 => .ok []
  | count + 1 =>
    .schedule { link := true } (Client.run role.callbacks servers role.argument moves)
      fun pid => do
        let pids ← spawnRole role servers moves count
        .ok (pid :: pids)

/-- Spawn the instances of every role, returning each role's name with its
pids. -/
@[expose] def spawnRoles (servers : Term) (moves instances : Nat) : List Role →
    Result (List (Term × List PID))
  | [] => .ok []
  | role :: roles => do
    let pids ← spawnRole role servers moves instances
    let spawned ← spawnRoles servers moves instances roles
    .ok ((role.name, pids) :: spawned)

/-- Wait for nothing, forever. -/
@[expose] def idle : Result :=
  .receive .infinity (fun _ _ => (none : Option Unit)) fun _ => .ok .nil

/-- Run a law's servers and clients: start the servers, then `instances`
clients of each role, each taking up to `moves` steps, and check the law's
expectation of the pids of the servers, keyed by name, and of each role's
clients, given as `#{servers => #{Name => Pid}, clients => #{Role => [Pid]}}`.
The root then waits forever while the servers and clients run, unless the
expectation does not hold, which it returns instead. It is linked to every
server and client, so a server that crashes, or a client that ends with any
reason other than `normal`, kills it. -/
@[expose] def root (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (moves instances : Nat) (expects : Term → Result) : Result := do
  let started ← startServers dispatcher servers
  let serverMap : Term := .map started
  let spawned ← spawnRoles serverMap moves instances roles
  let config : Term := .map [(.atom "servers", serverMap),
    (.atom "clients", .map (Concurrent.Kernel.map (fun (name, pids) =>
      (name, GenServer.list (Concurrent.Kernel.map Term.pid pids))) spawned))]
  match ← expects config with
  | .atom "true" => idle
  | result => .ok result

/-- Whether a run of a law with `servers` servers and `clients` clients ended
as the law expects: its root spawned them all and is still waiting, and every
other process left is a server, the root's first children. So every server
started and none crashed, the expectation held, and every client ended with
reason `normal`. -/
@[expose] def settled (servers clients : Nat) : Concurrent.Config Term → Bool
  | .running state tasks none false =>
      (state.process []).children == servers + clients && Concurrent.Kernel.all tasks fun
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
`Lynx.concurrent_of_check` does for outcomes. Prove `checked` by evaluation
for an unknown elapsed time, with a depth bounding the steps of each run. -/
theorem concurrent_of_check (computation : Result) (servers clients depth : Nat)
    (checked : ∀ elapsed,
      Concurrent.check (settled servers clients) depth (.start {} computation elapsed) = true) :
    concurrent servers clients computation :=
  fun elapsed _ _ run stuck => Concurrent.check_sound (checked elapsed) run stuck

/-- Exploring every run of a law for one elapsed time establishes that each
ends settled when no run cancels a timer yet to fire, as
`Lynx.concurrent_of_uncanceled_check` does for outcomes. `checked` is closed,
so `lynx_native` can evaluate it. -/
theorem concurrent_of_uncanceled_check (computation : Result) (servers clients depth : Nat)
    (checked : Concurrent.check (fun last => settled servers clients last && last.uncanceled) depth
      (.start {} computation fun _ _ => 0) = true) :
    concurrent servers clients computation :=
  fun _ _ _ run stuck => Concurrent.check_sound_uncanceled (accept := settled servers clients)
    (fun config => by
      cases config with
      | start => rfl
      | running state tasks finished exhausted => cases finished <;> cases exhausted <;> rfl)
    checked run stuck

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
