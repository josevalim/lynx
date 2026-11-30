module

public import Lynx.Servers.GenServer
public import Lynx.Servers.Client

public section

/-! The root process of a law over servers. It starts the servers, runs the
clients against them, and waits for the clients to end, so that a run holds
only the servers' and the clients' own steps. The translator passes each
server's and client's callbacks as Lean functions. -/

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

/-- Spawn `count` instances of a role, monitored, returning their pids. -/
@[expose] def spawnRole (role : Role) (servers : Term) (moves : Nat) :
    Nat → Result (List PID)
  | 0 => .ok []
  | count + 1 =>
    .schedule { monitor := true } (Client.run role.callbacks servers role.argument moves)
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

/-- The `DOWN` message of one of the clients, with the client and its reason. -/
@[expose] def down (clients : List PID) : Term → Option (PID × Term)
  | .tuple ⟨[.atom "DOWN", _, .atom "process", .pid pid, reason]⟩ =>
    if Concurrent.Kernel.any clients (Concurrent.Kernel.pidEq pid) then some (pid, reason)
    else none
  | _ => none

/-- Wait for the `DOWN` of each of `count` clients, in any order. A client
that ends with any other reason than `normal` fails the run with its reason. -/
@[expose] def awaitClients (clients : List PID) : Nat → Result Unit
  | 0 => .ok ()
  | count + 1 =>
    .receive .infinity (fun _ => down clients) fun
      | some (pid, .atom "normal") =>
        awaitClients (Concurrent.Kernel.filter (fun other => !Concurrent.Kernel.pidEq other pid)
          clients) count
      | some (_, reason) => .error (.exit reason)
      | none => .error .exhausted

/-- Unlink and kill the servers, so that the run ends. -/
@[expose] def stopServers (dispatcher : Dispatcher) : List (Term × Term) → Result Unit
  | [] => .ok ()
  | (_, pid) :: servers => do
    let _ ← «unlink/1» dispatcher pid
    let _ ← «exit/2» dispatcher pid (.atom "kill")
    stopServers dispatcher servers

/-- Run a law's servers and clients: start the servers, then `instances`
clients of each role, each taking up to `moves` steps, wait for every client
to end, and stop the servers. Returns the pids of the servers, keyed by name,
and of each role's clients, as `#{servers => #{Name => Pid}, clients => #{Role
=> [Pid]}}`. -/
@[expose] def root (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (moves instances : Nat) : Result := do
  let started ← startServers dispatcher servers
  let serverMap : Term := .map started
  let spawned ← spawnRoles serverMap moves instances roles
  let clients := Concurrent.Kernel.flatMap Prod.snd spawned
  awaitClients clients clients.length
  stopServers dispatcher started
  .ok (.map [(.atom "servers", serverMap),
    (.atom "clients", .map (Concurrent.Kernel.map (fun (name, pids) =>
      (name, GenServer.list (Concurrent.Kernel.map Term.pid pids))) spawned))])

end Lynx.Servers
