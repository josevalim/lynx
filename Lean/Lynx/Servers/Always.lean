module

public import Lynx.Servers

public section

/-! What a law over any number of clients and turns states with `always:`:
at every point of every run, a check holds of the states the servers and the
clients last carried. Servers carry the states they record
(`GenServer.observed`), and clients the states their loops start each turn
with (`Client.loop`), and the one they record as they end (`Client.exit`),
which every run already holds as events, so nothing is published for it. -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent

/-- The state a server last recorded among `events`, most recent first, if any.
Servers that keep a history store their states with `.set` instead, which is
why a law over any number of clients and turns accepts no `:history`. -/
@[expose] def serverCarried (pid : PID) : List Event → Option Term
  | [] => none
  | .request other (.record state) (some _) :: events =>
    if Kernel.pidEq other pid then some state else serverCarried pid events
  | _ :: events => serverCarried pid events

/-- The state a client last carried among `events`, most recent first, if any:
the state a turn of its loop starts with, `{Remaining, State}`, the one it
recorded in the middle of a turn (`Client.update`), or the one it recorded as
it ended (`Client.done`). A state a turn reaches counts only once the client
records it, the next turn starts with it, or the client ends with it. -/
@[expose] def clientCarried (pid : PID) : List Event → Option Term
  | [] => none
  | .request other (.iterate _ (.tuple ⟨[_, state]⟩)) (some _) :: events =>
    if Kernel.pidEq other pid then some state else clientCarried pid events
  | .request other (.record state) (some _) :: events =>
    if Kernel.pidEq other pid then some (clientState state) else clientCarried pid events
  | _ :: events => clientCarried pid events

/-- The entries of the processes of a list of pids that carried a state,
in order, as an Erlang list. -/
@[expose] def carriedEntries (entry : PID → Term → Term) (stateOf : PID → Option Term) :
    List PID → Term
  | [] => .nil
  | pid :: pids =>
    match stateOf pid with
    | some state => .cons (entry pid state) (carriedEntries entry stateOf pids)
    | none => carriedEntries entry stateOf pids

/-- The states the servers and the clients last carried among `events`, most
recent first, as `#{Name => [#{pid => Pid, state => State}]}` each, as
`:ensures` reads them at the end of a run, leaving out the processes that
carried none yet. -/
@[expose] def carriedStates (servers roles : List Term) (instances : Nat) (events : List Event) :
    Term × Term :=
  (.map (Kernel.map (fun (name, pids) => (name, carriedEntries entryOf (serverCarried · events) pids))
      (serverPids servers)),
    .map (Kernel.map (fun (name, pids) => (name, carriedEntries clientEntry (clientCarried · events) pids))
      (clientPids servers.length roles instances)))

/-- Whether a law's checks hold of the states carried among `events`, most
recent first (`carriedStates`). -/
@[expose] def holdsAlways (servers roles : List Term) (instances : Nat)
    (checks : List (Term → Term → Except Exception Term)) (events : List Event) : Bool :=
  let (serverStates, clientStates) := carriedStates servers roles instances events
  Kernel.all checks fun check => match check serverStates clientStates with
    | .ok (.atom "true") => true
    | _ => false

/-- At every point of every run of a computation from a fresh runtime, a
law's checks hold of the states its servers and clients last carried
(`holdsAlways`), given the names of its servers and roles and the instances of
each role, as a law over any number of clients and turns states its
`:always`. -/
@[expose] def always (servers roles : List Term) (instances : Nat)
    (checks : List (Term → Term → Except Exception Term)) (computation : Result) : Prop :=
  ∀ elapsed events last, Run (.start {} computation elapsed) events last →
    holdsAlways servers roles instances checks events.reverse = true

end Lynx.Servers
