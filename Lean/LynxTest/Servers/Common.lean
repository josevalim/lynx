module

public import Lynx
public import Lynx.Servers
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.gen_server

/-! What the laws over servers of `LynxTest.Servers` share: their roots, servers,
clients and expectations. -/

namespace LynxTest.Servers
open Lynx Lynx.Servers Erlang.erlang

/-- Accept exactly one outcome, for proofs over every schedule. -/
@[expose] public def only (expected : Outcome Term) (actual : Outcome Term) : Bool :=
  match expected, actual with
  | .ok expected, .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.exit expected), .error (.exit actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.error expected), .error (.error actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error .exhausted, .error .exhausted => true
  | .deadlock, .deadlock => true
  | _, _ => false

@[expose] public def deep : Dispatcher := Dispatcher.ofTable [] 4

@[expose] public def ok (value : Term) : Term := .tuple #[.atom "ok", value]

/-- A counter, which replies to `bump` with its count and increments it, and
never replies to `hold`. -/
@[expose] public def counter : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_call/3» := some fun request _ count => pure (match request, count with
      | .atom "bump", .integer n => .tuple #[.atom "reply", count, .integer (n + 1)]
      | _, _ => .tuple #[.atom "noreply", count]) }

/-- Clients that keep the servers' map as their state, and send their argument
to the counter on each turn. -/
@[expose] public def caller : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "bump") (.atom "infinity")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- A root with one counter server and one role, which publishes nothing. -/
@[expose] public def root (server : GenServer.Callbacks) (client : Client.Callbacks)
    (turns instances : Nat) : Result :=
  Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", server, .integer 0⟩]
    [⟨.atom "callers", client, .nil⟩] turns instances false

/-- Accept any published states. -/
@[expose] public def anything : (PID → Option Term) → Bool := fun _ => true

/-- A list of `#{pid => Pid, state => State}`. -/
@[expose] public def entries (entries : List (PID × Term)) : Term :=
  GenServer.list (entries.map fun (pid, state) => .map [(.atom "pid", .pid pid), (.atom "state", state)])

/-- Accept runs whose root is still waiting with exactly these processes left. -/
@[expose] public def leaves (expected : List PID) : Concurrent.Kernel.Config Term → Bool
  | .running _ tasks none false =>
      tasks.length == expected.length && expected.all fun pid => tasks.any (·.1 == pid)
  | _ => false

/-- The sum of the clients' counts, from their `#{pid => Pid, state => State}` entries. -/
@[expose] public def counted : Term → Int
  | .cons (.map [_, (_, .tuple ⟨[_, .integer n]⟩)]) rest => n + counted rest
  | _ => 0

@[expose] public def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

/-- Accept the runs whose root returns one of these values. -/
@[expose] public def oneOf (values : List Term) (last : Concurrent.Kernel.Config Term) : Bool :=
  match last.outcome with
  | .ok value => values.any fun expected => Term.equalExact (Term.fuel expected value) expected value
  | _ => false

end LynxTest.Servers
