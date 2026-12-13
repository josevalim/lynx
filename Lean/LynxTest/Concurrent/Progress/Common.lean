module

public import Lynx.Servers.Closed
public import Lynx.Concurrent.Closure.Progress
public import Lynx.Modules.Erlang.gen_server

/-! What the tests of the progress check share: the check of a law's root, and
locks. -/

namespace LynxTest.Concurrent.Progress
open Lynx Lynx.Servers Lynx.Concurrent.Closure

@[expose] public def deep : Dispatcher := Dispatcher.ofTable [] 4

@[expose] public def ok (value : Term) : Term := .tuple #[.atom "ok", value]

/-- The progress check of a law with these servers and one role of `instances`
clients, which take any number of turns, accepting the configurations
`Lynx.Servers.safely_of_closed` accepts, or, unless `safely`, every one. -/
@[expose] public def progress (servers : List Server) (role : Role) (instances : Nat) (safely : Bool := true)
    (budget : Nat := 20000) (reduce : Bool := false) : Verdict :=
  let count := servers.length
  progressCheck (root deep servers [role] 1 instances false true)
    (fun config => !safely || safe count instances config && config.uncanceled) budget
    ((List.range instances).map fun client => [count + client + 1])
    (stuck := fun config => !safely || done count instances config) (groups := roleGroups count [instances])
    (reduce := reduce)

/-- Append a caller to a list. -/
@[expose] public def snoc (caller : Term) : Term → Term
  | .cons head rest => .cons head (snoc caller rest)
  | _ => .cons caller .nil

/-- A lock, `{Holder, Waiting}`, granted to one caller at a time, a caller
asking while it is held joining those waiting by `enqueue`, and the first of
them taking it next. -/
@[expose] public def lock (enqueue : Term → Term → Term) : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok (.tuple #[.atom "nil", .nil]))
    «handle_call/3» := some fun request caller state => match request, state with
      | .atom "lock", .tuple ⟨[.atom "nil", waiting]⟩ =>
        pure (.tuple #[.atom "reply", .atom "ok", .tuple #[caller, waiting]])
      | .atom "lock", .tuple ⟨[holder, waiting]⟩ =>
        pure (.tuple #[.atom "noreply", .tuple #[holder, enqueue caller waiting]])
      | .atom "unlock", .tuple ⟨[_, .cons next rest]⟩ => do
        let _ ← GenServer.respond deep next (.atom "ok")
        pure (.tuple #[.atom "reply", .atom "ok", .tuple #[next, rest]])
      | .atom "unlock", .tuple ⟨[_, _]⟩ =>
        pure (.tuple #[.atom "reply", .atom "ok", .tuple #[.atom "nil", .nil]])
      | _, _ => pure (.tuple #[.atom "noreply", state]) }

/-- Lockers, which take and release the lock on each turn. -/
@[expose] public def lockers : Role :=
  ⟨.atom "lockers",
    { «init/2» := some fun servers _ => pure servers
      «turn/1» := some fun servers => do
        match servers with
        | .map [(_, server)] =>
          let _ ← Erlang.gen_server.«call/3» deep server (.atom "lock") (.atom "infinity")
          let _ ← Erlang.gen_server.«call/3» deep server (.atom "unlock") (.atom "infinity")
          pure (ok servers)
        | _ => pure (ok servers) }, .nil⟩

/-- A lock granting itself in the order callers ask for it. -/
@[expose] public def fifo : Server := ⟨.atom "lock", .atom "lock", lock snoc, .nil⟩

/-- A lock granting itself to the latest caller to ask for it. -/
@[expose] public def lifo : Server := ⟨.atom "lock", .atom "lock", lock .cons, .nil⟩

end LynxTest.Concurrent.Progress
