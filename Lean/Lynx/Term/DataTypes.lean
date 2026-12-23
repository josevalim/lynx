module

public import Lynx.Term.FiniteFloat
public import Lynx.Term.Bitstring

private instance : Repr ByteArray where
  reprPrec bytes prec := reprPrec bytes.data prec

@[expose] public section

namespace Lynx

/-- Process identifiers are paths from the process that started the run, which
is `[]`. A process's `n`-th child extends its parent's path with `n`, so
allocation does not depend on how processes interleave. -/
abbrev PID := List Nat

/-- Immutable data a reference names, as the magic references OTP's built-ins
return name theirs. -/
inductive Resource where
  /-- The nonempty binaries `binary:compile_pattern/1` compiled. -/
  | binaryPattern (patterns : List (List UInt8))
deriving Repr

/-- Compare resources in evaluation. -/
def Resource.beq : Resource → Resource → Bool
  | .binaryPattern first, .binaryPattern second => first == second

instance : BEq Resource := ⟨Resource.beq⟩

instance : LawfulBEq Resource where
  eq_of_beq {first second} equal := by
    cases first; cases second
    change ((_ : List (List UInt8)) == _) = true at equal
    rw [eq_of_beq equal]
  rfl {resource} := by
    cases resource
    exact beq_self_eq_true (α := List (List UInt8)) _

open _root_.Lynx.Term.Bitstring.Measure in
inductive Term where
  | integer : Int → Term
  | float : _root_.Lynx.Term.FiniteFloat → Term
  | atom : String → Term
  /-- Reference identity: the allocating process's PID extended with its own
  allocation count, unique across the run, and the resource the reference
  names, if any. -/
  | reference (id : List Nat) (resource : Option Resource := none) : Term
  /-- Whether the function is external, as `fun m:f/0` is, the module, name, and
  arity the compiler gave it, and its captured values. Comparison orders them in
  turn, local functions first. -/
  | function (external : Bool) (module name : String) (arity : Nat) (captures : Array Term) : Term
  | pid : PID → Term
  | tuple : Array Term → Term
  | map : List (Term × Term) → Term
  | nil : Term
  | cons : Term → Term → Term
  /-- Packed bits, with `0` denoting whole bytes and `1`–`7` denoting
  the used high bits of the last byte. Empty storage must use `0`, and
  unused low bits must be zero. -/
  | bitstring (bytes : ByteArray) (lastBits : Fin 8)
      (valid : _root_.Lynx.Term.Bitstring.Valid bytes lastBits := by
        first
        | assumption
        | exact _root_.Lynx.Term.Bitstring.valid_aligned _
        | decide) : Term
deriving Repr

namespace Term

/-- A proper list of the given elements. -/
@[reducible] def list : List Term → Term
  | [] => .nil
  | head :: tail => .cons head (list tail)

@[simp] theorem list_nil : list [] = .nil := rfl

@[simp] theorem list_cons (head : Term) (tail : List Term) :
    list (head :: tail) = .cons head (list tail) := rfl

end Term

inductive Exception where
  | error : Term → Exception
  | throw : Term → Exception
  | exit : Term → Exception
  /-- The computation does not return: it reached a translation cutoff, diverged
  in a partial fixed point, or exceeded the dynamic-call depth. This is not an
  Erlang exception. Handlers never receive it, so no Erlang code observes it, and
  it is the least element of the order used by partial fixed points. -/
  | exhausted : Exception
deriving Repr

instance : Inhabited Exception := ⟨.exhausted⟩

namespace Exception

/-- Handlers never receive `exhausted`, so its class is never observed. -/
def classTerm : Exception → Term
  | .error _ => .atom "error"
  | .throw _ => .atom "throw"
  | .exit _ => .atom "exit"
  | .exhausted => .atom "exhausted"

/-- Handlers never receive `exhausted`, so its reason is never observed. -/
def reason : Exception → Term
  | .error value | .throw value | .exit value => value
  | .exhausted => .atom "exhausted"

/-- Raw Core exception tokens retain their class when re-raised. -/
def withReason : Exception → Term → Exception
  | .error _, value => .error value
  | .throw _, value => .throw value
  | .exit _, value => .exit value
  | .exhausted, _ => .exhausted

/-- Stack frames are not recorded by the runtime model. -/
def stacktrace (_ : Exception) : Term := .nil

/-- Why computations stopped without returning, as compiled code records them
for reports, by the thread that evaluates them, as searches running at the same
time each run on their own. Proofs never read them. -/
private initialize exhaustionReasons : IO.Ref (List (UInt64 × Array String)) ← IO.mkRef []

/-- The reasons a thread recorded. -/
private def threadReasons (thread : UInt64) (threads : List (UInt64 × Array String)) :
    Array String :=
  (threads.find? (·.1 == thread)).map (·.2) |>.getD #[]

/-- Record a reason for a thread, once. -/
private def recordReason (thread : UInt64) (reason : String)
    (threads : List (UInt64 × Array String)) : List (UInt64 × Array String) :=
  let reasons := threadReasons thread threads
  if reasons.contains reason then threads
  else (thread, reasons.push reason) :: threads.filter (·.1 != thread)

-- The value comes from the IO action, so compiled code keeps its effect, and it
-- is never extracted or inlined, so every evaluation records again. It is not
-- private, as modules that import it only see `never_extract` on public
-- declarations, and would otherwise evaluate calls with a constant reason once.
@[never_extract, noinline, no_expose]
unsafe def exhaustedByImpl (reason : String) : Exception :=
  unsafeBaseIO do
    let thread ← IO.getTID
    exhaustionReasons.modify (recordReason thread reason)
    pure .exhausted

/-- `exhausted`, for the given reason, which compiled code records for reports,
such as the counterexamples `lynx_counterexample` finds. Proofs see `exhausted`. -/
@[never_extract, implemented_by exhaustedByImpl]
def exhaustedBy (_reason : String) : Exception := .exhausted

@[simp] theorem exhaustedBy_eq (reason : String) : exhaustedBy reason = .exhausted := rfl

/-- Forget the reasons this thread recorded, and return `value`, which compiled
code evaluates with to order the evaluation after forgetting. -/
@[noinline, no_expose] def forgetReasons {α : Type} (value : α) : BaseIO α := do
  let thread ← IO.getTID
  exhaustionReasons.modify fun threads => threads.filter (·.1 != thread)
  pure value

/-- The reasons this thread recorded once `value` is evaluated, which compiled
code passes to order the read after the evaluation that records them. Reading
its address, which is never 0, keeps compiled code from dropping the evaluation. -/
@[noinline, no_expose] unsafe def reasonsAfter {α : Type u} (value : α) : BaseIO (Array String) := do
  let thread ← IO.getTID
  if ptrAddrUnsafe value == 0 then pure #[] else
    return threadReasons thread (← exhaustionReasons.get)

end Exception

/-- Scheduler decisions, consumed after each step of a process other than an
environment access. They are supplied to the runner, not stored in the
environment processes observe. Queued signals are handled before any choice.
No remaining choice defaults to the current process when runnable. `swap pid`
prefers the named process; blocked or finished processes yield automatically.
Positive receive durations are abstract: timeout choices express expiry
order, without measuring or waiting for elapsed time. Blocking also consumes
choices; when no process can run, a finite receive expires automatically, and
otherwise the oldest timer fires. -/
inductive ScheduleChoice where
  | current
  /-- Prefer this runnable process; unavailable choices fall back to the current/first runnable process. -/
  | swap : PID → ScheduleChoice
  /-- Expire a positive-timeout receive belonging to this PID, if it has no
  matching message. Unavailable choices fall back to ordinary scheduling. -/
  | timeout : PID → ScheduleChoice
deriving Repr

instance : Inhabited ScheduleChoice := ⟨.current⟩

/-- What a running process observes and may replace. Mailboxes and other
processes belong to the scheduler, so a process cannot change them, and
replacing `currentPid` does not change which process is running. -/
structure Environment where
  /-- PID of the process running the current computation. -/
  currentPid : PID := []
  /-- Number of references the process running the current computation allocated.
  Once processes run concurrently, a process cannot lower it. -/
  refCounter : Nat := 0
  /-- Process dictionary of the process running the current computation. -/
  pdict : List (Term × Term) := []
  /-- The state a process of a law keeps for the law's checks to read at the
  end of a run, out of reach of Erlang code. A process publishes it as it
  returns or raises. -/
  recorded : Option Term := none
deriving Repr, Inhabited

/-- How a run ended. The final environment is returned separately by the
low-level runners, so laws and callers of `Lynx.sequential` compare outcomes alone. -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  /-- An uncaught exception. `Exception.exhausted` means some process did not
  return, which ends the whole run. -/
  | error : Exception → Outcome α
  /-- No modeled process can proceed. This is not an Erlang exception. -/
  | deadlock : Outcome α
deriving Repr

/-- Receive durations are validated before entering the process operation.
Positive durations share one mode: expiry order is chosen by the scheduler. -/
inductive ReceiveTimeout where
  | infinity
  /-- No timeout, as `infinity`, for the receive a server's loop waits in
  between messages (`Lynx.Servers.GenServer.act`), which laws tell apart from a
  server waiting anywhere else, as in a callback. -/
  | loop
  | immediate
  | finite
deriving Repr, Inhabited

/-- Who sent a message, as a process that keeps senders sees it
(`SpawnOptions.senders`). -/
inductive Sender where
  /-- A process sent it. -/
  | process (pid : PID)
  /-- A timer fired, which no process is. -/
  | timer
  /-- The receiver does not keep senders. -/
  | untracked
deriving Repr, Inhabited

/-- How a spawn relates the parent to its child. -/
structure SpawnOptions where
  /-- Link the parent and the child. -/
  link : Bool := false
  /-- Monitor the child, allocating the monitor's reference from the parent's
  counter. -/
  monitor : Bool := false
  /-- The child keeps the sender of each message it handles
  (`ProcessState.senders`), as a server keeping its history does. -/
  senders : Bool := false
deriving Repr, Inhabited

/-- An operation on one atomic of an array, by its index, counting from 1.
Answering it checks that values are in the range of the array, as signed or
unsigned 64-bit integers. Increments wrap around, so callers check that they are
from `-2^63` to `2^64 - 1`, as `get_incr` in `erl_bif_atomics.c` does. -/
inductive AtomicsOp where
  /-- Reply the atomic. -/
  | get (index : Nat)
  /-- Set the atomic, replying `ok`. -/
  | put (index : Nat) (value : Int)
  /-- Add to the atomic, wrapping around, replying `ok`, or the result with `read`. -/
  | add (index : Nat) (increment : Int) (read : Bool)
  /-- Set the atomic, replying what it was. -/
  | exchange (index : Nat) (value : Int)
  /-- Set the atomic to `desired` if it is `expected`, replying `ok`, or
  otherwise what it is. -/
  | compareExchange (index : Nat) (expected desired : Int)
  /-- Reply `[Signed, Size]` of the array, which never change. -/
  | info
deriving Repr

/-- The type of an ETS table, which `ets:new/2` fixes. -/
inductive TableType where
  /-- One object per key. -/
  | set
  /-- Objects with a key, each once, as compared exactly, in the order they
  were first inserted. -/
  | bag
  /-- Objects with a key, exact copies included, in the order they were
  inserted. -/
  | duplicateBag
deriving Repr

/-- Which processes other than its owner may use an ETS table, as `ets:new/2`
fixes it. Its owner reads and writes it whatever its access. -/
inductive TableAccess where
  /-- Every process reads and writes the table. -/
  | «public»
  /-- Every process reads the table. -/
  | «protected»
  /-- No other process reads or writes the table. -/
  | «private»
deriving Repr

/-- An operation on an ETS table, its objects tuples keyed by their first
element, compared exactly (`erl_db.c`, `erl_db_hash.c`). -/
inductive EtsOp where
  /-- Insert objects, replying `true`: in a `set`, each replacing the object
  with its key, in a `bag`, each after the objects with its key, unless one
  is exactly equal to it, and in a `duplicate_bag`, each after them, when the
  table's access lets the requester write it. -/
  | insert (objects : List Term)
  /-- Insert objects, as `insert` does, unless the table holds an object with
  the key of one of them, replying whether it inserted them. -/
  | insertNew (objects : List Term)
  /-- Reply the objects with a key, as a list. -/
  | lookup (key : Term)
  /-- Reply `[Element]`, the element at a position, from `1`, of the object
  with a key in a `set`, or the list of those of each object with the key in
  a `bag` or `duplicate_bag`, or `[]` when no object has the key. A position
  beyond an object raises `badarg`. -/
  | lookupElement (key : Term) (position : Nat)
  /-- Replace elements of the object with a key in a `set`, each position,
  from `2`, with its value, in order, replying `true`, or `false` when no
  object has the key. When one has it, updates that are `none`, as OTP
  rejects them, or a position that is the key's or beyond the object, raise
  `badarg` and change nothing. In a `bag` or `duplicate_bag`, it raises
  `badarg`. -/
  | updateElement (key : Term) (updates : Option (List (Term × Term)))
  /-- Add increments to the integers of the object with a key in a `set`, in
  order, each at a position from `2`, with the threshold past which it takes
  another value instead, if any, replying the list of their new values. When
  no object has the key, the default, if given, an object with the key, is
  inserted first. A missing key without a default, a position beyond the
  object or one that holds no integer raise `badarg` and change nothing, the
  default included. In a `bag` or `duplicate_bag`, it raises `badarg`. -/
  | updateCounter (key : Term) (counters : List (Nat × Int × Option (Int × Int))) (default : Option Term)
  /-- Replace each object exactly equal to an expected object, which has the
  key of the proposal, with the proposal, in place, replying the number of
  objects replaced: at most one in a `set`, and each copy in a `duplicate_bag`.
  In a `bag`, it raises `badarg`. -/
  | replaceRow (expected proposal : Term)
  /-- Delete the objects with a key, replying `true`. -/
  | delete (key : Term)
  /-- Delete the objects exactly equal to an object, replying `true`. -/
  | deleteObject (object : Term)
  /-- Set the table's access and its heir, each if given, replying `true`,
  when the requester owns the table (`ets_setopts_2`). An heir is a process,
  and the data sent with the table, if any, or `none`. -/
  | protect (access : Option TableAccess) (heir : Option (Option (PID × Option Term)))
  /-- Delete the table, replying `true`. -/
  | drop
deriving Repr

/-- A request about other processes, which the scheduler answers with a term. -/
inductive Request where
  /-- Monitor a process, replying with the monitor's reference. An alias also
  makes the reference a destination for the requester until the monitor ends. -/
  | monitor (target : PID) (alias : Bool)
  /-- End a monitor. Flushing an inactive monitor removes the oldest
  `{_, Reference, _, _, _}` message from the mailbox. With `info`, replies
  whether the monitor was active, and otherwise `true`. -/
  | demonitor (reference : List Nat) (flush info : Bool)
  /-- Link to a process. Replies `true`, or `noproc` when the process does not
  exist and the requester does not trap exits. -/
  | link (target : PID)
  /-- Remove a link. Replies `true`. -/
  | unlink (target : PID)
  /-- Send an exit signal. Replies `true`. With `quirk`, as `exit/2` does, a
  requester sending itself `kill`, or any reason while not trapping exits, waits
  until it handles its own signal and ends; otherwise it handles it later, as
  `exit_signal/2` always does. -/
  | exit (target : PID) (reason : Term) (quirk : Bool)
  /-- Set whether exit signals arrive as messages. Replies the previous value. -/
  | trapExit (enabled : Bool)
  /-- Reply whether a process is alive, as `is_process_alive/1` does. A live
  target handles the request after the signals queued before it, but ahead of a
  monitor signal parked for it, and its reply after what it sent before; a
  requester otherwise handles everything queued at it before the reply. -/
  | alive (target : PID)
  /-- Reply whether a process is alive, as `process_info/2` does: as `alive`
  for a live target, while a dead one replies at once, without the requester
  handling what is queued at it. -/
  | processInfo (target : PID)
  /-- Send to an alias, discarding the message once the alias is inactive.
  Replies the message. -/
  | sendAlias (alias : List Nat) (message : Term)
  /-- Start a timer sending a message to a process, replying its reference. A
  timer for a process that is not alive never fires. -/
  | startTimer (destination : PID) (message : Term) (duration : Nat)
  /-- Cancel a timer by its reference. Replies the milliseconds it had left, or
  `false` once it fired, was canceled, or its destination exited. A fired
  timer's message may still be queued. -/
  | cancelTimer (reference : List Nat)
  /-- Cancel a timer without asking how long it had left, as `cancel_timer/2`
  does with `{info, false}`: a timer yet to fire is canceled, and the reply is
  `ok` either way, so it reads no time elapsed. -/
  | dropTimer (reference : List Nat)
  /-- Look up a persistent term, as `persistent_term:get/1,2` do, without
  waiting for an update in progress. Replies `[Value]`, or `[]` when the key is
  not stored. -/
  | persistentGet (key : Term)
  /-- Store a persistent term, as `persistent_term:put/2` does, or with `new`
  as `put_new/2` does. Updates take turns: the requester is suspended while
  another update is in progress. Replies `ok` when the value is already stored and
  `badarg` when `new` finds another one; otherwise the update is staged and
  becomes visible later, even if the requester exits first, and the requester
  continues once it is. -/
  | persistentPut (key value : Term) (new : Bool)
  /-- Erase a persistent term, as `persistent_term:erase/1` does, replying
  whether it was stored. An erase takes turns and becomes visible as an update
  does. -/
  | persistentErase (key : Term)
  /-- Wait until the requester's staged persistent update is visible. Replies `ok`. -/
  | persistentAwait
  /-- Create an array of `size` atomics, which every process can reach through its
  reference, all `0`, replying the reference, the requester's next one. Arrays
  outlive the process that created them, as OTP only frees them once no term
  refers to them, which no process observes. -/
  | atomicsNew (signed : Bool) (size : Nat)
  /-- Do an operation on an array of atomics, as one step that every process
  sees at once, as OTP's sequentially consistent atomics do. Replies `[Reply]`,
  or `[]` when the reference names no array, the index is not in it, or a value
  is not in its range, which raise `badarg`. -/
  | atomics (reference : List Nat) (op : AtomicsOp)
  /-- Create an ETS table of a type and access, owned by the requester, with
  an heir and the data sent with the table, if any, replying its reference,
  the requester's next one. -/
  | etsNew (name : String) (type : TableType) (access : TableAccess) (heir : Option (PID × Option Term))
  /-- Do an operation on an ETS table, as one step that every process sees at
  once. Replies `[Reply]`, or `[]` when the reference names no table, the
  table's access does not let the requester read or write it as the operation
  does, or `Table.apply` rejects it otherwise, which raise `badarg`. -/
  | ets (reference : List Nat) (op : EtsOp)
  /-- Give an ETS table the requester owns to another live process, as
  `ets_give_away_3` does, replying `[true]`: in one step, the target becomes
  its owner and is sent `{'ETS-TRANSFER', Tab, Requester, Gift}`. Replies `[]`,
  which raises `badarg`, when the reference names no table, the requester does
  not own it, or the target is the requester or is not alive. -/
  | etsGiveAway (reference : List Nat) (target : PID) (gift : Term)
  /-- Keep a state in the requester's environment (`Environment.recorded`) for
  a law's checks to read at the end of a run, replying `ok`. No other process
  reads it, so every run takes the step alone. Only the library records, for
  laws over servers. Servers that keep their histories write their record
  with `Result.set` instead, right after reading it, so that both take one
  step (`Lynx.Servers.GenServer.holds`). -/
  | record (recorded : Term)
  /-- Continue with any value of a domain. The requester waits for the value
  (`Wait.choose`), and continuing with each one is a step of its own
  (`Task.choices`), so that exploration follows every one. A domain without
  values never continues. Only the library chooses, for laws over servers
  (`Lynx.Servers.Client.choose`). -/
  | choose (domain : List Term)
  /-- Start a turn of the loop the requester repeats. The first one makes its
  continuation the loop (`Lynx.Concurrent.Kernel.Task.loop`), and every turn continues
  it with `argument`, counting turns from `fuel` down to `0`, so the loop takes
  `fuel + 1` turns; a turn past the last leaves the requester waiting forever.
  Turns never see the count. Each turn thus starts
  from data a check can compare, and loops end. Only the library iterates, for
  the loops of clients and servers in laws over servers. -/
  | iterate (fuel : Nat) (argument : Term)
deriving Repr

/-- A resumable process computation. Bind stores continuations so scheduling
does not require translated functions to use continuation-passing style. -/
inductive Result : (α : Type := Term) → Type 1 where
  | ok {α : Type} : α → Result α
  | error {α : Type} : Exception → Result α
  | get {α : Type} : (Environment → Result α) → Result α
  | set {α : Type} : Environment → Result α → Result α
  /-- A spawned child process, then the continuation receiving its PID. -/
  | schedule {α : Type} : SpawnOptions → Result Term → (PID → Result α) → Result α
  /-- Local asynchronous send. The message joins the receiver's queue, and the sender continues at once. -/
  | send {α : Type} : PID → Term → Result α → Result α
  /-- A receive with an already validated timeout. Select the oldest matching
  message and schedule before executing its body. The selector also sees who
  sent each message (`Sender`), which only the library reads (the servers'
  histories), as Erlang code cannot. `some`
  carries clause bindings; `none` resumes the timeout body. No match without
  expiry suspends the process. -/
  | receive {α β : Type} : ReceiveTimeout → (Environment → Sender → Term → Option β) → (Option β → Result α) →
      Result α
  /-- A request about other processes, then the continuation receiving the reply. -/
  | request {α : Type} : Request → (Term → Result α) → Result α

/-- Validate before scanning, including when a matching message is queued.
Positive durations are abstract scheduler events, not elapsed milliseconds. -/
def ReceiveTimeout.ofTerm : Term → Result ReceiveTimeout
  | .atom "infinity" => .ok .infinity
  | .integer n =>
      if n < 0 || n > 4294967295 then .error (.error (.atom "timeout_value"))
      else if n == 0 then .ok .immediate else .ok .finite
  | _ => .error (.error (.atom "timeout_value"))

namespace Result

protected def bind (computation : Result α) (next : α → Result β) : Result β :=
  match computation with
  | .ok value => next value
  | .error exception => .error exception
  | .get continuation => .get fun env => Result.bind (continuation env) next
  | .set env continuation => .set env (Result.bind continuation next)
  | Result.schedule options child continuation =>
      Result.schedule options child fun pid => Result.bind (continuation pid) next
  | .send pid message continuation => .send pid message (Result.bind continuation next)
  | .receive timeout select continuation =>
      .receive timeout select fun reply => Result.bind (continuation reply) next
  | .request query continuation => .request query fun reply => Result.bind (continuation reply) next

instance : Monad @Result where
  pure := .ok
  bind := Result.bind

/-- Validate once before receiving. Every consumed message and timeout is a
scheduler boundary before its continuation, including queued matches. -/
def receiveWith (timeout : Term) (select : Environment → Term → Option β)
    (next : Option β → Result α) : Result α := do
  let duration ← ReceiveTimeout.ofTerm timeout
  .receive duration (fun env _ message => select env message) next

/-- Normalize a successful monadic return without unfolding the `Monad` instance. -/
@[simp] theorem pure_eq_ok (value : α) : (pure value : Result α) = .ok value := rfl

instance : MonadStateOf Environment @Result where
  get := .get .ok
  set env := .set env (.ok .unit)
  modifyGet update := .get fun env =>
    let (value, next) := update env
    .set next (.ok value)

/-- Reading the environment, as `get` does in `do` notation. -/
theorem get_eq : (MonadState.get : Result Environment) = Result.get Result.ok := rfl

/-- Handle exceptions raised by the computation. `exhausted` is not an Erlang
exception, so it propagates without reaching the handler. -/
protected def handle (computation : Result α) (handler : Exception → Result α) : Result α :=
  match computation with
  | .ok value => .ok value
  | .error .exhausted => .error .exhausted
  | .error exception => handler exception
  | .get continuation => .get fun env => Result.handle (continuation env) handler
  | .set env continuation => .set env (Result.handle continuation handler)
  | Result.schedule options child continuation =>
      Result.schedule options child fun pid => Result.handle (continuation pid) handler
  | .send pid message continuation => .send pid message (Result.handle continuation handler)
  | .receive timeout select continuation =>
      .receive timeout select fun reply => Result.handle (continuation reply) handler
  | .request query continuation =>
      .request query fun reply => Result.handle (continuation reply) handler

/-- Catch only the protected computation. Exceptions raised by either
continuation propagate to an enclosing handler. -/
def tryWith (computation : Result α) (next : α → Result β)
    (handler : Exception → Result β) : Result β :=
  Result.bind
    (Result.handle (Result.bind computation (fun value => .ok (Except.ok value)))
      (fun exception => .ok (Except.error exception)))
    (fun reply => match reply with
      | .ok value => next value
      | .error exception => handler exception)

@[simp] theorem tryWith_ok (value : α) (next : α → Result β)
    (handler : Exception → Result β) :
    Result.tryWith (.ok value) next handler = next value := rfl

@[simp] theorem tryWith_error (exception : Exception) (next : α → Result β)
    (handler : Exception → Result β) (raised : exception ≠ .exhausted) :
    Result.tryWith (.error exception) next handler = handler exception := by
  cases exception <;> first | rfl | contradiction

@[simp] theorem tryWith_exhausted (next : α → Result β) (handler : Exception → Result β) :
    Result.tryWith (.error .exhausted) next handler = .error .exhausted := rfl

/-- Erlang `orelse`, or Elixir's strict `or` when `badbool`. The right operand is
selected only after the left one returns `false`; other values raise `badarg`,
or `badbool` for Elixir. Like `||`, compiled code inlines it so that the right
operand is not evaluated before the choice. -/
@[macro_inline] def orElse (left right : Result) (badbool : Bool := false) : Result :=
  Result.bind left fun value => match value with
    | .atom "true" => .ok (.atom "true")
    | .atom "false" => right
    | other => .error (.error (if badbool then .tuple #[.atom "badbool", .atom "or", other]
        else .tuple #[.atom "badarg", other]))

/-- Erlang `andalso`, or Elixir's strict `and` when `badbool`. The right operand
is selected only after the left one returns `true`; other values raise `badarg`,
or `badbool` for Elixir. Like `&&`, compiled code inlines it so that the right
operand is not evaluated before the choice. -/
@[macro_inline] def andAlso (left right : Result) (badbool : Bool := false) : Result :=
  Result.bind left fun value => match value with
    | .atom "true" => right
    | .atom "false" => .ok (.atom "false")
    | other => .error (.error (if badbool then .tuple #[.atom "badbool", .atom "and", other]
        else .tuple #[.atom "badarg", other]))

/-- Proofs see the case on the left operand that Core's lowering produces. -/
@[simp] theorem orElse_eq (left right : Result) (badbool : Bool) :
    orElse left right badbool = left >>= fun value => match value with
      | .atom "true" => .ok (.atom "true")
      | .atom "false" => right
      | other => .error (.error (if badbool then .tuple #[.atom "badbool", .atom "or", other]
          else .tuple #[.atom "badarg", other])) := rfl

/-- Proofs see the case on the left operand that Core's lowering produces. -/
@[simp] theorem andAlso_eq (left right : Result) (badbool : Bool) :
    andAlso left right badbool = left >>= fun value => match value with
      | .atom "true" => right
      | .atom "false" => .ok (.atom "false")
      | other => .error (.error (if badbool then .tuple #[.atom "badbool", .atom "and", other]
          else .tuple #[.atom "badarg", other])) := rfl

instance : MonadExceptOf Exception @Result where
  throw := .error
  tryCatch := Result.handle

@[simp] theorem bind_ok (computation : Result α) :
    (computation >>= Result.ok) = computation := by
  change Result.bind computation .ok = computation
  induction computation with
  | ok | error => rfl
  | get continuation ih =>
      simp only [Result.bind]
      congr
      funext env
      exact ih env
  | set env continuation ih => simp [Result.bind, ih]
  | schedule options child continuation childIh continuationIh =>
      simp only [Result.bind]
      congr
      funext pid
      exact continuationIh pid
  | send pid message continuation ih => simp [Result.bind, ih]
  | receive timeout select continuation ih =>
      simp only [Result.bind]
      congr
      funext value
      exact ih value
  | request query continuation ih =>
      simp only [Result.bind]
      congr
      funext reply
      exact ih reply

private theorem bind_assoc_proof (computation : Result α)
    (next : α → Result β) (final : β → Result γ) :
    Result.bind (Result.bind computation next) final =
      Result.bind computation fun value => Result.bind (next value) final := by
  induction computation with
  | ok | error => rfl
  | get continuation ih =>
      simp only [Result.bind]
      congr
      funext env
      exact ih env next
  | set env continuation ih => simp [Result.bind, ih next]
  | schedule options child continuation childIh continuationIh =>
      simp only [Result.bind]
      congr
      funext pid
      exact continuationIh pid next
  | send pid message continuation ih => simp [Result.bind, ih next]
  | receive timeout select continuation ih =>
      simp only [Result.bind]
      congr
      funext value
      exact ih value next
  | request query continuation ih =>
      simp only [Result.bind]
      congr
      funext reply
      exact ih reply next

instance : LawfulMonad @Result := LawfulMonad.mk' _
  (id_map := fun computation => bind_ok computation)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc_proof)

/-- A pure computation is already terminal and therefore independent of runtime state. -/
def IsPure : Result α → Prop
  | .ok _ | .error _ => True
  | _ => False

@[simp] theorem isPure_ok (value : α) : IsPure (.ok value) := trivial
@[simp] theorem isPure_error (exception : Exception) : IsPure (.error exception : Result α) := trivial

@[simp] theorem not_isPure_get (next : Environment → Result α) :
    ¬ IsPure (.get next) := by simp [IsPure]
@[simp] theorem not_isPure_set (env : Environment) (next : Result α) :
    ¬ IsPure (.set env next) := by simp [IsPure]

@[simp] theorem not_isPure_schedule (options : SpawnOptions) (child : Result Term)
    (next : PID → Result α) :
    ¬ IsPure (Result.schedule options child next) := by simp [IsPure]

@[simp] theorem not_isPure_send (pid : PID) (message : Term) (next : Result α) :
    ¬ IsPure (.send pid message next) := by simp [IsPure]
@[simp] theorem not_isPure_receive (timeout : ReceiveTimeout) (select : Environment → Sender → Term → Option β)
    (next : Option β → Result α) :
    ¬ IsPure (.receive timeout select next) := by simp [IsPure]
@[simp] theorem not_isPure_request (query : Request) (next : Term → Result α) :
    ¬ IsPure (.request query next) := by simp [IsPure]

end Result

-- Receives validate their timeout before making a request.
@[simp↓] theorem ReceiveTimeout.ofTerm_pure (timeout : Term) :
    Result.IsPure (ReceiveTimeout.ofTerm timeout) := by
  cases timeout <;> simp [ReceiveTimeout.ofTerm] <;>
    split <;> simp_all <;> split <;> simp_all

namespace Result

/-- Prove a shared fallthrough once, then reason about both bodies with related
abstract continuations instead of copying the fallthrough into every branch. -/
theorem rel_shared (rel : Result α → Result α → Prop)
    (leftNext rightNext : Unit → Result α)
    (leftBody rightBody : (Unit → Result α) → Result α)
    (next : ∀ token, rel (leftNext token) (rightNext token))
    (body : ∀ left right, (∀ token, rel (left token) (right token)) →
      rel (leftBody left) (rightBody right)) :
    rel (leftBody leftNext) (rightBody rightNext) :=
  body leftNext rightNext next

/-- Prove a shared continuation once, then use its purity throughout the body. -/
theorem IsPure.shared (next : α → Result β) (body : (α → Result β) → Result γ)
    (nextPure : ∀ value, IsPure (next value))
    (bodyPure : ∀ next, (∀ value, IsPure (next value)) → IsPure (body next)) :
    IsPure (body next) := bodyPure next nextPure

@[simp↓] theorem IsPure.handle (computation : Result α) (handler : Exception → Result α)
    (computationPure : IsPure computation) (handlerPure : ∀ exception, IsPure (handler exception)) :
    IsPure (Result.handle computation handler) := by
  cases computation <;> try (rename_i exception; cases exception)
  all_goals simp_all [IsPure, Result.handle]

@[simp↓] theorem IsPure.bind (computation : Result α) (next : α → Result β)
    (computationPure : IsPure computation) (nextPure : ∀ value, IsPure (next value)) :
    IsPure (computation >>= next) := by
  change IsPure (Result.bind computation next)
  cases computation <;> simp_all [IsPure, Result.bind]

/-- The explicit bind spelling emitted by the translator has a separate simp index. -/
@[simp↓] theorem IsPure.bind_explicit (computation : Result α) (next : α → Result β)
    (computationPure : IsPure computation) (nextPure : ∀ value, IsPure (next value)) :
    IsPure (Result.bind computation next) :=
  IsPure.bind computation next computationPure nextPure

@[simp↓] theorem IsPure.tryWith (computation : Result α) (next : α → Result β)
    (handler : Exception → Result β) (protectedPure : IsPure computation)
    (nextPure : ∀ value, IsPure (next value))
    (handlerPure : ∀ exception, IsPure (handler exception)) :
    IsPure (Result.tryWith computation next handler) := by
  cases computation <;> try (rename_i exception; cases exception)
  all_goals simp_all [IsPure, Result.tryWith, Result.bind, Result.handle]

@[simp↓] theorem IsPure.orElse (left right : Result) (badbool : Bool) (leftPure : IsPure left)
    (rightPure : IsPure right) : IsPure (Result.orElse left right badbool) := by
  apply IsPure.bind_explicit _ _ leftPure
  intro value
  split <;> simp_all [IsPure]

@[simp↓] theorem IsPure.andAlso (left right : Result) (badbool : Bool) (leftPure : IsPure left)
    (rightPure : IsPure right) : IsPure (Result.andAlso left right badbool) := by
  apply IsPure.bind_explicit _ _ leftPure
  intro value
  split <;> simp_all [IsPure]

/-- A guard may read its process environment, but cannot modify it, schedule,
or make unresolved calls. Every environment read must eventually terminate. -/
def IsReadOnly : Result α → Prop
  | .ok _ | .error _ => True
  | .get next => ∀ env, IsReadOnly (next env)
  | _ => False

@[simp↓] theorem IsPure.readOnly (computation : Result α) (pure : IsPure computation) :
    IsReadOnly computation := by
  cases computation <;> simp_all [IsPure, IsReadOnly]

@[simp] theorem isReadOnly_get (next : Environment → Result α) :
    IsReadOnly (.get next) ↔ ∀ env, IsReadOnly (next env) := Iff.rfl

@[simp↓] theorem IsReadOnly.bind (computation : Result α) (next : α → Result β)
    (readOnly : IsReadOnly computation) (nextReadOnly : ∀ value, IsReadOnly (next value)) :
    IsReadOnly (Result.bind computation next) := by
  induction computation with
  | get continuation ih =>
      exact fun env => ih env next (readOnly env) nextReadOnly
  | ok value => exact nextReadOnly value
  | error exception => trivial
  | _ =>
      exact False.elim readOnly

@[simp↓] theorem IsReadOnly.bind_monadic (computation : Result α) (next : α → Result β)
    (readOnly : IsReadOnly computation) (nextReadOnly : ∀ value, IsReadOnly (next value)) :
    IsReadOnly (computation >>= next) := IsReadOnly.bind computation next readOnly nextReadOnly

@[simp↓] theorem IsReadOnly.handle (computation : Result α) (handler : Exception → Result α)
    (readOnly : IsReadOnly computation) (handlerReadOnly : ∀ exception, IsReadOnly (handler exception)) :
    IsReadOnly (Result.handle computation handler) := by
  induction computation with
  | get continuation ih => exact fun env => ih env handler (readOnly env) handlerReadOnly
  | ok value => trivial
  | error exception =>
      cases exception
      all_goals first | trivial | exact handlerReadOnly _
  | _ =>
      exact False.elim readOnly

@[simp↓] theorem IsReadOnly.tryWith (computation : Result α) (next : α → Result β)
    (handler : Exception → Result β) (readOnly : IsReadOnly computation)
    (nextReadOnly : ∀ value, IsReadOnly (next value))
    (handlerReadOnly : ∀ exception, IsReadOnly (handler exception)) :
    IsReadOnly (Result.tryWith computation next handler) := by
  unfold Result.tryWith
  apply IsReadOnly.bind
  · apply IsReadOnly.handle
    · apply IsReadOnly.bind computation _ readOnly
      intro value
      trivial
    · intro exception
      trivial
  · intro reply
    cases reply with
    | ok value => exact nextReadOnly value
    | error exception => exact handlerReadOnly exception

@[simp↓] theorem IsReadOnly.orElse (left right : Result) (badbool : Bool)
    (leftReadOnly : IsReadOnly left) (rightReadOnly : IsReadOnly right) :
    IsReadOnly (Result.orElse left right badbool) := by
  apply IsReadOnly.bind _ _ leftReadOnly
  intro value
  split <;> simp_all

@[simp↓] theorem IsReadOnly.andAlso (left right : Result) (badbool : Bool)
    (leftReadOnly : IsReadOnly left) (rightReadOnly : IsReadOnly right) :
    IsReadOnly (Result.andAlso left right badbool) := by
  apply IsReadOnly.bind _ _ leftReadOnly
  intro value
  split <;> simp_all

/-- Evaluate a proven read-only computation without invoking the scheduler. -/
def toExceptRead (computation : Result α) (env : Environment)
    (readOnly : IsReadOnly computation) : Except Exception α :=
  match computation with
  | .ok value => .ok value
  | .error exception => .error exception
  | .get next => toExceptRead (next env) env (readOnly env)
  | .set .. | .schedule .. | .send .. | .receive .. | .request .. =>
      False.elim readOnly

@[simp] theorem ok_bind (value : α) (next : α → Result β) :
    (Result.ok value >>= next) = next value := by rfl
@[simp] theorem error_bind (exception : Exception) (next : α → Result β) :
    (Result.error exception >>= next) = .error exception := by rfl

@[simp] theorem get_bind (continuation : Environment → Result α) (next : α → Result β) :
    (Result.get continuation >>= next) =
      .get (fun env => continuation env >>= next) := by rfl
@[simp] theorem set_bind (env : Environment) (continuation : Result α)
    (next : α → Result β) :
    (Result.set env continuation >>= next) = .set env (continuation >>= next) := by rfl
@[simp] theorem schedule_bind (options : SpawnOptions) (child : Result Term)
    (continuation : PID → Result α) (next : α → Result β) :
    (Result.schedule options child continuation >>= next) =
      Result.schedule options child (fun pid => continuation pid >>= next) := by rfl

@[simp] theorem request_bind (query : Request) (continuation : Term → Result α)
    (next : α → Result β) :
    (Result.request query continuation >>= next) =
      .request query (fun reply => continuation reply >>= next) := rfl

@[simp] theorem send_bind (pid : PID) (message : Term) (continuation : Result α)
    (next : α → Result β) :
    (Result.send pid message continuation >>= next) =
      .send pid message (continuation >>= next) := rfl

@[simp] theorem receive_bind (timeout : ReceiveTimeout) (select : Environment → Sender → Term → Option γ)
    (continuation : Option γ → Result α) (next : α → Result β) :
    (Result.receive timeout select continuation >>= next) =
      .receive timeout select (fun reply => continuation reply >>= next) := rfl

@[simp] theorem throw_eq (exception : Exception) :
    (throw exception : Result α) = .error exception := rfl

end Result

end Lynx

namespace Lynx.Term

/-- Executable implementation of a function term. Arguments use a Lean array,
avoiding Erlang-list encoding at internal call sites. -/
public abbrev Fun := Array Term → Result

/-- Completed pure calls cannot contain runtime requests. -/
public abbrev PureFun := Array Term → Except Exception Term

end Lynx.Term

namespace Lynx

/-- Calls function values through the program table. Translated definitions that
are not pure receive it as their first parameter, so calls to function values
are ordinary calls rather than runtime requests. -/
public structure Dispatcher where
  /-- Call from a computation returning `Except`. Entries that are not pure apart
  from their own calls to function values do not return. -/
  pure : Term → Array Term → Except Exception Term
  /-- Call from a computation returning `Result`. -/
  call : Term → Array Term → Result Term
  /-- The function value named `Module:Name/Arity`, when the program has one. -/
  resolve : Term → Term → Nat → Option Term := fun _ _ _ => none
  /-- The dispatcher one call depth down, which receives run with, or `none`
  once the depth is exhausted. Recursion through a receive decreases it. -/
  inner : Option Dispatcher := none
  /-- Whether `Module` exports `Name/Arity`, for the modules whose exports the
  program lists, or `none` for other modules. -/
  exports : String → String → Nat → Option Bool := fun _ _ _ => none
  /-- Whether the servers of a law keep their histories, so that the replies
  a server sends with `GenServer.reply/2` and the messages it sends join its
  history (`Lynx.Term.recordEvent`). -/
  histories : Bool := false

end Lynx

namespace Lynx.Term

/-- Purity is enforced by the callable's return type, rather than a boolean.
Entries that dispatch further receive the dispatcher for the remaining call depth.
Each entry receives the captured values before the invocation arguments. -/
public inductive FunEntry where
  | pure (body : Array Term → PureFun)
  /-- Pure apart from calling function values. -/
  | apply (body : Dispatcher → Array Term → PureFun)
  | effectful (body : Dispatcher → Array Term → Fun)

/-- A function of the program, named by the module, name, and arity the
compiler gave it, which function values name. -/
public structure FunDef where
  module : String
  name : String
  arity : Nat
  entry : FunEntry
  /-- Whether its module exports it, in programs that list the exports of
  modules, which they do when they ask which functions a module exports.
  Exports the program does not translate do not return when called. -/
  exported : Bool := false

/-- The program's functions, sorted by their names. -/
public abbrev FunTable := List FunDef

end Lynx.Term

namespace Lynx.Result

/-- Embed a completed call in a resumable computation. -/
public def ofExcept (reply : Except Exception α) : Result α :=
  match reply with
  | .ok value => .ok value
  | .error exception => .error exception

attribute [coe] ofExcept

/-- Embeds `Except` calls where a `Result` is expected, as `ofExcept`. A function
that calls function values translates to `Except` or `Result` depending on its
group, and the translator embeds its calls with `ofExcept` when it returns `Except`.
Ascribing a call, as in `(f d x : Result Term)`, elaborates to the translator's
term in either case, so a postlude shared by both groups can state it once. -/
instance : Coe (Except Exception α) (Result α) := ⟨ofExcept⟩

/-- Extract a completed call using a kernel-checked purity proof. -/
public def toExcept (computation : Result α) (pure : IsPure computation) : Except Exception α :=
  match computation with
  | .ok value => .ok value
  | .error exception => .error exception
  | .get .. | .set .. | .schedule .. | .send .. | .receive .. | .request .. => False.elim pure

/-- Read-only evaluation agrees with pure extraction when there are no reads. -/
@[simp] public theorem toExceptRead_pure (computation : Result α) (env : Environment)
    (readOnly : IsReadOnly computation) (pure : IsPure computation) :
    toExceptRead computation env readOnly = toExcept computation pure := by
  cases computation <;> first | rfl | exact False.elim pure

/-- Embedding a completed pure call preserves its result, including exceptions. -/
@[simp] public theorem ofExcept_toExcept (computation : Result α) (pure : IsPure computation) :
    ofExcept (toExcept computation pure) = computation := by
  cases computation <;> first | rfl | exact False.elim pure

end Lynx.Result

namespace Lynx

/-- Compare table types in evaluation. -/
def TableType.beq : TableType → TableType → Bool
  | .set, .set | .bag, .bag | .duplicateBag, .duplicateBag => true
  | _, _ => false

instance : BEq TableType := ⟨TableType.beq⟩

instance : LawfulBEq TableType where
  eq_of_beq {first second} equal := by
    change TableType.beq first second = true at equal
    cases first <;> cases second <;> simp_all [TableType.beq]
  rfl {type} := by
    change TableType.beq type type = true
    cases type <;> simp [TableType.beq]

/-- Compare table accesses in evaluation. -/
def TableAccess.beq : TableAccess → TableAccess → Bool
  | .«public», .«public» | .«protected», .«protected» | .«private», .«private» => true
  | _, _ => false

instance : BEq TableAccess := ⟨TableAccess.beq⟩

instance : LawfulBEq TableAccess where
  eq_of_beq {first second} equal := by
    change TableAccess.beq first second = true at equal
    cases first <;> cases second <;> simp_all [TableAccess.beq]
  rfl {access} := by
    change TableAccess.beq access access = true
    cases access <;> simp [TableAccess.beq]

/-- Works around lean4lean's replay (digama0/lean4lean#69). lean4lean adds `Char.ofNat`
and `String.ofList` to the dependencies of the first declaration with a string literal
it meets, and replays those dependencies in name order, so another dependency with a
string literal can be added before them. lean4lean replays declarations in the order of
their names' hashes. The suffix gives this name a hash below 2^35, the lowest in the
environment, so it is replayed first and adds both before any declaration with a string
literal. Remove it once lean4lean is fixed. -/
theorem charOfNatFirst879528131 : String.ofList [Char.ofNat 0] = String.ofList [Char.ofNat 0] := rfl

end Lynx
