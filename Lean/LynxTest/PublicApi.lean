module

meta import Lean
public import Lynx.Runner
public import Lynx.Runner.Command
public import Lynx.Runner.Native
public import Lynx.Servers.Counterexample
public import Lynx
public import Lynx.Modules
public import Lynx.Servers.Client
public import Lynx.Servers.GenStatem
public import Lynx.Servers.Unbounded
public import Lynx.Servers.UnboundedStatem
public import Lynx.Equivariant.Servers
public import Lynx.Concurrent.Rename
public import Lynx.Concurrent.Equivariant
public import Lynx.Concurrent.Closure.Progress
public import Lynx.Runner.Equivariant

-- Keep constructor and table adapter signatures part of the API check.
private def bitstringConstructor : (bytes : ByteArray) → (lastBits : Fin 8) →
    Lynx.Term.Bitstring.Valid bytes lastBits → Lynx.Term :=
  fun bytes lastBits valid => Lynx.Term.bitstring bytes lastBits valid
private def referenceConstructor : List Nat → Lynx.Term := Lynx.Term.reference
private def makeRef : Lynx.Result := Erlang.erlang.«make_ref/0» (Lynx.Dispatcher.ofTable [] 0)

-- Bit-field proof interfaces are available through ordinary public imports.
private theorem decodeBigEndian (value width : Nat) :
    Lynx.Term.Bitstring.decodeInteger (Lynx.Term.Bitstring.integerBits value width false) false =
      value % 2 ^ width :=
  Lynx.Term.Bitstring.decodeInteger_integerBits value width

private theorem bitViewRoundTrip (bits : List Bool) :
    Lynx.Term.Bitstring.integerBits (Lynx.Term.Bitstring.decodeInteger bits false)
      bits.length false = bits :=
  Lynx.Term.Bitstring.integerBits_decodeInteger bits

private theorem matchBinaryBitwise (input size : Lynx.Term) (unit : Nat) :
    Lynx.Term.Bitstring.matchBinary input size unit =
      match input, size with
      | .bitstring bytes last _, .integer size =>
        let bits := Lynx.Term.Bitstring.toBits bytes last
        let width := size.toNat * unit
        if 0 ≤ size ∧ 1 ≤ unit ∧ unit ≤ 256 ∧ width ≤ bits.length then
          some (Lynx.Term.Bitstring.ofBits (bits.take width),
            Lynx.Term.Bitstring.ofBits (bits.drop width))
        else none
      | _, _ => none :=
  Lynx.Term.Bitstring.matchBinary_eq_bitwise input size unit

private theorem alignedBitView (bytes : ByteArray) :
    Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.toBits bytes 0) =
      .bitstring bytes 0 (Lynx.Term.Bitstring.valid_aligned bytes) :=
  Lynx.Term.Bitstring.ofBits_toBits_aligned bytes

private theorem appendBitwise (left right : Lynx.Term) :
    Lynx.Term.Bitstring.append left right =
      match left, right with
      | .bitstring a ab _, .bitstring b bb _ =>
        .ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.toBits a ab ++ Lynx.Term.Bitstring.toBits b bb))
      | _, _ => .error (.error (.atom "badarg")) :=
  Lynx.Term.Bitstring.append_eq_bitwise left right

private theorem utf8ConstructionRoundTrip (value : Nat) (tail : List Bool)
    (bounded : value ≤ 0x10ffff) (scalar : value < 0xd800 ∨ 0xdfff < value) :
    ∃ encoded : List Bool,
      Lynx.Term.Bitstring.utf8Segment (.integer value) =
        .ok (Lynx.Term.Bitstring.ofBits encoded) ∧
      encoded.length % 8 = 0 ∧
      Lynx.Term.Bitstring.matchUtf8 (Lynx.Term.Bitstring.ofBits (encoded ++ tail)) =
        some (.integer value, Lynx.Term.Bitstring.ofBits tail) :=
  Lynx.Term.Bitstring.matchUtf8_construct value tail bounded scalar

private theorem atomEquality (term : Lynx.Term) (name : String) :
    Lynx.Term.compareExact (Lynx.Term.fuel term (.atom name)) term (.atom name) = .eq ↔ term = .atom name :=
  Lynx.Term.compareExact_eq_atom term name

private theorem integerEquality (term : Lynx.Term) (value : Int) :
    Lynx.Term.compareExact (Lynx.Term.fuel term (.integer value)) term (.integer value) = .eq ↔
      term = .integer value :=
  Lynx.Term.compareExact_eq_integer term value

private theorem extractBigEndian (value fieldWidth tailWidth : Nat) :
    Lynx.Term.Bitstring.matchInteger
      (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits value (fieldWidth + tailWidth) false))
      (.integer fieldWidth) 1 false false =
        some (.integer (((value >>> tailWidth) % 2 ^ fieldWidth : Nat) : Int),
          Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits value tailWidth false)) :=
  Lynx.Term.Bitstring.matchInteger_big value fieldWidth tailWidth

private theorem extractLittleEndian (head tail : List UInt8) (width : Int)
    (exactWidth : head.length * 8 = width) :
    Lynx.Term.Bitstring.matchInteger
        (.bitstring ⟨(head ++ tail).toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer width) 1 false true =
      some (.integer ((head.foldr (fun b rest => b.toNat + 256 * rest) 0 : Nat) : Int),
        .bitstring ⟨tail.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) :=
  Lynx.Term.Bitstring.matchInteger_little_bytes head tail _ width exactWidth

private theorem binary64Encoding (value : Lynx.Term.FiniteFloat) :
    ∃ encoded : Nat,
      Lynx.Term.Bitstring.floatSegment (.float value) 64 false =
        .ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits encoded 64 false)) := by
  obtain ⟨encoded, built, _⟩ := Lynx.Term.Bitstring.floatSegment_fields value
  exact ⟨encoded, built⟩

-- Numeric float ordering is available without unfolding comparison internals.
private theorem floatOrdering (left right : Lynx.Term.FiniteFloat) :
    Lynx.Term.compare (Lynx.Term.fuel (.float left) (.float right)) (.float left) (.float right) =
      compareOfLessAndEq left.toRat right.toRat :=
  Lynx.Term.compare_floats left right

private theorem floatZeroEncoding (value : Lynx.Term.FiniteFloat) :
    value.toRat = 0 ↔ value.exponent.val = 0 ∧ value.fraction.val = 0 :=
  Lynx.Term.FiniteFloat.toRat_eq_zero value

-- Allocation equations remain usable through ordinary public imports.
private theorem makeRefEquation (env : Lynx.Environment) :
    makeRef env = (.ok (.reference (env.currentPid ++ [env.refCounter + 1])),
      { env with refCounter := env.refCounter + 1 }) := by
  simp [makeRef]

private theorem makeRefContinuationEquation (next : Lynx.Term → Lynx.Result α)
    (env : Lynx.Environment) :
    (makeRef >>= next) env = next (.reference (env.currentPid ++ [env.refCounter + 1]))
      { env with refCounter := env.refCounter + 1 } := by
  simp [makeRef]
example : Bool → String → String → Nat → Array Lynx.Term → Lynx.Term := Lynx.Term.function
example (entry : Lynx.Dispatcher → Array Lynx.Term → Array Lynx.Term → Lynx.Result) :
    Lynx.Term.FunTable := [{ module := "m", name := "f", arity := 0, entry := .effectful entry }]
example (entry : Lynx.Dispatcher → Array Lynx.Term → Array Lynx.Term →
    Except Lynx.Exception Lynx.Term) :
    Lynx.Term.FunTable := [{ module := "m", name := "f", arity := 0, entry := .apply entry }]
example (entry : Array Lynx.Term → Array Lynx.Term → Except Lynx.Exception Lynx.Term) :
    Lynx.Term.FunTable := [{ module := "m", name := "f", arity := 0, entry := .pure entry }]

example : Lynx.Term.FunTable → Nat → Lynx.Dispatcher := Lynx.Dispatcher.ofTable
example : Lynx.Dispatcher → Lynx.Term → Array Lynx.Term → Except Lynx.Exception Lynx.Term :=
  Lynx.Dispatcher.pure
example : Lynx.Dispatcher → Lynx.Term → Array Lynx.Term → Lynx.Result := Lynx.Dispatcher.call
example : Lynx.Result → Lynx.Environment → Lynx.Outcome Lynx.Term × Lynx.Environment :=
  Lynx.Result.run
example : Lynx.Result → Lynx.Outcome Lynx.Term := fun computation => Lynx.sequential computation
example : Lynx.Dispatcher → Lynx.Term → Lynx.Term → Lynx.Result := Erlang.erlang.«apply/2»
example : Lynx.Dispatcher → Lynx.Term → Lynx.Term → Except Lynx.Exception Lynx.Term :=
  Erlang.erlang.«apply/2»
example : (Lynx.Dispatcher → Lynx.Term → Except Lynx.Exception Lynx.Term) →
    Lynx.Term.FunTable → Nat → Lynx.Term → Except Lynx.Exception Lynx.Term := Lynx.apply
example : Lynx.Dispatcher → Lynx.Term → Lynx.Result := Erlang.erlang.«spawn/1»
example : Lynx.Term → (Lynx.Environment → Lynx.Term → Option β) →
    (Option β → Lynx.Result α) → Lynx.Result α :=
  Lynx.Result.receiveWith
example : Lynx.PID → Lynx.ScheduleChoice := Lynx.ScheduleChoice.timeout
example : Lynx.Result → Lynx.Environment → List Lynx.ScheduleChoice →
    Lynx.Outcome Lynx.Term × Lynx.Environment :=
  fun computation env choices => computation.run env choices

-- Concurrent laws hold for every run, and checking proves them.
example (computation : Lynx.Result) (depth : Nat)
    (checked : ∀ elapsed,
      Lynx.Concurrent.Kernel.check (Lynx.Outcome.isTrue ·.outcome) depth (.start {} computation elapsed) = true) :
    Lynx.concurrent computation (.ok Lynx.Term.true) :=
  Lynx.concurrent_of_check computation _ depth (.everyElapsed checked) fun _ => Lynx.Outcome.eq_of_isTrue

-- No run goes on forever.
example : WellFounded fun next first : Lynx.Concurrent.Kernel.Config Lynx.Term =>
    ∃ event, Lynx.Concurrent.Kernel.Step first event next :=
  Lynx.Concurrent.Kernel.Config.terminates

example : List Lynx.Term → Lynx.Term → List Lynx.Term := Lynx.Term.getMapKeys

example (a b : Int) :
    Erlang.erlang.«=:=/2» (.integer a) (.integer b) = .ok Lynx.Term.true ↔ a = b := by
  simp [Erlang.erlang.«=:=/2», Lynx.Term.true, Lynx.Term.false]

example (a b : String) :
    Erlang.erlang.«=:=/2» (.atom a) (.atom b) = .ok Lynx.Term.true ↔ a = b := by
  simp [Erlang.erlang.«=:=/2», Lynx.Term.true, Lynx.Term.false]

example (keys : List Lynx.Term) (input : Lynx.Term)
    (nonempty : Lynx.Term.getMapKeys keys input ≠ []) :
    (Lynx.Term.getMapKeys keys input).length = keys.length :=
  Lynx.Term.getMapKeys_arity keys input nonempty

-- Conversion cancellation works through ordinary public imports without unfolding.
example (computation : Lynx.Result α) (pure : Lynx.Result.IsPure computation) :
    Lynx.Result.ofExcept (Lynx.Result.toExcept computation pure) = computation := by
  simp

-- Ascribing a call to `Result` elaborates to the translator's term whether the
-- callee returns `Except` or `Result`, so postludes shared by groups that
-- translate it differently can state it once.
example (call : Except Lynx.Exception Lynx.Term) (next : Lynx.Term → Lynx.Result) :
    (do let value ← (call : Lynx.Result); next value) =
      (do let value ← Lynx.Result.ofExcept call; next value) := by
  with_reducible rfl

example (call : Lynx.Result) (next : Lynx.Term → Lynx.Result) :
    (do let value ← (call : Lynx.Result); next value) = (do let value ← call; next value) := by
  with_reducible rfl

example (call : Except Lynx.Exception Lynx.Term) (value : Lynx.Term) :
    (call : Lynx.Result) = .ok value ↔ call = .ok value := by
  simp

-- Table entries apply through the dispatcher, consuming depth unless pure.
-- A sorted table finds the entry at each index, and the kernel decides its order.
private def dispatchTable : Lynx.Term.FunTable :=
  [⟨"a", "f", 1, .pure fun _ _ => .ok .nil, false⟩, ⟨"b", "f", 1, .pure fun _ _ => .ok .nil, false⟩,
    ⟨"a", "f", 2, .pure fun _ _ => .ok .nil, false⟩]

example : Lynx.Dispatcher.find dispatchTable "a" "f" 2 = some (.pure fun _ _ => .ok .nil) :=
  Lynx.Dispatcher.find_of_sorted (index := 2) (by decide +kernel) rfl

example (table : Lynx.Term.FunTable) (external : Bool) (depth arity : Nat) (module name : String)
    (captures arguments : Array Lynx.Term) (body : Array Lynx.Term → Lynx.Term.PureFun)
    (entry : Lynx.Dispatcher.find table module name arity = some (.pure body)) (size : arguments.size = arity) :
    (Lynx.Dispatcher.ofTable table depth).pure (.function external module name arity captures) arguments =
      body captures arguments :=
  Lynx.Dispatcher.pure_pure entry size

example (table : Lynx.Term.FunTable) (external : Bool) (depth arity : Nat) (module name : String)
    (captures arguments : Array Lynx.Term)
    (body : Lynx.Dispatcher → Array Lynx.Term → Lynx.Term.PureFun)
    (entry : Lynx.Dispatcher.find table module name arity = some (.apply body)) (size : arguments.size = arity) :
    (Lynx.Dispatcher.ofTable table (depth + 1)).pure (.function external module name arity captures) arguments =
      body (Lynx.Dispatcher.ofTable table depth) captures arguments :=
  Lynx.Dispatcher.pure_apply entry size

example (table : Lynx.Term.FunTable) (external : Bool) (depth arity : Nat) (module name : String)
    (captures arguments : Array Lynx.Term)
    (body : Lynx.Dispatcher → Array Lynx.Term → Lynx.Term.Fun)
    (entry : Lynx.Dispatcher.find table module name arity = some (.effectful body)) (size : arguments.size = arity) :
    (Lynx.Dispatcher.ofTable table (depth + 1)).call (.function external module name arity captures) arguments =
      body (Lynx.Dispatcher.ofTable table depth) captures arguments :=
  Lynx.Dispatcher.call_effectful entry size

example (computation : Lynx.Result α) :
    (do let value ← computation; pure value) = computation := by
  simp

-- Ordinary guard evaluation supports environment reads without process effects.
example (dispatcher : Lynx.Dispatcher) (env : Lynx.Environment) :
    Lynx.Result.toExceptRead (Erlang.erlang.«self/0» dispatcher) env
        (Erlang.erlang.self_readOnly dispatcher) =
      .ok (.pid env.currentPid) := by rfl

example (computation : Lynx.Result α) (next : α → Lynx.Result β)
    (handler : Lynx.Exception → Lynx.Result β) (pure : Lynx.Result.IsPure computation)
    (nextPure : ∀ value, Lynx.Result.IsPure (next value))
    (handlerPure : ∀ exception, Lynx.Result.IsPure (handler exception)) :
    Lynx.Result.IsPure (Lynx.Result.tryWith computation next handler) := by simp [*]

meta section

/-! Snapshot of public types and executable declarations available through `Lynx`,
the Erlang runtime modules, and the runner command, and how many declarations of
the concurrency model are public only for the kernel.
Inspect the exporting environment across every Lynx and Erlang module, so internal helpers
cannot escape the check by living in a module omitted from a contributor list.
Proofs, generated declarations, and meta elaborator code are not snapshotted. -/

namespace LynxTest.PublicApi
open Lean Elab Command

private def expectedDeclarations : Array String := #[
  "Lynx.Concurrent.Allowed",
  "Lynx.Concurrent.Allowed.instCoeFun",
  "Lynx.Concurrent.Allowed.iterates",
  "Lynx.Concurrent.Allowed.mk",
  "Lynx.Concurrent.Allowed.ofRecords",
  "Lynx.Concurrent.Allowed.receives",
  "Lynx.Concurrent.Allowed.records",
  "Lynx.Concurrent.Allowed.withoutSystem",
  "Lynx.Concurrent.Always.CallReplied",
  "Lynx.Concurrent.Always.Causal",
  "Lynx.Concurrent.Always.Client.CarriedOnly",
  "Lynx.Concurrent.Always.Client.Carries",
  "Lynx.Concurrent.Always.Client.Keeps",
  "Lynx.Concurrent.Always.Client.TurnReturn",
  "Lynx.Concurrent.Always.ClientPart",
  "Lynx.Concurrent.Always.ClientPart.carries",
  "Lynx.Concurrent.Always.ClientPart.invariant",
  "Lynx.Concurrent.Always.ClientPart.mk",
  "Lynx.Concurrent.Always.ClientPart.sends",
  "Lynx.Concurrent.Always.Counted",
  "Lynx.Concurrent.Always.Guarantee",
  "Lynx.Concurrent.Always.Guarantee.Holds",
  "Lynx.Concurrent.Always.Guarantee.Valid",
  "Lynx.Concurrent.Always.Guarantee.holds",
  "Lynx.Concurrent.Always.Guarantee.iterates",
  "Lynx.Concurrent.Always.Guarantee.mk",
  "Lynx.Concurrent.Always.Guarantee.ofParts",
  "Lynx.Concurrent.Always.Guarantee.ofRoles",
  "Lynx.Concurrent.Always.Guarantee.ofSends",
  "Lynx.Concurrent.Always.Guarantee.roleParts",
  "Lynx.Concurrent.Always.Injected",
  "Lynx.Concurrent.Always.IsCall",
  "Lynx.Concurrent.Always.IsCast",
  "Lynx.Concurrent.Always.Occurs",
  "Lynx.Concurrent.Always.Part",
  "Lynx.Concurrent.Always.Part.carries",
  "Lynx.Concurrent.Always.Part.client",
  "Lynx.Concurrent.Always.Part.iterates",
  "Lynx.Concurrent.Always.Part.mk",
  "Lynx.Concurrent.Always.Part.sends",
  "Lynx.Concurrent.Always.Part.server",
  "Lynx.Concurrent.Always.Quietly",
  "Lynx.Concurrent.Always.ReceivedIn",
  "Lynx.Concurrent.Always.ReplyEvent",
  "Lynx.Concurrent.Always.ReplyOk",
  "Lynx.Concurrent.Always.Returns",
  "Lynx.Concurrent.Always.RolesKeep",
  "Lynx.Concurrent.Always.RuntimeMade",
  "Lynx.Concurrent.Always.RuntimeOnly",
  "Lynx.Concurrent.Always.SendEvent",
  "Lynx.Concurrent.Always.Sends",
  "Lynx.Concurrent.Always.Sent",
  "Lynx.Concurrent.Always.SentIn",
  "Lynx.Concurrent.Always.Server.CallOnly",
  "Lynx.Concurrent.Always.Server.CallReturn",
  "Lynx.Concurrent.Always.Server.Delivers",
  "Lynx.Concurrent.Always.Server.InfoReturn",
  "Lynx.Concurrent.Always.Server.InitReturn",
  "Lynx.Concurrent.Always.Server.Keeps",
  "Lynx.Concurrent.Always.ServerPart",
  "Lynx.Concurrent.Always.ServerPart.invariant",
  "Lynx.Concurrent.Always.ServerPart.mk",
  "Lynx.Concurrent.Always.ServerPart.sends",
  "Lynx.Concurrent.Always.ServersKeep",
  "Lynx.Concurrent.Always.Throwing",
  "Lynx.Concurrent.Always.Traced",
  "Lynx.Concurrent.Always.Undelivering",
  "Lynx.Concurrent.Always.carriesState",
  "Lynx.Concurrent.Always.deliveredCount",
  "Lynx.Concurrent.Always.ownAfter",
  "Lynx.Concurrent.Always.ownHistory",
  "Lynx.Concurrent.Always.quietEvent",
  "Lynx.Concurrent.Always.receivedCount",
  "Lynx.Concurrent.Always.rolePids",
  "Lynx.Concurrent.Always.sendsMessage",
  "Lynx.Concurrent.Ends",
  "Lynx.Concurrent.Entry",
  "Lynx.Concurrent.Entry.mk",
  "Lynx.Concurrent.Entry.signal",
  "Lynx.Concurrent.Entry.source",
  "Lynx.Concurrent.Equivariant.Holds",
  "Lynx.Concurrent.Equivariant.HoldsAll",
  "Lynx.Concurrent.Equivariant.Rel",
  "Lynx.Concurrent.Equivariant.Renames",
  "Lynx.Concurrent.Equivariant.Renames.mk",
  "Lynx.Concurrent.Equivariant.Renames.rename",
  "Lynx.Concurrent.Equivariant.TRel",
  "Lynx.Concurrent.Equivariant.XRel",
  "Lynx.Concurrent.Equivariant.instRenamesBool",
  "Lynx.Concurrent.Equivariant.instRenamesByteArray",
  "Lynx.Concurrent.Equivariant.instRenamesEmpty",
  "Lynx.Concurrent.Equivariant.instRenamesExceptException",
  "Lynx.Concurrent.Equivariant.instRenamesException",
  "Lynx.Concurrent.Equivariant.instRenamesFiniteFloat",
  "Lynx.Concurrent.Equivariant.instRenamesInt",
  "Lynx.Concurrent.Equivariant.instRenamesListProdTerm",
  "Lynx.Concurrent.Equivariant.instRenamesListTerm",
  "Lynx.Concurrent.Equivariant.instRenamesListUInt8",
  "Lynx.Concurrent.Equivariant.instRenamesListUInt8_1",
  "Lynx.Concurrent.Equivariant.instRenamesNat",
  "Lynx.Concurrent.Equivariant.instRenamesOption",
  "Lynx.Concurrent.Equivariant.instRenamesOptionTableAccess",
  "Lynx.Concurrent.Equivariant.instRenamesProd",
  "Lynx.Concurrent.Equivariant.instRenamesReceiveTimeout",
  "Lynx.Concurrent.Equivariant.instRenamesSender",
  "Lynx.Concurrent.Equivariant.instRenamesSum",
  "Lynx.Concurrent.Equivariant.instRenamesTableAccess",
  "Lynx.Concurrent.Equivariant.instRenamesTableType",
  "Lynx.Concurrent.Equivariant.instRenamesTerm",
  "Lynx.Concurrent.Equivariant.instRenamesUInt8",
  "Lynx.Concurrent.Equivariant.instRenamesUnit",
  "Lynx.Concurrent.Equivariant.renameArray",
  "Lynx.Concurrent.Equivariant.rex",
  "Lynx.Concurrent.Event",
  "Lynx.Concurrent.Event.Delivers",
  "Lynx.Concurrent.Event.commit",
  "Lynx.Concurrent.Event.delivering",
  "Lynx.Concurrent.Event.exit",
  "Lynx.Concurrent.Event.fire",
  "Lynx.Concurrent.Event.handle",
  "Lynx.Concurrent.Event.internal",
  "Lynx.Concurrent.Event.monitorSend",
  "Lynx.Concurrent.Event.own",
  "Lynx.Concurrent.Event.phase",
  "Lynx.Concurrent.Event.receive",
  "Lynx.Concurrent.Event.receiving",
  "Lynx.Concurrent.Event.request",
  "Lynx.Concurrent.Event.send",
  "Lynx.Concurrent.Event.spawn",
  "Lynx.Concurrent.Event.timeout",
  "Lynx.Concurrent.Event.unpark",
  "Lynx.Concurrent.Invariably.ClientsPublish",
  "Lynx.Concurrent.Invariably.Server.CallOnly",
  "Lynx.Concurrent.Invariably.Server.CallReturn",
  "Lynx.Concurrent.Invariably.Server.Carries",
  "Lynx.Concurrent.Invariably.Server.Delivers",
  "Lynx.Concurrent.Invariably.Server.InfoReturn",
  "Lynx.Concurrent.Invariably.Server.InitReturn",
  "Lynx.Concurrent.Invariably.Server.Keeps",
  "Lynx.Concurrent.Invariably.ServersKeep",
  "Lynx.Concurrent.Invariably.Stronger",
  "Lynx.Concurrent.Invariably.serversAllowed",
  "Lynx.Concurrent.Invariably.serversCarry",
  "Lynx.Concurrent.Invariably.serversOk",
  "Lynx.Concurrent.Signal",
  "Lynx.Concurrent.Signal.aliasMessage",
  "Lynx.Concurrent.Signal.down",
  "Lynx.Concurrent.Signal.exit",
  "Lynx.Concurrent.Signal.flush",
  "Lynx.Concurrent.Signal.isAlive",
  "Lynx.Concurrent.Signal.link",
  "Lynx.Concurrent.Signal.message",
  "Lynx.Concurrent.Signal.monitor",
  "Lynx.Concurrent.Signal.reply",
  "Lynx.Concurrent.Signal.unlink",
  "Lynx.Concurrent.Signal.unlinkAck",
  "Lynx.Concurrent.Table.transfer",
  "Lynx.Concurrent.Trace",
  "Lynx.Dispatcher.Equivariant",
  "Lynx.Equivariance.Builtins.instRenamesSplitOptions",
  "Lynx.Request.defers",
  "Lynx.Request.isPersistentAwait",
  "Lynx.Request.messages",
  "Lynx.Request.replies",
  "Lynx.Request.stagedReply",
  "Lynx.Request.states",
  "Lynx.Result.Childless",
  "Lynx.Result.Publishes",
  "Lynx.Result.Yields",
  "Lynx.Result.run",
  "Lynx.Runner.serve",
  "Lynx.Sender.of",
  "Lynx.Servers.Client.Callbacks",
  "Lynx.Servers.Client.Callbacks.Equivariant",
  "Lynx.Servers.Client.Callbacks.mk",
  "Lynx.Servers.Client.Callbacks.«init/2»",
  "Lynx.Servers.Client.Callbacks.«turn/1»",
  "Lynx.Servers.Client.choices",
  "Lynx.Servers.Client.choices.available",
  "Lynx.Servers.Client.choose",
  "Lynx.Servers.Client.domainOf",
  "Lynx.Servers.Client.domainOf.elements",
  "Lynx.Servers.Client.domainOf.integers",
  "Lynx.Servers.Client.done",
  "Lynx.Servers.Client.emptyError",
  "Lynx.Servers.Client.exit",
  "Lynx.Servers.Client.init",
  "Lynx.Servers.Client.loop",
  "Lynx.Servers.Client.loopForever",
  "Lynx.Servers.Client.run",
  "Lynx.Servers.Client.takeTurn",
  "Lynx.Servers.Client.turn",
  "Lynx.Servers.Client.update",
  "Lynx.Servers.GenServer.Acks",
  "Lynx.Servers.GenServer.Action",
  "Lynx.Servers.GenServer.Action.continue",
  "Lynx.Servers.GenServer.Action.infinity",
  "Lynx.Servers.GenServer.Action.message",
  "Lynx.Servers.GenServer.Action.ofTerm",
  "Lynx.Servers.GenServer.Action.rename",
  "Lynx.Servers.GenServer.Action.timeout",
  "Lynx.Servers.GenServer.Action.toTerm",
  "Lynx.Servers.GenServer.ActionDelivers",
  "Lynx.Servers.GenServer.Answer",
  "Lynx.Servers.GenServer.Answer.down",
  "Lynx.Servers.GenServer.Answer.rename",
  "Lynx.Servers.GenServer.Answer.reply",
  "Lynx.Servers.GenServer.Asked",
  "Lynx.Servers.GenServer.CallTag",
  "Lynx.Servers.GenServer.Callbacks",
  "Lynx.Servers.GenServer.Callbacks.Equivariant",
  "Lynx.Servers.GenServer.Callbacks.collector",
  "Lynx.Servers.GenServer.Callbacks.histories",
  "Lynx.Servers.GenServer.Callbacks.invariant",
  "Lynx.Servers.GenServer.Callbacks.mk",
  "Lynx.Servers.GenServer.Callbacks.publishes",
  "Lynx.Servers.GenServer.Callbacks.recurs",
  "Lynx.Servers.GenServer.Callbacks.settles",
  "Lynx.Servers.GenServer.Callbacks.«handle_call/3»",
  "Lynx.Servers.GenServer.Callbacks.«handle_cast/2»",
  "Lynx.Servers.GenServer.Callbacks.«handle_continue/2»",
  "Lynx.Servers.GenServer.Callbacks.«handle_info/2»",
  "Lynx.Servers.GenServer.Callbacks.«init/1»",
  "Lynx.Servers.GenServer.Callbacks.«terminate/2»",
  "Lynx.Servers.GenServer.Collector",
  "Lynx.Servers.GenServer.Collector.Equivariant",
  "Lynx.Servers.GenServer.Collector.argument",
  "Lynx.Servers.GenServer.Collector.mk",
  "Lynx.Servers.GenServer.Collector.«collect/2»",
  "Lynx.Servers.GenServer.Collector.«init/1»",
  "Lynx.Servers.GenServer.Server",
  "Lynx.Servers.GenServer.Server.callbacks",
  "Lynx.Servers.GenServer.Server.mk",
  "Lynx.Servers.GenServer.Server.module",
  "Lynx.Servers.GenServer.Server.parent",
  "Lynx.Servers.GenServer.Server.rename",
  "Lynx.Servers.GenServer.Server.self",
  "Lynx.Servers.GenServer.Server.state",
  "Lynx.Servers.GenServer.Started",
  "Lynx.Servers.GenServer.Started.ack",
  "Lynx.Servers.GenServer.Started.down",
  "Lynx.Servers.GenServer.Started.nack",
  "Lynx.Servers.GenServer.Started.rename",
  "Lynx.Servers.GenServer.absolute",
  "Lynx.Servers.GenServer.act",
  "Lynx.Servers.GenServer.action",
  "Lynx.Servers.GenServer.action.absoluteTimer",
  "Lynx.Servers.GenServer.action.listify",
  "Lynx.Servers.GenServer.ancestors",
  "Lynx.Servers.GenServer.answer",
  "Lynx.Servers.GenServer.awaitDown",
  "Lynx.Servers.GenServer.callAnswer",
  "Lynx.Servers.GenServer.callCaught",
  "Lynx.Servers.GenServer.callback",
  "Lynx.Servers.GenServer.called",
  "Lynx.Servers.GenServer.cast",
  "Lynx.Servers.GenServer.castEvent",
  "Lynx.Servers.GenServer.caught",
  "Lynx.Servers.GenServer.checked",
  "Lynx.Servers.GenServer.collect",
  "Lynx.Servers.GenServer.collectFresh",
  "Lynx.Servers.GenServer.conjoin",
  "Lynx.Servers.GenServer.depth",
  "Lynx.Servers.GenServer.doCall",
  "Lynx.Servers.GenServer.doCall.awaitReply",
  "Lynx.Servers.GenServer.doCall.awaitReplyFor",
  "Lynx.Servers.GenServer.doForProc",
  "Lynx.Servers.GenServer.elixirCall",
  "Lynx.Servers.GenServer.flushExit",
  "Lynx.Servers.GenServer.genCall",
  "Lynx.Servers.GenServer.genCall.callProcess",
  "Lynx.Servers.GenServer.handle",
  "Lynx.Servers.GenServer.handleCall",
  "Lynx.Servers.GenServer.handleCast",
  "Lynx.Servers.GenServer.handleContinue",
  "Lynx.Servers.GenServer.historyOf",
  "Lynx.Servers.GenServer.holds",
  "Lynx.Servers.GenServer.info",
  "Lynx.Servers.GenServer.initialCall",
  "Lynx.Servers.GenServer.initialHistory",
  "Lynx.Servers.GenServer.initialized",
  "Lynx.Servers.GenServer.instRenamesAction",
  "Lynx.Servers.GenServer.instRenamesAnswer",
  "Lynx.Servers.GenServer.instRenamesStarted",
  "Lynx.Servers.GenServer.iterating",
  "Lynx.Servers.GenServer.list",
  "Lynx.Servers.GenServer.observed",
  "Lynx.Servers.GenServer.procStop",
  "Lynx.Servers.GenServer.procStop.stopWith",
  "Lynx.Servers.GenServer.received",
  "Lynx.Servers.GenServer.replied",
  "Lynx.Servers.GenServer.reply",
  "Lynx.Servers.GenServer.respond",
  "Lynx.Servers.GenServer.respond.respondAlias",
  "Lynx.Servers.GenServer.respondRecorded",
  "Lynx.Servers.GenServer.run",
  "Lynx.Servers.GenServer.serve",
  "Lynx.Servers.GenServer.server",
  "Lynx.Servers.GenServer.server.initializing",
  "Lynx.Servers.GenServer.serverRecord",
  "Lynx.Servers.GenServer.start",
  "Lynx.Servers.GenServer.start.spawned",
  "Lynx.Servers.GenServer.start.spawning",
  "Lynx.Servers.GenServer.terminate",
  "Lynx.Servers.GenServer.terminate.callTerminate",
  "Lynx.Servers.GenServer.timer",
  "Lynx.Servers.GenServer.turn",
  "Lynx.Servers.GenServer.verdicts",
  "Lynx.Servers.GenStatem.ActionsOk",
  "Lynx.Servers.GenStatem.ActiveTimer",
  "Lynx.Servers.GenStatem.ActiveTimer.isZero",
  "Lynx.Servers.GenStatem.ActiveTimer.kind",
  "Lynx.Servers.GenStatem.ActiveTimer.message",
  "Lynx.Servers.GenStatem.ActiveTimer.mk",
  "Lynx.Servers.GenStatem.ActiveTimer.ofTerm",
  "Lynx.Servers.GenStatem.ActiveTimer.ref",
  "Lynx.Servers.GenStatem.ActiveTimer.rename",
  "Lynx.Servers.GenStatem.ActiveTimer.toTerm",
  "Lynx.Servers.GenStatem.CallbackMode",
  "Lynx.Servers.GenStatem.CallbackMode.handleEventFunction",
  "Lynx.Servers.GenStatem.CallbackMode.improper",
  "Lynx.Servers.GenStatem.CallbackMode.invalid",
  "Lynx.Servers.GenStatem.CallbackMode.stateFunctions",
  "Lynx.Servers.GenStatem.CallbackModeReturn",
  "Lynx.Servers.GenStatem.Callbacks",
  "Lynx.Servers.GenStatem.Callbacks.Equivariant",
  "Lynx.Servers.GenStatem.Callbacks.collector",
  "Lynx.Servers.GenStatem.Callbacks.hasFormatStatus",
  "Lynx.Servers.GenStatem.Callbacks.histories",
  "Lynx.Servers.GenStatem.Callbacks.instrumentation",
  "Lynx.Servers.GenStatem.Callbacks.invariant",
  "Lynx.Servers.GenStatem.Callbacks.mk",
  "Lynx.Servers.GenStatem.Callbacks.publishes",
  "Lynx.Servers.GenStatem.Callbacks.recurs",
  "Lynx.Servers.GenStatem.Callbacks.settles",
  "Lynx.Servers.GenStatem.Callbacks.«callback_mode/0»",
  "Lynx.Servers.GenStatem.Callbacks.«handle_event/4»",
  "Lynx.Servers.GenStatem.Callbacks.«init/1»",
  "Lynx.Servers.GenStatem.Callbacks.«terminate/3»",
  "Lynx.Servers.GenStatem.Carries",
  "Lynx.Servers.GenStatem.EnterReturn",
  "Lynx.Servers.GenStatem.Event",
  "Lynx.Servers.GenStatem.Event.content",
  "Lynx.Servers.GenStatem.Event.mk",
  "Lynx.Servers.GenStatem.Event.ofTerm",
  "Lynx.Servers.GenStatem.Event.rename",
  "Lynx.Servers.GenStatem.Event.sender",
  "Lynx.Servers.GenStatem.Event.toTerm",
  "Lynx.Servers.GenStatem.Event.type",
  "Lynx.Servers.GenStatem.EventReturn",
  "Lynx.Servers.GenStatem.ExternalEvent",
  "Lynx.Servers.GenStatem.InitReturn",
  "Lynx.Servers.GenStatem.Keeps",
  "Lynx.Servers.GenStatem.Phase",
  "Lynx.Servers.GenStatem.Phase.entering",
  "Lynx.Servers.GenStatem.Phase.ofTerm",
  "Lynx.Servers.GenStatem.Phase.ready",
  "Lynx.Servers.GenStatem.Phase.rename",
  "Lynx.Servers.GenStatem.Phase.toTerm",
  "Lynx.Servers.GenStatem.PhaseOk",
  "Lynx.Servers.GenStatem.RepliesOk",
  "Lynx.Servers.GenStatem.ReplyActionsOk",
  "Lynx.Servers.GenStatem.Server",
  "Lynx.Servers.GenStatem.Server.callbacks",
  "Lynx.Servers.GenStatem.Server.mk",
  "Lynx.Servers.GenStatem.Server.module",
  "Lynx.Servers.GenStatem.Server.parent",
  "Lynx.Servers.GenStatem.Server.rename",
  "Lynx.Servers.GenStatem.Server.self",
  "Lynx.Servers.GenStatem.Server.stateEnter",
  "Lynx.Servers.GenStatem.Spec",
  "Lynx.Servers.GenStatem.Spec.argument",
  "Lynx.Servers.GenStatem.Spec.callbacks",
  "Lynx.Servers.GenStatem.Spec.mk",
  "Lynx.Servers.GenStatem.Spec.module",
  "Lynx.Servers.GenStatem.Spec.name",
  "Lynx.Servers.GenStatem.TimeoutAction",
  "Lynx.Servers.GenStatem.TimeoutAction.kind",
  "Lynx.Servers.GenStatem.TimeoutAction.mk",
  "Lynx.Servers.GenStatem.TimeoutAction.ofTerm",
  "Lynx.Servers.GenStatem.TimeoutAction.rename",
  "Lynx.Servers.GenStatem.TimeoutAction.spec",
  "Lynx.Servers.GenStatem.TimeoutAction.toTerm",
  "Lynx.Servers.GenStatem.TimeoutActionOk",
  "Lynx.Servers.GenStatem.TimeoutSpec",
  "Lynx.Servers.GenStatem.TimeoutSpec.absolute",
  "Lynx.Servers.GenStatem.TimeoutSpec.cancel",
  "Lynx.Servers.GenStatem.TimeoutSpec.relative",
  "Lynx.Servers.GenStatem.TimeoutSpec.rename",
  "Lynx.Servers.GenStatem.TimeoutSpec.update",
  "Lynx.Servers.GenStatem.TimerOk",
  "Lynx.Servers.GenStatem.ZeroEntry",
  "Lynx.Servers.GenStatem.ZeroEntry.kind",
  "Lynx.Servers.GenStatem.ZeroEntry.mk",
  "Lynx.Servers.GenStatem.ZeroEntry.ofTerm",
  "Lynx.Servers.GenStatem.ZeroEntry.ref",
  "Lynx.Servers.GenStatem.ZeroEntry.rename",
  "Lynx.Servers.GenStatem.ZeroEntry.toTerm",
  "Lynx.Servers.GenStatem.act",
  "Lynx.Servers.GenStatem.actT0q",
  "Lynx.Servers.GenStatem.answer",
  "Lynx.Servers.GenStatem.appendProper",
  "Lynx.Servers.GenStatem.applyTimeouts",
  "Lynx.Servers.GenStatem.callHandleEvent",
  "Lynx.Servers.GenStatem.callTimeout",
  "Lynx.Servers.GenStatem.callbackResult",
  "Lynx.Servers.GenStatem.cancelActive",
  "Lynx.Servers.GenStatem.cancelKind",
  "Lynx.Servers.GenStatem.containsRef",
  "Lynx.Servers.GenStatem.decodeList",
  "Lynx.Servers.GenStatem.doForProc",
  "Lynx.Servers.GenStatem.encodeList",
  "Lynx.Servers.GenStatem.enter",
  "Lynx.Servers.GenStatem.exactEq",
  "Lynx.Servers.GenStatem.findTimer",
  "Lynx.Servers.GenStatem.finishTransition",
  "Lynx.Servers.GenStatem.handleMessage",
  "Lynx.Servers.GenStatem.hasFormatStatus",
  "Lynx.Servers.GenStatem.historyEvent",
  "Lynx.Servers.GenStatem.holds",
  "Lynx.Servers.GenStatem.initialized",
  "Lynx.Servers.GenStatem.instRenamesActiveTimer",
  "Lynx.Servers.GenStatem.instRenamesCallbackMode",
  "Lynx.Servers.GenStatem.instRenamesEvent",
  "Lynx.Servers.GenStatem.instRenamesListActiveTimer",
  "Lynx.Servers.GenStatem.instRenamesListEvent",
  "Lynx.Servers.GenStatem.instRenamesListTimeoutAction",
  "Lynx.Servers.GenStatem.instRenamesListZeroEntry",
  "Lynx.Servers.GenStatem.instRenamesPhase",
  "Lynx.Servers.GenStatem.instRenamesTimeoutAction",
  "Lynx.Servers.GenStatem.instRenamesTimeoutSpec",
  "Lynx.Servers.GenStatem.instRenamesZeroEntry",
  "Lynx.Servers.GenStatem.isEventType",
  "Lynx.Servers.GenStatem.isFrom",
  "Lynx.Servers.GenStatem.isTimeoutEventType",
  "Lynx.Servers.GenStatem.iterating",
  "Lynx.Servers.GenStatem.listify",
  "Lynx.Servers.GenStatem.parseCallbackMode",
  "Lynx.Servers.GenStatem.parseCallbackMode.go",
  "Lynx.Servers.GenStatem.parseTimeoutAction",
  "Lynx.Servers.GenStatem.processActions",
  "Lynx.Servers.GenStatem.receiveMessage",
  "Lynx.Servers.GenStatem.refOfTerm",
  "Lynx.Servers.GenStatem.registerTimer",
  "Lynx.Servers.GenStatem.removeRef",
  "Lynx.Servers.GenStatem.removeTimer",
  "Lynx.Servers.GenStatem.removeZeroRef",
  "Lynx.Servers.GenStatem.replyActions",
  "Lynx.Servers.GenStatem.replyThenTerminate",
  "Lynx.Servers.GenStatem.replyThenTerminate.sendReplies",
  "Lynx.Servers.GenStatem.seenContains",
  "Lynx.Servers.GenStatem.senderOfTerm",
  "Lynx.Servers.GenStatem.senderToTerm",
  "Lynx.Servers.GenStatem.serve",
  "Lynx.Servers.GenStatem.server",
  "Lynx.Servers.GenStatem.server.initializing",
  "Lynx.Servers.GenStatem.start",
  "Lynx.Servers.GenStatem.start.spawned",
  "Lynx.Servers.GenStatem.start.spawning",
  "Lynx.Servers.GenStatem.startWithOptions",
  "Lynx.Servers.GenStatem.statemCallCaught",
  "Lynx.Servers.GenStatem.terminate",
  "Lynx.Servers.GenStatem.terminate.callTerminate",
  "Lynx.Servers.GenStatem.terminate.finish",
  "Lynx.Servers.GenStatem.turn",
  "Lynx.Servers.GenStatem.updateTimerMessage",
  "Lynx.Servers.Member",
  "Lynx.Servers.Member.Fixed",
  "Lynx.Servers.Member.configure",
  "Lynx.Servers.Member.genServer",
  "Lynx.Servers.Member.genStatem",
  "Lynx.Servers.Member.name",
  "Lynx.Servers.MemberInvariant",
  "Lynx.Servers.MemberInvariant.genServer",
  "Lynx.Servers.MemberInvariant.genStatem",
  "Lynx.Servers.MemberInvariant.invariant",
  "Lynx.Servers.MemberKeep",
  "Lynx.Servers.MemberKeeps",
  "Lynx.Servers.MembersKeep",
  "Lynx.Servers.Role",
  "Lynx.Servers.Role.Fixed",
  "Lynx.Servers.Role.argument",
  "Lynx.Servers.Role.callbacks",
  "Lynx.Servers.Role.mk",
  "Lynx.Servers.Role.name",
  "Lynx.Servers.RootChildren",
  "Lynx.Servers.Server",
  "Lynx.Servers.Server.Fixed",
  "Lynx.Servers.Server.argument",
  "Lynx.Servers.Server.callbacks",
  "Lynx.Servers.Server.mk",
  "Lynx.Servers.Server.module",
  "Lynx.Servers.Server.name",
  "Lynx.Servers.always",
  "Lynx.Servers.carriedEntries",
  "Lynx.Servers.carriedStates",
  "Lynx.Servers.clientCarried",
  "Lynx.Servers.clientEntry",
  "Lynx.Servers.clientPids",
  "Lynx.Servers.clientState",
  "Lynx.Servers.clientsOf",
  "Lynx.Servers.concurrent",
  "Lynx.Servers.count",
  "Lynx.Servers.done",
  "Lynx.Servers.ended",
  "Lynx.Servers.entryOf",
  "Lynx.Servers.finalState",
  "Lynx.Servers.findBrokenAlways",
  "Lynx.Servers.findBrokenInvariant",
  "Lynx.Servers.holdsAlways",
  "Lynx.Servers.holdsExcept",
  "Lynx.Servers.holdsResult",
  "Lynx.Servers.idle",
  "Lynx.Servers.invariably",
  "Lynx.Servers.left",
  "Lynx.Servers.meets",
  "Lynx.Servers.membersAllowed",
  "Lynx.Servers.membersCarry",
  "Lynx.Servers.pidList",
  "Lynx.Servers.progresses",
  "Lynx.Servers.progressing",
  "Lynx.Servers.publishedOf",
  "Lynx.Servers.reachable",
  "Lynx.Servers.recurs",
  "Lynx.Servers.reportProgress",
  "Lynx.Servers.roleGroups",
  "Lynx.Servers.roleStates",
  "Lynx.Servers.root",
  "Lynx.Servers.rootOf",
  "Lynx.Servers.safe",
  "Lynx.Servers.safely",
  "Lynx.Servers.serverCarried",
  "Lynx.Servers.serverPids",
  "Lynx.Servers.settled",
  "Lynx.Servers.settles",
  "Lynx.Servers.settling",
  "Lynx.Servers.spawnRole",
  "Lynx.Servers.spawnRoles",
  "Lynx.Servers.startMembers",
  "Lynx.Servers.startServers",
  "Lynx.Servers.stateEntries",
  "Lynx.Servers.statesOf",
  "Lynx.Servers.verdict",
  "Lynx.Term.FunEntry.Equivariant",
  "Lynx.Term.FunTable.Equivariant",
  "Lynx.Term.decEqWritten",
  "Lynx.Term.hashTerm",
  "Lynx.Term.hashableWritten",
  "Lynx.Term.mapNames",
  "Lynx.Term.mapNamesEntries",
  "Lynx.Term.mapNamesList",
  "Lynx.Term.rename",
  "Lynx.Term.renameEntries",
  "Lynx.Term.renameList",
  "Lynx.Term.same",
  "Lynx.Term.sameList",
  "Lynx.Term.samePairs",
  "Lynx.Term.unname",
  "Lynx.Term.unref",
  "Lynx.instCoeFunResultForallEnvironmentProdOutcome",
  "main"
]

/-- What the kernel unfolds as it evaluates checks of runs: the concurrency
model, its exploration and the runner's state for them, in
`Lynx.Concurrent.Kernel`, public so that the kernel can unfold them. They are
snapshotted by count. Proofs see the rest of `Lynx.Concurrent`, listed with the
other declarations: events and what they carry, what proofs take
(`Allowed`), traces and outcomes (`Trace`, `Ends`), and the proof APIs. -/
private def kernelNamespace : String := "Lynx.Concurrent.Kernel."

private def expectedKernelCount : Nat := 675

private def sorted (items : List String) : Array String :=
  (items.mergeSort (fun left right => left < right)).toArray

private def actualDeclarations : MetaM (Array String) := do
  let env := (← getEnv).setExporting true
  let declarations ← env.constants.toList.filterMapM fun (name, info) => do
    match env.getModuleIdxFor? name with
    | none => pure none
    | some moduleIdx =>
        let moduleName := env.header.moduleNames[moduleIdx.toNat]!.toString
        -- Functions named after Erlang and Elixir ones, such as `«__choices__/1»`,
        -- are public even when their names start with `_`.
        let erlangFunction := match name with
          | .str _ last => last.contains '/'
          | _ => false
        let isGenerated := !erlangFunction && (← Lean.isAutoDeclOrPrivate_Internal name) ||
          Lean.isRecCore env name || Lean.Meta.isInstanceCore env name.getPrefix
        -- The runtime, which the kernel evaluates, is public and exposed by
        -- default, so it is not listed: the equivariance command checks it.
        let runtime := (moduleName == "Lynx.Term" || moduleName.startsWith "Lynx.Term." ||
          moduleName.startsWith "Lynx.Modules.") && moduleName != "Lynx.Term.Runner"
        if (moduleName == "Lynx" || moduleName.startsWith "Lynx.") && !runtime &&
            (env.find? name).isSome && !isMarkedMeta env name &&
            !isPrivateName name && !isGenerated then
          if ← Meta.isProp info.type then pure none else pure (some name.toString)
        else pure none
  return sorted declarations

private def lines (items : Array String) : String :=
  String.intercalate "\n" items.toList

-- The runner links `Lynx.Modules`, so it has to import every model.
run_cmd do
  let files ← System.FilePath.walkDir ("Lynx" / "Modules")
  let models := files.filterMap fun file =>
    if file.extension == some "lean" then
      some <| (file.withExtension "").components.foldl Name.str .anonymous
    else none
  if models.isEmpty then throwError "no models found under Lynx/Modules"
  let env ← getEnv
  let some index := env.getModuleIdx? `Lynx.Modules | throwError "Lynx.Modules is not imported"
  let imported := env.header.moduleData[index.toNat]!.imports.map (·.module)
  let missing := models.filter (!imported.contains ·)
  unless missing.isEmpty do
    throwError "Lynx.Modules does not import {missing.toList}"

-- Public definitions under `Erlang.*` and `Elixir.*` are functions of those
-- modules, which carry an arity: helpers go in `Lynx.*`. The runtime is not in
-- the snapshot, so this keeps the rule.
run_cmd do
  let env := (← getEnv).setExporting true
  let misplaced ← liftTermElabM <| env.constants.toList.filterMapM fun (name, info) => do
    let root := name.getRoot
    unless root == `Erlang || root == `Elixir do return none
    if isPrivateName name || (← Lean.isAutoDeclOrPrivate_Internal name) || Lean.isRecCore env name ||
        Lean.Meta.isInstanceCore env name || (← Meta.isProp info.type) then return none
    let .str _ last := name | return none
    -- Auxiliary definitions of a function, as `f.match_1`, sit under its name.
    if name.getPrefix.components.any fun part => part.toString.contains '/' then return none
    if last.contains '/' then return none
    return some name.toString
  unless misplaced.isEmpty do
    throwError "public definitions under Erlang.* or Elixir.* that are not functions of those modules: \
      {misplaced}. Put helpers in Lynx.*"

run_cmd do
  let declarations ← liftTermElabM actualDeclarations
  let forKernel := fun (name : String) => name.startsWith kernelNamespace && !expectedDeclarations.contains name
  let listed := declarations.filter (!forKernel ·)
  unless listed == expectedDeclarations do
    let added := listed.filter (!expectedDeclarations.contains ·)
    let removed := expectedDeclarations.filter (!listed.contains ·)
    throwError "public declaration snapshot changed:\nUnexpected:\n{lines added}\nMissing:\n{lines removed}"
  let count := (declarations.filter forKernel).size
  unless count == expectedKernelCount do
    throwError "the concurrency model has {count} public declarations for the kernel, not \
      {expectedKernelCount}: update `expectedKernelCount`, or add to `expectedDeclarations` \
      those that public statements, the docs or the runner name"

end LynxTest.PublicApi
