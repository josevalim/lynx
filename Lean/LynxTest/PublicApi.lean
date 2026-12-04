module

meta import Lean
public import Lynx.Runner
public import Lynx.Runner.Command
public import Lynx.Runner.Native
public import Lynx.Servers.Counterexample
public import Lynx
public import Lynx.Modules
public import Lynx.Servers.Client
public import Lynx.Servers.Unbounded
public import Lynx.Concurrent.Rename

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
      Lynx.Concurrent.check (Lynx.Outcome.isTrue ·.outcome) depth (.start {} computation elapsed) = true) :
    Lynx.concurrent computation (.ok Lynx.Term.true) :=
  Lynx.concurrent_of_check computation _ depth (.everyElapsed checked) fun _ => Lynx.Outcome.eq_of_isTrue

-- No run goes on forever.
example : WellFounded fun next first : Lynx.Concurrent.Config Lynx.Term =>
    ∃ event, Lynx.Concurrent.Step first event next :=
  Lynx.Concurrent.Config.terminates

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
the Erlang runtime modules, and the runner command.
Inspect the exporting environment across every Lynx and Erlang module, so internal helpers
cannot escape the check by living in a module omitted from a contributor list.
Proofs, generated declarations, and meta elaborator code are not snapshotted. -/

namespace LynxTest.PublicApi
open Lean Elab Command

private def expectedDeclarations : Array String := #[
  "Elixir.GenServer.«call/2»",
  "Elixir.GenServer.«call/3»",
  "Elixir.GenServer.«cast/2»",
  "Elixir.GenServer.«reply/2»",
  "Elixir.GenServer.«stop/1»",
  "Elixir.GenServer.«stop/2»",
  "Elixir.GenServer.«stop/3»",
  "Elixir.Lynx.Client.«__choices__/1»",
  "Elixir.Lynx.Client.«choose/1»",
  "Elixir.Lynx.Client.«update/1»",
  "Erlang.binary.«copy/1»",
  "Erlang.binary.«copy/2»",
  "Erlang.binary.«encode_unsigned/1»",
  "Erlang.binary.«last/1»",
  "Erlang.binary.«match/2»",
  "Erlang.binary.«match/3»",
  "Erlang.binary.«split/2»",
  "Erlang.binary.«split/3»",
  "Erlang.elixir_erl_pass.«no_parens_remote/2»",
  "Erlang.elixir_erl_pass.«parens_map_field/2»",
  "Erlang.erlang.«*/2»",
  "Erlang.erlang.«++/2»",
  "Erlang.erlang.«+/1»",
  "Erlang.erlang.«+/2»",
  "Erlang.erlang.«--/2»",
  "Erlang.erlang.«-/1»",
  "Erlang.erlang.«-/2»",
  "Erlang.erlang.«//2»",
  "Erlang.erlang.«/=/2»",
  "Erlang.erlang.«</2_marked»",
  "Erlang.erlang.«</2»",
  "Erlang.erlang.«=/=/2»",
  "Erlang.erlang.«=:=/2»",
  "Erlang.erlang.«=</2_marked»",
  "Erlang.erlang.«=</2»",
  "Erlang.erlang.«==/2»",
  "Erlang.erlang.«>/2_marked»",
  "Erlang.erlang.«>/2»",
  "Erlang.erlang.«>=/2_marked»",
  "Erlang.erlang.«>=/2»",
  "Erlang.erlang.«abs/1»",
  "Erlang.erlang.«and/2»",
  "Erlang.erlang.«apply/2»",
  "Erlang.erlang.«apply/3»",
  "Erlang.erlang.«atom_to_binary/1»",
  "Erlang.erlang.«atom_to_binary/2»",
  "Erlang.erlang.«atom_to_list/1»",
  "Erlang.erlang.«band/2»",
  "Erlang.erlang.«binary_part/2»",
  "Erlang.erlang.«binary_part/3»",
  "Erlang.erlang.«binary_to_atom/1»",
  "Erlang.erlang.«binary_to_atom/2»",
  "Erlang.erlang.«binary_to_float/1»",
  "Erlang.erlang.«binary_to_integer/1»",
  "Erlang.erlang.«bit_size/1»",
  "Erlang.erlang.«bnot/1»",
  "Erlang.erlang.«bor/2»",
  "Erlang.erlang.«bsl/2»",
  "Erlang.erlang.«bsr/2»",
  "Erlang.erlang.«bxor/2»",
  "Erlang.erlang.«byte_size/1»",
  "Erlang.erlang.«cancel_timer/1_marked»",
  "Erlang.erlang.«cancel_timer/1»",
  "Erlang.erlang.«ceil/1»",
  "Erlang.erlang.«demonitor/1»",
  "Erlang.erlang.«demonitor/2»",
  "Erlang.erlang.«div/2»",
  "Erlang.erlang.«element/2»",
  "Erlang.erlang.«erase/0»",
  "Erlang.erlang.«erase/1»",
  "Erlang.erlang.«error/2»",
  "Erlang.erlang.«error/3»",
  "Erlang.erlang.«exit/1»",
  "Erlang.erlang.«exit/2»",
  "Erlang.erlang.«exit_signal/2»",
  "Erlang.erlang.«float/1»",
  "Erlang.erlang.«float_to_binary/2»",
  "Erlang.erlang.«floor/1»",
  "Erlang.erlang.«fun_info_mfa/1»",
  "Erlang.erlang.«function_exported/3»",
  "Erlang.erlang.«get/0»",
  "Erlang.erlang.«get/1»",
  "Erlang.erlang.«get_keys/0»",
  "Erlang.erlang.«get_keys/1»",
  "Erlang.erlang.«hd/1»",
  "Erlang.erlang.«integer_to_binary/1»",
  "Erlang.erlang.«integer_to_binary/2»",
  "Erlang.erlang.«iolist_size/1»",
  "Erlang.erlang.«iolist_to_binary/1»",
  "Erlang.erlang.«is_atom/1»",
  "Erlang.erlang.«is_binary/1»",
  "Erlang.erlang.«is_bitstring/1»",
  "Erlang.erlang.«is_boolean/1»",
  "Erlang.erlang.«is_float/1»",
  "Erlang.erlang.«is_function/1»",
  "Erlang.erlang.«is_function/2»",
  "Erlang.erlang.«is_integer/1»",
  "Erlang.erlang.«is_integer/3»",
  "Erlang.erlang.«is_list/1»",
  "Erlang.erlang.«is_map/1»",
  "Erlang.erlang.«is_map_key/2»",
  "Erlang.erlang.«is_number/1»",
  "Erlang.erlang.«is_pid/1»",
  "Erlang.erlang.«is_port/1»",
  "Erlang.erlang.«is_process_alive/1»",
  "Erlang.erlang.«is_reference/1»",
  "Erlang.erlang.«is_tuple/1»",
  "Erlang.erlang.«length/1»",
  "Erlang.erlang.«link/1»",
  "Erlang.erlang.«list_to_bitstring/1»",
  "Erlang.erlang.«list_to_integer/1»",
  "Erlang.erlang.«list_to_tuple/1»",
  "Erlang.erlang.«make_fun/3»",
  "Erlang.erlang.«make_ref/0»",
  "Erlang.erlang.«make_tuple/2»",
  "Erlang.erlang.«map_get/2»",
  "Erlang.erlang.«map_size/1»",
  "Erlang.erlang.«max/2_marked»",
  "Erlang.erlang.«max/2»",
  "Erlang.erlang.«min/2_marked»",
  "Erlang.erlang.«min/2»",
  "Erlang.erlang.«module_loaded/1»",
  "Erlang.erlang.«monitor/2»",
  "Erlang.erlang.«monitor/3»",
  "Erlang.erlang.«node/0»",
  "Erlang.erlang.«node/1»",
  "Erlang.erlang.«not/1»",
  "Erlang.erlang.«or/2»",
  "Erlang.erlang.«phash2/1_marked»",
  "Erlang.erlang.«phash2/1»",
  "Erlang.erlang.«phash2/2_marked»",
  "Erlang.erlang.«phash2/2»",
  "Erlang.erlang.«process_flag/2»",
  "Erlang.erlang.«process_info/2»",
  "Erlang.erlang.«put/2»",
  "Erlang.erlang.«raise/3»",
  "Erlang.erlang.«rem/2»",
  "Erlang.erlang.«round/1»",
  "Erlang.erlang.«self/0»",
  "Erlang.erlang.«send/2»",
  "Erlang.erlang.«send/3»",
  "Erlang.erlang.«send_after/3»",
  "Erlang.erlang.«send_after/4»",
  "Erlang.erlang.«setelement/3»",
  "Erlang.erlang.«size/1»",
  "Erlang.erlang.«spawn/1»",
  "Erlang.erlang.«spawn_link/1»",
  "Erlang.erlang.«spawn_monitor/1»",
  "Erlang.erlang.«throw/1»",
  "Erlang.erlang.«tl/1»",
  "Erlang.erlang.«trunc/1»",
  "Erlang.erlang.«tuple_size/1»",
  "Erlang.erlang.«tuple_to_list/1»",
  "Erlang.erlang.«unlink/1»",
  "Erlang.erlang.«xor/2»",
  "Erlang.erts_internal.«cmp_term/2_marked»",
  "Erlang.erts_internal.«cmp_term/2»",
  "Erlang.erts_internal.«mc_iterator/1_marked»",
  "Erlang.erts_internal.«mc_iterator/1»",
  "Erlang.erts_internal.«mc_refill/1»",
  "Erlang.gen_server.«call/2»",
  "Erlang.gen_server.«call/3»",
  "Erlang.gen_server.«cast/2»",
  "Erlang.gen_server.«reply/2»",
  "Erlang.gen_server.«stop/1»",
  "Erlang.gen_server.«stop/3»",
  "Erlang.lists.«keyfind/3»",
  "Erlang.lists.«keymember/3»",
  "Erlang.lists.«member/2»",
  "Erlang.lists.«reverse/2»",
  "Erlang.maps.«filter/2_marked»",
  "Erlang.maps.«filter/2»",
  "Erlang.maps.«find/2»",
  "Erlang.maps.«fold/3_marked»",
  "Erlang.maps.«fold/3»",
  "Erlang.maps.«from_keys/2»",
  "Erlang.maps.«from_list/1»",
  "Erlang.maps.«get/2»",
  "Erlang.maps.«intersect_with/3_marked»",
  "Erlang.maps.«intersect_with/3»",
  "Erlang.maps.«is_key/2»",
  "Erlang.maps.«iterator/1_marked»",
  "Erlang.maps.«iterator/1»",
  "Erlang.maps.«keys/1_marked»",
  "Erlang.maps.«keys/1»",
  "Erlang.maps.«merge/2»",
  "Erlang.maps.«merge_with/3_marked»",
  "Erlang.maps.«merge_with/3»",
  "Erlang.maps.«new/0»",
  "Erlang.maps.«next/1»",
  "Erlang.maps.«put/3»",
  "Erlang.maps.«remove/2»",
  "Erlang.maps.«take/2»",
  "Erlang.maps.«to_list/1_marked»",
  "Erlang.maps.«to_list/1»",
  "Erlang.maps.«update/3»",
  "Erlang.maps.«values/1_marked»",
  "Erlang.maps.«values/1»",
  "Erlang.math.«ceil/1»",
  "Erlang.math.«floor/1»",
  "Erlang.persistent_term.«erase/1»",
  "Erlang.persistent_term.«get/1»",
  "Erlang.persistent_term.«get/2»",
  "Erlang.persistent_term.«put/2»",
  "Erlang.persistent_term.«put_new/2»",
  "Erlang.sets.elements?",
  "Erlang.sets.«add_element/2»",
  "Erlang.sets.«del_element/2»",
  "Erlang.sets.«from_list/1»",
  "Erlang.sets.«from_list/2»",
  "Erlang.sets.«intersection/2_marked»",
  "Erlang.sets.«intersection/2»",
  "Erlang.sets.«is_element/2»",
  "Erlang.sets.«is_subset/2»",
  "Erlang.sets.«new/0»",
  "Erlang.sets.«new/1»",
  "Erlang.sets.«size/1»",
  "Erlang.sets.«subtract/2_marked»",
  "Erlang.sets.«subtract/2»",
  "Erlang.sets.«union/2»",
  "Lynx.Check",
  "Lynx.Check.mk",
  "Lynx.Check.run",
  "Lynx.Concurrent.Allowed",
  "Lynx.Concurrent.Allowed.instCoeFun",
  "Lynx.Concurrent.Allowed.iterates",
  "Lynx.Concurrent.Allowed.mk",
  "Lynx.Concurrent.Allowed.ofRecords",
  "Lynx.Concurrent.Allowed.receives",
  "Lynx.Concurrent.Allowed.records",
  "Lynx.Concurrent.Answer",
  "Lynx.Concurrent.Answer.Shape",
  "Lynx.Concurrent.Answer.Shape.continue",
  "Lynx.Concurrent.Answer.Shape.identical",
  "Lynx.Concurrent.Answer.Shape.reply",
  "Lynx.Concurrent.Answer.Shape.suspended",
  "Lynx.Concurrent.Answer.Shape.wait",
  "Lynx.Concurrent.Answer.continue",
  "Lynx.Concurrent.Answer.reply",
  "Lynx.Concurrent.Answer.shape",
  "Lynx.Concurrent.Answer.suspended",
  "Lynx.Concurrent.Answer.wait",
  "Lynx.Concurrent.AnswerRenamed",
  "Lynx.Concurrent.Checked",
  "Lynx.Concurrent.Config",
  "Lynx.Concurrent.Config.Reached",
  "Lynx.Concurrent.Config.TimerCanceled",
  "Lynx.Concurrent.Config.advance",
  "Lynx.Concurrent.Config.apart",
  "Lynx.Concurrent.Config.commutesAfter",
  "Lynx.Concurrent.Config.confined",
  "Lynx.Concurrent.Config.distinctTasks",
  "Lynx.Concurrent.Config.follow",
  "Lynx.Concurrent.Config.frames",
  "Lynx.Concurrent.Config.keepsTasks",
  "Lynx.Concurrent.Config.outcome",
  "Lynx.Concurrent.Config.reaches",
  "Lynx.Concurrent.Config.running",
  "Lynx.Concurrent.Config.sameAfter",
  "Lynx.Concurrent.Config.sameView",
  "Lynx.Concurrent.Config.spawnsFresh",
  "Lynx.Concurrent.Config.start",
  "Lynx.Concurrent.Config.staysAfter",
  "Lynx.Concurrent.Config.stepOf",
  "Lynx.Concurrent.Config.successors",
  "Lynx.Concurrent.Config.taggedSteps",
  "Lynx.Concurrent.Config.uncanceled",
  "Lynx.Concurrent.Config.withElapsed",
  "Lynx.Concurrent.ConfigRenamed",
  "Lynx.Concurrent.Entry",
  "Lynx.Concurrent.Entry.carries",
  "Lynx.Concurrent.Entry.identical",
  "Lynx.Concurrent.Entry.mk",
  "Lynx.Concurrent.Entry.signal",
  "Lynx.Concurrent.Entry.source",
  "Lynx.Concurrent.Event",
  "Lynx.Concurrent.Event.commit",
  "Lynx.Concurrent.Event.exit",
  "Lynx.Concurrent.Event.fire",
  "Lynx.Concurrent.Event.handle",
  "Lynx.Concurrent.Event.internal",
  "Lynx.Concurrent.Event.phase",
  "Lynx.Concurrent.Event.receive",
  "Lynx.Concurrent.Event.request",
  "Lynx.Concurrent.Event.send",
  "Lynx.Concurrent.Event.spawn",
  "Lynx.Concurrent.Event.timeout",
  "Lynx.Concurrent.Event.unpark",
  "Lynx.Concurrent.ExceptRenamed",
  "Lynx.Concurrent.Exiting",
  "Lynx.Concurrent.Exiting.downs",
  "Lynx.Concurrent.Exiting.identical",
  "Lynx.Concurrent.Exiting.links",
  "Lynx.Concurrent.Exiting.mk",
  "Lynx.Concurrent.Exiting.reason",
  "Lynx.Concurrent.Failure",
  "Lynx.Concurrent.Failure.rejected",
  "Lynx.Concurrent.Failure.unfinished",
  "Lynx.Concurrent.Field.aliases",
  "Lynx.Concurrent.Field.all",
  "Lynx.Concurrent.Field.cancels",
  "Lynx.Concurrent.Field.children",
  "Lynx.Concurrent.Field.eagerExits",
  "Lynx.Concurrent.Field.ended",
  "Lynx.Concurrent.Field.exiting",
  "Lynx.Concurrent.Field.links",
  "Lynx.Concurrent.Field.live",
  "Lynx.Concurrent.Field.mailbox",
  "Lynx.Concurrent.Field.monitoring",
  "Lynx.Concurrent.Field.monitors",
  "Lynx.Concurrent.Field.parked",
  "Lynx.Concurrent.Field.pdict",
  "Lynx.Concurrent.Field.published",
  "Lynx.Concurrent.Field.queueHead",
  "Lynx.Concurrent.Field.queueTail",
  "Lynx.Concurrent.Field.refCounter",
  "Lynx.Concurrent.Field.staged",
  "Lynx.Concurrent.Field.table",
  "Lynx.Concurrent.Field.trapExit",
  "Lynx.Concurrent.Field.unlinks",
  "Lynx.Concurrent.Frame",
  "Lynx.Concurrent.Kernel.all",
  "Lynx.Concurrent.Kernel.any",
  "Lynx.Concurrent.Kernel.append",
  "Lynx.Concurrent.Kernel.contains",
  "Lynx.Concurrent.Kernel.erase",
  "Lynx.Concurrent.Kernel.filter",
  "Lynx.Concurrent.Kernel.filterMap",
  "Lynx.Concurrent.Kernel.find?",
  "Lynx.Concurrent.Kernel.flatMap",
  "Lynx.Concurrent.Kernel.foldl",
  "Lynx.Concurrent.Kernel.foldr",
  "Lynx.Concurrent.Kernel.insertSorted",
  "Lynx.Concurrent.Kernel.lookup",
  "Lynx.Concurrent.Kernel.map",
  "Lynx.Concurrent.Kernel.pidBEq",
  "Lynx.Concurrent.Kernel.pidBefore",
  "Lynx.Concurrent.Kernel.pidEq",
  "Lynx.Concurrent.Kernel.stdEq",
  "Lynx.Concurrent.Kernel.zipIdx",
  "Lynx.Concurrent.Key",
  "Lynx.Concurrent.Key.beq",
  "Lynx.Concurrent.Key.choose",
  "Lynx.Concurrent.Key.chooser",
  "Lynx.Concurrent.Key.commit",
  "Lynx.Concurrent.Key.fire",
  "Lynx.Concurrent.Key.handle",
  "Lynx.Concurrent.Key.isOwn",
  "Lynx.Concurrent.Key.link",
  "Lynx.Concurrent.Key.own",
  "Lynx.Concurrent.Key.owner",
  "Lynx.Concurrent.Key.phase",
  "Lynx.Concurrent.Key.unpark",
  "Lynx.Concurrent.ListRel",
  "Lynx.Concurrent.Loop",
  "Lynx.Concurrent.Loop.child",
  "Lynx.Concurrent.Loop.continue",
  "Lynx.Concurrent.Loop.top",
  "Lynx.Concurrent.Loop.turns",
  "Lynx.Concurrent.Loop.within",
  "Lynx.Concurrent.LoopRenamed",
  "Lynx.Concurrent.Meet",
  "Lynx.Concurrent.OwnView",
  "Lynx.Concurrent.OwnView.answer",
  "Lynx.Concurrent.OwnView.cancel",
  "Lynx.Concurrent.OwnView.child",
  "Lynx.Concurrent.OwnView.env",
  "Lynx.Concurrent.OwnView.identical",
  "Lynx.Concurrent.OwnView.none",
  "Lynx.Concurrent.OwnView.receive",
  "Lynx.Concurrent.PersistentTerms",
  "Lynx.Concurrent.PersistentTerms.identical",
  "Lynx.Concurrent.PersistentTerms.lookup",
  "Lynx.Concurrent.PersistentTerms.mk",
  "Lynx.Concurrent.PersistentTerms.staged",
  "Lynx.Concurrent.PersistentTerms.table",
  "Lynx.Concurrent.ProcessState",
  "Lynx.Concurrent.ProcessState.Quiet",
  "Lynx.Concurrent.ProcessState.aliases",
  "Lynx.Concurrent.ProcessState.cancels",
  "Lynx.Concurrent.ProcessState.children",
  "Lynx.Concurrent.ProcessState.demonitor",
  "Lynx.Concurrent.ProcessState.down",
  "Lynx.Concurrent.ProcessState.downQueued",
  "Lynx.Concurrent.ProcessState.eagerExits",
  "Lynx.Concurrent.ProcessState.endMonitor",
  "Lynx.Concurrent.ProcessState.exiting",
  "Lynx.Concurrent.ProcessState.finished",
  "Lynx.Concurrent.ProcessState.flushMonitor",
  "Lynx.Concurrent.ProcessState.forget",
  "Lynx.Concurrent.ProcessState.forgetFrom",
  "Lynx.Concurrent.ProcessState.identical",
  "Lynx.Concurrent.ProcessState.links",
  "Lynx.Concurrent.ProcessState.mailbox",
  "Lynx.Concurrent.ProcessState.mk",
  "Lynx.Concurrent.ProcessState.monitorTarget",
  "Lynx.Concurrent.ProcessState.monitoring",
  "Lynx.Concurrent.ProcessState.monitors",
  "Lynx.Concurrent.ProcessState.parked",
  "Lynx.Concurrent.ProcessState.pdict",
  "Lynx.Concurrent.ProcessState.queue",
  "Lynx.Concurrent.ProcessState.recorded",
  "Lynx.Concurrent.ProcessState.refCounter",
  "Lynx.Concurrent.ProcessState.trapExit",
  "Lynx.Concurrent.ProcessState.unlinks",
  "Lynx.Concurrent.ProcessState.weight",
  "Lynx.Concurrent.RaceFree",
  "Lynx.Concurrent.Received",
  "Lynx.Concurrent.RecordOk",
  "Lynx.Concurrent.Renaming",
  "Lynx.Concurrent.Renaming.CheckRenamed",
  "Lynx.Concurrent.Renaming.ConfigFits",
  "Lynx.Concurrent.Renaming.EnvFits",
  "Lynx.Concurrent.Renaming.Fits",
  "Lynx.Concurrent.Renaming.RequestRenamed",
  "Lynx.Concurrent.Renaming.count",
  "Lynx.Concurrent.Renaming.entry",
  "Lynx.Concurrent.Renaming.envOf",
  "Lynx.Concurrent.Renaming.exception",
  "Lynx.Concurrent.Renaming.exiting",
  "Lynx.Concurrent.Renaming.mk",
  "Lynx.Concurrent.Renaming.monitors",
  "Lynx.Concurrent.Renaming.name",
  "Lynx.Concurrent.Renaming.namesFrom",
  "Lynx.Concurrent.Renaming.number",
  "Lynx.Concurrent.Renaming.pairs",
  "Lynx.Concurrent.Renaming.persistent",
  "Lynx.Concurrent.Renaming.process",
  "Lynx.Concurrent.Renaming.records",
  "Lynx.Concurrent.Renaming.ref",
  "Lynx.Concurrent.Renaming.request",
  "Lynx.Concurrent.Renaming.signal",
  "Lynx.Concurrent.Renaming.state",
  "Lynx.Concurrent.Renaming.timer",
  "Lynx.Concurrent.Renaming.update",
  "Lynx.Concurrent.Renaming.wait",
  "Lynx.Concurrent.Request.observesParked",
  "Lynx.Concurrent.ResultRenamed",
  "Lynx.Concurrent.ResultRenamed.Same",
  "Lynx.Concurrent.ResultRenamed.renameExcept",
  "Lynx.Concurrent.Run",
  "Lynx.Concurrent.Signal",
  "Lynx.Concurrent.Signal.aliasMessage",
  "Lynx.Concurrent.Signal.down",
  "Lynx.Concurrent.Signal.exit",
  "Lynx.Concurrent.Signal.flush",
  "Lynx.Concurrent.Signal.identical",
  "Lynx.Concurrent.Signal.isAlive",
  "Lynx.Concurrent.Signal.link",
  "Lynx.Concurrent.Signal.message",
  "Lynx.Concurrent.Signal.monitor",
  "Lynx.Concurrent.Signal.reply",
  "Lynx.Concurrent.Signal.starts",
  "Lynx.Concurrent.Signal.unlink",
  "Lynx.Concurrent.Signal.unlinkAck",
  "Lynx.Concurrent.Signal.weight",
  "Lynx.Concurrent.SignalOk",
  "Lynx.Concurrent.Single",
  "Lynx.Concurrent.StartsAs",
  "Lynx.Concurrent.State",
  "Lynx.Concurrent.State.Publishes",
  "Lynx.Concurrent.State.Quiet",
  "Lynx.Concurrent.State.alive",
  "Lynx.Concurrent.State.allocate",
  "Lynx.Concurrent.State.allocated",
  "Lynx.Concurrent.State.answer",
  "Lynx.Concurrent.State.answersEntry",
  "Lynx.Concurrent.State.append",
  "Lynx.Concurrent.State.appendFrames",
  "Lynx.Concurrent.State.awaitedEntry",
  "Lynx.Concurrent.State.commit",
  "Lynx.Concurrent.State.down",
  "Lynx.Concurrent.State.dropsDown",
  "Lynx.Concurrent.State.eagerLink",
  "Lynx.Concurrent.State.elapsed",
  "Lynx.Concurrent.State.endFrames",
  "Lynx.Concurrent.State.enqueue",
  "Lynx.Concurrent.State.enqueueFrames",
  "Lynx.Concurrent.State.exitLinks",
  "Lynx.Concurrent.State.exitSignal",
  "Lynx.Concurrent.State.fallback",
  "Lynx.Concurrent.State.fire",
  "Lynx.Concurrent.State.firing",
  "Lynx.Concurrent.State.forgetMonitor",
  "Lynx.Concurrent.State.gone",
  "Lynx.Concurrent.State.handle",
  "Lynx.Concurrent.State.identical",
  "Lynx.Concurrent.State.inertEntry",
  "Lynx.Concurrent.State.initial",
  "Lynx.Concurrent.State.keepEntry",
  "Lynx.Concurrent.State.keepsRecord",
  "Lynx.Concurrent.State.leavesOthers",
  "Lynx.Concurrent.State.linkExit",
  "Lynx.Concurrent.State.linkPhase",
  "Lynx.Concurrent.State.mk",
  "Lynx.Concurrent.State.modify",
  "Lynx.Concurrent.State.normalize",
  "Lynx.Concurrent.State.normalizeRecord",
  "Lynx.Concurrent.State.parkedMonitored",
  "Lynx.Concurrent.State.persistent",
  "Lynx.Concurrent.State.phase",
  "Lynx.Concurrent.State.phaseFrames",
  "Lynx.Concurrent.State.phases",
  "Lynx.Concurrent.State.process",
  "Lynx.Concurrent.State.processes",
  "Lynx.Concurrent.State.publish",
  "Lynx.Concurrent.State.publishRecorded",
  "Lynx.Concurrent.State.published",
  "Lynx.Concurrent.State.record",
  "Lynx.Concurrent.State.remove",
  "Lynx.Concurrent.State.request",
  "Lynx.Concurrent.State.requestFrames",
  "Lynx.Concurrent.State.send",
  "Lynx.Concurrent.State.sendFrames",
  "Lynx.Concurrent.State.set",
  "Lynx.Concurrent.State.spawnWith",
  "Lynx.Concurrent.State.stage",
  "Lynx.Concurrent.State.store",
  "Lynx.Concurrent.State.terminate",
  "Lynx.Concurrent.State.timerCanceled",
  "Lynx.Concurrent.State.timers",
  "Lynx.Concurrent.State.unpark",
  "Lynx.Concurrent.State.view",
  "Lynx.Concurrent.State.weight",
  "Lynx.Concurrent.Step",
  "Lynx.Concurrent.Task",
  "Lynx.Concurrent.Task.blocked",
  "Lynx.Concurrent.Task.child",
  "Lynx.Concurrent.Task.choices",
  "Lynx.Concurrent.Task.computation",
  "Lynx.Concurrent.Task.ended",
  "Lynx.Concurrent.Task.finish",
  "Lynx.Concurrent.Task.forcedHead",
  "Lynx.Concurrent.Task.handle",
  "Lynx.Concurrent.Task.handleFrames",
  "Lynx.Concurrent.Task.handleView",
  "Lynx.Concurrent.Task.loop",
  "Lynx.Concurrent.Task.mk",
  "Lynx.Concurrent.Task.own",
  "Lynx.Concurrent.Task.ownFrames",
  "Lynx.Concurrent.Task.ownTagged",
  "Lynx.Concurrent.Task.ownView",
  "Lynx.Concurrent.Task.returned",
  "Lynx.Concurrent.Task.root",
  "Lynx.Concurrent.Task.transitions",
  "Lynx.Concurrent.Task.unparks",
  "Lynx.Concurrent.Task.wait",
  "Lynx.Concurrent.Task.waits",
  "Lynx.Concurrent.Task.β",
  "Lynx.Concurrent.TaskRenamed",
  "Lynx.Concurrent.TasksRenamed",
  "Lynx.Concurrent.Terminal",
  "Lynx.Concurrent.Timer",
  "Lynx.Concurrent.Timer.destination",
  "Lynx.Concurrent.Timer.duration",
  "Lynx.Concurrent.Timer.identical",
  "Lynx.Concurrent.Timer.message",
  "Lynx.Concurrent.Timer.mk",
  "Lynx.Concurrent.Timer.reference",
  "Lynx.Concurrent.Transition",
  "Lynx.Concurrent.Transition.apply",
  "Lynx.Concurrent.Transition.event",
  "Lynx.Concurrent.Transition.exhausted",
  "Lynx.Concurrent.Transition.finished",
  "Lynx.Concurrent.Transition.mk",
  "Lynx.Concurrent.Transition.state",
  "Lynx.Concurrent.Transition.tasks",
  "Lynx.Concurrent.TransitionRenamed",
  "Lynx.Concurrent.Update",
  "Lynx.Concurrent.Update.identical",
  "Lynx.Concurrent.Update.key",
  "Lynx.Concurrent.Update.mk",
  "Lynx.Concurrent.Update.owner",
  "Lynx.Concurrent.Update.value",
  "Lynx.Concurrent.Wait",
  "Lynx.Concurrent.Wait.choose",
  "Lynx.Concurrent.Wait.exit",
  "Lynx.Concurrent.Wait.flush",
  "Lynx.Concurrent.Wait.identical",
  "Lynx.Concurrent.Wait.reply",
  "Lynx.Concurrent.check",
  "Lynx.Concurrent.checkFrom",
  "Lynx.Concurrent.checkMemo",
  "Lynx.Concurrent.checkMemoTerm",
  "Lynx.Concurrent.checkSleep",
  "Lynx.Concurrent.clock",
  "Lynx.Concurrent.counterexample",
  "Lynx.Concurrent.counterexampleFrom",
  "Lynx.Concurrent.counterexampleSleep",
  "Lynx.Concurrent.environmentIdentical",
  "Lynx.Concurrent.exitReason",
  "Lynx.Concurrent.explore",
  "Lynx.Concurrent.exploreFailure",
  "Lynx.Concurrent.firstOfEach",
  "Lynx.Concurrent.forcedIndex",
  "Lynx.Concurrent.framesApart",
  "Lynx.Concurrent.handleViewIdentical",
  "Lynx.Concurrent.identicalLists",
  "Lynx.Concurrent.insertPid",
  "Lynx.Concurrent.insertRecord",
  "Lynx.Concurrent.insertSorted",
  "Lynx.Concurrent.insertTimer",
  "Lynx.Concurrent.instBEqKey",
  "Lynx.Concurrent.instDecidableEqEntry",
  "Lynx.Concurrent.instDecidableEqEnvironment",
  "Lynx.Concurrent.instDecidableEqException",
  "Lynx.Concurrent.instDecidableEqExiting",
  "Lynx.Concurrent.instDecidableEqKey",
  "Lynx.Concurrent.instDecidableEqPersistentTerms",
  "Lynx.Concurrent.instDecidableEqProcessState",
  "Lynx.Concurrent.instDecidableEqSignal",
  "Lynx.Concurrent.instDecidableEqTimer",
  "Lynx.Concurrent.instDecidableEqUpdate",
  "Lynx.Concurrent.instDecidableEqWait",
  "Lynx.Concurrent.instHashableEntry",
  "Lynx.Concurrent.instHashableEnvironment",
  "Lynx.Concurrent.instHashableException",
  "Lynx.Concurrent.instHashableExiting",
  "Lynx.Concurrent.instHashablePersistentTerms",
  "Lynx.Concurrent.instHashableProcessState",
  "Lynx.Concurrent.instHashableSignal",
  "Lynx.Concurrent.instHashableTimer",
  "Lynx.Concurrent.instHashableUpdate",
  "Lynx.Concurrent.instHashableWait",
  "Lynx.Concurrent.instInhabitedProcessState",
  "Lynx.Concurrent.instReprEntry",
  "Lynx.Concurrent.instReprEvent",
  "Lynx.Concurrent.instReprExiting",
  "Lynx.Concurrent.instReprPersistentTerms",
  "Lynx.Concurrent.instReprProcessState",
  "Lynx.Concurrent.instReprSignal",
  "Lynx.Concurrent.instReprTimer",
  "Lynx.Concurrent.instReprUpdate",
  "Lynx.Concurrent.instReprWait",
  "Lynx.Concurrent.isKill",
  "Lynx.Concurrent.isMonitorEntry",
  "Lynx.Concurrent.isMonitorMessage",
  "Lynx.Concurrent.isNormal",
  "Lynx.Concurrent.isRequest",
  "Lynx.Concurrent.nativeEnvironments",
  "Lynx.Concurrent.optionIdentical",
  "Lynx.Concurrent.pidBefore",
  "Lynx.Concurrent.queueWeight",
  "Lynx.Concurrent.recordsWeight",
  "Lynx.Concurrent.refBefore",
  "Lynx.Concurrent.removeMonitorEntry",
  "Lynx.Concurrent.removeMonitorMessage",
  "Lynx.Concurrent.report",
  "Lynx.Concurrent.reportWithReasons",
  "Lynx.Concurrent.selectMessage",
  "Lynx.Concurrent.splitAt",
  "Lynx.Concurrent.splits",
  "Lynx.Concurrent.witness",
  "Lynx.Concurrent.witness.witnessFrom",
  "Lynx.Dispatch",
  "Lynx.Dispatch.dispatch",
  "Lynx.Dispatch.mk",
  "Lynx.Dispatcher",
  "Lynx.Dispatcher.badarity",
  "Lynx.Dispatcher.badfun",
  "Lynx.Dispatcher.call",
  "Lynx.Dispatcher.exported",
  "Lynx.Dispatcher.exports",
  "Lynx.Dispatcher.find",
  "Lynx.Dispatcher.inner",
  "Lynx.Dispatcher.lookup",
  "Lynx.Dispatcher.mk",
  "Lynx.Dispatcher.named",
  "Lynx.Dispatcher.ofTable",
  "Lynx.Dispatcher.pure",
  "Lynx.Dispatcher.resolve",
  "Lynx.Dispatcher.sorted",
  "Lynx.Dispatcher.step",
  "Lynx.Environment",
  "Lynx.Environment.currentPid",
  "Lynx.Environment.mk",
  "Lynx.Environment.pdict",
  "Lynx.Environment.recorded",
  "Lynx.Environment.refCounter",
  "Lynx.Except.andAlso",
  "Lynx.Except.bindWith",
  "Lynx.Except.cutoff",
  "Lynx.Except.guard",
  "Lynx.Except.guardPassed",
  "Lynx.Except.instCCPO",
  "Lynx.Except.instPartialOrder",
  "Lynx.Except.isExhausted",
  "Lynx.Except.orElse",
  "Lynx.Except.tryWith",
  "Lynx.Exception",
  "Lynx.Exception.classTerm",
  "Lynx.Exception.error",
  "Lynx.Exception.exhausted",
  "Lynx.Exception.exhaustedBy",
  "Lynx.Exception.exit",
  "Lynx.Exception.forgetReasons",
  "Lynx.Exception.reason",
  "Lynx.Exception.reasonsAfter",
  "Lynx.Exception.stacktrace",
  "Lynx.Exception.throw",
  "Lynx.Exception.withReason",
  "Lynx.Outcome",
  "Lynx.Outcome.deadlock",
  "Lynx.Outcome.error",
  "Lynx.Outcome.isTrue",
  "Lynx.Outcome.ok",
  "Lynx.PID",
  "Lynx.ReceiveTimeout",
  "Lynx.ReceiveTimeout.finite",
  "Lynx.ReceiveTimeout.immediate",
  "Lynx.ReceiveTimeout.infinity",
  "Lynx.ReceiveTimeout.ofTerm",
  "Lynx.Request",
  "Lynx.Request.alive",
  "Lynx.Request.cancelTimer",
  "Lynx.Request.choose",
  "Lynx.Request.demonitor",
  "Lynx.Request.exit",
  "Lynx.Request.iterate",
  "Lynx.Request.link",
  "Lynx.Request.messages",
  "Lynx.Request.monitor",
  "Lynx.Request.persistentAwait",
  "Lynx.Request.persistentErase",
  "Lynx.Request.persistentGet",
  "Lynx.Request.persistentPut",
  "Lynx.Request.processInfo",
  "Lynx.Request.publish",
  "Lynx.Request.record",
  "Lynx.Request.sendAlias",
  "Lynx.Request.startTimer",
  "Lynx.Request.states",
  "Lynx.Request.trapExit",
  "Lynx.Request.unlink",
  "Lynx.Result",
  "Lynx.Result.Childless",
  "Lynx.Result.IsPure",
  "Lynx.Result.IsReadOnly",
  "Lynx.Result.Publishes",
  "Lynx.Result.Talks",
  "Lynx.Result.Yields",
  "Lynx.Result.andAlso",
  "Lynx.Result.bind",
  "Lynx.Result.error",
  "Lynx.Result.get",
  "Lynx.Result.guard",
  "Lynx.Result.guardPassed",
  "Lynx.Result.handle",
  "Lynx.Result.instMonad",
  "Lynx.Result.instMonadExceptOfException",
  "Lynx.Result.instMonadStateOfEnvironment",
  "Lynx.Result.isExhausted",
  "Lynx.Result.ofExcept",
  "Lynx.Result.ofExceptWith",
  "Lynx.Result.ok",
  "Lynx.Result.orElse",
  "Lynx.Result.receive",
  "Lynx.Result.receiveWith",
  "Lynx.Result.request",
  "Lynx.Result.resultCCPO",
  "Lynx.Result.run",
  "Lynx.Result.schedule",
  "Lynx.Result.send",
  "Lynx.Result.set",
  "Lynx.Result.toExcept",
  "Lynx.Result.toExceptRead",
  "Lynx.Result.tryWith",
  "Lynx.Runner.serve",
  "Lynx.ScheduleChoice",
  "Lynx.ScheduleChoice.current",
  "Lynx.ScheduleChoice.swap",
  "Lynx.ScheduleChoice.timeout",
  "Lynx.Servers.Client.Callbacks",
  "Lynx.Servers.Client.Callbacks.mk",
  "Lynx.Servers.Client.Callbacks.«init/2»",
  "Lynx.Servers.Client.Callbacks.«step/1»",
  "Lynx.Servers.Client.Publishing",
  "Lynx.Servers.Client.Publishing.each",
  "Lynx.Servers.Client.Publishing.none",
  "Lynx.Servers.Client.choices",
  "Lynx.Servers.Client.choices.available",
  "Lynx.Servers.Client.choose",
  "Lynx.Servers.Client.domainOf",
  "Lynx.Servers.Client.domainOf.elements",
  "Lynx.Servers.Client.done",
  "Lynx.Servers.Client.emptyError",
  "Lynx.Servers.Client.exit",
  "Lynx.Servers.Client.loop",
  "Lynx.Servers.Client.publish",
  "Lynx.Servers.Client.publishChanged",
  "Lynx.Servers.Client.run",
  "Lynx.Servers.Client.running",
  "Lynx.Servers.Client.turn",
  "Lynx.Servers.Client.update",
  "Lynx.Servers.ClientsPublish",
  "Lynx.Servers.GenServer.Acks",
  "Lynx.Servers.GenServer.Action",
  "Lynx.Servers.GenServer.Action.continue",
  "Lynx.Servers.GenServer.Action.infinity",
  "Lynx.Servers.GenServer.Action.message",
  "Lynx.Servers.GenServer.Action.ofTerm",
  "Lynx.Servers.GenServer.Action.timeout",
  "Lynx.Servers.GenServer.Action.toTerm",
  "Lynx.Servers.GenServer.ActionDelivers",
  "Lynx.Servers.GenServer.Answer",
  "Lynx.Servers.GenServer.Answer.down",
  "Lynx.Servers.GenServer.Answer.reply",
  "Lynx.Servers.GenServer.Asked",
  "Lynx.Servers.GenServer.CallOnly",
  "Lynx.Servers.GenServer.CallReturn",
  "Lynx.Servers.GenServer.CallTag",
  "Lynx.Servers.GenServer.Callbacks",
  "Lynx.Servers.GenServer.Callbacks.always",
  "Lynx.Servers.GenServer.Callbacks.invariant",
  "Lynx.Servers.GenServer.Callbacks.mk",
  "Lynx.Servers.GenServer.Callbacks.publishes",
  "Lynx.Servers.GenServer.Callbacks.«handle_call/3»",
  "Lynx.Servers.GenServer.Callbacks.«handle_cast/2»",
  "Lynx.Servers.GenServer.Callbacks.«handle_continue/2»",
  "Lynx.Servers.GenServer.Callbacks.«handle_info/2»",
  "Lynx.Servers.GenServer.Callbacks.«init/1»",
  "Lynx.Servers.GenServer.Callbacks.«terminate/2»",
  "Lynx.Servers.GenServer.Carries",
  "Lynx.Servers.GenServer.Delivers",
  "Lynx.Servers.GenServer.InfoReturn",
  "Lynx.Servers.GenServer.InitReturn",
  "Lynx.Servers.GenServer.Keeps",
  "Lynx.Servers.GenServer.Server",
  "Lynx.Servers.GenServer.Server.callbacks",
  "Lynx.Servers.GenServer.Server.mk",
  "Lynx.Servers.GenServer.Server.module",
  "Lynx.Servers.GenServer.Server.parent",
  "Lynx.Servers.GenServer.Server.self",
  "Lynx.Servers.GenServer.Server.state",
  "Lynx.Servers.GenServer.Started",
  "Lynx.Servers.GenServer.Started.ack",
  "Lynx.Servers.GenServer.Started.down",
  "Lynx.Servers.GenServer.Started.nack",
  "Lynx.Servers.GenServer.absolute",
  "Lynx.Servers.GenServer.act",
  "Lynx.Servers.GenServer.action",
  "Lynx.Servers.GenServer.ancestors",
  "Lynx.Servers.GenServer.answer",
  "Lynx.Servers.GenServer.awaitDown",
  "Lynx.Servers.GenServer.callAnswer",
  "Lynx.Servers.GenServer.callCaught",
  "Lynx.Servers.GenServer.callback",
  "Lynx.Servers.GenServer.called",
  "Lynx.Servers.GenServer.cast",
  "Lynx.Servers.GenServer.caught",
  "Lynx.Servers.GenServer.depth",
  "Lynx.Servers.GenServer.doCall",
  "Lynx.Servers.GenServer.doForProc",
  "Lynx.Servers.GenServer.flushExit",
  "Lynx.Servers.GenServer.genCall",
  "Lynx.Servers.GenServer.handle",
  "Lynx.Servers.GenServer.holds",
  "Lynx.Servers.GenServer.initialCall",
  "Lynx.Servers.GenServer.initialized",
  "Lynx.Servers.GenServer.list",
  "Lynx.Servers.GenServer.observed",
  "Lynx.Servers.GenServer.procStop",
  "Lynx.Servers.GenServer.replied",
  "Lynx.Servers.GenServer.reply",
  "Lynx.Servers.GenServer.respond",
  "Lynx.Servers.GenServer.run",
  "Lynx.Servers.GenServer.serve",
  "Lynx.Servers.GenServer.server",
  "Lynx.Servers.GenServer.start",
  "Lynx.Servers.GenServer.terminate",
  "Lynx.Servers.GenServer.timer",
  "Lynx.Servers.GenServer.turn",
  "Lynx.Servers.Role",
  "Lynx.Servers.Role.argument",
  "Lynx.Servers.Role.callbacks",
  "Lynx.Servers.Role.mk",
  "Lynx.Servers.Role.name",
  "Lynx.Servers.Server",
  "Lynx.Servers.Server.argument",
  "Lynx.Servers.Server.callbacks",
  "Lynx.Servers.Server.mk",
  "Lynx.Servers.Server.module",
  "Lynx.Servers.Server.name",
  "Lynx.Servers.ServersKeep",
  "Lynx.Servers.Stronger",
  "Lynx.Servers.always",
  "Lynx.Servers.clientPids",
  "Lynx.Servers.clientState",
  "Lynx.Servers.concurrent",
  "Lynx.Servers.count",
  "Lynx.Servers.ended",
  "Lynx.Servers.expected",
  "Lynx.Servers.finalState",
  "Lynx.Servers.findBrokenInvariant",
  "Lynx.Servers.holdsExcept",
  "Lynx.Servers.holdsResult",
  "Lynx.Servers.idle",
  "Lynx.Servers.invariably",
  "Lynx.Servers.pidList",
  "Lynx.Servers.publishedOf",
  "Lynx.Servers.publishedStates",
  "Lynx.Servers.reachable",
  "Lynx.Servers.roleStates",
  "Lynx.Servers.root",
  "Lynx.Servers.serverPids",
  "Lynx.Servers.serversAllowed",
  "Lynx.Servers.serversCarry",
  "Lynx.Servers.serversOk",
  "Lynx.Servers.settled",
  "Lynx.Servers.spawnRole",
  "Lynx.Servers.spawnRoles",
  "Lynx.Servers.startServers",
  "Lynx.Servers.statePairs",
  "Lynx.Servers.statesOf",
  "Lynx.Servers.verdict",
  "Lynx.SpawnOptions",
  "Lynx.SpawnOptions.link",
  "Lynx.SpawnOptions.mk",
  "Lynx.SpawnOptions.monitor",
  "Lynx.Term",
  "Lynx.Term.Bitstring.Measure.bytes",
  "Lynx.Term.Bitstring.Measure.lastBits",
  "Lynx.Term.Bitstring.Valid",
  "Lynx.Term.Bitstring.append",
  "Lynx.Term.Bitstring.binarySegment",
  "Lynx.Term.Bitstring.bitSize",
  "Lynx.Term.Bitstring.decodeInteger",
  "Lynx.Term.Bitstring.extract",
  "Lynx.Term.Bitstring.extractWith",
  "Lynx.Term.Bitstring.floatSegment",
  "Lynx.Term.Bitstring.floatWidth",
  "Lynx.Term.Bitstring.instDecidableValid",
  "Lynx.Term.Bitstring.integerBits",
  "Lynx.Term.Bitstring.integerSegment",
  "Lynx.Term.Bitstring.matchBinary",
  "Lynx.Term.Bitstring.matchEnd",
  "Lynx.Term.Bitstring.matchFloat",
  "Lynx.Term.Bitstring.matchInteger",
  "Lynx.Term.Bitstring.matchNarrowFloat",
  "Lynx.Term.Bitstring.matchTail",
  "Lynx.Term.Bitstring.matchUtf16",
  "Lynx.Term.Bitstring.matchUtf32",
  "Lynx.Term.Bitstring.matchUtf8",
  "Lynx.Term.Bitstring.narrowFloatSegment",
  "Lynx.Term.Bitstring.ofBits",
  "Lynx.Term.Bitstring.pack",
  "Lynx.Term.Bitstring.toBits",
  "Lynx.Term.Bitstring.utf16Segment",
  "Lynx.Term.Bitstring.utf32Segment",
  "Lynx.Term.Bitstring.utf8Segment",
  "Lynx.Term.Bitstring.zeroWidth",
  "Lynx.Term.Compare.compareMapViews",
  "Lynx.Term.Compare.compareOn",
  "Lynx.Term.Compare.compareStep",
  "Lynx.Term.Compare.equalLists",
  "Lynx.Term.Compare.equalMaps",
  "Lynx.Term.Compare.equalStep",
  "Lynx.Term.Compare.exactFloatCompare",
  "Lynx.Term.Compare.exactFloatCompareSlow",
  "Lynx.Term.Compare.functionIdentityCompare",
  "Lynx.Term.Compare.functionOrder",
  "Lynx.Term.Compare.identityCompare",
  "Lynx.Term.Compare.lookupBy",
  "Lynx.Term.Compare.mapView",
  "Lynx.Term.Compare.mapViewInsert",
  "Lynx.Term.Compare.optionRel",
  "Lynx.Term.Compare.pidOrder",
  "Lynx.Term.Compare.ratCompare",
  "Lynx.Term.Compare.referenceOrder",
  "Lynx.Term.FiniteFloat",
  "Lynx.Term.FiniteFloat.add",
  "Lynx.Term.FiniteFloat.binary16",
  "Lynx.Term.FiniteFloat.div",
  "Lynx.Term.FiniteFloat.exponent",
  "Lynx.Term.FiniteFloat.fraction",
  "Lynx.Term.FiniteFloat.magnitude",
  "Lynx.Term.FiniteFloat.mk",
  "Lynx.Term.FiniteFloat.mul",
  "Lynx.Term.FiniteFloat.narrow",
  "Lynx.Term.FiniteFloat.narrowInt",
  "Lynx.Term.FiniteFloat.negative",
  "Lynx.Term.FiniteFloat.ofInt",
  "Lynx.Term.FiniteFloat.ofScientific",
  "Lynx.Term.FiniteFloat.sub",
  "Lynx.Term.FiniteFloat.toRat",
  "Lynx.Term.FiniteFloat.widen",
  "Lynx.Term.Fun",
  "Lynx.Term.FunDef",
  "Lynx.Term.FunDef.arity",
  "Lynx.Term.FunDef.entry",
  "Lynx.Term.FunDef.exported",
  "Lynx.Term.FunDef.mk",
  "Lynx.Term.FunDef.module",
  "Lynx.Term.FunDef.name",
  "Lynx.Term.FunEntry",
  "Lynx.Term.FunEntry.apply",
  "Lynx.Term.FunEntry.effectful",
  "Lynx.Term.FunEntry.pure",
  "Lynx.Term.FunTable",
  "Lynx.Term.Marked.hasPidOrRef",
  "Lynx.Term.Marked.hasPidOrRefEntries",
  "Lynx.Term.Marked.hasPidOrRefList",
  "Lynx.Term.Marked.observes",
  "Lynx.Term.Marked.unobserved",
  "Lynx.Term.Marked.unobservedM",
  "Lynx.Term.PureFun",
  "Lynx.Term.atom",
  "Lynx.Term.bitstring",
  "Lynx.Term.compare",
  "Lynx.Term.compareExact",
  "Lynx.Term.cons",
  "Lynx.Term.demonitorOptions",
  "Lynx.Term.equal",
  "Lynx.Term.equalExact",
  "Lynx.Term.false",
  "Lynx.Term.float",
  "Lynx.Term.fuel",
  "Lynx.Term.function",
  "Lynx.Term.getMapKeys",
  "Lynx.Term.identical",
  "Lynx.Term.identicalEntries",
  "Lynx.Term.identicalList",
  "Lynx.Term.insertions",
  "Lynx.Term.instDecidableEqFiniteFloat",
  "Lynx.Term.instReprFiniteFloat",
  "Lynx.Term.integer",
  "Lynx.Term.isMember",
  "Lynx.Term.isStacktrace",
  "Lynx.Term.keysDistinct",
  "Lynx.Term.list",
  "Lynx.Term.map",
  "Lynx.Term.mapEntries",
  "Lynx.Term.mapEnumeration",
  "Lynx.Term.mapLookup",
  "Lynx.Term.mapNames",
  "Lynx.Term.mapNamesEntries",
  "Lynx.Term.mapNamesList",
  "Lynx.Term.mapPut",
  "Lynx.Term.mapPutAll",
  "Lynx.Term.monitorAlias",
  "Lynx.Term.nesting",
  "Lynx.Term.nestingEntries",
  "Lynx.Term.nestingList",
  "Lynx.Term.nil",
  "Lynx.Term.orders",
  "Lynx.Term.pairList?",
  "Lynx.Term.pid",
  "Lynx.Term.properList?",
  "Lynx.Term.reference",
  "Lynx.Term.rename",
  "Lynx.Term.renameEntries",
  "Lynx.Term.renameList",
  "Lynx.Term.sendAfter",
  "Lynx.Term.sendElsewhere",
  "Lynx.Term.sendOptions",
  "Lynx.Term.timerAbsolute",
  "Lynx.Term.true",
  "Lynx.Term.tuple",
  "Lynx.Term.unname",
  "Lynx.Term.unref",
  "Lynx.apply",
  "Lynx.concurrent",
  "Lynx.instBEqTerm",
  "Lynx.instCoeFunResultForallEnvironmentProdOutcome",
  "Lynx.instDispatchExceptException",
  "Lynx.instDispatchResult",
  "Lynx.instInhabitedEnvironment",
  "Lynx.instInhabitedException",
  "Lynx.instInhabitedReceiveTimeout",
  "Lynx.instInhabitedScheduleChoice",
  "Lynx.instInhabitedSpawnOptions",
  "Lynx.instReprCheck",
  "Lynx.instReprEnvironment",
  "Lynx.instReprException",
  "Lynx.instReprOutcome",
  "Lynx.instReprReceiveTimeout",
  "Lynx.instReprRequest",
  "Lynx.instReprScheduleChoice",
  "Lynx.instReprSpawnOptions",
  "Lynx.instReprTerm",
  "Lynx.reachable",
  "Lynx.sequential",
  "main"
]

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
        if (moduleName == "Lynx" || moduleName.startsWith "Lynx.") &&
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

run_cmd do
  let declarations ← liftTermElabM actualDeclarations
  unless declarations == expectedDeclarations do
    let added := declarations.filter (!expectedDeclarations.contains ·)
    let removed := expectedDeclarations.filter (!declarations.contains ·)
    throwError "public declaration snapshot changed:\nUnexpected:\n{lines added}\nMissing:\n{lines removed}"

end LynxTest.PublicApi
