module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.atomics
meta import LynxTest.ProofAudit
import Lynx
import LynxTest.Decide
import Lynx.Runner.Elab
import all Lynx.Concurrent.Closure
-- The reaches search runs the runtime in compiled code, which needs its imports compiled.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.atomics
-- The closure search runs the runtime in the interpreter, which needs its compiled code.
meta import Lynx
meta import Lynx.Modules
meta import all Lynx.Concurrent.Closure
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! Arrays of atomics, which every process holding their reference shares.
Each operation is one step every process sees at once, and arrays outlive the
process that created them. -/

namespace LynxTest.Modules.Atomics
open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel.Closure Erlang Erlang.erlang Lynx.Concurrent.Kernel

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

private def one : Term := .integer 1

/-- Children that each take the array and the root's PID: one adds `1` and
sends what it read back, one adds `1` by reading and then writing, one swaps
`0` for its tag, sending its tag and what it got back, and one creates an array holding `7`
and sends it before it ends. -/
private def functions : Term.FunTable := [
  { module := "test", name := "adds", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [array, root] => do
        let value ← atomics.«add_get/3» dispatcher array one one
        «send/2» dispatcher root value
      | _ => .error .exhausted },
  { module := "test", name := "reads_then_writes", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [array, root] => do
        let value ← atomics.«get/2» dispatcher array one
        match value with
        | .integer value =>
          let _ ← atomics.«put/3» dispatcher array one (.integer (value + 1))
          «send/2» dispatcher root (.atom "done")
        | _ => .error .exhausted
      | _ => .error .exhausted },
  { module := "test", name := "swaps", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [array, root, tag] => do
        let reply ← atomics.«compare_exchange/4» dispatcher array one (.integer 0) tag
        «send/2» dispatcher root (.tuple #[tag, reply])
      | _ => .error .exhausted },
  { module := "test", name := "creates", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root] => do
        let array ← atomics.«new/2» dispatcher one .nil
        let _ ← atomics.«put/3» dispatcher array one (.integer 7)
        «send/2» dispatcher root array
      | _ => .error .exhausted }]

private def dispatcher : Dispatcher := Dispatcher.ofTable functions 1

private def child (name : String) (captures : Array Term) : Term := .function false "test" name 0 captures

/-- Accept exactly one outcome, for proofs over every schedule. -/
private def only (expected : Term) : Outcome Term → Bool
  | .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | _ => false

/-- Accept any of the given results. -/
private def oneOf (expected : List Term) : Outcome Term → Bool
  | .ok actual => expected.any fun candidate => Term.equalExact (Term.fuel candidate actual) candidate actual
  | _ => false

/-- Accept exactly one result, to find a run reaching it. -/
private def exactly (expected : Term) : Outcome Term → Bool
  | .ok actual => expected.identical actual
  | _ => false

private theorem eq_of_exactly {expected : Term} {outcome : Outcome Term}
    (accepted : exactly expected outcome = true) : outcome = .ok expected := by
  cases outcome with
  | ok actual => simp only [exactly] at accepted; rw [Term.eq_of_identical accepted]
  | _ => simp [exactly] at accepted

/-- What an operation returns, or the reason it raised. -/
private def attempt (computation : Result) : Result :=
  Result.handle computation fun exception => .ok (.tuple #[.atom "error", exception.reason])

/-! ### One process -/

/-- Operations on one array, as OTP's `erl_bif_atomics.c` answers them: values
wrap around, a failed exchange returns what the atomic holds, unsigned arrays
read their 64-bit patterns, and indexes, values out of range and references
that name no array raise `badarg`. A reference made after an array is another
one. -/
theorem one_process :
    Concurrent.Kernel.check (only (.tuple #[
        .integer (-9223372036854775808), .integer 3, .atom "ok", .integer 4, .integer 5,
        .tuple #[.atom "error", .atom "badarg"], .tuple #[.atom "error", .atom "badarg"],
        .tuple #[.atom "error", .atom "badarg"], .integer 18446744073709551615, .atom "false",
        .map [(.atom "max", .integer 18446744073709551615), (.atom "memory", .integer 56),
          (.atom "min", .integer 0), (.atom "size", .integer 2)]]) ·.outcome) 64
      (.start {} (do
        let signed ← atomics.«new/2» dispatcher one .nil
        let _ ← atomics.«put/3» dispatcher signed one (.integer 9223372036854775807)
        let wrapped ← atomics.«add_get/3» dispatcher signed one one
        let _ ← atomics.«put/3» dispatcher signed one (.integer 3)
        let failed ← atomics.«compare_exchange/4» dispatcher signed one (.integer 0) (.integer 4)
        let swapped ← atomics.«compare_exchange/4» dispatcher signed one (.integer 3) (.integer 4)
        let previous ← atomics.«exchange/3» dispatcher signed one (.integer 5)
        let current ← atomics.«get/2» dispatcher signed one
        let outside ← attempt (atomics.«get/2» dispatcher signed (.integer 2))
        let large ← attempt (atomics.«put/3» dispatcher signed one (.integer 9223372036854775808))
        let plain ← «make_ref/0» dispatcher
        let named ← attempt (atomics.«get/2» dispatcher plain one)
        let unsigned ← atomics.«new/2» dispatcher (.integer 2) (.cons (.tuple #[.atom "signed", .atom "false"]) .nil)
        let below ← atomics.«add_get/3» dispatcher unsigned (.integer 2) (.integer (-1))
        let info ← atomics.«info/1» dispatcher unsigned
        pure (.tuple #[wrapped, failed, swapped, previous, current, outside, large, named, below,
          .atom (if Term.equalExact (Term.fuel plain signed) plain signed then "true" else "false"), info]))) = true := by
  decide_check

/-- `new/2` reads its options before its arity: invalid options, including an
improper list, raise `badarg` whatever the arity, an arity of `0` raises
`badarg`, and one whose memory does not fit in a machine word `system_limit`
(OTP's commit 3f7a602). -/
theorem new_errors :
    Concurrent.Kernel.check (only (.tuple #[.atom "badarg", .atom "badarg", .atom "badarg", .atom "system_limit",
        .atom "system_limit"]) ·.outcome) 64
      (.start {} (do
        let reason := fun computation => Result.handle (computation >>= fun _ => .ok (.atom "ok"))
          fun exception => .ok exception.reason
        let improper ← reason (atomics.«new/2» dispatcher (.integer 18446744073709551616)
          (.cons (.tuple #[.atom "signed", .atom "true"]) (.atom "tail")))
        let zero ← reason (atomics.«new/2» dispatcher (.integer 0) .nil)
        let negative ← reason (atomics.«new/2» dispatcher (.integer (-1)) .nil)
        let wide ← reason (atomics.«new/2» dispatcher (.integer 18446744073709551616) .nil)
        let overflowing ← reason (atomics.«new/2» dispatcher (.integer 2305843009213693950) .nil)
        pure (.tuple #[improper, zero, negative, wide, overflowing]))) = true := by
  decide_check

/-! ### Races -/

/-- Two processes adding at once read `1` and `2`, in either order, and lose
no update. -/
private def addsTwice : Result := do
  let root ← «self/0» dispatcher
  let array ← atomics.«new/2» dispatcher one .nil
  let _ ← «spawn/1» dispatcher (child "adds" #[array, root])
  let _ ← «spawn/1» dispatcher (child "adds" #[array, root])
  let first ← receiveAny
  let second ← receiveAny
  let total ← atomics.«get/2» dispatcher array one
  pure (.tuple #[first, second, total])

theorem adds_twice :
    Concurrent.Kernel.check (oneOf [.tuple #[.integer 1, .integer 2, .integer 2], .tuple #[.integer 2, .integer 1, .integer 2]]
      ·.outcome) 64 (.start {} addsTwice) = true := by decide_check

theorem adds_twice_in_order : Lynx.reachable addsTwice (.ok (.tuple #[.integer 1, .integer 2, .integer 2])) :=
  Lynx.reachable_of_schedule addsTwice (exactly (.tuple #[.integer 1, .integer 2, .integer 2])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem adds_twice_out_of_order : Lynx.reachable addsTwice (.ok (.tuple #[.integer 2, .integer 1, .integer 2])) :=
  Lynx.reachable_of_schedule addsTwice (exactly (.tuple #[.integer 2, .integer 1, .integer 2])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- Two processes adding by reading and then writing may lose an update. -/
private def readsThenWritesTwice : Result := do
  let root ← «self/0» dispatcher
  let array ← atomics.«new/2» dispatcher one .nil
  let _ ← «spawn/1» dispatcher (child "reads_then_writes" #[array, root])
  let _ ← «spawn/1» dispatcher (child "reads_then_writes" #[array, root])
  let _ ← receiveAny
  let _ ← receiveAny
  atomics.«get/2» dispatcher array one

theorem reads_then_writes_twice :
    Concurrent.Kernel.check (oneOf [.integer 1, .integer 2] ·.outcome) 64 (.start {} readsThenWritesTwice) = true := by
  decide_check

theorem reads_then_writes_loses : Lynx.reachable readsThenWritesTwice (.ok (.integer 1)) :=
  Lynx.reachable_of_schedule readsThenWritesTwice (exactly (.integer 1)) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- Of two processes exchanging `0` at once, exactly one does, and the other
reads the winner's tag. -/
private def exchanges : Result := do
        let root ← «self/0» dispatcher
        let array ← atomics.«new/2» dispatcher one .nil
        let _ ← «spawn/1» dispatcher (child "swaps" #[array, root, .integer 1])
        let _ ← «spawn/1» dispatcher (child "swaps" #[array, root, .integer 2])
        let reply := fun tag : Int => Result.receive .infinity (fun _ _ message => match message with
          | .tuple ⟨[.integer sent, reply]⟩ => if sent == tag then some reply else none
          | _ => none) fun
            | some reply => .ok reply
            | none => .ok .nil
        let first ← reply 1
        let second ← reply 2
        pure (.tuple #[first, second])

theorem one_exchange_wins :
    Concurrent.Kernel.check (oneOf [.tuple #[.atom "ok", .integer 1], .tuple #[.integer 2, .atom "ok"]] ·.outcome) 64
      (.start {} exchanges) = true := by
  decide_check

theorem first_exchange_wins : Lynx.reachable exchanges (.ok (.tuple #[.atom "ok", .integer 1])) :=
  Lynx.reachable_of_schedule exchanges (exactly (.tuple #[.atom "ok", .integer 1])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem second_exchange_wins : Lynx.reachable exchanges (.ok (.tuple #[.integer 2, .atom "ok"])) :=
  Lynx.reachable_of_schedule exchanges (exactly (.tuple #[.integer 2, .atom "ok"])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- Three processes creating arrays at once each get their own, and the arrays
are kept in the order of their references, so every order of creating them
reaches the same state. -/
private def createsThree : Result := do
  let root ← «self/0» dispatcher
  let _ ← «spawn/1» dispatcher (child "creates" #[root])
  let _ ← «spawn/1» dispatcher (child "creates" #[root])
  let _ ← «spawn/1» dispatcher (child "creates" #[root])
  let first ← receiveAny
  let second ← receiveAny
  let third ← receiveAny
  let _ ← atomics.«add/3» dispatcher first one one
  let a ← atomics.«get/2» dispatcher first one
  let b ← atomics.«get/2» dispatcher second one
  let c ← atomics.«get/2» dispatcher third one
  pure (.tuple #[a, b, c])

theorem creates_three :
    Concurrent.Kernel.check (only (.tuple #[.integer 8, .integer 7, .integer 7]) ·.outcome) 128
      (.start {} createsThree) = true := by
  decide_check

/-- An array outlives the process that created it. -/
theorem outlives_creator :
    Concurrent.Kernel.check (only (.integer 7) ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let _ ← «spawn_monitor/1» dispatcher (child "creates" #[root])
        let array ← receiveAny
        let _ ← receiveAny
        atomics.«get/2» dispatcher array one)) = true := by
  decide_check

/-- A monitor signal waits until its sender is scheduled out, and writing an
atomic does not schedule it out: a process that sees the write and kills the
monitored process may find it before the monitor does, which then reports
`noproc`, or after, which reports `killed`. -/
private def killsOnceSeen (dispatcher : Dispatcher) (captures : Array Term) : Result :=
  match captures.toList with
  | [array, root, target] => do
    let seen ← atomics.«get/2» dispatcher array one
    let _ ← «send/2» dispatcher root (.tuple #[.atom "seen", seen])
    «exit/2» dispatcher target (.atom "kill")
  | _ => .error .exhausted

private def monitorTable : Term.FunTable := [
  { module := "test", name := "waits", arity := 0, entry := .effectful fun _ _ _ => receiveAny },
  { module := "test", name := "kills", arity := 0, entry := .effectful fun dispatcher captures _ =>
      killsOnceSeen dispatcher captures }]

private def monitors : Dispatcher := Dispatcher.ofTable monitorTable 1

private def writesWhileMonitoring : Result := do
  let root ← «self/0» monitors
  let array ← atomics.«new/2» monitors one .nil
  let target ← «spawn/1» monitors (child "waits" #[])
  let _ ← «spawn/1» monitors (child "kills" #[array, root, target])
  let _ ← «monitor/2» monitors (.atom "process") target
  let _ ← atomics.«put/3» monitors array one one
  let seen ← Result.receive .infinity (fun _ _ message => match message with
    | .tuple ⟨[.atom "seen", seen]⟩ => some seen
    | _ => none) fun
      | some seen => .ok seen
      | none => .ok .nil
  let reason ← Result.receive .infinity (fun _ _ message => match message with
    | .tuple ⟨[.atom "DOWN", _, _, _, reason]⟩ => some reason
    | _ => none) fun
      | some reason => .ok reason
      | none => .ok .nil
  pure (.tuple #[seen, reason])

theorem seen_write_before_monitor :
    Lynx.reachable writesWhileMonitoring (.ok (.tuple #[one, .atom "noproc"])) :=
  Lynx.reachable_of_schedule writesWhileMonitoring (exactly (.tuple #[one, .atom "noproc"])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem seen_write_after_monitor :
    Lynx.reachable writesWhileMonitoring (.ok (.tuple #[one, .atom "killed"])) :=
  Lynx.reachable_of_schedule writesWhileMonitoring (exactly (.tuple #[one, .atom "killed"])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- Creating an array observes no monitor signal its process parked, which
waits until the array's reference is sent: the process killing the monitored
one may still find it before the monitor does, or after. -/
private def createsWhileMonitoring : Result := do
  let root ← «self/0» monitors
  let target ← «spawn/1» monitors (child "waits" #[])
  let _ ← «monitor/2» monitors (.atom "process") target
  let array ← atomics.«new/2» monitors one .nil
  let _ ← atomics.«put/3» monitors array one one
  let _ ← «spawn/1» monitors (child "kills" #[array, root, target])
  let reason ← Result.receive .infinity (fun _ _ message => match message with
    | .tuple ⟨[.atom "DOWN", _, _, _, reason]⟩ => some reason
    | _ => none) fun
      | some reason => .ok reason
      | none => .ok .nil
  pure reason

theorem created_before_monitor : Lynx.reachable createsWhileMonitoring (.ok (.atom "noproc")) :=
  Lynx.reachable_of_schedule createsWhileMonitoring (exactly (.atom "noproc")) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem created_after_monitor : Lynx.reachable createsWhileMonitoring (.ok (.atom "killed")) :=
  Lynx.reachable_of_schedule createsWhileMonitoring (exactly (.atom "killed")) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-! ### Any number of turns -/

/-- The root process is still running. -/
private def lives : Config Term → Bool
  | .running _ tasks _ _ => tasks.any (·.1 == [])
  | .start .. => true

/-- A worker that, for each message, adds `1` to the array it holds and takes
it away again, replying what it read in between, forever. -/
private def worker (dispatcher : Dispatcher) (array : Term) : Result :=
  .request (.iterate 1000 .nil) fun _ => do
    let request ← receiveAny
    let .tuple #[from_, _] := request | .ok .nil
    let value ← atomics.«add_get/3» dispatcher array one one
    let _ ← atomics.«add/3» dispatcher array one (.integer (-1))
    let _ ← «send/2» dispatcher from_ value
    .request (.iterate 0 .nil) fun _ => .ok .nil

private def turnsTable : Term.FunTable := [
  { module := "test", name := "worker", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [array] => worker dispatcher array
      | _ => .error .exhausted }]

private def turns : Dispatcher := Dispatcher.ofTable turnsTable 1

/-- The root asks the worker forever, with a fresh tag each turn, and fails if
it ever reads anything but `1`. The array it shares with the worker repeats up
to renaming the references each turn allocates, so the closure closes. -/
private def asksForever : Result := do
  let array ← atomics.«new/2» turns one .nil
  let child ← «spawn/1» turns (.function false "test" "worker" 0 #[array])
  .request (.iterate 1000 .nil) fun _ => do
    let me ← «self/0» turns
    let tag ← «make_ref/0» turns
    let _ ← «send/2» turns child (.tuple #[me, tag])
    let value ← receiveAny
    if value == one then .request (.iterate 0 .nil) fun _ => .ok .nil
    else .error (.error (.atom "unexpected"))

#guard closed asksForever lives 1000

/-- A loop that counts its turns only in an array, and fails on its third:
the search tells configurations apart by their arrays, so it finds the run. -/
private def countsInArray : Result := do
  let array ← atomics.«new/2» turns one .nil
  .request (.iterate 1000 .nil) fun _ => do
    let count ← atomics.«add_get/3» turns array one one
    if count == .integer 3 then .error (.error (.atom "third"))
    else .request (.iterate 0 .nil) fun _ => .ok .nil

#guard closureSize countsInArray 100 |>.isSome
#guard !closed countsInArray lives 100

/-- Arrays are never freed, so a loop creating one each turn never closes. -/
private def createsEachTurn : Result :=
  .request (.iterate 1000 .nil) fun _ => do
    let _ ← atomics.«new/2» turns one .nil
    .request (.iterate 0 .nil) fun _ => .ok .nil

#guard closureSize createsEachTurn 100 == none

end LynxTest.Modules.Atomics

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Modules.Atomics
