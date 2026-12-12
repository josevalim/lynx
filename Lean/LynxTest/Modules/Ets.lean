module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.ets
meta import LynxTest.ProofAudit
import Lynx
import Lynx.Runner.Elab
-- The reaches search runs the runtime in compiled code, which needs its imports compiled.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.ets
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! ETS tables created with the default options: a protected `set` that every
process reads, that only its owner writes, and that is deleted when its owner
exits. -/

namespace LynxTest.Modules.Ets
open Lynx Erlang Erlang.erlang

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

private def object (key value : Term) : Term := .tuple #[key, value]

private def a : Term := .atom "a"
private def b : Term := .atom "b"

/-- Children that each take a table and the root's PID: one looks up `a` and
sends what it found, one inserts `{a, 2}` and sends what it got back, and one
creates a table holding `{a, 1}`, sends it, and ends. -/
private def functions : Term.FunTable := [
  { module := "test", name := "reads", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root] => do
        let found ← ets.«lookup/2» dispatcher table a
        «send/2» dispatcher root found
      | _ => .error .exhausted },
  { module := "test", name := "writes", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root] => do
        let reply ← Result.handle (ets.«insert/2» dispatcher table (object a (.integer 2)))
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        «send/2» dispatcher root reply
      | _ => .error .exhausted },
  { module := "test", name := "creates", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root] => do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        «send/2» dispatcher root table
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

private def list (terms : List Term) : Term := terms.foldr .cons .nil

/-! ### One process -/

/-- Operations on one table, as `erl_db.c` answers them: an object replaces
the one with its key, keys compare exactly, a list inserts every object,
deleting a key removes its object, and a deleted table, a plain reference or
an improper list raise `badarg`. -/
theorem one_process :
    Concurrent.check (only (list [
        list [object a (.integer 2)], .nil, list [object b (.integer 3)], .nil,
        .tuple #[.atom "error", .atom "badarg"], .tuple #[.atom "error", .atom "badarg"],
        .tuple #[.atom "error", .atom "badarg"]]) ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 2))
        let _ ← ets.«insert/2» dispatcher table (list [object b (.integer 3), object (.integer 1) .nil])
        let replaced ← ets.«lookup/2» dispatcher table a
        -- 1.0 is not the key 1.
        let inexact ← ets.«lookup/2» dispatcher table
          (.float ⟨false, ⟨1023, by decide⟩, ⟨0, by decide⟩⟩)
        let listed ← ets.«lookup/2» dispatcher table b
        let _ ← ets.«delete/2» dispatcher table (.integer 1)
        let deleted ← ets.«lookup/2» dispatcher table (.integer 1)
        let improper ← attempt (ets.«insert/2» dispatcher table (.cons (object a .nil) (object b .nil)))
        let plain ← «make_ref/0» dispatcher
        let unnamed ← attempt (ets.«lookup/2» dispatcher plain a)
        let _ ← ets.«delete/1» dispatcher table
        let dropped ← attempt (ets.«lookup/2» dispatcher table a)
        pure (list [replaced, inexact, listed, deleted, improper, unnamed, dropped]))) = true := by
  decide +kernel

/-! ### Processes -/

/-- Another process reads a protected table, but writing it raises `badarg`. -/
theorem protected_from_others :
    Concurrent.check (only (.tuple #[list [object a (.integer 1)], .tuple #[.atom "error", .atom "badarg"]])
      ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← «spawn/1» dispatcher (child "writes" #[table, root])
        let written ← receiveAny
        let _ ← «spawn/1» dispatcher (child "reads" #[table, root])
        let read ← receiveAny
        pure (.tuple #[read, written]))) = true := by
  decide +kernel

/-- A reader racing the owner's write finds the object before or after it. -/
private def readsWhileWriting : Result := do
  let root ← «self/0» dispatcher
  let table ← ets.«new/2» dispatcher (.atom "t") .nil
  let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
  let _ ← «spawn/1» dispatcher (child "reads" #[table, root])
  let _ ← ets.«insert/2» dispatcher table (object a (.integer 2))
  receiveAny

theorem reads_while_writing :
    Concurrent.check (oneOf [list [object a (.integer 1)], list [object a (.integer 2)]] ·.outcome) 64
      (.start {} readsWhileWriting) = true := by
  decide +kernel

theorem reads_before_write : Lynx.reachable readsWhileWriting (.ok (list [object a (.integer 1)])) :=
  Lynx.reachable_of_schedule readsWhileWriting (exactly (list [object a (.integer 1)])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem reads_after_write : Lynx.reachable readsWhileWriting (.ok (list [object a (.integer 2)])) :=
  Lynx.reachable_of_schedule readsWhileWriting (exactly (list [object a (.integer 2)])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- A table is deleted as its owner ends, before the owner's `DOWN` is sent
(the `USING_DB` phase of `erts_continue_exit_process` precedes its monitors):
a process that receives the `DOWN` finds no table. -/
theorem deleted_before_down :
    Concurrent.check (only (.tuple #[.atom "error", .atom "badarg"]) ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let _ ← «spawn_monitor/1» dispatcher (child "creates" #[root])
        let table ← receiveAny
        let _ ← receiveAny
        attempt (ets.«lookup/2» dispatcher table a))) = true := by
  decide +kernel

end LynxTest.Modules.Ets

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Modules.Ets
