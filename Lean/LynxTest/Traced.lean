module

import Lynx
import Lynx.Runner.Traced

/-! `lynx_traced` steps through code judged by `Lynx.Result.Returns`, and
leaves only the obligations of its steps. -/

namespace LynxTest.Traced

open Lynx Lynx.Concurrent

private def anything : Allowed := .ofRecords fun _ _ => True

/-- Every process sends only `ping`. -/
private def pings : Guarantee :=
  .ofSends (fun _ _ message => message = .atom "ping") (fun _ _ _ => True) (fun _ _ _ => True)

/-- Sends `ping` or `pong` to itself, as `count` is positive or not, then
receives `ping` or times out. -/
private def echo (dispatcher : Dispatcher) (count : Int) : Result := do
  let me ← Erlang.erlang.«self/0» dispatcher
  let _ ← Erlang.erlang.«send/2» dispatcher me (.atom (if 0 < count then "ping" else "pong"))
  Result.receiveWith (.atom "infinity") (fun _ message => match message with | .atom "ping" => some () | _ => none)
    fun | some () => pure (.atom "pong") | none => pure (.atom "timeout")

-- It reads the pid, splits on the condition, sends, and selects the clause the
-- message matched, leaving what the guarantee says of each send and receive,
-- and what each clause returns.
example (dispatcher : Dispatcher) (self : PID) (count : Int) (positive : 0 < count) :
    Result.Returns anything pings self []
      (fun history value => (value = .atom "pong" ∧
        ∃ sender, history = [.receive self sender (.atom "ping"), .send self self (.atom "ping")]) ∨
        value = .atom "timeout") (fun _ _ => True) (echo dispatcher count) := by
  unfold echo
  lynx_traced [positive]
  all_goals first
    | exact Guarantee.ofSends_send.mpr rfl
    | exact fun _ _ _ => Guarantee.ofSends_silent rfl fun _ _ => trivial
    | exact Guarantee.ofSends_silent rfl fun _ _ => trivial
    | exact .inl ⟨rfl, _, rfl⟩
    | exact .inr rfl

end LynxTest.Traced
