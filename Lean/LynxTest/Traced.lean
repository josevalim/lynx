module

import Lynx
import Lynx.Runner.Traced

/-! `lynx_traced` steps through code judged by `Lynx.Concurrent.Always.Returns`, and
leaves only the obligations of its steps. -/

namespace LynxTest.Traced

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Lynx.Concurrent.Kernel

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
    Returns anything pings self []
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

/-- Sends `ping` to each pid of a list. -/
private def pingAll (dispatcher : Dispatcher) : Term → Result
  | .cons (.pid pid) rest => do
    let _ ← Erlang.erlang.«send/2» dispatcher (.pid pid) (.atom "ping")
    pingAll dispatcher rest
  | _ => pure (.atom "ok")

private theorem pingAll_returns (dispatcher : Dispatcher) (self : PID) (pids : Term) :
    ∀ history, Returns anything pings self history (fun _ value => value = .atom "ok") (fun _ _ => True)
      (pingAll dispatcher pids) := by
  induction pids with
  | cons head rest _ ih =>
    intro history
    cases head <;> unfold pingAll <;> lynx_traced using [ih _]
    all_goals first | exact Guarantee.ofSends_send.mpr rfl | trivial
  | _ => intro history; unfold pingAll; lynx_traced

-- A recursive call is judged by a lemma about it, and what follows goes on
-- from what the lemma says it returns.
example (dispatcher : Dispatcher) (self : PID) (pids : Term) :
    Returns anything pings self [] (fun _ value => value = Term.atom "done") (fun _ _ => True)
      (do
        let _ ← pingAll dispatcher pids
        pure (Term.atom "done") : Result) := by
  lynx_traced using [pingAll_returns dispatcher self pids _]

end LynxTest.Traced
