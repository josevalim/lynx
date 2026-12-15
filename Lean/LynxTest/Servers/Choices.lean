module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx
import LynxTest.Decide
import Lynx.Servers
import LynxTest.Servers.Common
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! Laws over servers whose clients choose. -/

namespace LynxTest.Servers
open Lynx Lynx.Servers Erlang.erlang

/-- Choose a value of a domain, as a client does. -/
private def chooseFrom (domain : List Term) : Result := .request (.choose domain) .ok

/-- Receive a queued message, or `timeout` when there is none. -/
private def poll : Result :=
  .receive .immediate (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

private def pairOf (first second : Int) : Term := .tuple #[.integer first, .integer second]

/-- Exploration follows every value a process chooses. -/
theorem choose_follows_every_value :
    Concurrent.Kernel.check (oneOf [.integer 1, .integer 2, .integer 3]) 8
      (.start {} (chooseFrom [.integer 1, .integer 2, .integer 3])) = true := by
  decide_check

theorem choose_reaches_every_value :
    Concurrent.Kernel.check (oneOf [.integer 1, .integer 2]) 8
      (.start {} (chooseFrom [.integer 1, .integer 2, .integer 3])) = false := by
  decide_check

/-- A child chooses a value and sends it, while its parent chooses one too:
taking each process's choices alone still reaches every pair. -/
private def choosingPair : Result :=
  .get fun env => .schedule {} (do
      let value ← chooseFrom [.integer 1, .integer 2]
      .send env.currentPid value (.ok .nil))
    fun _ => do
      let chosen ← chooseFrom [.integer 1, .integer 2]
      let received ← receiveAny
      .ok (.tuple #[received, chosen])

theorem choices_combine :
    Concurrent.Kernel.check (oneOf [pairOf 1 1, pairOf 1 2, pairOf 2 1, pairOf 2 2]) 32 (.start {} choosingPair) = true := by
  decide_check

theorem choices_reach_every_pair :
    Concurrent.Kernel.check (oneOf [pairOf 1 1, pairOf 1 2, pairOf 2 1]) 32 (.start {} choosingPair) = false := by
  decide_check

/-- A process killed while it chooses sends nothing, and otherwise sends
what it chose. -/
private def killedChooser : Result :=
  .get fun env => .schedule {} (do
      let value ← chooseFrom [.atom "a", .atom "b"]
      .send env.currentPid value (.ok .nil))
    fun child => do
      let _ ← «exit/2» deep (.pid child) (.atom "kill")
      poll

theorem killed_chooser :
    Concurrent.Kernel.check (oneOf [.atom "a", .atom "b", .atom "timeout"]) 32 (.start {} killedChooser) = true := by
  decide_check

theorem killed_chooser_may_send_each :
    (Concurrent.Kernel.check (oneOf [.atom "a", .atom "timeout"]) 32 (.start {} killedChooser) ||
      Concurrent.Kernel.check (oneOf [.atom "b", .atom "timeout"]) 32 (.start {} killedChooser) ||
      Concurrent.Kernel.check (oneOf [.atom "a", .atom "b"]) 32 (.start {} killedChooser)) = false := by
  decide_check

/-- A chooser trapping exits keeps choosing when an exit signal reaches it, and
receives it as a message. -/
private def trappingChooser : Result :=
  .get fun env => .schedule {} (do
      let _ ← «process_flag/2» deep (.atom "trap_exit") (.atom "true")
      .send env.currentPid (.atom "ready") (do
        let value ← chooseFrom [.atom "a", .atom "b"]
        let signal ← receiveAny
        .send env.currentPid (.tuple #[value, signal]) (.ok .nil)))
    fun child => do
      let _ ← receiveAny
      let _ ← «exit/2» deep (.pid child) (.atom "boom")
      receiveAny

private def exitFrom (value : String) : Term :=
  .tuple #[.atom value, .tuple #[.atom "EXIT", .pid [], .atom "boom"]]

theorem trapping_chooser_keeps_choosing :
    Concurrent.Kernel.check (oneOf [exitFrom "a", exitFrom "b"]) 64 (.start {} trappingChooser) = true := by
  decide_check

theorem trapping_chooser_reaches_every_value :
    Concurrent.Kernel.check (oneOf [exitFrom "a"]) 64 (.start {} trappingChooser) = false := by
  decide_check

/-- A message reaching a chooser is handled before or after it chooses. -/
private def messagedChooser : Result :=
  .get fun env => .schedule {} (do
      let value ← chooseFrom [.atom "a", .atom "b"]
      let message ← receiveAny
      .send env.currentPid (.tuple #[value, message]) (.ok .nil))
    fun child => .send child (.atom "hi") receiveAny

theorem messaged_chooser :
    Concurrent.Kernel.check (oneOf [.tuple #[.atom "a", .atom "hi"], .tuple #[.atom "b", .atom "hi"]]) 32
      (.start {} messagedChooser) = true := by
  decide_check

/-- Choosing from no value never continues: the run deadlocks. `Lynx.Client.choose/1`
raises instead before choosing. -/
theorem choose_nothing_deadlocks :
    Concurrent.Kernel.check (·.outcome matches .deadlock) 8 (.start {} (chooseFrom [])) = true := by
  decide_check

end LynxTest.Servers
