import LynxTest.ProofAudit
import Lynx.Concurrent.Forced
import Lynx.Concurrent.Trace
import Lynx.Concurrent.Termination
import Lynx.Term
import Lynx.Servers
import Lynx.Concurrent.Elapsed
import Lynx.Concurrent.Rename
import Lynx.Concurrent.Canonical
import Lynx.Concurrent.Closure
import Lynx.Servers.Closed
import Lynx.Servers.Progress
import Lynx.Concurrent.Closure.Fairness
import Lynx.Concurrent.Closure.Reduced
import Lynx.Concurrent.Closure.Reduced.Moves
import Lynx.Equivariant.Servers
import Lynx.Concurrent.Traced
import Lynx.Concurrent.Delivery
import Lynx.Servers.Traced
import Lynx.Servers.Always

/-! Axiom audits of the concurrent model, of `checkSleep`'s soundness proof,
of `check`'s, which rests on it, of laws over servers, of
reaching an outcome by following a schedule, and of
runs of configurations that differ by a renaming of pids and references,
their canonical keys, the closure search over them, and the progress check of
clients over fair paths, of what servers' states settle into and return
to, which takes forced steps alone, and of what each process guarantees of its
own events, along every run, when its code says so. -/

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Termination
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Commute
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Diamond
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Frames
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Sleep
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Forced
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Reduction
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Trace
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.checkSleep_sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.check_sound
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Elapsed
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.check_sound_uncanceled
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.check_of_checkMemo
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.check_of_checkMemoTerm
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.check_of_checkGuided
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.check_of_checkGuidedTerm
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.Checked.sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.concurrent_of_check
  LynxTest.ProofAudit.checkModule `Lynx.Servers
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Servers.concurrent_of_check
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Servers.reachable_of_schedule
  LynxTest.ProofAudit.checkDeclaration ``Lynx.reachable_of_schedule
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.SortBy
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Orders
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Rename
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Canonical
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Closure
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Closure.Core
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Closure.Fairness
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Closure.Reduced
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Closure.Reduced.Moves
  LynxTest.ProofAudit.checkModule `Lynx.Servers.Closed
  LynxTest.ProofAudit.checkModule `Lynx.Servers.Progress
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Traced
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.Run.traced
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Delivery
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.Run.counted
  LynxTest.ProofAudit.checkModule `Lynx.Servers.Traced
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Always.root_run_traced
  LynxTest.ProofAudit.checkModule `Lynx.Servers.Always
  LynxTest.ProofAudit.checkModule `Lynx.Equivariant.GenServer.Shared
  LynxTest.ProofAudit.checkModule `Lynx.Equivariant.GenServer
  LynxTest.ProofAudit.checkModule `Lynx.Equivariant.GenStatem
  LynxTest.ProofAudit.checkModule `Lynx.Equivariant.Servers
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.Renaming.run_rename
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Kernel.Renaming.run_unrename
