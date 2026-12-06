import LynxTest.ProofAudit
import Lynx.Concurrent.Forced
import Lynx.Concurrent.Trace
import Lynx.Concurrent.Termination
import Lynx.Concurrent.Confluence
import Lynx.Term
import Lynx.Servers
import Lynx.Concurrent.Elapsed
import Lynx.Concurrent.Rename
import Lynx.Concurrent.Canonical
import Lynx.Concurrent.Closure
import Lynx.Servers.Closed
import Lynx.Equivariant.Servers

/-! Axiom audits of the concurrent model, of `checkSleep`'s soundness proof,
of `check`'s, which rests on it, of laws over servers, of
programs without races, of reaching an outcome by following a schedule, and of
runs of configurations that differ by a renaming of pids and references,
their canonical keys, and the closure search over them. -/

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
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Confluence
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.checkSleep_sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.check_sound
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Elapsed
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.check_sound_uncanceled
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.check_of_checkMemo
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.check_of_checkMemoTerm
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.check_of_checkGuided
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.check_of_checkGuidedTerm
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Checked.sound
  LynxTest.ProofAudit.checkDeclaration ``Lynx.concurrent_of_check
  LynxTest.ProofAudit.checkModule `Lynx.Servers
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Servers.concurrent_of_check
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Servers.reachable_of_schedule
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.RaceFree.of_talks
  LynxTest.ProofAudit.checkDeclaration ``Lynx.reachable_of_schedule
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.SortBy
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Orders
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Rename
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Canonical
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Closure
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Closure.Core
  LynxTest.ProofAudit.checkModule `Lynx.Servers.Closed
  LynxTest.ProofAudit.checkModule `Lynx.Equivariant.Servers
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Renaming.run_rename
  LynxTest.ProofAudit.checkDeclaration ``Lynx.Concurrent.Renaming.run_unrename
