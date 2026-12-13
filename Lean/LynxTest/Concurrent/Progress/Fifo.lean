module

import LynxTest.Concurrent.Progress.Common
-- The check runs the runtime in the interpreter, which needs its compiled code.
meta import LynxTest.Concurrent.Progress.Common

/-! Three lockers of a lock granted in the order they ask for it each take it
again, in every fair path. A module of its own, as the check takes long. -/

namespace LynxTest.Concurrent.Progress.Fifo
open LynxTest.Concurrent.Progress

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 5923, edges := 16250, nodes := 16056, productEdges := 41860, components := 123 } -/
#guard_msgs in #eval progress [fifo] lockers 3

end LynxTest.Concurrent.Progress.Fifo
