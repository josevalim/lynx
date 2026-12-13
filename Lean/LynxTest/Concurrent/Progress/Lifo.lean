module

import LynxTest.Concurrent.Progress.Common
-- The check runs the runtime in the interpreter, which needs its compiled code.
meta import LynxTest.Concurrent.Progress.Common

/-! A lock granted to the latest caller to ask for it starves one of three
lockers: the other two can take it in turn forever while it waits, in a fair
path. A module of its own, as the check takes long. -/

namespace LynxTest.Concurrent.Progress.Lifo
open LynxTest.Concurrent.Progress

/-- info: Lynx.Concurrent.Closure.Verdict.starves
  { keys := 4362, edges := 11708, nodes := 11713, productEdges := 29613, components := 94 }
  [3]
  [2733, 2789, 2882, 2951, 3005, 3061, 3164, 3219, 3256, 3296, 3298, 3305, 3376, 3377, 3387, 3422, 3453, 3485, 3487,
   3559, 3560, 3646, 3720, 3792, 3872, 3873, 3932] -/
#guard_msgs in #eval progress [lifo] lockers 3

end LynxTest.Concurrent.Progress.Lifo
