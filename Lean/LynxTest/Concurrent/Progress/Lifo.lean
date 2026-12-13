module

import LynxTest.Concurrent.Progress.Common
-- The check runs the runtime in the interpreter, which needs its compiled code.
meta import LynxTest.Concurrent.Progress.Common

/-! A lock granted to the latest caller to ask for it starves one of three
lockers: the other two can take it in turn forever while it waits, in a fair
path. A module of its own, as the check takes long. It takes forced steps alone
(`reduce`), as exploring every step of every key takes minutes in the
interpreter. It exercises the reducing mode, which nothing proves sound yet:
only the check exploring every step is (`progressChecked`). -/

namespace LynxTest.Concurrent.Progress.Lifo
open LynxTest.Concurrent.Progress

/-- info: Lynx.Concurrent.Closure.Verdict.starves
  { keys := 5963, edges := 16326, nodes := 16172, productEdges := 42080, components := 125 }
  [3]
  [3770, 3830, 3877, 3940, 3942, 4096, 4100, 4163, 4206, 4266, 4269, 4399, 4403, 4462, 4489, 4536, 4548, 4549, 4644,
   4646, 4657, 4658, 4703, 4728, 4769, 4771, 4780, 4853, 4854, 4957, 4958, 5037, 5135, 5204, 5307, 5308, 5371, 5372,
   5474] -/
#guard_msgs in #eval progress [lifo] lockers 3 (reduce := true)

end LynxTest.Concurrent.Progress.Lifo
