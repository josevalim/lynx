module

public section

/-- Close a decidable goal by kernel evaluation, as `decide +kernel` does, but
fail at once when the kernel does not reduce it to `true`: `decide`'s own
failure message re-reduces the goal with the elaborator, which on concurrent
checks can take minutes and gigabytes. -/
macro "decide_check" : tactic =>
  `(tactic| first | decide +kernel | fail "the kernel did not evaluate the check to `true`")
