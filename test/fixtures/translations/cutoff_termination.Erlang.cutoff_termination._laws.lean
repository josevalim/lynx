module

public import Lynx
import Lynx.Runner.Elab
public import Erlang.cutoff_termination._cutoffs
public import Erlang.cutoff_termination
meta import Erlang.cutoff_termination._cutoffs
meta import Erlang.cutoff_termination

@[expose] public section

namespace Erlang.cutoff_termination._laws

theorem «returns/1» (value : Lynx.Term) (canonical_value : Lynx.Term.Canonical value)
    (requires : «returns_requires/1» value = Except.ok Lynx.Term.true) :
    «returns_ensures/1» value = Except.ok Lynx.Term.true := by
  have actual : value = .atom "true" := by simpa [«returns_requires/1»] using requires
  subst value
  simp [«returns_ensures/1», «choose/1»]

end Erlang.cutoff_termination._laws
