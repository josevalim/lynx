module

public import Lynx
import Lynx.Runner.Elab

@[expose] public section

namespace Erlang.cutoff_termination._cutoffs

section

set_option «match».ignoreUnusedAlts true

def _root_.Erlang.cutoff_termination.«unavailable/1» (_0 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  Lynx.Except.cutoff ":cutoff_termination.unavailable/1"

end

end Erlang.cutoff_termination._cutoffs
