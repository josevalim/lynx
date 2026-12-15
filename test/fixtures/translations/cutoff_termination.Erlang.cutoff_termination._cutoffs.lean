module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Equivariant.Builtins
public import Lynx.Equivariant.Servers

@[expose] public section

namespace Erlang.cutoff_termination._cutoffs

section

set_option «match».ignoreUnusedAlts true

def _root_.Erlang.cutoff_termination.«unavailable/1» (_0 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  Lynx.Except.cutoff ":cutoff_termination.unavailable/1"

theorem _root_.Erlang.cutoff_termination.«unavailable/1».equivariant
    (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ (_root_.Erlang.cutoff_termination.«unavailable/1» _0)
      (_root_.Erlang.cutoff_termination.«unavailable/1» (Lynx.Term.rename ρ _0)) :=
  by lynx_injected_equivariant

end

end Erlang.cutoff_termination._cutoffs
