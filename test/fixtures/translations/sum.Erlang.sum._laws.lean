module

public import Lynx
import Lynx.Runner.Elab
public import Erlang.sum
meta import Erlang.sum

@[expose] public section

namespace Erlang.sum._laws

theorem «sum_singleton/1» (x : Lynx.Term) (canonical_x : Lynx.Term.Canonical x)
    (requires : «sum_singleton_requires/1» x = Except.ok Lynx.Term.true) :
    «sum_singleton_ensures/1» x = Except.ok Lynx.Term.true := by
  cases x <;> simp [«sum_singleton_requires/1», «sum_singleton_ensures/1», Erlang.erlang.«is_integer/1», «sum/1», Erlang.lists.«sum/1», Erlang.lists.«sum/2», Erlang.erlang.«==/2»] at requires ⊢

theorem «sum_singleton_again/1» (y : Lynx.Term) (canonical_y : Lynx.Term.Canonical y)
    (requires : «sum_singleton_requires/1» y = Except.ok Lynx.Term.true) :
    «sum_singleton_ensures/1» y = Except.ok Lynx.Term.true := by
  exact «sum_singleton/1» y canonical_y requires

end Erlang.sum._laws
