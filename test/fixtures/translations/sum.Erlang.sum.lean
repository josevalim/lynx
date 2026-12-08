module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang
public import Erlang.lists

@[expose] public section

namespace Erlang.sum

section

set_option «match».ignoreUnusedAlts true

def «sum/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Erlang.lists.«sum/1» _0

def «sum_singleton_requires/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Erlang.erlang.«is_integer/1» _0

def «sum_singleton_ensures/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _1 ← «sum/1» (Lynx.Term.list [_0])
  Erlang.erlang.«==/2» _1 _0

end

end Erlang.sum
