module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.lists

@[expose] public section

namespace Erlang.«higher@order»

section

set_option «match».ignoreUnusedAlts true

def «map/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_v_F : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.nil => pure Lynx.Term.nil
  | Lynx.Term.cons vHead vTail => do
    let _3 ← Lynx.Dispatcher.pure lynxDispatch _v_F #[vHead]
    let _2 ← «map/2» lynxDispatch vTail _v_F
    pure (Lynx.Term.cons _3 _2)
  | _5 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

def «proper_list/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.nil => pure (Lynx.Term.atom "true")
  | Lynx.Term.cons _2 vTail => «proper_list/1» vTail
  | _3 => pure (Lynx.Term.atom "false")

def «-map_returns_list_requires/2-fun-1-/1» (_6 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure _6

def «-map_returns_list_requires/2-fun-0-/1» (_3 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.tuple #[_3])

def «map_returns_list_requires/2» (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  Lynx.Except.andAlso («proper_list/1» _0) do
    let _8 ←
      pure
          (Lynx.Term.function Bool.false "higher@order" "-map_returns_list_requires/2-fun-1-" 1 #[])
    let _5 ←
      pure
          (Lynx.Term.function Bool.false "higher@order" "-map_returns_list_requires/2-fun-0-" 1 #[])
    Erlang.lists.«member/2» _1 (Lynx.Term.list [_8, _5])

def «map_returns_list_ensures/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term)
    (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _2 ← «map/2» lynxDispatch _0 _1
  Erlang.erlang.«is_list/1» _2

end

end Erlang.«higher@order»
