module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.functions

section

set_option «match».ignoreUnusedAlts true

def «make/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.function Bool.false "functions" "-make/1-fun-0-" 1 #[_0])

def «-make/1-fun-0-/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Erlang.erlang.«+/2» _0 _1

def «explicit/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term :=
  Erlang.erlang.«apply/2» lynxDispatch _0 _1

def «inc/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Erlang.erlang.«+/2» _0 (Lynx.Term.integer 1)

def «zero/0» : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.integer 0)

def «remember/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  Erlang.erlang.«put/2» lynxDispatch (Lynx.Term.atom "last") _0

def «make_store/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.function Bool.false "functions" "-make_store/1-fun-0-" 1 #[_0])

def «-make_store/1-fun-0-/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term :=
  Erlang.erlang.«put/2» lynxDispatch _0 _1

def «references/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let vFirst ← Erlang.erlang.«make_ref/0» lynxDispatch
  let vSecond ← Erlang.erlang.«make_ref/0» lynxDispatch
  let _5 ← Lynx.Result.ofExcept (Erlang.erlang.«is_reference/1» vFirst)
  let _4 ← Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» vFirst vSecond)
  let _3 ← pure (Lynx.Term.map (Lynx.Term.mapPutAll [] [(vFirst, vSecond)]))
  pure (Lynx.Term.tuple #[_5, _4, _3])

def «calls_by_name/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let vInc ← Erlang.erlang.«make_fun/3» lynxDispatch _0 (Lynx.Term.atom "inc") (Lynx.Term.integer 1)
  let _5 ← Erlang.erlang.«apply/3» lynxDispatch _0 (Lynx.Term.atom "inc") (Lynx.Term.list [_1])
  let _4 ← Erlang.erlang.«apply/3» lynxDispatch _0 (Lynx.Term.atom "inc") (Lynx.Term.list [_1])
  let _3 ← Lynx.Dispatcher.call lynxDispatch vInc #[_1]
  pure (Lynx.Term.tuple #[_5, _4, _3])

def «captured_closures/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let vF ← Lynx.Result.ofExcept («make/1» _0)
  let _2 ← Lynx.Result.ofExcept (Erlang.erlang.«+/2» _0 (Lynx.Term.integer 10))
  let vG ← Lynx.Result.ofExcept («make/1» _2)
  let vA ← Lynx.Dispatcher.call lynxDispatch vF #[Lynx.Term.integer 1]
  let vB ← Lynx.Dispatcher.call lynxDispatch vG #[Lynx.Term.integer 2]
  Lynx.Result.ofExcept (Erlang.erlang.«+/2» vA vB)

def «zero_arity_calls/0» (lynxDispatch : Lynx.Dispatcher) : Lynx.Result Lynx.Term := do
  let vZ ← Lynx.Result.ofExcept «zero/0»
  let _1 ← pure (Lynx.Term.function Bool.false "functions" "zero" 0 #[])
  let vC ← Lynx.Dispatcher.call lynxDispatch _1 #[]
  Lynx.Result.ofExcept (Erlang.erlang.«+/2» vZ vC)

def «apply_calls/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term := do
  let vF ← Lynx.Result.ofExcept («make/1» _0)
  let vA ← «explicit/2» lynxDispatch vF (Lynx.Term.list [Lynx.Term.integer 2])
  let _3 ← pure (Lynx.Term.function Bool.false "functions" "inc" 1 #[])
  let _5 ← pure (Lynx.Term.function Bool.false "functions" "remember" 1 #[])
  let vStore ← Lynx.Result.ofExcept («make_store/1» _0)
  let _8 ← Lynx.Dispatcher.call lynxDispatch _3 #[vA]
  let _9 ← Lynx.Dispatcher.call lynxDispatch _5 #[_8]
  Lynx.Dispatcher.call lynxDispatch vStore #[_9]

def «sequence_calls/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  do
  let _ ← «remember/1» lynxDispatch _0
  pure _0

def «qualified_capture/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let _3 ← Lynx.Result.ofExcept («inc/1» _0)
  let _2 ←
    «explicit/2» lynxDispatch (Lynx.Term.function Bool.true "functions" "inc" 1 #[])
        (Lynx.Term.list [_0])
  pure (Lynx.Term.tuple #[_3, _2])

end

end Erlang.functions
