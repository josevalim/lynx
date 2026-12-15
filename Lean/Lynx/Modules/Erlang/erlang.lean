module

public import Lynx.Modules.Erlang.erlang.Guards
public import Lynx.Modules.Erlang.erlang.Process
public import Lynx.Modules.Erlang.erlang.Exceptions
public import Lynx.Modules.Erlang.erlang.Conversions
public import Lynx.Modules.Erlang.erlang.Hashing
public import Lynx.Servers.GenServer
public import Lynx.Servers
public import Lynx.Servers.Unbounded
public import Lynx.Servers.Always
public import Lynx.Servers.Traced
public import Lynx.Servers.Closed
public import Lynx.Servers.Progress

@[expose] public section

namespace Erlang.erlang

open Lynx

/-- Dynamically apply a function to an Erlang list of arguments. Internal
application uses an array and does not retain the source list encoding. It
returns `Except` when the program's function values do. -/
def «apply/2» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (function arguments : Term) : m Term :=
  match Lynx.Term.properList? arguments with
  | none => throw (.error (.atom "badarg"))
  | some decoded => Dispatch.dispatch dispatcher function decoded.toArray

/-- Apply `Module:Name` to an Erlang list of arguments. Calls by name reach
the function values the program creates, such as `&Module.name/arity`, and the
targets a law declares with `dynamic`. Lean cannot load other code, so calls to
other functions do not return. -/
def «apply/3» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m] [Dispatch m]
    (dispatcher : Dispatcher) (module name arguments : Term) : m Term :=
  match module, name, Lynx.Term.properList? arguments with
  | .atom _, .atom _, some decoded =>
    match dispatcher.resolve module name decoded.length with
    | some function => Dispatch.dispatch dispatcher function decoded.toArray
    | none => throw (Exception.exhaustedBy
        "a call by name reached a function the program neither captures nor declares with dynamic")
  | _, _, _ => throw (.error (.atom "badarg"))

/-- The function `fun Module:Name/Arity`. Like `apply/3`, it reaches the function
values the program creates, and does not return for others. -/
def «make_fun/3» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m]
    (dispatcher : Dispatcher) (module name arity : Term) : m Term :=
  match module, name, arity with
  | .atom _, .atom _, .integer (.ofNat arity) =>
    match dispatcher.resolve module name arity with
    | some function => pure function
    | none => throw (Exception.exhaustedBy
        "make_fun/3 named a function the program neither captures nor declares with dynamic")
  | _, _, _ => throw (.error (.atom "badarg"))

/-- Whether `Module` exports `Name/Arity`. Programs run as releases do, with
every module loaded, and list the exports of the modules their calls by name
reach, those of the targets a law declares with `dynamic`, when they ask. Lean
cannot tell for other modules, so asking about them does not return. Arities
must be small integers, those of 60 bits, which OTP reduces to 32 bits, so
`2 ^ 32 + 1` asks about arity 1. -/
def «function_exported/3» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m]
    (dispatcher : Dispatcher) (module name arity : Term) : m Term :=
  match module, name, arity with
  | .atom module, .atom name, .integer arity =>
    if arity < -2 ^ 59 || arity ≥ 2 ^ 59 then throw (.error (.atom "badarg")) else
    match dispatcher.exports module name (arity % 2 ^ 32).toNat with
    | some exported => pure (if exported then Term.true else Term.false)
    | none => throw (Exception.exhaustedBy
        "function_exported/3 or module_loaded/1 asked about a module none of whose functions is declared with dynamic")
  | _, _, _ => throw (.error (.atom "badarg"))

/-- Whether `Module` is loaded: true for the modules whose exports the program
lists, as `function_exported/3` describes. Lean cannot tell for other modules,
so asking about them does not return. -/
def «module_loaded/1» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m]
    (dispatcher : Dispatcher) (module : Term) : m Term :=
  match module with
  | .atom module =>
    match dispatcher.exports module "module_info" 0 with
    | some _ => pure Term.true
    | none => throw (Exception.exhaustedBy
        "function_exported/3 or module_loaded/1 asked about a module none of whose functions is declared with dynamic")
  | _ => throw (.error (.atom "badarg"))

/-- The `{Module, Name, Arity}` the compiler gave a function value, which the value
carries. -/
def «fun_info_mfa/1» (function : Term) : Except Exception Term :=
  match function with
  | .function _ module name arity _ =>
    .ok (.tuple #[.atom module, .atom name, .integer arity])
  | _ => .error (.error (.atom "badarg"))

end Erlang.erlang

end
