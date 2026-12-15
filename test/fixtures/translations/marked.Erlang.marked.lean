module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang
public import Lynx.Modules.Erlang.maps
public import Lynx.Equivariant.Builtins
public import Lynx.Equivariant.Servers

@[expose] public section

namespace Erlang.marked

section

set_option «match».ignoreUnusedAlts true

def «tagged/2» (lynxDispatch : Lynx.Dispatcher) (vPid : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term :=
  match _1 with
  | vMap@(Lynx.Term.map _) => do
    let _3 ← Erlang.erlang.«self/0» lynxDispatch
    let _2 ← Lynx.Result.ofExcept (Erlang.erlang.«map_get/2» (Lynx.Term.atom "key") vMap)
    let _ ← Erlang.erlang.«send/2» lynxDispatch vPid (Lynx.Term.tuple #[_3, _2])
    let _4 ← Erlang.erlang.«self/0» lynxDispatch
    let lynxGenerated0 ← Lynx.Result.ofExcept (Erlang.erlang.«==/2» vPid _4)
    (match lynxGenerated0 with
      | Lynx.Term.atom "true" => do
        let _5 ← Lynx.Result.ofExcept (Erlang.maps.«put/3» (Lynx.Term.atom "key") vPid vMap)
        pure (Lynx.Term.cons vPid _5)
      | Lynx.Term.atom "false" => pure (Lynx.Term.list [vPid, vMap])
      | lynxUnmatched0 =>
        Lynx.Result.error
          (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "case_clause", lynxUnmatched0])))
  | _7 => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

theorem «tagged/2».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
    (lynxDispatch : Lynx.Dispatcher) (vPid : Lynx.Term) (_1 : Lynx.Term)
    (lynxEquivariant : Lynx.Dispatcher.Equivariant ρ lynxDispatch) :
    Lynx.Concurrent.Equivariant.Rel ρ owner («tagged/2» lynxDispatch vPid _1)
      («tagged/2» lynxDispatch (Lynx.Term.rename ρ vPid) (Lynx.Term.rename ρ _1)) :=
  by lynx_injected_equivariant

def «keyed/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let _2 ← Erlang.erlang.«make_ref/0» lynxDispatch
  let vMap ← pure (Lynx.Term.map (Lynx.Term.mapPutAll [] [(_0, _1), (Lynx.Term.atom "other", _2)]))
  let _6 ← Lynx.Result.ofExcept (Erlang.maps.«keys/1_marked» vMap)
  let _5 ← Lynx.Result.ofExcept (Erlang.maps.«values/1_marked» vMap)
  let _4 ← Lynx.Result.ofExcept (Erlang.maps.«to_list/1_marked» vMap)
  pure (Lynx.Term.tuple #[_6, _5, _4])

theorem «keyed/2».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
    (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term)
    (lynxEquivariant : Lynx.Dispatcher.Equivariant ρ lynxDispatch) :
    Lynx.Concurrent.Equivariant.Rel ρ owner («keyed/2» lynxDispatch _0 _1)
      («keyed/2» lynxDispatch (Lynx.Term.rename ρ _0) (Lynx.Term.rename ρ _1)) :=
  by lynx_injected_equivariant

def «ordered/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _5 ← Erlang.erlang.«</2_marked» _0 _1
  let _4 ← Erlang.erlang.«>=/2_marked» _0 _1
  let _3 ← Erlang.erlang.«min/2_marked» _0 _1
  let _2 ← Erlang.erlang.«max/2_marked» _0 _1
  pure (Lynx.Term.tuple #[_5, _4, _3, _2])

theorem «ordered/2».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term)
    (_1 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («ordered/2» _0 _1)
      («ordered/2» (Lynx.Term.rename ρ _0) (Lynx.Term.rename ρ _1)) :=
  by lynx_injected_equivariant

mutual
  def «alternate/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
    match _0 with
    | Lynx.Term.cons vPid vPids => do
      let _1 ← «tag/1» lynxDispatch vPids
      pure (Lynx.Term.cons vPid _1)
    | Lynx.Term.nil => pure Lynx.Term.nil
    | _2 => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))
  def «tag/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
    match _0 with
    | Lynx.Term.cons vPid vPids => do
      let _2 ← Erlang.erlang.«self/0» lynxDispatch
      let _1 ← «alternate/1» lynxDispatch vPids
      pure (Lynx.Term.cons (Lynx.Term.tuple #[_2, vPid]) _1)
    | Lynx.Term.nil => pure Lynx.Term.nil
    | _3 => Lynx.Result.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))
end

mutual
  theorem «alternate/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
      (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term)
      (lynxEquivariant : Lynx.Dispatcher.Equivariant ρ lynxDispatch) :
      Lynx.Concurrent.Equivariant.Rel ρ owner («alternate/1» lynxDispatch _0)
        («alternate/1» lynxDispatch (Lynx.Term.rename ρ _0)) :=
    by lynx_injected_equivariant
  theorem «tag/1».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (owner : Lynx.PID)
      (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term)
      (lynxEquivariant : Lynx.Dispatcher.Equivariant ρ lynxDispatch) :
      Lynx.Concurrent.Equivariant.Rel ρ owner («tag/1» lynxDispatch _0)
        («tag/1» lynxDispatch (Lynx.Term.rename ρ _0)) :=
    by lynx_injected_equivariant
end

mutual
  def «outer/2» (_0 : Lynx.Term) (vRefs : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
    match _0 with
    | Lynx.Term.cons vPid vPids => «inner/4» vRefs vPids vRefs vPid
    | Lynx.Term.nil => pure Lynx.Term.nil
    | _3 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))
  termination_by (sizeOf _0, (0, sizeOf _0))
  def «inner/4» (_0 : Lynx.Term) (vPids : Lynx.Term) (vRefs : Lynx.Term) (vPid : Lynx.Term) :
      Except Lynx.Exception Lynx.Term :=
    match _0 with
    | Lynx.Term.cons vRef vRest => do
      let _4 ← «inner/4» vRest vPids vRefs vPid
      pure (Lynx.Term.cons (Lynx.Term.tuple #[vPid, vRef]) _4)
    | Lynx.Term.nil => «outer/2» vPids vRefs
    | _8 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))
  termination_by (sizeOf vPids, (1, sizeOf _0))
end

mutual
  theorem «outer/2».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term)
      (vRefs : Lynx.Term) :
      Lynx.Concurrent.Equivariant.XRel ρ («outer/2» _0 vRefs)
        («outer/2» (Lynx.Term.rename ρ _0) (Lynx.Term.rename ρ vRefs)) :=
    by lynx_injected_equivariant
  termination_by (sizeOf _0, (0, sizeOf _0))
  theorem «inner/4».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term)
      (vPids : Lynx.Term) (vRefs : Lynx.Term) (vPid : Lynx.Term) :
      Lynx.Concurrent.Equivariant.XRel ρ («inner/4» _0 vPids vRefs vPid)
        («inner/4» (Lynx.Term.rename ρ _0) (Lynx.Term.rename ρ vPids) (Lynx.Term.rename ρ vRefs)
          (Lynx.Term.rename ρ vPid)) :=
    by lynx_injected_equivariant
  termination_by (sizeOf vPids, (1, sizeOf _0))
end

def «pairs/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  «outer/2» _0 _1

theorem «pairs/2».equivariant (ρ : Lynx.Concurrent.Kernel.Renaming) (_0 : Lynx.Term)
    (_1 : Lynx.Term) :
    Lynx.Concurrent.Equivariant.XRel ρ («pairs/2» _0 _1)
      («pairs/2» (Lynx.Term.rename ρ _0) (Lynx.Term.rename ρ _1)) :=
  by lynx_injected_equivariant

end

end Erlang.marked
