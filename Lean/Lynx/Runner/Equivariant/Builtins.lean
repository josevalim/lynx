module

public import Lynx.Runner.Equivariant
public import Lynx.Modules

/-! Equivariance of the built-ins translated code calls (`f.equivariant`),
proven by `lynx_equivariant` from their definitions. Built-ins that order,
hash or enumerate pids or references have no lemma: code reaching them is
proven only through their marked variants (`Lynx.Term.Marked`). -/

namespace Lynx.Equivariance.Builtins

lynx_equivariant_lemmas
  Erlang.erlang.«is_map/1» Erlang.erlang.«is_atom/1» Erlang.erlang.«is_list/1» Erlang.erlang.«is_tuple/1»
  Erlang.erlang.«is_integer/1» Erlang.erlang.«is_pid/1» Erlang.erlang.«is_reference/1»
  Erlang.erlang.«==/2» Erlang.erlang.«/=/2» Erlang.erlang.«=:=/2» Erlang.erlang.«=/=/2»
  Erlang.erlang.«++/2» Erlang.erlang.«hd/1» Erlang.erlang.«tl/1» Erlang.erlang.«length/1»
  Erlang.erlang.«+/2» Erlang.erlang.«-/2» Erlang.erlang.«not/1» Erlang.erlang.«and/2» Erlang.erlang.«or/2»
  Erlang.elixir_erl_pass.«no_parens_remote/2»
  Erlang.maps.«get/2» Erlang.maps.«put/3» Erlang.maps.«update/3» Erlang.maps.«remove/2» Erlang.maps.«find/2»
  Erlang.maps.«is_key/2» Erlang.maps.«new/0» Erlang.maps.«merge/2»

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

/-- `make_ref/0` allocates the renamed reference in a renamed process. -/
public theorem _root_.Erlang.erlang.«make_ref/0».equivariant (ρ : Lynx.Concurrent.Renaming) (owner : Lynx.PID)
    (dispatcher : Lynx.Dispatcher) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Erlang.erlang.«make_ref/0» dispatcher) (Erlang.erlang.«make_ref/0» dispatcher) :=
  Lynx.Concurrent.ResultRenamed.make_ref owner dispatcher dispatcher

public theorem _root_.Lynx.Term.sendElsewhere.equivariant (ρ : Lynx.Concurrent.Renaming) (owner : Lynx.PID)
    (destination : Lynx.Term) :
    Lynx.Concurrent.Equivariant.Rel ρ owner (Lynx.Term.sendElsewhere (α := Lynx.Term) destination)
      (Lynx.Term.sendElsewhere (destination.rename ρ)) := by
  lynx_equivariant

lynx_equivariant_lemmas
  Erlang.erlang.«self/0» Erlang.erlang.«send/2» Erlang.erlang.«monitor/2» Erlang.erlang.«demonitor/1»
  Erlang.erlang.«demonitor/2» Erlang.erlang.«spawn/1» Erlang.erlang.«spawn_link/1»

end Lynx.Equivariance.Builtins

namespace Lynx.Equivariance.Builtins

lynx_equivariant_lemmas
  Erlang.erlang.«map_get/2» Erlang.erlang.«tuple_size/1» Erlang.erlang.«is_float/1» Erlang.erlang.«is_number/1»
  Erlang.erlang.«is_binary/1» Erlang.erlang.«is_boolean/1» Erlang.erlang.«is_function/1»
  Erlang.erlang.«is_function/2» Erlang.erlang.«*/2» Erlang.erlang.«div/2» Erlang.erlang.«rem/2»
  Erlang.erlang.«abs/1» Erlang.erlang.«-/1» Erlang.erlang.«throw/1» Erlang.erlang.«error/2» Erlang.erlang.«exit/1»
  Erlang.erlang.«xor/2» Erlang.lists.«member/2» Erlang.erlang.«link/1» Erlang.erlang.«unlink/1»
  Erlang.erlang.«is_process_alive/1» Erlang.erlang.«exit/2» Erlang.erlang.«byte_size/1»
  Erlang.erlang.«bit_size/1» Lynx.ReceiveTimeout.ofTerm

end Lynx.Equivariance.Builtins
