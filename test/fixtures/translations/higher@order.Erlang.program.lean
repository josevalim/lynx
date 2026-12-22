module

public import Lynx
import Lynx.Runner.Elab
public import Erlang.«higher@order»

@[expose] public section

namespace Erlang.program

section

set_option «match».ignoreUnusedAlts true

def fun_table : Lynx.Term.FunTable :=
  [Lynx.Term.FunDef.mk "higher@order" "-map_returns_list_requires/2-fun-0-" 1
      (Lynx.Term.FunEntry.pure fun captures args =>
        match (captures).toList, (args).toList with
        | [], [varg1] => Erlang.«higher@order».«-map_returns_list_requires/2-fun-0-/1» varg1
        | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg")))
      Bool.false,
    Lynx.Term.FunDef.mk "higher@order" "-map_returns_list_requires/2-fun-1-" 1
      (Lynx.Term.FunEntry.pure fun captures args =>
        match (captures).toList, (args).toList with
        | [], [varg1] => Erlang.«higher@order».«-map_returns_list_requires/2-fun-1-/1» varg1
        | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg")))
      Bool.false]

private theorem fun_table.sorted : Lynx.Dispatcher.sorted fun_table = true := by decide +kernel

private theorem «higher@order:-map_returns_list_requires/2-fun-0-/1».entry :
    Lynx.Dispatcher.find fun_table "higher@order" "-map_returns_list_requires/2-fun-0-" 1 =
      some
        (Lynx.Term.FunEntry.pure fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1] => Erlang.«higher@order».«-map_returns_list_requires/2-fun-0-/1» varg1
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 0) fun_table.sorted rfl

@[simp]
theorem «higher@order:-map_returns_list_requires/2-fun-0-/1».pure (depth : Nat) {external : Bool}
    (varg1 : Lynx.Term) :
    Lynx.Dispatcher.pure (Lynx.Dispatcher.ofTable fun_table depth)
        (Lynx.Term.function external "higher@order" "-map_returns_list_requires/2-fun-0-" 1 #[])
        #[varg1] =
      Erlang.«higher@order».«-map_returns_list_requires/2-fun-0-/1» varg1 :=
  Lynx.Dispatcher.pure_pure (table := fun_table) (external := external) (depth := depth) (module :=
    "higher@order") (name := "-map_returns_list_requires/2-fun-0-") (arity := 1) (captures := #[])
    (arguments := #[varg1]) «higher@order:-map_returns_list_requires/2-fun-0-/1».entry (by rfl)

@[simp]
theorem «higher@order:-map_returns_list_requires/2-fun-0-/1».call (depth : Nat) {external : Bool}
    (varg1 : Lynx.Term) :
    Lynx.Dispatcher.call (Lynx.Dispatcher.ofTable fun_table depth)
        (Lynx.Term.function external "higher@order" "-map_returns_list_requires/2-fun-0-" 1 #[])
        #[varg1] =
      Lynx.Result.ofExcept (Erlang.«higher@order».«-map_returns_list_requires/2-fun-0-/1» varg1) :=
  Lynx.Dispatcher.call_pure (table := fun_table) (external := external) (depth := depth) (module :=
    "higher@order") (name := "-map_returns_list_requires/2-fun-0-") (arity := 1) (captures := #[])
    (arguments := #[varg1]) «higher@order:-map_returns_list_requires/2-fun-0-/1».entry (by rfl)

private theorem «higher@order:-map_returns_list_requires/2-fun-1-/1».entry :
    Lynx.Dispatcher.find fun_table "higher@order" "-map_returns_list_requires/2-fun-1-" 1 =
      some
        (Lynx.Term.FunEntry.pure fun captures args =>
          match (captures).toList, (args).toList with
          | [], [varg1] => Erlang.«higher@order».«-map_returns_list_requires/2-fun-1-/1» varg1
          | _, _ => Except.error (Lynx.Exception.error (Lynx.Term.atom "badarg"))) :=
  Lynx.Dispatcher.find_of_sorted (index := 1) fun_table.sorted rfl

@[simp]
theorem «higher@order:-map_returns_list_requires/2-fun-1-/1».pure (depth : Nat) {external : Bool}
    (varg1 : Lynx.Term) :
    Lynx.Dispatcher.pure (Lynx.Dispatcher.ofTable fun_table depth)
        (Lynx.Term.function external "higher@order" "-map_returns_list_requires/2-fun-1-" 1 #[])
        #[varg1] =
      Erlang.«higher@order».«-map_returns_list_requires/2-fun-1-/1» varg1 :=
  Lynx.Dispatcher.pure_pure (table := fun_table) (external := external) (depth := depth) (module :=
    "higher@order") (name := "-map_returns_list_requires/2-fun-1-") (arity := 1) (captures := #[])
    (arguments := #[varg1]) «higher@order:-map_returns_list_requires/2-fun-1-/1».entry (by rfl)

@[simp]
theorem «higher@order:-map_returns_list_requires/2-fun-1-/1».call (depth : Nat) {external : Bool}
    (varg1 : Lynx.Term) :
    Lynx.Dispatcher.call (Lynx.Dispatcher.ofTable fun_table depth)
        (Lynx.Term.function external "higher@order" "-map_returns_list_requires/2-fun-1-" 1 #[])
        #[varg1] =
      Lynx.Result.ofExcept (Erlang.«higher@order».«-map_returns_list_requires/2-fun-1-/1» varg1) :=
  Lynx.Dispatcher.call_pure (table := fun_table) (external := external) (depth := depth) (module :=
    "higher@order") (name := "-map_returns_list_requires/2-fun-1-") (arity := 1) (captures := #[])
    (arguments := #[varg1]) «higher@order:-map_returns_list_requires/2-fun-1-/1».entry (by rfl)

end

end Erlang.program
