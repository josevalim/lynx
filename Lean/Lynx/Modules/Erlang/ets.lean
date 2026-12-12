module

public import Lynx.Term

@[expose] public section

/-! ETS tables, modeled after `erl_db.c` in OTP: only tables created with the
default options, a `set` of tuples keyed by their first element, compared
exactly, that only their owner writes (`protected`). Each operation is one step
every process sees at once. A table is deleted when its owner exits, as it has
no heir. Tables are named only by the references `new/2` replies. -/

namespace Lynx.Ets

/-- Whether the options of `new/2` are the default ones (`some true`), other
options (`some false`), or a list OTP rejects (`none`), which raises `badarg`:
not a proper list, or one with an atom OTP does not know (`erl_db.c`). -/
def defaults : Term → Option Bool
  | .nil => some true
  | .cons (.atom "set") rest | .cons (.atom "protected") rest => defaults rest
  | .cons (.atom "bag") rest | .cons (.atom "duplicate_bag") rest | .cons (.atom "ordered_set") rest
  | .cons (.atom "public") rest | .cons (.atom "private") rest | .cons (.atom "named_table") rest
  | .cons (.atom "compressed") rest | .cons (.tuple _) rest =>
      (defaults rest).map fun _ => false
  | _ => none

/-- A proper list of objects, each a tuple with at least one element, its key. -/
def objectList : Term → Option (List Term)
  | .nil => some []
  | .cons (.tuple elements) rest => if 0 < elements.size then (objectList rest).map (.tuple elements :: ·) else none
  | _ => none

/-- The objects `insert/2` inserts: one object, or a proper list of them. -/
def objects : Term → Option (List Term)
  | .tuple elements => if 0 < elements.size then some [.tuple elements] else none
  | other => objectList other

/-- The reply of an operation on a table: `badarg` when the reference names no
table, or the operation writes a table the requester does not own. -/
def answer (reply : Term) : Result :=
  match reply with
  | .cons reply _ => .ok reply
  | _ => .error (.error (.atom "badarg"))

end Lynx.Ets

namespace Erlang.ets

open Lynx Lynx.Ets

/-- Create a table with the default options, owned by the caller, returning
its reference. A name that is not an atom, or options that are not a proper
list, raise `badarg`, and options other than `set` and `protected` are not
modeled. -/
def «new/2» (_ : Dispatcher) (name options : Term) : Result :=
  match name, defaults options with
  | .atom name, some true => .request (.etsNew name) .ok
  | .atom _, some false => .error (Exception.exhaustedBy "ETS options other than set and protected are not modeled")
  | _, _ => .error (.error (.atom "badarg"))

/-- Insert an object, or a list of them, each replacing the one with its key,
returning `true`. -/
def «insert/2» (_ : Dispatcher) (tab objects : Term) : Result :=
  match tab, Lynx.Ets.objects objects with
  | .reference reference, some objects => .request (.ets reference (.insert objects)) answer
  | _, _ => .error (.error (.atom "badarg"))

/-- The objects with a key, as a list. -/
def «lookup/2» (_ : Dispatcher) (tab key : Term) : Result :=
  match tab with
  | .reference reference => .request (.ets reference (.lookup key)) answer
  | _ => .error (.error (.atom "badarg"))

/-- Delete the object with a key, returning `true`. -/
def «delete/2» (_ : Dispatcher) (tab key : Term) : Result :=
  match tab with
  | .reference reference => .request (.ets reference (.delete key)) answer
  | _ => .error (.error (.atom "badarg"))

/-- Delete the table, returning `true`. -/
def «delete/1» (_ : Dispatcher) (tab : Term) : Result :=
  match tab with
  | .reference reference => .request (.ets reference .drop) answer
  | _ => .error (.error (.atom "badarg"))

end Erlang.ets

end
