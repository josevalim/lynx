module

public import Lynx.Term

@[expose] public section

/-! ETS tables, modeled after `erl_db.c` in OTP: only a `set`, `bag` or
`duplicate_bag` of tuples keyed by their first element, compared exactly, as
`new/2` creates with options that only tune its performance or choose its
access: its owner reads and writes it, and other processes read and write it
when it is `public`, only read it when it is `protected`, and neither when it
is `private`.
`setopts/2` changes a table's access and its heir, and `give_away/3` its
owner. Each operation is one step every process sees at once. When its owner
exits, a table goes to its heir, if any, alive and another process, which is
sent `{'ETS-TRANSFER', Tab, FromPid, HeirData}` when data was given, and is
deleted otherwise. Tables are named only by the references `new/2` replies. -/

namespace Lynx.Ets

/-- The options of `new/2`, as `ets_new_2` reads them: `none` when OTP rejects
them, which raises `badarg`, `some (some (type, access, heir))` when the table
they make is a `set`, `bag` or `duplicate_bag` keyed by its first element,
without a name, and `some none` otherwise. Options that only tune performance
are accepted and change nothing, as do `set` and `protected`, so a type or
access given before them stays. `type` is the last type given, `none` when it
is not modeled, `tree` whether it is `ordered_set`, `access` the last of
`public` and `private` given, `protected` until then, `locks` whether the last
`write_concurrency` fixes the number of locks, which OTP rejects for an
`ordered_set` whatever its access, `named` whether a name was given, `keypos`
whether the last key position given is not the default, and `heir` the last
heir given, a process and its data, if any. -/
def options (type : Option TableType) (access : TableAccess) (tree locks named keypos : Bool)
    (heir : Option (Term × Option Term)) : Term → Option (Option (TableType × TableAccess × Option (Term × Option Term)))
  | .nil =>
      if tree && locks then none
      else some (if named || keypos then none else type.map (·, access, heir))
  | .cons option rest =>
      match option with
      | .atom "set" | .atom "protected" | .atom "compressed" => options type access tree locks named keypos heir rest
      | .atom "bag" => options (some .bag) access false locks named keypos heir rest
      | .atom "duplicate_bag" => options (some .duplicateBag) access false locks named keypos heir rest
      | .atom "ordered_set" => options none access true locks named keypos heir rest
      | .atom "public" => options type .«public» tree locks named keypos heir rest
      | .atom "private" => options type .«private» tree locks named keypos heir rest
      | .atom "named_table" => options type access tree locks true keypos heir rest
      | .tuple ⟨[.atom "keypos", .integer position]⟩ =>
          if 1 ≤ position ∧ position < 2 ^ 59 then options type access tree locks named (position != 1) heir rest else none
      | .tuple ⟨[.atom "write_concurrency", .atom "true"]⟩ | .tuple ⟨[.atom "write_concurrency", .atom "false"]⟩
      | .tuple ⟨[.atom "write_concurrency", .atom "auto"]⟩ => options type access tree false named keypos heir rest
      | .tuple ⟨[.atom "write_concurrency", .tuple ⟨[.atom "debug_hash_fixed_number_of_locks", .integer count]⟩]⟩ =>
          if 1 ≤ count ∧ count ≤ 32768 then options type access tree true named keypos heir rest else none
      | .tuple ⟨[.atom "read_concurrency", .atom "true"]⟩ | .tuple ⟨[.atom "read_concurrency", .atom "false"]⟩
      | .tuple ⟨[.atom "decentralized_counters", .atom "true"]⟩
      | .tuple ⟨[.atom "decentralized_counters", .atom "false"]⟩ => options type access tree locks named keypos heir rest
      | .tuple ⟨[.atom "heir", .atom "none"]⟩ => options type access tree locks named keypos none rest
      | .tuple ⟨[.atom "heir", .pid pid]⟩ => options type access tree locks named keypos (some (.pid pid, none)) rest
      | .tuple ⟨[.atom "heir", .pid pid, data]⟩ =>
          options type access tree locks named keypos (some (.pid pid, some data)) rest
      | _ => none
  | _ => none

/-- A proper list of options of `setopts/2`, as `ets_setopts_2` reads them:
`none` when OTP rejects them, which raises `badarg`, and otherwise the access
and the heir given, if any, an heir being a process and its data, if any, or
`none`. Each of `heir` and `protection` is given at most once, and no other
option is. `access` and `heir` are those given before. -/
def setoptList (access : Option TableAccess) (heir : Option (Option (Term × Option Term))) :
    Term → Option (Option TableAccess × Option (Option (Term × Option Term)))
  | .nil => some (access, heir)
  | .cons option rest =>
      match option, access, heir with
      | .tuple ⟨[.atom "heir", .atom "none"]⟩, _, none => setoptList access (some none) rest
      | .tuple ⟨[.atom "heir", .pid pid]⟩, _, none => setoptList access (some (some (.pid pid, none))) rest
      | .tuple ⟨[.atom "heir", .pid pid, data]⟩, _, none => setoptList access (some (some (.pid pid, some data))) rest
      | .tuple ⟨[.atom "protection", .atom "public"]⟩, none, _ => setoptList (some .«public») heir rest
      | .tuple ⟨[.atom "protection", .atom "protected"]⟩, none, _ => setoptList (some .«protected») heir rest
      | .tuple ⟨[.atom "protection", .atom "private"]⟩, none, _ => setoptList (some .«private») heir rest
      | _, _, _ => none
  | _ => none

/-- The options of `setopts/2`: one tuple, or a proper list of them. -/
def setopts : Term → Option (Option TableAccess × Option (Option (Term × Option Term)))
  | .tuple elements => setoptList none none (.cons (.tuple elements) .nil)
  | other => setoptList none none other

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
table, the table's access does not let the requester read or write it as the
operation does, the operation updates elements of a `bag`, a `duplicate_bag`
or ones OTP rejects, or it replaces objects of a `bag`. -/
def answer (reply : Term) : Result :=
  match reply with
  | .cons reply _ => .ok reply
  | _ => .error (.error (.atom "badarg"))

/-- Whether a lookup found an object. -/
def member (reply : Term) : Result :=
  match reply with
  | .cons .nil _ => .ok (.atom "false")
  | .cons _ _ => .ok (.atom "true")
  | _ => .error (.error (.atom "badarg"))

/-- A position OTP reads as a small integer from `1` (`ets_lookup_element_3`). -/
def position : Term → Option Nat
  | .integer position => if 1 ≤ position ∧ position < 2 ^ 59 then some position.toNat else none
  | _ => none

/-- The element, or elements, a lookup found, and the default, if any, when
there is no object with the key. -/
def element (default : Option Term) (reply : Term) : Result :=
  match reply with
  | .cons (.cons element _) _ => .ok element
  | .cons .nil _ =>
      match default with
      | some default => .ok default
      | none => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- An update `{Pos, Value}` of `update_element/3`. -/
def update : Term → Option (Term × Term)
  | .tuple ⟨[position, value]⟩ => some (position, value)
  | _ => none

/-- A proper list of updates. -/
def updateList : Term → Option (List (Term × Term))
  | .nil => some []
  | .cons update rest =>
      match Lynx.Ets.update update, updateList rest with
      | some update, some rest => some (update :: rest)
      | _, _ => none
  | _ => none

/-- The updates of `update_element/3`: one tuple, or a proper list of them
(`do_update_element`), `none` otherwise. -/
def updates : Term → Option (List (Term × Term))
  | .tuple elements => updateList (.cons (.tuple elements) .nil)
  | other => updateList other

/-- An update `{Pos, Incr}` or `{Pos, Incr, Threshold, SetValue}` of
`update_counter`, of integers, its position past the key's: the position, the
increment and the threshold with its value, if any. -/
def counter : Term → Option (Nat × Int × Option (Int × Int))
  | .tuple ⟨[.integer position, .integer increment]⟩ =>
      if 2 ≤ position then some (position.toNat, increment, none) else none
  | .tuple ⟨[.integer position, .integer increment, .integer threshold, .integer value]⟩ =>
      if 2 ≤ position then some (position.toNat, increment, some (threshold, value)) else none
  | _ => none

/-- A proper list of updates of `update_counter`. -/
def counterList : Term → Option (List (Nat × Int × Option (Int × Int)))
  | .nil => some []
  | .cons update rest =>
      match counter update, counterList rest with
      | some update, some rest => some (update :: rest)
      | _, _ => none
  | _ => none

/-- The updates of `update_counter` (`do_update_counter`): an increment of the
second element, one update or a list of them, each rejected whatever the table
holds when it is not one OTP accepts or its position is not past the key's,
and whether the reply is a list. -/
def counters : Term → Option (List (Nat × Int × Option (Int × Int)) × Bool)
  | .integer increment => some ([(2, increment, none)], false)
  | .tuple elements =>
      match counter (.tuple elements) with
      | some update => some ([update], false)
      | none => none
  | other =>
      match counterList other with
      | some updates => some (updates, true)
      | none => none

/-- The reply of `update_counter`: the new values, as a list, or the only one. -/
def counterReply (listed : Bool) (reply : Term) : Result :=
  match listed, reply with
  | true, .cons values _ => .ok values
  | false, .cons (.cons value _) _ => .ok value
  | _, _ => .error (.error (.atom "badarg"))

mutual
/-- A literal in a match head. Maps match supersets and a dollar-prefixed
atom may be a match variable (db_is_variable). -/
def literal : Term → Bool
  | .atom name => name != "_" && name.toUTF8.data[0]? != some 36
  | .map _ => false
  | .tuple ⟨fields⟩ => literals fields
  | .cons head tail => literal head && literal tail
  | _ => true

/-- Every term in the fields is a literal. -/
def literals : List Term → Bool
  | [] => true
  | field :: rest => literal field && literals rest
end

/-- Exact equality for comparing keys and recognizing the field variable. -/
def exact (key next : Term) : Bool :=
  Term.equalExact (Term.fuel key next) key next

/-- Bind exactly one non-key field with the guard '$1' =:= {const, Value}.
Its value is data, even when it contains maps or match variables. -/
def bindField (value : Term) : List Term → Option (List Term)
  | [] => none
  | field :: rest =>
      if exact field (.atom "$1") then
        if literals rest then some (value :: rest) else none
      else if literal field then
        match bindField value rest with
        | some tail => some (field :: tail)
        | none => none
      else none

/-- The expected object of a fully bound head with a literal key. -/
def expected (key : Term) (fields : List Term) : Term → Option Term
  | .nil => if literals fields then some (.tuple ⟨key :: fields⟩) else none
  | .cons (.tuple ⟨[.atom "=:=", .atom "$1", .tuple ⟨[.atom "const", value]⟩]⟩) .nil =>
      match bindField value fields with
      | some bound => some (.tuple ⟨key :: bound⟩)
      | none => none
  | _ => none

/-- A clause `{Head, Guards, [{const, New}]}` of `select_replace` as a
compare-and-swap: replace each object exactly equal to the one the head
`{Key, ...}` and its guards expect with `New`, in place. `New` must be a tuple
with the head's key (`db_match_keeps_key`), or it raises `badarg`. The key is
bound, so OTP only walks the bucket of that key, under one lock and without
trapping, which makes the replacement atomic, every copy in a `duplicate_bag`
included. -/
def replace (tab head guards proposal : Term) : Result :=
  match tab, head, proposal with
  | .reference reference _, .tuple ⟨key :: fields⟩, .tuple ⟨next :: _⟩ =>
    if literal key then
      if exact key next then
        match expected key fields guards with
        | some old => .request (.ets reference (.replaceRow old proposal)) answer
        | none =>
          match guards with
          | .nil | .cons (.tuple ⟨[.atom "=:=", .atom "$1", .tuple ⟨[.atom "const", _]⟩]⟩) .nil =>
            .error (Exception.exhaustedBy "ets:select_replace/2 is only modeled as a compare-and-swap, whose expected object is compared exactly and therefore cannot contain maps, '_' or atoms starting with '$', except for one field '$1' given by the guard [{'=:=', '$1', {const, Value}}]")
          | _ => .error (Exception.exhaustedBy shape)
      else .error (.error (.atom "badarg"))
    else .error (Exception.exhaustedBy "ets:select_replace/2 is only modeled as a compare-and-swap, whose key is compared exactly and therefore cannot contain maps, '_' or atoms starting with '$'")
  | _, _, _ => .error (.error (.atom "badarg"))
where
  shape : String := "ets:select_replace/2 is only modeled as a compare-and-swap, with the match specification [{Old, [], [{const, New}]}] or [{Old, [{'=:=', '$1', {const, Value}}], [{const, New}]}]"

/-- A body `[{const, New}]`, returned as is, of a clause of `select_replace`. -/
def replacement (tab head guards body : Term) : Result :=
  match body with
  | .cons (.tuple ⟨[.atom "const", proposal]⟩) .nil => replace tab head guards proposal
  | .nil => .error (.error (.atom "badarg"))
  | _ => .error (Exception.exhaustedBy replace.shape)

end Lynx.Ets

namespace Erlang.ets

open Lynx Lynx.Ets

/-- Create a table, owned by the caller, returning its reference, with the
last heir given, `{heir, Pid}` or `{heir, Pid, HeirData}`, if any, which
inherits the table when the caller exits. A name that is not an atom, or
options OTP rejects, raise `badarg`. -/
def «new/2» (_ : Dispatcher) (name options : Term) : Result :=
  match name, Lynx.Ets.options (some .set) .«protected» false false false false none options with
  | .atom name, some (some (type, access, none)) => .request (.etsNew name type access none) .ok
  | .atom name, some (some (type, access, some (.pid heir, data))) =>
      .request (.etsNew name type access (some (heir, data))) .ok
  | .atom _, some none => .error (Exception.exhaustedBy "ETS tables other than sets, bags or duplicate bags keyed by their first element, without a name, are not modeled")
  | _, _ => .error (.error (.atom "badarg"))

/-- Insert an object, or a list of them, returning `true`: in a `set`, each
replacing the object with its key, in a `bag`, each unless an object is
exactly equal to it, and in a `duplicate_bag`, each. -/
def «insert/2» (_ : Dispatcher) (tab objects : Term) : Result :=
  match tab, Lynx.Ets.objects objects with
  | .reference reference _, some objects => .request (.ets reference (.insert objects)) answer
  | _, _ => .error (.error (.atom "badarg"))

/-- Insert an object, or a list of them, as `insert/2` does, unless the table
holds an object with the key of one of them, returning whether it did. -/
def «insert_new/2» (_ : Dispatcher) (tab objects : Term) : Result :=
  match tab, Lynx.Ets.objects objects with
  | .reference reference _, some objects => .request (.ets reference (.insertNew objects)) answer
  | _, _ => .error (.error (.atom "badarg"))

/-- The objects with a key, as a list. -/
def «lookup/2» (_ : Dispatcher) (tab key : Term) : Result :=
  match tab with
  | .reference reference _ => .request (.ets reference (.lookup key)) answer
  | _ => .error (.error (.atom "badarg"))

/-- Whether an object has a key. -/
def «member/2» (_ : Dispatcher) (tab key : Term) : Result :=
  match tab with
  | .reference reference _ => .request (.ets reference (.lookup key)) member
  | _ => .error (.error (.atom "badarg"))

/-- The element at a position of the object with a key in a `set`, or the
list of those of each object with the key in a `bag` or `duplicate_bag`,
raising `badarg` when there is no such object or an object has no such
position. -/
def «lookup_element/3» (_ : Dispatcher) (tab key position : Term) : Result :=
  match tab, Lynx.Ets.position position with
  | .reference reference _, some position => .request (.ets reference (.lookupElement key position)) (element none)
  | _, _ => .error (.error (.atom "badarg"))

/-- The element, or elements, at a position of the objects with a key, as
`lookup_element/3`, or the default when there is no such object. -/
def «lookup_element/4» (_ : Dispatcher) (tab key position default : Term) : Result :=
  match tab, Lynx.Ets.position position with
  | .reference reference _, some position => .request (.ets reference (.lookupElement key position)) (element (some default))
  | _, _ => .error (.error (.atom "badarg"))

/-- Replace elements of the object with a key in a `set`, given as one `{Pos,
Value}` or a list of them, returning `true`, or `false` when there is no such
object, whatever the updates. A `bag` or `duplicate_bag` raises `badarg`,
whatever the key and updates. -/
def «update_element/3» (_ : Dispatcher) (tab key updates : Term) : Result :=
  match tab with
  | .reference reference _ =>
      match Lynx.Ets.updates updates with
      | some updates => .request (.ets reference (.updateElement key (some updates))) answer
      | none => .request (.ets reference (.updateElement key none)) answer
  | _ => .error (.error (.atom "badarg"))

/-- Add increments to the integers of the object with a key in a `set`, given
as an increment of its second element, one `{Pos, Incr}` or `{Pos, Incr,
Threshold, SetValue}`, or a list of them, applied in order, returning the new
value, or a list of them for a list. Past its threshold, below it for a
negative increment and above it otherwise, a value becomes `SetValue`. A
missing key, a `bag` or `duplicate_bag`, or updates OTP rejects raise `badarg`
and change nothing. -/
def «update_counter/3» (_ : Dispatcher) (tab key updates : Term) : Result :=
  match tab, Lynx.Ets.counters updates with
  | .reference reference _, some (counters, listed) =>
      .request (.ets reference (.updateCounter key counters none)) (counterReply listed)
  | _, _ => .error (.error (.atom "badarg"))

/-- Update counters as `update_counter/3`, first inserting the default, a
tuple whose first element is replaced by the key, when there is no object with
the key, unless updating it raises `badarg`. A default that is not a tuple
with an element raises `badarg`, even when there is an object with the key. -/
def «update_counter/4» (_ : Dispatcher) (tab key updates default : Term) : Result :=
  match tab, Lynx.Ets.counters updates, default with
  | .reference reference _, some (counters, listed), .tuple ⟨_ :: rest⟩ =>
      .request (.ets reference (.updateCounter key counters (some (.tuple ⟨key :: rest⟩)))) (counterReply listed)
  | _, _, _ => .error (.error (.atom "badarg"))

/-- Replace each object exactly equal to `Old` with `New`, in place, given
as the match specification `[{Old, [], [{const, New}]}]`, or
`[{Old, [{'=:=', '$1', {const, Value}}], [{const, New}]}]` with `Value` in place
of the field `'$1'` of `Old`, returning the number of objects replaced, in one
step: at most one in a `set`, and each copy in a `duplicate_bag`
(`ets_select_replace_2`). `Old` and `New` must be tuples with exactly equal
keys, or the call raises `badarg`, as does a `bag`. -/
def «select_replace/2» (_ : Dispatcher) (tab spec : Term) : Result :=
  match tab, spec with
  | .reference .., .cons (.tuple ⟨[head, guards, body]⟩) .nil => replacement tab head guards body
  | .reference .., .cons _ .nil => .error (.error (.atom "badarg"))
  | .reference .., .cons _ _ | .reference .., .nil => .error (Exception.exhaustedBy replace.shape)
  | _, _ => .error (.error (.atom "badarg"))

/-- Delete the objects with a key, returning `true`. -/
def «delete/2» (_ : Dispatcher) (tab key : Term) : Result :=
  match tab with
  | .reference reference _ => .request (.ets reference (.delete key)) answer
  | _ => .error (.error (.atom "badarg"))

/-- Delete the objects exactly equal to an object, returning `true`. -/
def «delete_object/2» (_ : Dispatcher) (tab object : Term) : Result :=
  match tab, object with
  | .reference reference _, .tuple elements =>
      if 0 < elements.size then .request (.ets reference (.deleteObject (.tuple elements))) answer
      else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

/-- Set the options of a table its caller owns, one `{Option, Value}` or a
list of them, returning `true`: its access, `{protection, Access}`, and its
heir, `{heir, none}`, `{heir, Pid}` or `{heir, Pid, HeirData}`. A repeated or
other option raises `badarg`, as does a caller that does not own the table,
even when the table is public. -/
def «setopts/2» (_ : Dispatcher) (tab options : Term) : Result :=
  match tab, Lynx.Ets.setopts options with
  | .reference reference _, some (access, none) => .request (.ets reference (.protect access none)) answer
  | .reference reference _, some (access, some none) => .request (.ets reference (.protect access (some none))) answer
  | .reference reference _, some (access, some (some (.pid heir, data))) =>
      .request (.ets reference (.protect access (some (some (heir, data))))) answer
  | _, _ => .error (.error (.atom "badarg"))

/-- Give a table the caller owns to another live process, returning `true`:
the process becomes its owner, and is sent `{'ETS-TRANSFER', Tab, FromPid,
GiftData}`. A caller that does not own the table, even a public one, or a
target that is the caller, is not alive, or is not a pid, raises `badarg`. -/
def «give_away/3» (_ : Dispatcher) (tab pid giftData : Term) : Result :=
  match tab, pid with
  | .reference reference _, .pid target => .request (.etsGiveAway reference target giftData) answer
  | _, _ => .error (.error (.atom "badarg"))

/-- Delete the table, returning `true`. -/
def «delete/1» (_ : Dispatcher) (tab : Term) : Result :=
  match tab with
  | .reference reference _ => .request (.ets reference .drop) answer
  | _ => .error (.error (.atom "badarg"))

end Erlang.ets

end
