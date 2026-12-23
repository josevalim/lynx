module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.ets
meta import LynxTest.ProofAudit
import Lynx
import LynxTest.Decide
import Lynx.Runner.Elab
-- The reaches search runs the runtime in compiled code, which needs its imports compiled.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.ets
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! ETS tables created with options that only tune performance, choose its
access or name its heir: a `set`, `bag` or `duplicate_bag` that its owner
reads and writes, that other processes read and write when public, only read
when protected, and neither when private, whose access and heir its owner
changes with `setopts/2`, which its owner gives to another process with
`give_away/3`, and that goes to its heir, or is deleted, when its owner
exits. -/

namespace LynxTest.Modules.Ets
open Lynx Erlang Erlang.erlang

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

private def object (key value : Term) : Term := .tuple #[key, value]

private def a : Term := .atom "a"
private def b : Term := .atom "b"

/-- Replace one exact object with a constant, as in the ETS compare-and-swap idiom. -/
private def replacement (old next : Term) : Term :=
  Term.list [.tuple #[old, .nil, Term.list [object (.atom "const") next]]]

/-- Options with the atom `me` as heir naming the process reading them. -/
private def withSelf (me : Term) : Term → Term
  | .cons (.tuple #[key, .atom "me", data]) rest => .cons (.tuple #[key, me, data]) (withSelf me rest)
  | .cons (.tuple #[key, .atom "me"]) rest => .cons (.tuple #[key, me]) (withSelf me rest)
  | .cons option rest => .cons option (withSelf me rest)
  | other => other

/-- Children that each take a table and the root's PID: one looks up `a` and
sends what it found, one writes the table in every way and sends what it got
back, one sends whether `b` is a key and the second element of the object with
key `a`, one reads and writes the table in every way and sends what it got
back, one inserts `{a, Value}` and sends `ok`, one looks up `a`, inserts
`{b, 1}` and sends what it got back, one sets options of the table and sends
what it got back, one creates a table holding `{a, 1}`, sends it, and
ends, one gives the table to a process and sends what it got back, one takes a
table given to it, writes and reads it, sends what it got and ends once told
to, one creates a table holding `{a, 1}`, gives it to the root and ends, one
ends at once, one creates a public table holding `{a, 1}`, sends it and waits,
one receives three messages and sends them, each transfer of a table as
`transfer`, one creates a table with options, inserts `{a, 1}`, sets other
options, gives it to a process, if any, and sends it, and one adds an
increment to the counter of `a` and sends the increment and what it got
back, and one attempts to replace an object and sends the tagged count or error. -/
private def functions : Term.FunTable := [
  { module := "test", name := "reads", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root] => do
        let found ← ets.«lookup/2» dispatcher table a
        «send/2» dispatcher root found
      | _ => .error .exhausted },
  { module := "test", name := "writes", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root] => do
        let attempt := fun computation : Result => Result.handle computation
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        let inserted ← attempt (ets.«insert/2» dispatcher table (object a (.integer 2)))
        let deleted ← attempt (ets.«delete/2» dispatcher table a)
        let dropped ← attempt (ets.«delete/1» dispatcher table)
        let insertedNew ← attempt (ets.«insert_new/2» dispatcher table (object b (.integer 2)))
        let updated ← attempt (ets.«update_element/3» dispatcher table b (.tuple #[.integer 2, .nil]))
        let deletedObject ← attempt (ets.«delete_object/2» dispatcher table (object a (.integer 1)))
        let none ← attempt (ets.«insert_new/2» dispatcher table .nil)
        «send/2» dispatcher root (.tuple #[inserted, deleted, dropped, insertedNew, updated, deletedObject, none])
      | _ => .error .exhausted },
  { module := "test", name := "inspects", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root] => do
        let member ← ets.«member/2» dispatcher table b
        let element ← ets.«lookup_element/4» dispatcher table a (.integer 2) .nil
        «send/2» dispatcher root (.tuple #[member, element])
      | _ => .error .exhausted },
  { module := "test", name := "probes", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root] => do
        let attempt := fun computation : Result => Result.handle computation
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        let found ← attempt (ets.«lookup/2» dispatcher table a)
        let member ← attempt (ets.«member/2» dispatcher table a)
        let element ← attempt (ets.«lookup_element/3» dispatcher table a (.integer 2))
        let defaulted ← attempt (ets.«lookup_element/4» dispatcher table (.atom "c") (.integer 2) .nil)
        let inserted ← attempt (ets.«insert/2» dispatcher table (object b (.integer 1)))
        let insertedNew ← attempt (ets.«insert_new/2» dispatcher table (object (.atom "c") (.integer 1)))
        let updated ← attempt (ets.«update_element/3» dispatcher table a (.tuple #[.integer 2, .atom "x"]))
        let deletedObject ← attempt (ets.«delete_object/2» dispatcher table (object (.atom "c") (.integer 1)))
        let deleted ← attempt (ets.«delete/2» dispatcher table b)
        let after ← attempt (ets.«lookup/2» dispatcher table a)
        let dropped ← attempt (ets.«delete/1» dispatcher table)
        «send/2» dispatcher root (.tuple #[found, member, element, defaulted, inserted, insertedNew, updated,
          deletedObject, deleted, after, dropped])
      | _ => .error .exhausted },
  { module := "test", name := "replaces", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root, tag, spec] => do
        let replaced ← Result.handle (ets.«select_replace/2» dispatcher table spec)
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        «send/2» dispatcher root (object tag replaced)
      | _ => .error .exhausted },
  { module := "test", name := "increments", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root, increment] => do
        let counted ← Result.handle (ets.«update_counter/3» dispatcher table a increment)
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        «send/2» dispatcher root (.tuple #[increment, counted])
      | _ => .error .exhausted },
  { module := "test", name := "inserts", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root, value] => do
        let _ ← ets.«insert/2» dispatcher table (object a value)
        «send/2» dispatcher root (.atom "ok")
      | _ => .error .exhausted },
  { module := "test", name := "accesses", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root] => do
        let attempt := fun computation : Result => Result.handle computation
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        let found ← attempt (ets.«lookup/2» dispatcher table a)
        let inserted ← attempt (ets.«insert/2» dispatcher table (object b (.integer 1)))
        «send/2» dispatcher root (.tuple #[found, inserted])
      | _ => .error .exhausted },
  { module := "test", name := "protects", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, root, options] => do
        let set ← Result.handle (ets.«setopts/2» dispatcher table options)
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        «send/2» dispatcher root set
      | _ => .error .exhausted },
  { module := "test", name := "creates", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root] => do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        «send/2» dispatcher root table
      | _ => .error .exhausted },
  { module := "test", name := "gives", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [table, target, root] => do
        let given ← Result.handle (ets.«give_away/3» dispatcher table target .nil)
          fun exception => .ok (.tuple #[.atom "error", exception.reason])
        «send/2» dispatcher root given
      | _ => .error .exhausted },
  { module := "test", name := "takes", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root] => do
        let message ← receiveAny
        match message with
        | .tuple #[_, table, _, _] =>
          let inserted ← ets.«insert/2» dispatcher table (object b (.integer 1))
          let found ← ets.«lookup/2» dispatcher table a
          let _ ← «send/2» dispatcher root (.tuple #[message, inserted, found])
          receiveAny
        | _ => .error .exhausted
      | _ => .error .exhausted },
  { module := "test", name := "owns", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root] => do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        ets.«give_away/3» dispatcher table root (.atom "gift")
      | _ => .error .exhausted },
  { module := "test", name := "ends", arity := 0, entry := .effectful fun _ _ _ => .ok (.atom "ok") },
  { module := "test", name := "shares", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root] => do
        let table ← ets.«new/2» dispatcher (.atom "t") (.cons (.atom "public") .nil)
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← «send/2» dispatcher root table
        receiveAny
      | _ => .error .exhausted },
  { module := "test", name := "collects", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root] => do
        let shown := fun message : Term => match message with
          | .tuple #[.atom "ETS-TRANSFER", _, _, _] => Term.atom "transfer"
          | other => other
        let first ← receiveAny
        let second ← receiveAny
        let third ← receiveAny
        «send/2» dispatcher root (Term.cons (shown first) (.cons (shown second) (.cons (shown third) .nil)))
      | _ => .error .exhausted },
  { module := "test", name := "bequeaths", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [root, options, extra, target] => do
        let me ← «self/0» dispatcher
        let table ← ets.«new/2» dispatcher (.atom "t") (withSelf me options)
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← match extra with
          | .nil => pure Term.nil
          | extra => ets.«setopts/2» dispatcher table (withSelf me extra)
        let _ ← match target with
          | .nil => pure Term.nil
          | target => ets.«give_away/3» dispatcher table target (.atom "gift")
        «send/2» dispatcher root table
      | _ => .error .exhausted }]

private def dispatcher : Dispatcher := Dispatcher.ofTable functions 1

private def child (name : String) (captures : Array Term) : Term := .function false "test" name 0 captures


/-- Accept exactly one outcome, for proofs over every schedule. -/
private def only (expected : Term) : Outcome Term → Bool
  | .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | _ => false

/-- Accept any of the given results. -/
private def oneOf (expected : List Term) : Outcome Term → Bool
  | .ok actual => expected.any fun candidate => Term.equalExact (Term.fuel candidate actual) candidate actual
  | _ => false

/-- Accept exactly one result, to find a run reaching it. -/
private def exactly (expected : Term) : Outcome Term → Bool
  | .ok actual => expected.identical actual
  | _ => false

private theorem eq_of_exactly {expected : Term} {outcome : Outcome Term}
    (accepted : exactly expected outcome = true) : outcome = .ok expected := by
  cases outcome with
  | ok actual => simp only [exactly] at accepted; rw [Term.eq_of_identical accepted]
  | _ => simp [exactly] at accepted

/-- What an operation returns, or the reason it raised. -/
private def attempt (computation : Result) : Result :=
  Result.handle computation fun exception => .ok (.tuple #[.atom "error", exception.reason])

private def list (terms : List Term) : Term := terms.foldr .cons .nil

/-! ### One process -/

/-- Operations on one table, as `erl_db.c` answers them: an object replaces
the one with its key, keys compare exactly, a list inserts every object, the
last of those with the same key winning, inserting `[]` returns `true`,
deleting a key removes its object, and a deleted table, a plain reference, an
improper list or an empty tuple raise `badarg`, as do `new/2` with a name that
is not an atom or options that are not a proper list of known options. -/
theorem one_process :
    Concurrent.Kernel.check (only (list [
        list [object a (.integer 2)], .nil, list [object b (.integer 4)], .nil,
        .tuple #[.atom "error", .atom "badarg"], .tuple #[.atom "error", .atom "badarg"],
        .tuple #[.atom "error", .atom "badarg"], .atom "true", .tuple #[.atom "error", .atom "badarg"],
        .tuple #[.atom "error", .atom "badarg"], .tuple #[.atom "error", .atom "badarg"],
        .tuple #[.atom "error", .atom "badarg"]]) ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 2))
        let _ ← ets.«insert/2» dispatcher table
          (list [object b (.integer 3), object (.integer 1) .nil, object b (.integer 4)])
        let replaced ← ets.«lookup/2» dispatcher table a
        -- 1.0 is not the key 1.
        let inexact ← ets.«lookup/2» dispatcher table
          (.float ⟨false, ⟨1023, by decide⟩, ⟨0, by decide⟩⟩)
        let listed ← ets.«lookup/2» dispatcher table b
        let _ ← ets.«delete/2» dispatcher table (.integer 1)
        let deleted ← ets.«lookup/2» dispatcher table (.integer 1)
        let improper ← attempt (ets.«insert/2» dispatcher table (.cons (object a .nil) (object b .nil)))
        let plain ← «make_ref/0» dispatcher
        let unnamed ← attempt (ets.«lookup/2» dispatcher plain a)
        let empty ← ets.«insert/2» dispatcher table .nil
        let noKey ← attempt (ets.«insert/2» dispatcher table (.tuple #[]))
        let _ ← ets.«delete/1» dispatcher table
        let dropped ← attempt (ets.«lookup/2» dispatcher table a)
        let named ← attempt (ets.«new/2» dispatcher (.integer 1) .nil)
        let improperOptions ← attempt (ets.«new/2» dispatcher (.atom "t") (.cons (.atom "set") (.atom "set")))
        let unknown ← attempt (ets.«new/2» dispatcher (.atom "t") (list [.atom "foo"]))
        pure (list [replaced, inexact, listed, deleted, improper, unnamed, dropped, empty, noKey, named,
          improperOptions, unknown]))) = true := by
  decide_check

private def badarg : Term := .tuple #[.atom "error", .atom "badarg"]

private def one : Term := .float ⟨false, ⟨1023, by decide⟩, ⟨0, by decide⟩⟩

/-- The other operations on a `set`, as `erl_db.c` answers them, on a table
created with options that only tune performance: `insert_new/2` inserts
nothing when one key is taken, and otherwise every object, the last with a key
winning; `lookup_element` raises `badarg` for positions below `1` or beyond the
object, and for a missing key unless given a default; `update_element/3`
replies `false` for a missing key whatever the updates, applies repeated
positions in order, and raises `badarg`, changing nothing, for the key's
position or one beyond the object; `delete_object/2` deletes only an exactly
equal object. Malformed performance options raise `badarg`, as do fixed locks
for an `ordered_set`, even a private one, and the last key position and heir given decide. -/
theorem set_operations :
    Concurrent.Kernel.check (only (list [
        .atom "true", .atom "false", .atom "false", .atom "true", .integer 3, badarg, .atom "default",
        badarg, badarg, .atom "false", .atom "true", badarg, badarg, list [object b (.atom "y")],
        .atom "true", .atom "false", .atom "true", badarg, badarg, badarg, .atom "false", .atom "true",
        .atom "true"])
        ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") (list [.tuple #[.atom "read_concurrency", .atom "true"],
          .tuple #[.atom "write_concurrency", .atom "auto"], .atom "compressed", .tuple #[.atom "keypos", .integer 1],
          .tuple #[.atom "heir", .atom "none"]])
        let new ← ets.«insert_new/2» dispatcher table (object a (.integer 1))
        let taken ← ets.«insert_new/2» dispatcher table (list [object b (.integer 2), object a (.integer 3)])
        let notInserted ← ets.«member/2» dispatcher table b
        let repeated ← ets.«insert_new/2» dispatcher table (list [object b (.integer 2), object b (.integer 3)])
        let element ← ets.«lookup_element/3» dispatcher table b (.integer 2)
        let missing ← attempt (ets.«lookup_element/3» dispatcher table (.atom "c") (.integer 2))
        let defaulted ← ets.«lookup_element/4» dispatcher table (.atom "c") (.integer 2) (.atom "default")
        let beyond ← attempt (ets.«lookup_element/4» dispatcher table a (.integer 3) (.atom "default"))
        let zero ← attempt (ets.«lookup_element/4» dispatcher table (.atom "c") (.integer 0) (.atom "default"))
        let absent ← ets.«update_element/3» dispatcher table (.atom "c") (.atom "foo")
        let updated ← ets.«update_element/3» dispatcher table b
          (list [.tuple #[.integer 2, .atom "x"], .tuple #[.integer 2, .atom "y"]])
        let keyPosition ← attempt (ets.«update_element/3» dispatcher table b (.tuple #[.integer 1, .atom "z"]))
        let partly ← attempt (ets.«update_element/3» dispatcher table b
          (list [.tuple #[.integer 2, .atom "z"], .tuple #[.integer 3, .atom "w"]]))
        let unchanged ← ets.«lookup/2» dispatcher table b
        let _ ← ets.«delete_object/2» dispatcher table (object a one)
        let kept ← ets.«member/2» dispatcher table a
        let _ ← ets.«delete_object/2» dispatcher table (object a (.integer 1))
        let deleted ← ets.«member/2» dispatcher table a
        let single ← ets.«insert/2» dispatcher table (list [object a (.integer 1)])
        let malformed ← attempt (ets.«new/2» dispatcher (.atom "t") (list [.tuple #[.atom "read_concurrency", .atom "x"]]))
        let locks ← attempt (ets.«new/2» dispatcher (.atom "t") (list [.atom "ordered_set", .atom "private",
          .tuple #[.atom "write_concurrency", .tuple #[.atom "debug_hash_fixed_number_of_locks", .integer 4]]]))
        let big ← attempt (ets.«lookup_element/4» dispatcher table (.atom "c") (.integer (2 ^ 59)) (.atom "default"))
        let improper ← ets.«update_element/3» dispatcher table (.atom "c") (.cons (.tuple #[.integer 2, .atom "x"]) (.atom "y"))
        -- The last key position and heir given decide.
        let keypos ← ets.«new/2» dispatcher (.atom "t") (list [.tuple #[.atom "keypos", .integer 2],
          .tuple #[.atom "keypos", .integer 1]])
        let keyed ← ets.«insert/2» dispatcher keypos (.tuple #[a])
        let me ← «self/0» dispatcher
        let heir ← ets.«new/2» dispatcher (.atom "t") (list [.tuple #[.atom "heir", me], .tuple #[.atom "heir", .atom "none"]])
        let inherited ← ets.«insert/2» dispatcher heir (.tuple #[a])
        pure (list [new, taken, notInserted, repeated, element, missing, defaulted, beyond, zero, absent, updated,
          keyPosition, partly, unchanged, kept, deleted, single, malformed, locks, big, improper, keyed,
          inherited]))) = true := by
  decide_check

/-- The operations on a `bag`, as `erl_db_hash.c` answers them. `bag` undoes
`duplicate_bag` given before it, and `set` does not undo `bag`. An object
exactly equal to one with its key is not inserted again, from a list too, but
one with an equal key that is not exactly equal is, and `lookup/2` replies the
objects with a key in the order they were inserted. `lookup_element` replies
the elements of each object with the key, in that order, and raises `badarg`
when one has no such position, even with a default. `insert_new/2` inserts
nothing when a key is taken, and otherwise every object, except those exactly
equal to one before. `update_element/3` raises `badarg`, even for a missing
key. `delete_object/2` deletes only the exactly equal object, and inserting it
again puts it after the others, and `delete/2` deletes every object with the
key. -/
theorem bag_operations :
    Concurrent.Kernel.check (only (list [
        list [object a (.integer 1), object a (.integer 2), object a one],
        list [object b (.integer 1), .tuple #[b, .integer 2, .atom "x"]],
        list [.integer 1, .integer 2], badarg, .atom "default", badarg,
        .atom "true", list [object (.atom "c") (.integer 1), object (.atom "c") (.integer 2)], .atom "false",
        badarg, badarg, list [object a (.integer 2), object a one, object a (.integer 1)], .atom "false"])
        ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") (list [.atom "duplicate_bag", .atom "bag", .atom "set"])
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 2))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a one)
        let inserted ← ets.«lookup/2» dispatcher table a
        let _ ← ets.«insert/2» dispatcher table
          (list [object b (.integer 1), object b (.integer 1), .tuple #[b, .integer 2, .atom "x"]])
        let listed ← ets.«lookup/2» dispatcher table b
        let elements ← ets.«lookup_element/3» dispatcher table b (.integer 2)
        let beyond ← attempt (ets.«lookup_element/3» dispatcher table b (.integer 3))
        let defaulted ← ets.«lookup_element/4» dispatcher table (.atom "c") (.integer 3) (.atom "default")
        let beyondDefault ← attempt (ets.«lookup_element/4» dispatcher table b (.integer 3) (.atom "default"))
        let new ← ets.«insert_new/2» dispatcher table
          (list [object (.atom "c") (.integer 1), object (.atom "c") (.integer 1), object (.atom "c") (.integer 2)])
        let newListed ← ets.«lookup/2» dispatcher table (.atom "c")
        let taken ← ets.«insert_new/2» dispatcher table (object a (.integer 9))
        let absent ← attempt (ets.«update_element/3» dispatcher table (.atom "d") (.tuple #[.integer 2, .nil]))
        let present ← attempt (ets.«update_element/3» dispatcher table a (.tuple #[.integer 2, .nil]))
        let _ ← ets.«delete_object/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let reinserted ← ets.«lookup/2» dispatcher table a
        let _ ← ets.«delete/2» dispatcher table a
        let deleted ← ets.«member/2» dispatcher table a
        pure (list [inserted, listed, elements, beyond, defaulted, beyondDefault, new, newListed, taken, absent,
          present, reinserted, deleted]))) = true := by
  decide_check

/-- The operations on a `duplicate_bag`, as `erl_db_hash.c` answers them.
`duplicate_bag` undoes `bag` given before it, and `set` does not undo it.
Every object is inserted after those with its key, exact copies too, from a
list too, and `lookup/2` replies them in the order they were inserted.
`lookup_element` replies the elements of each object with the key, copies
included, and raises `badarg` when one has no such position, even with a
default. `insert_new/2` inserts nothing when a key is taken, and otherwise
every object, copies included. `update_element/3` raises `badarg`, even for a
missing key. `delete_object/2` deletes every copy of the object, and
inserting it again puts it after the others. -/
theorem duplicate_bag_operations :
    Concurrent.Kernel.check (only (list [
        list [object a (.integer 1), object a (.integer 2), object a (.integer 1), object a one],
        list [object b (.integer 1), object b (.integer 1), .tuple #[b, .integer 2, .atom "x"]],
        list [.integer 1, .integer 1, .integer 2], badarg, badarg,
        .atom "true", list [object (.atom "c") (.integer 1), object (.atom "c") (.integer 1)], .atom "false",
        badarg, badarg, list [object a (.integer 2), object a one, object a (.integer 1)]])
        ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") (list [.atom "bag", .atom "duplicate_bag", .atom "set"])
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 2))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a one)
        let inserted ← ets.«lookup/2» dispatcher table a
        let _ ← ets.«insert/2» dispatcher table
          (list [object b (.integer 1), object b (.integer 1), .tuple #[b, .integer 2, .atom "x"]])
        let listed ← ets.«lookup/2» dispatcher table b
        let elements ← ets.«lookup_element/3» dispatcher table b (.integer 2)
        let beyond ← attempt (ets.«lookup_element/3» dispatcher table b (.integer 3))
        let beyondDefault ← attempt (ets.«lookup_element/4» dispatcher table b (.integer 3) (.atom "default"))
        let new ← ets.«insert_new/2» dispatcher table
          (list [object (.atom "c") (.integer 1), object (.atom "c") (.integer 1)])
        let newListed ← ets.«lookup/2» dispatcher table (.atom "c")
        let taken ← ets.«insert_new/2» dispatcher table (object a (.integer 9))
        let absent ← attempt (ets.«update_element/3» dispatcher table (.atom "d") (.tuple #[.integer 2, .nil]))
        let present ← attempt (ets.«update_element/3» dispatcher table a (.tuple #[.integer 2, .nil]))
        let _ ← ets.«delete_object/2» dispatcher table (object a (.integer 1))
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let reinserted ← ets.«lookup/2» dispatcher table a
        pure (list [inserted, listed, elements, beyond, beyondDefault, new, newListed, taken, absent, present,
          reinserted]))) = true := by
  decide_check

/-- A later `write_concurrency` undoes the fixed locks OTP rejects for an
`ordered_set`, which is not modeled. -/
theorem ordered_set_without_fixed_locks_exhausts :
    Concurrent.Kernel.check (fun config => match config.outcome with
        | .error .exhausted => true
        | _ => false) 64
      (.start {} (ets.«new/2» dispatcher (.atom "t") (list [.atom "ordered_set",
        .tuple #[.atom "write_concurrency", .tuple #[.atom "debug_hash_fixed_number_of_locks", .integer 4]],
        .tuple #[.atom "write_concurrency", .atom "true"]]))) = true := by
  decide_check

/-- Options OTP accepts other than the defaults, such as a name, exhaust. -/
theorem other_options_exhaust :
    Concurrent.Kernel.check (fun config => match config.outcome with
        | .error .exhausted => true
        | _ => false) 64
      (.start {} (ets.«new/2» dispatcher (.atom "t") (list [.atom "named_table"]))) = true := by
  decide_check

/-- `update_counter/3,4` on a `set`, as `do_update_counter` answers them: an
increment of the second element, one `{Pos, Incr}` or a list of them, applied
in order, replying the new value or a list of them, growing past small
integers. Past its threshold, above it, for an increment of `0` too, or below
it for a negative increment, a value becomes the one given with it, but not at
the threshold. The key's position, one beyond the object, an element, an
increment, a threshold or its value that is not an integer, even when unused,
an improper list, and a missing key raise `badarg` and change nothing. A default, its key replaced, is inserted when the key is missing,
even for no updates, unless updating it raises `badarg`, and a default that is
not a tuple with an element raises `badarg` even for a present key. A `bag`
raises `badarg`. -/
theorem update_counter_operations :
    Concurrent.Kernel.check (only (list [
        .integer 15, .integer 15, list [.integer 16, .integer 18, .integer 18], .integer 0, .integer 20,
        .integer 100, .integer 7, .nil, .integer 18446744073709551716, badarg, badarg, badarg, badarg, badarg,
        badarg, list [.tuple #[a, .integer 18446744073709551716, .integer 7]], badarg, .integer 1,
        list [.tuple #[.atom "c", .integer 1, .integer 5]], badarg, .atom "false", .nil, list [.tuple #[.atom "e"]],
        badarg, .integer 2, badarg])
        ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (.tuple #[a, .integer 10, .integer 20])
        let increment ← ets.«update_counter/3» dispatcher table a (.integer 5)
        let pair ← ets.«update_counter/3» dispatcher table a (.tuple #[.integer 3, .integer (-5)])
        let listed ← ets.«update_counter/3» dispatcher table a
          (list [.tuple #[.integer 2, .integer 1], .tuple #[.integer 2, .integer 2], .tuple #[.integer 3, .integer 3]])
        let above ← ets.«update_counter/3» dispatcher table a (.tuple #[.integer 2, .integer 5, .integer 20, .integer 0])
        let atThreshold ← ets.«update_counter/3» dispatcher table a
          (.tuple #[.integer 3, .integer 2, .integer 20, .integer 0])
        let below ← ets.«update_counter/3» dispatcher table a
          (.tuple #[.integer 2, .integer (-1), .integer 0, .integer 100])
        let zero ← ets.«update_counter/3» dispatcher table a (.tuple #[.integer 3, .integer 0, .integer 19, .integer 7])
        let empty ← ets.«update_counter/3» dispatcher table a .nil
        let big ← ets.«update_counter/3» dispatcher table a (.tuple #[.integer 2, .integer (2 ^ 64)])
        let keyPosition ← attempt (ets.«update_counter/3» dispatcher table a (.tuple #[.integer 1, .integer 1]))
        let beyond ← attempt (ets.«update_counter/3» dispatcher table a
          (list [.tuple #[.integer 3, .integer 1], .tuple #[.integer 4, .integer 1]]))
        let float ← attempt (ets.«update_counter/3» dispatcher table a one)
        let unusedValue ← attempt (ets.«update_counter/3» dispatcher table a
          (.tuple #[.integer 2, .integer 1, .integer (2 ^ 70), .atom "x"]))
        let improper ← attempt (ets.«update_counter/3» dispatcher table a (.cons (.tuple #[.integer 2, .integer 1]) (.atom "x")))
        let missing ← attempt (ets.«update_counter/3» dispatcher table (.atom "z") (.integer 1))
        let unchanged ← ets.«lookup/2» dispatcher table a
        let _ ← ets.«insert/2» dispatcher table (object b (.atom "x"))
        let notInteger ← attempt (ets.«update_counter/3» dispatcher table b (.integer 1))
        let defaulted ← ets.«update_counter/4» dispatcher table (.atom "c") (.tuple #[.integer 2, .integer 1])
          (.tuple #[.atom "q", .integer 0, .integer 5])
        let inserted ← ets.«lookup/2» dispatcher table (.atom "c")
        let failedDefault ← attempt (ets.«update_counter/4» dispatcher table (.atom "d") (.integer 1)
          (object (.atom "q") (.atom "x")))
        let notInserted ← ets.«member/2» dispatcher table (.atom "d")
        let emptyDefault ← ets.«update_counter/4» dispatcher table (.atom "e") .nil (.tuple #[.atom "q"])
        let insertedEmpty ← ets.«lookup/2» dispatcher table (.atom "e")
        let malformedDefault ← attempt (ets.«update_counter/4» dispatcher table (.atom "c") (.integer 1) (.atom "x"))
        let present ← ets.«update_counter/4» dispatcher table (.atom "c") (.integer 1) (object (.atom "q") (.integer 100))
        let bag ← ets.«new/2» dispatcher (.atom "t") (list [.atom "bag"])
        let bagged ← attempt (ets.«update_counter/4» dispatcher bag (.atom "z") (.integer 1)
          (object (.atom "q") (.integer 0)))
        pure (list [increment, pair, listed, above, atThreshold, below, zero, empty, big, keyPosition, beyond, float,
          unusedValue, improper, missing, unchanged, notInteger, defaulted, inserted, failedDefault, notInserted, emptyDefault,
          insertedEmpty, malformedDefault, present, bagged]))) = true := by
  decide_check

/-- An exact replacement can change the arity but not the key. A stale object,
a missing key and a numerically equal float do not match. A different key
raises even when there is no matching object. A bag rejects the operation. A
duplicate bag replaces each exact copy in place, and keeps a numerically equal
one. -/
theorem select_replace_objects :
    Concurrent.Kernel.check (only (list [
        .integer 0, .integer 0, badarg, badarg, badarg, badarg, list [object a (.integer 1)],
        .integer 1, .integer 0, list [.tuple #[a, b, .integer 2]], list [object b one],
        badarg, list [object a (.integer 1)], .integer 2,
        list [.tuple #[a, b, .integer 2], object a one, .tuple #[a, b, .integer 2], object a (.integer 2)],
        badarg]) ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let old := object a (.integer 1)
        let next := Term.tuple #[a, b, .integer 2]
        let spec := replacement old next
        let _ ← ets.«insert/2» dispatcher table (list [old, object b one])
        let missing ← ets.«select_replace/2» dispatcher table
          (replacement (object (.atom "z") a) (object (.atom "z") b))
        let float ← ets.«select_replace/2» dispatcher table (replacement (object a one) next)
        let key ← attempt (ets.«select_replace/2» dispatcher table (replacement old (object b a)))
        let absent ← attempt (ets.«select_replace/2» dispatcher table (replacement (object (.atom "z") a) old))
        let empty ← attempt (ets.«select_replace/2» dispatcher table (list [.tuple #[old, .nil, .nil]]))
        let malformed ← attempt (ets.«select_replace/2» dispatcher table (replacement old .nil))
        let before ← ets.«lookup/2» dispatcher table a
        let count ← ets.«select_replace/2» dispatcher table spec
        let stale ← ets.«select_replace/2» dispatcher table spec
        let after ← ets.«lookup/2» dispatcher table a
        let other ← ets.«lookup/2» dispatcher table b
        let bag ← ets.«new/2» dispatcher (.atom "t") (list [.atom "bag"])
        let _ ← ets.«insert/2» dispatcher bag old
        let denied ← attempt (ets.«select_replace/2» dispatcher bag spec)
        let unchanged ← ets.«lookup/2» dispatcher bag a
        let duplicates ← ets.«new/2» dispatcher (.atom "t") (list [.atom "duplicate_bag"])
        let _ ← ets.«insert/2» dispatcher duplicates (list [old, object a one, old, object a (.integer 2)])
        let copies ← ets.«select_replace/2» dispatcher duplicates spec
        let replaced ← ets.«lookup/2» dispatcher duplicates a
        let _ ← ets.«delete/1» dispatcher table
        let gone ← attempt (ets.«select_replace/2» dispatcher table spec)
        pure (list [missing, float, key, absent, empty, malformed, before, count, stale, after,
          other, denied, unchanged, copies, replaced, gone]))) = true := by
  decide_check

private def guarded (key data expiry next : Term) : Term :=
  let var := Term.atom "$1"
  let guard := Term.tuple #[.atom "=:=", var, object (.atom "const") data]
  list [.tuple #[.tuple #[key, var, expiry], list [guard], list [object (.atom "const") next]]]

/-- A map in a constant guard compares exactly, including its size, unlike a
map in a match head. The literal fields of the head must match as well. -/
theorem select_replace_guard :
    Concurrent.Kernel.check (only (list [
        .integer 0, .integer 0, .integer 0, .integer 1, .integer 0, .integer 1,
        list [object (.bitstring ⟨#[97]⟩ 0 (Term.Bitstring.valid_aligned _)) b],
        list [object (object a b) a]]) ·.outcome) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let key := Term.bitstring ⟨#[97]⟩ 0 (Term.Bitstring.valid_aligned _)
        let data := Term.map [(a, .integer 1), (b, .atom "$1")]
        let next := object key b
        let spec := guarded key data (.integer 9) next
        let _ ← ets.«insert/2» dispatcher table (list [
          .tuple #[key, data, .integer 9], object (object a b) b])
        let subset ← ets.«select_replace/2» dispatcher table (guarded key (.map [(a, .integer 1)]) (.integer 9) next)
        let float ← ets.«select_replace/2» dispatcher table
          (guarded key (.map [(a, one), (b, .atom "$1")]) (.integer 9) next)
        let expiry ← ets.«select_replace/2» dispatcher table (guarded key data (.integer 8) next)
        let count ← ets.«select_replace/2» dispatcher table spec
        let stale ← ets.«select_replace/2» dispatcher table spec
        let pair ← ets.«select_replace/2» dispatcher table (replacement (object (object a b) b) (object (object a b) a))
        let first ← ets.«lookup/2» dispatcher table key
        let second ← ets.«lookup/2» dispatcher table (object a b)
        pure (list [subset, float, expiry, count, stale, pair, first, second]))) = true := by
  decide_check

/-- A key holding a match variable, an atom starting with `'$'` or a map
exhausts, whatever the rest of the match specification. -/
theorem select_replace_dollar_keys :
    Concurrent.Kernel.check (fun config => match config.outcome with
        | .error .exhausted => true
        | _ => false) 64
      (.start {} (do
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let same (key : Term) := replacement (object key a) (object key b)
        let keys := [.atom "$1", .atom "$_", object a (.map []), .atom "$foo"]
        let exhausted := keys.all fun key =>
          match ets.«select_replace/2» dispatcher table (same key) with
          | .error .exhausted => true
          | _ => false
        if exhausted then ets.«select_replace/2» dispatcher table (same (.atom "$foo")) else pure a)) = true := by
  decide_check

/-! ### Processes -/

private def protection (access : String) : Term := .tuple #[.atom "protection", .atom access]

/-- `setopts/2` as `ets_setopts_2` answers it: its owner changes a table's
access, with one option or a list of them, `{heir, none}` among them, and other
processes then use the table as the new access lets them. Another process
raises `badarg` even on a public table, as does a repeated option, an option
other than `heir` and `protection` or a malformed one, an improper list, and a
deleted table. -/
theorem setopts_options :
    Concurrent.Kernel.check (only (list [
        .atom "true", .tuple #[list [object a (.integer 1)], .atom "true"],
        .atom "true", .tuple #[badarg, badarg],
        .atom "true", .tuple #[list [object a (.integer 1)], badarg],
        badarg, badarg, badarg,
        list [badarg, badarg, badarg, badarg, badarg, badarg, badarg, badarg, .atom "true"],
        list [object b (.integer 1)], badarg]) ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let table ← ets.«new/2» dispatcher (.atom "t") (list [.atom "bag"])
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let toPublic ← ets.«setopts/2» dispatcher table (protection "public")
        let _ ← «spawn/1» dispatcher (child "accesses" #[table, root])
        let fromPublic ← receiveAny
        let toPrivate ← ets.«setopts/2» dispatcher table
          (list [protection "private", .tuple #[.atom "heir", .atom "none"]])
        let _ ← «spawn/1» dispatcher (child "accesses" #[table, root])
        let fromPrivate ← receiveAny
        let toProtected ← ets.«setopts/2» dispatcher table (list [protection "protected"])
        let _ ← «spawn/1» dispatcher (child "accesses" #[table, root])
        let fromProtected ← receiveAny
        let _ ← ets.«setopts/2» dispatcher table (protection "public")
        let _ ← «spawn/1» dispatcher (child "protects" #[table, root, protection "private"])
        let byOther ← receiveAny
        let _ ← «spawn/1» dispatcher (child "protects" #[table, root, .tuple #[.atom "heir", root]])
        let heirByOther ← receiveAny
        let _ ← «spawn/1» dispatcher (child "protects" #[table, root, .tuple #[.atom "heir", .atom "none"]])
        let noneByOther ← receiveAny
        let rejected ← [list [protection "public", protection "public"],
            list [.tuple #[.atom "heir", .atom "none"], .tuple #[.atom "heir", .atom "none"]],
            .cons (protection "public") (.atom "tail"), protection "shared",
            .tuple #[.atom "protection", .atom "public", .nil], .tuple #[.atom "keypos", .integer 1],
            .tuple #[.atom "heir", .atom "none", .nil],
            list [.tuple #[.atom "heir", root], .tuple #[.atom "protection", .atom "shared"]],
            .nil].mapM fun options => attempt (ets.«setopts/2» dispatcher table options)
        let kept ← ets.«lookup/2» dispatcher table b
        let _ ← ets.«delete/1» dispatcher table
        let deleted ← attempt (ets.«setopts/2» dispatcher table (protection "public"))
        pure (list [toPublic, fromPublic, toPrivate, fromPrivate, toProtected, fromProtected, byOther,
          heirByOther, noneByOther, list rejected, kept, deleted]))) = true := by
  decide_check

/-- Another process reads a protected `set`, `bag` or `duplicate_bag`, but
every write raises `badarg`, even updating a key the table does not hold or
inserting no objects. -/
theorem protected_from_others :
    Concurrent.Kernel.check (only (list [list [object a (.integer 1)], .tuple #[badarg, badarg, badarg, badarg, badarg,
      badarg, badarg], list [object a (.integer 1), object a (.integer 2)], .tuple #[badarg, badarg, badarg, badarg,
      badarg, badarg, badarg], list [object a (.integer 1), object a (.integer 1)], .tuple #[badarg, badarg,
      badarg, badarg, badarg, badarg, badarg]]) ·.outcome) 72
      (.start {} (do
        let root ← «self/0» dispatcher
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let _ ← «spawn/1» dispatcher (child "writes" #[table, root])
        let written ← receiveAny
        let _ ← «spawn/1» dispatcher (child "reads" #[table, root])
        let read ← receiveAny
        let bag ← ets.«new/2» dispatcher (.atom "t") (list [.atom "bag"])
        let _ ← ets.«insert/2» dispatcher bag (list [object a (.integer 1), object a (.integer 2)])
        let _ ← «spawn/1» dispatcher (child "writes" #[bag, root])
        let writtenBag ← receiveAny
        let _ ← «spawn/1» dispatcher (child "reads" #[bag, root])
        let readBag ← receiveAny
        let duplicates ← ets.«new/2» dispatcher (.atom "t") (list [.atom "duplicate_bag"])
        let _ ← ets.«insert/2» dispatcher duplicates (list [object a (.integer 1), object a (.integer 1)])
        let _ ← «spawn/1» dispatcher (child "writes" #[duplicates, root])
        let writtenDuplicates ← receiveAny
        let _ ← «spawn/1» dispatcher (child "reads" #[duplicates, root])
        let readDuplicates ← receiveAny
        pure (list [read, written, readBag, writtenBag, readDuplicates, writtenDuplicates]))) = true := by
  decide_check

/-- Another process reads and writes a public table in every way, deleting it
too, while it neither reads nor writes a private one, getting `badarg` even
where the table holds no object with the key, as `db_get_table` checks access
first. `protected` does not undo `public` or `private` given before it
(`ets_new_2`), and the last of those decides. -/
theorem access_from_others :
    Concurrent.Kernel.check (only (list [
        .tuple #[list [object a (.integer 1)], .atom "true", .integer 1, .nil, .atom "true", .atom "true",
          .atom "true", .atom "true", .atom "true", list [object a (.atom "x")], .atom "true"],
        badarg,
        .tuple #[badarg, badarg, badarg, badarg, badarg, badarg, badarg, badarg, badarg, badarg, badarg],
        list [object a (.integer 1)]]) ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let shared ← ets.«new/2» dispatcher (.atom "t") (list [.atom "private", .atom "public", .atom "protected"])
        let _ ← ets.«insert/2» dispatcher shared (object a (.integer 1))
        let _ ← «spawn/1» dispatcher (child "probes" #[shared, root])
        let fromPublic ← receiveAny
        let dropped ← attempt (ets.«lookup/2» dispatcher shared a)
        let owned ← ets.«new/2» dispatcher (.atom "t") (list [.atom "bag", .atom "public", .atom "private",
          .atom "protected"])
        let _ ← ets.«insert/2» dispatcher owned (object a (.integer 1))
        let _ ← «spawn/1» dispatcher (child "probes" #[owned, root])
        let fromPrivate ← receiveAny
        let kept ← ets.«lookup/2» dispatcher owned a
        pure (list [fromPublic, dropped, fromPrivate, kept]))) = true := by
  decide_check

/-- Two processes racing to insert an object with the same key in a public
`set`: the last one wins, and each can be last. -/
private def writersRace : Result := do
  let root ← «self/0» dispatcher
  let table ← ets.«new/2» dispatcher (.atom "t") (list [.atom "public"])
  let _ ← «spawn/1» dispatcher (child "inserts" #[table, root, .integer 1])
  let _ ← «spawn/1» dispatcher (child "inserts" #[table, root, .integer 2])
  let _ ← receiveAny
  let _ ← receiveAny
  ets.«lookup/2» dispatcher table a

theorem writers_race :
    Concurrent.Kernel.check (oneOf [list [object a (.integer 1)], list [object a (.integer 2)]] ·.outcome) 64
      (.start {} writersRace) = true := by
  decide_check

theorem first_writer_last : Lynx.reachable writersRace (.ok (list [object a (.integer 1)])) :=
  Lynx.reachable_of_schedule writersRace (exactly (list [object a (.integer 1)])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem second_writer_last : Lynx.reachable writersRace (.ok (list [object a (.integer 2)])) :=
  Lynx.reachable_of_schedule writersRace (exactly (list [object a (.integer 2)])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- What a process sent tagged with a term. -/
private def receiveTagged (tag : Term) : Result :=
  .receive .infinity (fun _ _ message => match message with
      | .tuple #[found, reply] => if found.identical tag then some reply else none
      | _ => none) fun
    | some reply => .ok reply
    | none => .ok .nil

/-- Both writers expect the same object. The winner alone replaces it.
A third writer has the current object but no write access. -/
private def replacementsRace : Result := do
  let root ← «self/0» dispatcher
  let table ← ets.«new/2» dispatcher (.atom "t") (list [.atom "public"])
  let old := object a (.integer 0)
  let _ ← ets.«insert/2» dispatcher table old
  let _ ← «spawn/1» dispatcher (child "replaces" #[table, root, a, replacement old (object a a)])
  let _ ← «spawn/1» dispatcher (child "replaces" #[table, root, b, replacement old (object a b)])
  let first ← receiveTagged a
  let second ← receiveTagged b
  let current := object a (if first.identical (.integer 1) then a else b)
  let _ ← ets.«setopts/2» dispatcher table (protection "protected")
  let _ ← «spawn/1» dispatcher (child "replaces" #[table, root, a, replacement current old])
  let denied ← receiveTagged a
  let final ← ets.«lookup/2» dispatcher table a
  pure (list [first, second, denied, final])

private def firstWins : Term := list [.integer 1, .integer 0, badarg, list [object a a]]
private def secondWins : Term := list [.integer 0, .integer 1, badarg, list [object a b]]

theorem replacements_race :
    Concurrent.Kernel.check (oneOf [firstWins, secondWins] ·.outcome) 64
      (.start {} replacementsRace) = true := by
  decide_check

theorem first_replaces : Lynx.reachable replacementsRace (.ok firstWins) :=
  Lynx.reachable_of_schedule replacementsRace (exactly firstWins) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem second_replaces : Lynx.reachable replacementsRace (.ok secondWins) :=
  Lynx.reachable_of_schedule replacementsRace (exactly secondWins) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- Two processes racing to increment the same counter in a public `set`, by
`1` and by `10`: each update is atomic, so the one that goes second gets the
sum, and the counter always ends with it. Once the table is protected, a third
process, which does not own it, gets `badarg`. -/
private def countersRace : Result := do
  let root ← «self/0» dispatcher
  let table ← ets.«new/2» dispatcher (.atom "t") (list [.atom "public"])
  let _ ← ets.«insert/2» dispatcher table (object a (.integer 0))
  let _ ← «spawn/1» dispatcher (child "increments" #[table, root, .integer 1])
  let _ ← «spawn/1» dispatcher (child "increments" #[table, root, .integer 10])
  let first ← receiveTagged (.integer 1)
  let second ← receiveTagged (.integer 10)
  let final ← ets.«lookup/2» dispatcher table a
  let _ ← ets.«setopts/2» dispatcher table (protection "protected")
  let _ ← «spawn/1» dispatcher (child "increments" #[table, root, .integer 100])
  let denied ← receiveTagged (.integer 100)
  pure (list [first, second, final, denied])

theorem counters_race :
    Concurrent.Kernel.check (oneOf [list [.integer 1, .integer 11, list [object a (.integer 11)], badarg],
      list [.integer 11, .integer 10, list [object a (.integer 11)], badarg]] ·.outcome) 64
      (.start {} countersRace) = true := by
  decide_check

theorem first_increment_first :
    Lynx.reachable countersRace (.ok (list [.integer 1, .integer 11, list [object a (.integer 11)], badarg])) :=
  Lynx.reachable_of_schedule countersRace (exactly (list [.integer 1, .integer 11, list [object a (.integer 11)], badarg]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem second_increment_first :
    Lynx.reachable countersRace (.ok (list [.integer 11, .integer 10, list [object a (.integer 11)], badarg])) :=
  Lynx.reachable_of_schedule countersRace (exactly (list [.integer 11, .integer 10, list [object a (.integer 11)], badarg]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- A reader racing the owner's write finds the object before or after it. -/
private def readsWhileWriting : Result := do
  let root ← «self/0» dispatcher
  let table ← ets.«new/2» dispatcher (.atom "t") .nil
  let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
  let _ ← «spawn/1» dispatcher (child "reads" #[table, root])
  let _ ← ets.«insert/2» dispatcher table (object a (.integer 2))
  receiveAny

theorem reads_while_writing :
    Concurrent.Kernel.check (oneOf [list [object a (.integer 1)], list [object a (.integer 2)]] ·.outcome) 64
      (.start {} readsWhileWriting) = true := by
  decide_check

theorem reads_before_write : Lynx.reachable readsWhileWriting (.ok (list [object a (.integer 1)])) :=
  Lynx.reachable_of_schedule readsWhileWriting (exactly (list [object a (.integer 1)])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem reads_after_write : Lynx.reachable readsWhileWriting (.ok (list [object a (.integer 2)])) :=
  Lynx.reachable_of_schedule readsWhileWriting (exactly (list [object a (.integer 2)])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- A reader racing the owner's update of `a` and then insertion of `b` sees
each write at once and in order: once it finds `b`, it finds `a` updated. -/
private def inspectsWhileWriting : Result := do
  let root ← «self/0» dispatcher
  let table ← ets.«new/2» dispatcher (.atom "t") .nil
  let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
  let _ ← «spawn/1» dispatcher (child "inspects" #[table, root])
  let _ ← ets.«update_element/3» dispatcher table a (.tuple #[.integer 2, .integer 2])
  let _ ← ets.«insert_new/2» dispatcher table (object b .nil)
  receiveAny

theorem inspects_while_writing :
    Concurrent.Kernel.check (oneOf [.tuple #[.atom "false", .integer 1], .tuple #[.atom "false", .integer 2],
      .tuple #[.atom "true", .integer 2]] ·.outcome) 64 (.start {} inspectsWhileWriting) = true := by
  decide_check

theorem inspects_before_writes :
    Lynx.reachable inspectsWhileWriting (.ok (.tuple #[.atom "false", .integer 1])) :=
  Lynx.reachable_of_schedule inspectsWhileWriting (exactly (.tuple #[.atom "false", .integer 1])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem inspects_between_writes :
    Lynx.reachable inspectsWhileWriting (.ok (.tuple #[.atom "false", .integer 2])) :=
  Lynx.reachable_of_schedule inspectsWhileWriting (exactly (.tuple #[.atom "false", .integer 2])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem inspects_after_writes :
    Lynx.reachable inspectsWhileWriting (.ok (.tuple #[.atom "true", .integer 2])) :=
  Lynx.reachable_of_schedule inspectsWhileWriting (exactly (.tuple #[.atom "true", .integer 2])) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- A process reading and then writing a protected table while its owner makes
it public and then private: it reads the table unless it is private by then,
and writes it only while it is public. -/
private def accessesWhileProtecting : Result := do
  let root ← «self/0» dispatcher
  let table ← ets.«new/2» dispatcher (.atom "t") .nil
  let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
  let _ ← «spawn/1» dispatcher (child "accesses" #[table, root])
  let _ ← ets.«setopts/2» dispatcher table (protection "public")
  let _ ← ets.«setopts/2» dispatcher table (protection "private")
  receiveAny

theorem accesses_while_protecting :
    Concurrent.Kernel.check (oneOf [.tuple #[list [object a (.integer 1)], badarg],
      .tuple #[list [object a (.integer 1)], .atom "true"], .tuple #[badarg, badarg]] ·.outcome) 64
      (.start {} accessesWhileProtecting) = true := by
  decide_check

theorem writes_while_public :
    Lynx.reachable accessesWhileProtecting (.ok (.tuple #[list [object a (.integer 1)], .atom "true"])) :=
  Lynx.reachable_of_schedule accessesWhileProtecting (exactly (.tuple #[list [object a (.integer 1)], .atom "true"]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem reads_only_while_protected :
    Lynx.reachable accessesWhileProtecting (.ok (.tuple #[list [object a (.integer 1)], badarg])) :=
  Lynx.reachable_of_schedule accessesWhileProtecting (exactly (.tuple #[list [object a (.integer 1)], badarg]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem neither_once_private :
    Lynx.reachable accessesWhileProtecting (.ok (.tuple #[badarg, badarg])) :=
  Lynx.reachable_of_schedule accessesWhileProtecting (exactly (.tuple #[badarg, badarg]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- `give_away/3` as `ets_give_away_3` answers it: its owner gives a table to
another live process, which becomes its owner and is sent `{'ETS-TRANSFER',
Tab, FromPid, GiftData}` in the same step, and the table is then deleted as the
new owner ends, not as the old one does. A process that does not own the
table, even a public one, raises `badarg`, as does giving it to the caller, to
a process that ended, or to a term that is not a pid, or giving a deleted
table or a plain reference. The old owner then only reads the protected table. -/
theorem give_away_behaviors :
    Concurrent.Kernel.check (only (list [
        list [badarg, badarg, badarg, badarg, badarg], .atom "true", .atom "true", .atom "true",
        list [object a (.integer 1)], badarg, list [object a (.integer 1)], badarg, badarg,
        badarg, .atom "true", .atom "true", .atom "true", badarg]) ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let table ← ets.«new/2» dispatcher (.atom "t") (list [.atom "bag"])
        let _ ← ets.«insert/2» dispatcher table (object a (.integer 1))
        let (dead, watch) := match ← «spawn_monitor/1» dispatcher (child "ends" #[]) with
          | .tuple #[dead, watch] => (dead, watch)
          | other => (other, other)
        let _ ← Result.receive .infinity (fun _ _ message => match message with
          | .tuple #[.atom "DOWN", found, _, _, _] =>
              if Term.equalExact (Term.fuel found watch) found watch then some () else none
          | _ => none) fun _ => .ok Term.nil
        let plain ← «make_ref/0» dispatcher
        let (target, watchTarget) := match ← «spawn_monitor/1» dispatcher (child "takes" #[root]) with
          | .tuple #[target, watchTarget] => (target, watchTarget)
          | other => (other, other)
        let _ ← ets.«setopts/2» dispatcher table (.tuple #[.atom "protection", .atom "public"])
        let _ ← «spawn/1» dispatcher (child "gives" #[table, root, root])
        let byOther ← receiveAny
        let rejected ← [(root, table), (dead, table), (.atom "x", table), (target, plain)].mapM
          fun (to, tab) => attempt (ets.«give_away/3» dispatcher tab to .nil)
        let _ ← ets.«setopts/2» dispatcher table (.tuple #[.atom "protection", .atom "protected"])
        let given ← ets.«give_away/3» dispatcher table target (.atom "gift")
        let taken ← receiveAny
        let (transferred, inserted, found) := match taken with
          | .tuple #[message, inserted, found] =>
              let expected := Term.tuple #[.atom "ETS-TRANSFER", table, root, .atom "gift"]
              (Term.atom (if Term.equalExact (Term.fuel expected message) expected message then "true" else "false"),
                inserted, found)
          | other => (other, other, other)
        let mine ← attempt (ets.«insert/2» dispatcher table (object a (.integer 2)))
        let read ← ets.«lookup/2» dispatcher table a
        let again ← attempt (ets.«give_away/3» dispatcher table root .nil)
        let protect ← attempt (ets.«setopts/2» dispatcher table (.tuple #[.atom "protection", .atom "public"]))
        let _ ← «send/2» dispatcher target (.atom "stop")
        let _ ← Result.receive .infinity (fun _ _ message => match message with
          | .tuple #[.atom "DOWN", found, _, _, _] =>
              if Term.equalExact (Term.fuel found watchTarget) found watchTarget then some () else none
          | _ => none) fun _ => .ok Term.nil
        let ended ← attempt (ets.«lookup/2» dispatcher table a)
        -- An old owner that ends leaves the table it gave away.
        let (_, watchOwner) := match ← «spawn_monitor/1» dispatcher (child "owns" #[root]) with
          | .tuple #[owner, watchOwner] => (owner, watchOwner)
          | other => (other, other)
        let gift ← Result.receive .infinity (fun _ _ message => match message with
          | .tuple #[.atom "ETS-TRANSFER", tab, _, _] => some tab
          | _ => none) fun
          | some tab => .ok tab
          | none => .ok .nil
        let _ ← Result.receive .infinity (fun _ _ message => match message with
          | .tuple #[.atom "DOWN", found, _, _, _] =>
              if Term.equalExact (Term.fuel found watchOwner) found watchOwner then some () else none
          | _ => none) fun _ => .ok Term.nil
        let kept ← ets.«insert/2» dispatcher gift (object b (.integer 2))
        let _ ← ets.«delete/1» dispatcher gift
        let deleted ← attempt (ets.«give_away/3» dispatcher gift target .nil)
        pure (list [.cons byOther (list rejected), given, transferred, inserted, found, mine, read, again, protect,
          ended, kept, .atom "true", .atom "true", deleted]))) = true := by
  decide_check

/-- Giving a table to a process that is ending: either it ended, and giving
raises `badarg`, or it takes the table, which it deletes as it ends. -/
private def givesToEnding : Result := do
  let table ← ets.«new/2» dispatcher (.atom "t") .nil
  let target ← «spawn/1» dispatcher (child "ends" #[])
  let given ← attempt (ets.«give_away/3» dispatcher table target .nil)
  let found ← attempt (ets.«lookup/2» dispatcher table a)
  pure (.tuple #[given, found])

theorem gives_to_ending :
    Concurrent.Kernel.check (oneOf [.tuple #[badarg, .nil], .tuple #[.atom "true", .nil],
      .tuple #[.atom "true", badarg]] ·.outcome) 64 (.start {} givesToEnding) = true := by
  decide_check

theorem gives_to_ended :
    Lynx.reachable givesToEnding (.ok (.tuple #[badarg, .nil])) :=
  Lynx.reachable_of_schedule givesToEnding (exactly (.tuple #[badarg, .nil]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem deleted_with_new_owner :
    Lynx.reachable givesToEnding (.ok (.tuple #[.atom "true", badarg])) :=
  Lynx.reachable_of_schedule givesToEnding (exactly (.tuple #[.atom "true", badarg]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- The `ETS-TRANSFER` message is sent as the giver's other messages are, in
order between those it sent before and after, even with a monitor of the
target parked, which is sent ahead of it. -/
theorem transfer_in_order :
    Concurrent.Kernel.check (only (list [.atom "m1", .atom "transfer", .atom "m2"]) ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let table ← ets.«new/2» dispatcher (.atom "t") .nil
        let target ← «spawn/1» dispatcher (child "collects" #[root])
        let _ ← «send/2» dispatcher target (.atom "m1")
        let _ ← «monitor/2» dispatcher (.atom "process") target
        let _ ← ets.«give_away/3» dispatcher table target .nil
        let _ ← «send/2» dispatcher target (.atom "m2")
        receiveAny)) = true := by
  decide_check

/-- A table is deleted as its owner ends, before the owner's `DOWN` is sent
(the `USING_DB` phase of `erts_continue_exit_process` precedes its monitors):
a process that receives the `DOWN` finds no table. -/
theorem deleted_before_down :
    Concurrent.Kernel.check (only (.tuple #[.atom "error", .atom "badarg"]) ·.outcome) 64
      (.start {} (do
        let root ← «self/0» dispatcher
        let _ ← «spawn_monitor/1» dispatcher (child "creates" #[root])
        let table ← receiveAny
        let _ ← receiveAny
        attempt (ets.«lookup/2» dispatcher table a))) = true := by
  decide_check

/-- An owner killed is exiting before it deletes its tables, in the `USING_DB`
phase of `erts_continue_exit_process`: OTP finds it no longer alive
(`erts_pid2proc`), so giving it a table raises `badarg`, while another
process still reads its public table. -/
private def seesEnding : Result := do
  let root ← «self/0» dispatcher
  let owner ← «spawn/1» dispatcher (child "shares" #[root])
  let table ← receiveAny
  let mine ← ets.«new/2» dispatcher (.atom "t") .nil
  let _ ← «exit/2» dispatcher owner (.atom "kill")
  let given ← attempt (ets.«give_away/3» dispatcher mine owner .nil)
  let found ← attempt (ets.«lookup/2» dispatcher table a)
  pure (.tuple #[given, found])

theorem sees_ending :
    Concurrent.Kernel.check (oneOf [.tuple #[.atom "true", list [object a (.integer 1)]], .tuple #[.atom "true", badarg],
      .tuple #[badarg, list [object a (.integer 1)]], .tuple #[badarg, badarg]] ·.outcome) 64
      (.start {} seesEnding) = true := by
  decide_check

theorem exiting_owner_keeps_tables :
    Lynx.reachable seesEnding (.ok (.tuple #[badarg, list [object a (.integer 1)]])) :=
  Lynx.reachable_of_schedule seesEnding (exactly (.tuple #[badarg, list [object a (.integer 1)]]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

/-- Two owners ending independently each delete their own table. -/
theorem owners_end_apart :
    Concurrent.Kernel.check (only (.tuple #[.tuple #[.atom "error", .atom "badarg"], .tuple #[.atom "error", .atom "badarg"]])
      ·.outcome) 128
      (.start {} (do
        let root ← «self/0» dispatcher
        let _ ← «spawn_monitor/1» dispatcher (child "creates" #[root])
        let _ ← «spawn_monitor/1» dispatcher (child "creates" #[root])
        let tables := fun message : Term => match message with
          | .reference .. => some message
          | _ => none
        let first ← Result.receive .infinity (fun _ _ message => tables message) fun
          | some table => .ok table
          | none => .ok .nil
        let second ← Result.receive .infinity (fun _ _ message => tables message) fun
          | some table => .ok table
          | none => .ok .nil
        let _ ← receiveAny
        let _ ← receiveAny
        let one ← attempt (ets.«lookup/2» dispatcher first a)
        let two ← attempt (ets.«lookup/2» dispatcher second a)
        pure (.tuple #[one, two]))) = true := by
  decide_check

/-! ### Heirs -/

private def heir (pid : Term) (data : Option Term := none) : Term :=
  match data with
  | some data => .tuple #[.atom "heir", pid, data]
  | none => .tuple #[.atom "heir", pid]

private def pair : Term → Term × Term
  | .tuple #[first, second] => (first, second)
  | other => (other, other)

private def awaitDown (watch : Term) : Result :=
  Result.receive .infinity (fun _ _ message => match message with
    | .tuple #[.atom "DOWN", found, _, _, _] =>
        if Term.equalExact (Term.fuel found watch) found watch then some () else none
    | _ => none) fun _ => .ok Term.nil

private def same (expected actual : Term) : Bool := Term.equalExact (Term.fuel expected actual) expected actual

/-- The messages held, without waiting, each `{'ETS-TRANSFER', Table, Giver,
Data}` as `{transfer, Data}`. -/
private def held (table giver : Term) : Nat → List Term → Result
  | 0, _ => .error .exhausted
  | fuel + 1, acc =>
    .receive .immediate (fun _ _ message => some message) fun
      | some (.tuple #[.atom "ETS-TRANSFER", tab, from', data]) =>
          held table giver fuel ((if same table tab && same giver from' then .tuple #[.atom "transfer", data]
            else .atom "other") :: acc)
      | some message => held table giver fuel (message :: acc)
      | none => .ok (list acc.reverse)

/-- A process creates a table with options, sets others, gives it to a
target, sends it and ends: the messages the caller then holds, and whether it
writes the table, which it does once it owns it. -/
private def inherits (options extra target : Term) : Result := do
  let root ← «self/0» dispatcher
  let (owner, watch) := pair (← «spawn_monitor/1» dispatcher (child "bequeaths" #[root, options, extra, target]))
  let table ← receiveAny
  let _ ← awaitDown watch
  let messages ← held table owner 4 []
  let inserted ← attempt (ets.«insert/2» dispatcher table (object b (.integer 1)))
  pure (.tuple #[messages, inserted])

/-- An heir as `give_away_to_heir` takes a table: the last heir given to
`new/2` or `setopts/2`, alive and not the owner, becomes its owner as the owner
exits, sent `{'ETS-TRANSFER', Tab, FromPid, HeirData}` if data was given and no
message otherwise. Otherwise the table is deleted: with no heir, `{heir, none}`
given last, the owner as heir, or an heir that ended. -/
theorem heirs_inherit :
    Concurrent.Kernel.check (only (list [
        .tuple #[list [.tuple #[.atom "transfer", .atom "d"]], .atom "true"],
        .tuple #[list [], .atom "true"],
        .tuple #[list [], badarg],
        .tuple #[list [.tuple #[.atom "transfer", .atom "s"]], .atom "true"],
        .tuple #[list [], badarg],
        .tuple #[list [], badarg],
        .tuple #[list [], badarg]]) ·.outcome) 512
      (.start {} (do
        let root ← «self/0» dispatcher
        let (dead, watch) := pair (← «spawn_monitor/1» dispatcher (child "ends" #[]))
        let _ ← awaitDown watch
        let withData ← inherits (list [heir root (some (.atom "d"))]) .nil .nil
        let withoutData ← inherits (list [.atom "protected", heir root]) .nil .nil
        let noneLast ← inherits (list [heir root (some (.atom "x")), heir (.atom "none")]) .nil .nil
        let setLater ← inherits .nil (list [protection "public", heir root (some (.atom "s"))]) .nil
        let setNone ← inherits (list [heir root (some (.atom "d"))]) (heir (.atom "none")) .nil
        let itself ← inherits (list [heir (.atom "me") (some (.atom "d"))]) .nil .nil
        let ended ← inherits (list [heir dead (some (.atom "d"))]) .nil .nil
        pure (list [withData, withoutData, noneLast, setLater, setNone, itself, ended]))) = true := by
  decide_check

/-- Giving a table away keeps its heir, which takes it from the new owner as
that exits, and an heir that took a table keeps naming itself, so the table is
deleted as it exits in turn. -/
theorem heir_after_owners :
    Concurrent.Kernel.check (only (list [
        .tuple #[.atom "true", .atom "true", list [object a (.integer 1)]],
        .tuple #[list [.tuple #[.atom "transfer", .atom "d"]], .atom "true"],
        .tuple #[.atom "true", .atom "true", list [object a (.integer 1)]],
        badarg]) ·.outcome) 512
      (.start {} (do
        let root ← «self/0» dispatcher
        let taken := fun (table giver : Term) => Result.receive .infinity (fun _ _ message => match message with
          | .tuple #[.tuple #[.atom "ETS-TRANSFER", tab, from', _], inserted, found] =>
              if same table tab && same giver from' then some (.tuple #[.atom "true", inserted, found]) else none
          | _ => none) fun
          | some got => .ok got
          | none => .ok Term.nil
        let isTable := fun message : Term => match message with
          | .reference .. => some message
          | _ => none
        let receiveTable := Result.receive .infinity (fun _ _ message => isTable message) fun
          | some table => .ok table
          | none => .ok Term.nil
        -- The owner gives the table away: the heir takes it from the new owner.
        let (target, watchTarget) := pair (← «spawn_monitor/1» dispatcher (child "takes" #[root]))
        let (owner, watchOwner) := pair (← «spawn_monitor/1» dispatcher
          (child "bequeaths" #[root, list [heir root (some (.atom "d"))], .nil, target]))
        let table ← receiveTable
        let _ ← awaitDown watchOwner
        let given ← taken table owner
        let _ ← «send/2» dispatcher target (.atom "stop")
        let _ ← awaitDown watchTarget
        let messages ← held table target 4 []
        let inserted ← attempt (ets.«insert/2» dispatcher table (object b (.integer 1)))
        -- The heir takes the table and exits: the table is deleted.
        let (heirs, watchHeir) := pair (← «spawn_monitor/1» dispatcher (child "takes" #[root]))
        let (owner', watchOwner') := pair (← «spawn_monitor/1» dispatcher
          (child "bequeaths" #[root, list [.atom "public", heir heirs (some (.atom "d"))], .nil, .nil]))
        let table' ← receiveTable
        let _ ← awaitDown watchOwner'
        let inherited ← taken table' owner'
        let _ ← «send/2» dispatcher heirs (.atom "stop")
        let _ ← awaitDown watchHeir
        let deleted ← attempt (ets.«lookup/2» dispatcher table' a)
        pure (list [given, .tuple #[messages, inserted], inherited, deleted]))) = true := by
  decide_check

/-- As its owner exits, the table goes to its heir before the owner's links
and monitors are signaled (the `USING_DB` phase of `erts_continue_exit_process`
precedes them): the heir receives `ETS-TRANSFER` before the `EXIT` of a linked
owner, and before the `DOWN` of a monitored one. -/
theorem transfer_before_exit :
    Concurrent.Kernel.check (only (list [list [.atom "table", .atom "transfer", .atom "EXIT"],
      list [.atom "table", .atom "transfer", .atom "DOWN"]]) ·.outcome) 128
      (.start {} (do
        let root ← «self/0» dispatcher
        let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
        let shown := fun message : Term => match message with
          | .reference .. => Term.atom "table"
          | .tuple #[.atom "ETS-TRANSFER", _, _, _] => .atom "transfer"
          | .tuple #[.atom "DOWN", _, _, _, _] => .atom "DOWN"
          | .tuple #[.atom "EXIT", _, _] => .atom "EXIT"
          | other => other
        let three : Result := do
          let first ← receiveAny
          let second ← receiveAny
          let third ← receiveAny
          pure (list [shown first, shown second, shown third])
        let _ ← «spawn_link/1» dispatcher (child "bequeaths" #[root, list [heir root (some (.atom "d"))], .nil, .nil])
        let linked ← three
        let _ ← «spawn_monitor/1» dispatcher
          (child "bequeaths" #[root, list [heir root (some (.atom "d"))], .nil, .nil])
        let monitored ← three
        pure (list [linked, monitored]))) = true := by
  decide_check

/-- An owner and its heir exiting together: the heir takes the table if it is
still alive as the owner exits, and the table is deleted as the heir exits, or
it already exited, and the table is deleted with the owner. -/
private def heirEndsWithOwner : Result := do
  let root ← «self/0» dispatcher
  let (heirs, watchHeir) := pair (← «spawn_monitor/1» dispatcher (child "ends" #[]))
  let (_, watchOwner) := pair (← «spawn_monitor/1» dispatcher
    (child "bequeaths" #[root, list [.atom "public", heir heirs (some (.atom "d"))], .nil, .nil]))
  let table ← Result.receive .infinity (fun _ _ message => match message with
    | .reference .. => some message
    | _ => none) fun
    | some table => .ok table
    | none => .ok Term.nil
  let _ ← awaitDown watchOwner
  let found ← attempt (ets.«lookup/2» dispatcher table a)
  let _ ← awaitDown watchHeir
  let deleted ← attempt (ets.«lookup/2» dispatcher table a)
  pure (.tuple #[found, deleted])

theorem heir_ends_with_owner :
    Concurrent.Kernel.check (oneOf [.tuple #[list [object a (.integer 1)], badarg], .tuple #[badarg, badarg]] ·.outcome) 128
      (.start {} heirEndsWithOwner) = true := by
  decide_check

theorem heir_outlives_owner :
    Lynx.reachable heirEndsWithOwner (.ok (.tuple #[list [object a (.integer 1)], badarg])) :=
  Lynx.reachable_of_schedule heirEndsWithOwner (exactly (.tuple #[list [object a (.integer 1)], badarg]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

theorem heir_ends_first :
    Lynx.reachable heirEndsWithOwner (.ok (.tuple #[badarg, badarg])) :=
  Lynx.reachable_of_schedule heirEndsWithOwner (exactly (.tuple #[badarg, badarg]))
    (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000)) fun _ => eq_of_exactly

end LynxTest.Modules.Ets

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Modules.Ets
