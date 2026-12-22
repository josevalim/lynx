module

import Lynx.Modules
import Lynx

namespace LynxTest.Modules.Marked
open Lynx

/-! The marked variants of built-ins, which code reached by laws over any
number of turns calls, end the run as exhausted when they would order, hash or
enumerate a pid or reference, and otherwise give what the built-ins give. -/

private def pid : Term := .pid [1]
private def ref : Term := .reference [1, 2]
private def observes : Except Exception Term := .error Lynx.Term.Marked.observes

-- Ordering pids or references, directly or inside other terms, exhausts.
example : Erlang.erlang.«</2_marked» pid (.pid [2]) = observes := rfl
example : Erlang.erlang.«>=/2_marked» (.integer 1) (.tuple #[.integer 1, ref]) = observes := rfl
example : Erlang.erlang.«min/2_marked» (.cons ref .nil) .nil = observes := rfl
example : Erlang.erlang.«max/2_marked» (.map [(.atom "k", pid)]) (.integer 0) = observes := rfl
example : Erlang.erts_internal.«cmp_term/2_marked» pid pid = observes := rfl

-- Terms without them compare as usual.
example : Erlang.erlang.«</2_marked» (.integer 1) (.integer 2) = Erlang.erlang.«</2» (.integer 1) (.integer 2) := by
  rfl
example : Erlang.erlang.«=</2_marked» (.atom "a") (.tuple #[]) = Erlang.erlang.«=</2» (.atom "a") (.tuple #[]) := by
  rfl

-- Hashing them exhausts, and other terms hash as usual.
example : Erlang.erlang.«phash2/1_marked» (.tuple #[ref]) = observes := rfl
example : Erlang.erlang.«phash2/1_marked» (.integer 7) = Erlang.erlang.«phash2/1» (.integer 7) := rfl

-- Enumerating a map holding them, as keys or values, exhausts.
example : Erlang.maps.«keys/1_marked» (.map [(pid, .integer 1)]) = observes := rfl
example : Erlang.maps.«to_list/1_marked» (.map [(.atom "k", ref)]) = observes := rfl
example : Erlang.maps.«keys/1_marked» (.map [(.atom "k", .integer 1)]) =
    Erlang.maps.«keys/1» (.map [(.atom "k", .integer 1)]) := rfl
example : Erlang.sets.«subtract/2_marked» (.map [(pid, .nil)]) (.map []) = observes := rfl

-- Sorting a list holding them exhausts, and other lists sort as usual.
example : Erlang.lists.«sort/1_marked» (.cons (.integer 1) (.cons pid .nil)) = observes := rfl
example : Erlang.lists.«usort/1_marked» (.cons (.tuple #[ref]) .nil) = observes := rfl
example : Erlang.lists.«usort/1_marked» (.cons (.atom "b") (.cons (.atom "a") .nil)) =
    Erlang.lists.«usort/1» (.cons (.atom "b") (.cons (.atom "a") .nil)) := rfl

-- Sorting by keys exhausts when a key holds them, but not when only the rest of a tuple does.
example : Erlang.lists.«keysort/2_marked» (.integer 1)
    (.cons (.tuple #[pid, .integer 1]) (.cons (.tuple #[.integer 0]) .nil)) = observes := rfl
example : Erlang.lists.«keysort/2_marked» (.integer 2)
    (.cons (.tuple #[pid, .integer 1]) (.cons (.tuple #[ref, .integer 0]) .nil)) =
    .ok (.cons (.tuple #[ref, .integer 0]) (.cons (.tuple #[pid, .integer 1]) .nil)) := by
  cbv

-- So do the other enumerations, which are the built-ins on maps without them.
private def dispatcher : Dispatcher := Dispatcher.ofTable [] 0
private def function3 : Term := .function false "test" "f" 3 #[]
private def function2 : Term := .function false "test" "f" 2 #[]
private def named : Term := .map [(.atom "k", pid)]
private def plain : Term := .map []

example : Erlang.maps.«values/1_marked» named = observes := rfl
example : Erlang.erts_internal.«map_next/3_marked» (.integer 0) named (.atom "iterator") = observes := rfl
example : Erlang.erts_internal.«mc_iterator/1_marked» named = observes := rfl
example : Erlang.erlang.«phash2/2_marked» ref (.integer 8) = observes := rfl
example : Erlang.maps.«fold/3_marked» dispatcher function3 .nil named = observes := rfl
example : Erlang.maps.«filter/2_marked» dispatcher function2 named = observes := rfl
example : Erlang.maps.«filtermap/2_marked» dispatcher function2 named = observes := rfl
example : Erlang.maps.«map/2_marked» dispatcher function2 named = observes := rfl
example : Erlang.maps.«foreach/2_marked» dispatcher function2 named = observes := rfl
example : Erlang.maps.«merge_with/3_marked» dispatcher function3 plain named = observes := rfl
example : Erlang.maps.«intersect_with/3_marked» dispatcher function3 named plain = observes := rfl
example : (Erlang.maps.«fold/3_marked» dispatcher function3 .nil plain : Except Exception Term) =
    Erlang.maps.«fold/3» dispatcher function3 .nil plain := rfl
example : (Erlang.maps.«merge_with/3_marked» dispatcher function3 plain plain : Except Exception Term) =
    Erlang.maps.«merge_with/3» dispatcher function3 plain plain := rfl
example : Erlang.erlang.«phash2/2_marked» (.integer 7) (.integer 8) =
    Erlang.erlang.«phash2/2» (.integer 7) (.integer 8) := rfl

-- Equality still sees them.
example : Erlang.erlang.«==/2» pid pid = .ok Term.true := rfl

-- Canceling a timer exhausts, and other arguments raise `badarg` as usual.
example (dispatcher : Dispatcher) :
    (Erlang.erlang.«cancel_timer/1_marked» dispatcher ref matches .error .exhausted) = true := rfl
example (dispatcher : Dispatcher) :
    (Erlang.erlang.«cancel_timer/1_marked» dispatcher (.atom "a") matches
      .error (.error (.atom "badarg"))) = true := rfl

-- Canceling a timer with `{info, false}` reads no time, so it cancels as usual,
-- while asking the time left, by default or with `{async, false}`, exhausts.
example (dispatcher : Dispatcher) :
    Erlang.erlang.«cancel_timer/2_marked» dispatcher ref (Term.list [.tuple #[.atom "info", .atom "false"]]) =
      Erlang.erlang.«cancel_timer/2» dispatcher ref (Term.list [.tuple #[.atom "info", .atom "false"]]) := rfl
example (dispatcher : Dispatcher) :
    (Erlang.erlang.«cancel_timer/2_marked» dispatcher ref .nil matches .error .exhausted) = true := rfl
example (dispatcher : Dispatcher) :
    (Erlang.erlang.«cancel_timer/2_marked» dispatcher ref (Term.list [.tuple #[.atom "async", .atom "false"]])
      matches .error .exhausted) = true := rfl

end LynxTest.Modules.Marked
