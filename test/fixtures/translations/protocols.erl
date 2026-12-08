-module(protocols).
-export([size/1, describe/2, depth/1,
         size_list_requires/1, size_list_ensures/1,
         size_struct_ensures/2,
         size_undefined_requires/1, size_undefined_ensures/1,
         describe_fallback_requires/1, describe_fallback_ensures/1,
         depth_nested_requires/1, depth_nested_ensures/1]).

%% Protocols in test/support are consolidated with the project. Each protocol
%% function selects the implementation module with impl_for!/1 and calls it
%% directly, so dispatch reduces like any other match. Improper lists are
%% lists too, but both sides raise for them.
-law #{name => {size_list, [list]}, requires => size_list_requires, ensures => size_list_ensures,
       proof => ~"""
cases h : Erlang.erlang.«length/1» list with
| error => simp [«size_list_requires/1», h] at requires
| ok length =>
  cases list
  case nil | cons =>
    simp [«size_list_ensures/1», «size/1», Elixir.Lynx.Support.Size.«size/1»,
      Elixir.Lynx.Support.Size.«impl_for!/1», Elixir.Lynx.Support.Size.«impl_for/1»,
      Elixir.Lynx.Support.Size.List.«size/1», Erlang.erlang.«=:=/2», h]
  all_goals simp [Erlang.erlang.«length/1»] at h
"""}.

%% Structs dispatch to their own implementation, not the one for maps.
-law #{name => {size_struct, [x, y]}, ensures => size_struct_ensures,
       proof => ~"""
simp [«size_struct_ensures/2», «size/1», Elixir.Lynx.Support.Size.«size/1»,
  Elixir.Lynx.Support.Size.«impl_for!/1», Elixir.Lynx.Support.Size.«impl_for/1»,
  Elixir.Lynx.Support.Size.Lynx.Support.Point.«size/1», Erlang.erlang.«=:=/2»,
  Lynx.Term.getMapKeys]
"""}.

%% Values without an implementation raise Protocol.UndefinedError.
-law #{name => {size_undefined, [value]}, requires => size_undefined_requires, ensures => size_undefined_ensures,
       proof => ~"""
cases value <;> simp [«size_undefined_requires/1», Erlang.erlang.«is_float/1»] at requires
simp [«size_undefined_ensures/1», «size/1», Elixir.Lynx.Support.Size.«size/1»,
  Elixir.Lynx.Support.Size.«impl_for!/1», Elixir.Lynx.Support.Size.«impl_for/1»,
  Lynx.Exception.classTerm, Lynx.Exception.reason, Lynx.Term.getMapKeys,
  Lynx.Term.compareExact_atoms, Erlang.erlang.«=:=/2»]
"""}.

%% Protocols falling back to Any dispatch values without an implementation there.
-law #{name => {describe_fallback, [value]}, requires => describe_fallback_requires, ensures => describe_fallback_ensures,
       proof => ~"""
cases value <;> simp [«describe_fallback_requires/1», Erlang.erlang.«is_integer/1»] at requires
simp [«describe_fallback_ensures/1», «describe/2», Elixir.Lynx.Support.Describe.«describe/2»,
  Elixir.Lynx.Support.Describe.«impl_for!/1», Elixir.Lynx.Support.Describe.«impl_for/1»,
  Elixir.Lynx.Support.Describe.Any.«describe/2», Erlang.erlang.«=:=/2»]
"""}.

%% Lists call the protocol for their elements, which dispatches through a
%% local copy of the protocol's dispatch, so they recurse without calling
%% back into the protocol module.
-law #{name => {depth_nested, [value]}, requires => depth_nested_requires, ensures => depth_nested_ensures,
       proof => ~"""
cases value <;> simp [«depth_nested_requires/1», Erlang.erlang.«is_integer/1»] at requires
simp [«depth_nested_ensures/1», «depth/1», Elixir.Lynx.Support.Depth.«depth/1»,
  Elixir.Lynx.Support.Depth.«impl_for!/1», Elixir.Lynx.Support.Depth.«impl_for/1»,
  Elixir.Lynx.Support.Depth.List.«depth/1»,
  Elixir.Lynx.Support.Depth.List.«Lynx.Support.Depth.depth/1»,
  Elixir.Lynx.Support.Depth.List.«Lynx.Support.Depth.impl_for!/1»,
  Elixir.Lynx.Support.Depth.List.«Lynx.Support.Depth.impl_for/1»,
  Elixir.Lynx.Support.Depth.Integer.«depth/1», Erlang.erlang.«max/2», Erlang.erlang.«=:=/2»]
decide
"""}.

size(Data) -> 'Elixir.Lynx.Support.Size':size(Data).
describe(Data, Prefix) -> 'Elixir.Lynx.Support.Describe':describe(Data, Prefix).
depth(Data) -> 'Elixir.Lynx.Support.Depth':depth(Data).

size_list_requires(List) -> length(List) >= 0.
size_list_ensures(List) -> size(List) =:= length(List).

size_struct_ensures(X, Y) -> size(#{'__struct__' => 'Elixir.Lynx.Support.Point', x => X, y => Y}) =:= 2.

size_undefined_requires(Value) -> is_float(Value).
size_undefined_ensures(Value) ->
    try size(Value) of
        _ -> false
    catch
        error:#{'__struct__' := 'Elixir.Protocol.UndefinedError', value := Value} -> true
    end.

describe_fallback_requires(Value) -> is_integer(Value).
describe_fallback_ensures(Value) -> describe(Value, prefix) =:= {prefix, any}.

depth_nested_requires(Value) -> is_integer(Value).
depth_nested_ensures(Value) -> depth([[Value]]) =:= 2.
