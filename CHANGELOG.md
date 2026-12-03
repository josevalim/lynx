# CHANGELOG

## v0.3.0-dev

### Enhancements

* Add `server_law` for checking GenServers, with support for invariants and
  `always:` properties, both bounded (by clients and steps) and unbounded
  (`bound: :infinity`), with non-deterministic choice and quantification
* Add `Lynx.verify/3` and `Lynx.var/1`, a data centric API for verifying laws
* Add `Lynx.Recorder` to translate modules compiled in memory, such as those defined in scripts
* Add `cutoff Module` and `cutoff_impls Protocol, except: [...]`
* Add `trust: :native` to laws and the `lynx_native` tactic, to check concurrent laws in compiled code
* `lynx_native` skips configurations it already checked, such as those runs reach by taking
  steps in different orders (`Lynx.Concurrent.checkMemo`, proven to accept only what
  `Lynx.Concurrent.check` accepts). A configuration is identified by its records and, for each
  process, the inputs its computation took in since it started, or since the turn of its loop
  for clients and servers, which loop with `Lynx.Request.iterate`
* `lynx_native` evaluates in a thread of its own, so long checks no longer exhaust the
  heartbeats of the law's declaration
* Find witnesses for `reaches:` laws outside the kernel with `lynx_witness`
* `lynx_counterexample` runs in the goal's context and lists why the runs it explored did not return,
  such as the depth running out, cut off functions, or features that are not modeled
* Automatically bound by call depth the definitions that send messages or call function values
  when Lean cannot prove they terminate, and report them as information
* Model `GenServer` and `gen_server` starts, calls, casts, replies, stops, and callbacks
* Model `erlang:function_exported/3`, `erlang:module_loaded/1`, `erlang:send/3`,
  `sets:add_element/2`, `sets:del_element/2`, and `elixir_erl_pass` field access helpers
* List the remote calls that reached translation errors in dependencies
* Speed up axiom audits and cached runs

### Potentially breaking changes

Changes to the translation and to the Lean runtime may break existing proofs:

* `Lynx.Laws` was removed in favor of `Lynx.verify/3`
* Concurrent expectations are stated at some call depth (`∃ depth, …`) instead of
  at every depth from a bound (`∃ bound, ∀ depth, bound ≤ depth → …`), since a run
  that runs out of depth ends `exhausted`, which no law accepts. Proofs pick a fixed
  depth, as in `refine ⟨2, ?_⟩` followed by `Lynx.apply f fun_table 2`, instead of
  `refine ⟨2, fun depth deep => ?_⟩` and `depth + 2`. Preconditions are still assumed
  at every depth from a bound, so a concurrent law can no longer discharge another
  law's concurrent precondition
* `Lynx.reachable_of_witness` was replaced by `Lynx.reachable_of_schedule`, which takes the schedule
* `Lynx.concurrent_of_check` takes a `Lynx.Concurrent.Checked`, such as `.everyElapsed checked`,
  and `Lynx.Concurrent.check` predicates receive the final configuration
* Calls by module name, including `__MODULE__.f()`, reach only exported functions, as in OTP.
  Calls to unexported functions raise `undef`
* `elixir_erl_pass:no_parens_remote/2` and `parens_map_field/2` are now built into Lean,
  so they can no longer be cut off, and field access on atoms returns `{:badmap, atom}`
* Cut off functions are defined in `<Module>._cutoffs` under their qualified names,
  and `Lynx.Except.cutoff` takes the function's name. `cutoff_eq` still rewrites it to
  `.error .exhausted`. Termination suffixes on cut off functions are rejected
* Laws modules are named `<Module>._laws` instead of `<Module>.laws`
* `Lynx.Dispatcher` has a new `exports` field and `Lynx.FunDef` a new `exported` field,
  so proofs matching on or building them need the extra field
* Missing `gen_server` callbacks raise `undef` when called, as in OTP
* Maps built by translated code and the runtime bind each key once. `maps:put/3`,
  `maps:update/3` and `sets:add_element/2` replace a key's binding in place
  (`Lynx.Term.mapPut`) instead of shadowing it with a new binding in front, and
  `maps:merge/2`, `maps:from_list/1`, `maps:from_keys/2`, `maps:merge_with/3`, `maps:filter/2`
  on iterators, `sets:from_list/1`, `sets:union/2` and map literals whose keys are not
  distinct constants put their bindings in turn (`Lynx.Term.mapPutAll`). Map literals keep
  their entries in the order Core builds them, the reverse of the order they had before, and
  the process dictionary keeps keys where they were first put. Proofs that state a map's
  entries, such as a struct built by translated code, list them in that order, and proofs that
  expect `.map ((key, value) :: entries)` see `.map (Term.mapPut key value entries)`;
  `Term.mapLookup_mapPut`, `Term.mapLookup_mapPutAll`, `Term.getMapKeys_mapPut` and
  `Term.keysDistinct_mapPutAll` describe them. `Erlang.maps.merge_associative` now states that
  both groupings look up every key alike
* Changes to the concurrency model (`Task`, `State`, `Request`, frames, and forced steps)
  may break proofs that unfold its definitions

## v0.2.0 (2026-11-28)

* Track prelude and postlude as directories of multiple files for better caching
* Optimize proofs on function tables
* Elaborate laws in parallel by default

## v0.1.0 (2026-11-26)

* Initial release