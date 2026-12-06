# CHANGELOG

## v0.3.0-dev

### Enhancements

* Add `server_law` to check GenServers together with the clients that use them. There are three types of laws:
  * Bounded laws (`bound: [turns: k, instances: n]`) explore every run of a number of clients of each role, each taking a number of turns, where clients may choose non-deterministically and laws may quantify over their arguments
  * Bounded clients, unbounded turns (`bound: [turns: :infinity, instances: n]`) explore every point of every run is safe and that no run gets stuck with work left, though not that every client makes progress
  * Unbounded laws (`bound: :infinity`) state invariants for any number of clients and turns, proven by induction with `Lynx.Servers.invariably_root`, or with `Lynx.Servers.invariably_of_receives` when they hold because of the messages servers receive
* Add `Lynx.verify/3` and `Lynx.var/1`, a data centric API for verifying laws
* Add `Lynx.translate/3`, which translates functions and their callees to Lean without laws and
  writes the source of every translated module to a directory
* Add `Lynx.Recorder` to translate modules compiled in memory, such as those defined in scripts
* Add `cutoff Module` and `cutoff_impls Protocol, except: [...]`
* Add `chunk_clauses: n` to termination suffixes, which splits matches of many clauses into chains of at most `n`, so that `partial_fixpoint` proves them within its heartbeats
* Add `trust: :native` to laws and the `lynx_check` tactic, which proves a concurrent or server law from its statement, at a call depth of 8 unless given as `lynx_check (depth := n)`. It checks every run in compiled code when the law trusts it (`lynx_concurrent_native`) and otherwise in Lean's kernel (`lynx_concurrent_kernel`), finds the run a `reaches:` law needs in compiled code for the kernel to follow (`lynx_concurrent_reaches`), and searches the closure of a law over any number of turns in compiled code. Both searches give up after 100000 visits to configurations unless given as `lynx_check (budget := n)`
* `lynx_check` skips configurations it already checked, such as those runs reach by taking steps in different orders, in compiled code and in the kernel
* `lynx_counterexample` runs in the goal's context and lists why the runs it explored did not return, such as the depth running out, cut off functions, or features that are not modeled, and names the processes left waiting because their loop ran out of turns
* `lynx_check` fails at once, with a clear message, when compiled code finds the check false, so `first | lynx_check | lynx_counterexample` reaches the counterexample. `lynx_counterexample` also takes a law's statement, at the depth and budget given as `lynx_counterexample (depth := n)` and `(budget := n)`: it searches a law over every run for a failing run, and searches a law over some run or over any number of turns again as `lynx_check` does, failing with its error
* Automatically bound by call depth the definitions that send messages or call function values when Lean cannot prove they terminate, and report them as information
* Model `GenServer` and `gen_server` starts, calls, casts, replies, stops, and callbacks
* Model `erlang:function_exported/3`, `erlang:module_loaded/1`, `erlang:send/3`, `erlang:list_to_tuple/1`, `erlang:atom_to_list/1`, `erlang:list_to_integer/1,2`, `erlang:integer_to_binary/2`, `erlang:iolist_size/1`, `erlang:list_to_bitstring/1`, `erts_internal:cmp_term/2`, `binary:copy/1,2`, `sets:add_element/2`, `sets:del_element/2`, and `elixir_erl_pass` field access helpers
* Model `demonitor` with `flush` in a single step, and on inactive monitors as OTP does
* Speed up creating, appending, comparing, and matching byte-aligned bitstrings, and add a proof equation for little-endian integer fields
* List the remote calls that reached translation errors in dependencies
* Speed up axiom audits and cached runs

### Potentially breaking changes

Changes to the translation and to the Lean runtime may break existing proofs:

* `law` takes `ensures:` instead of `expects:`, pairing with `requires:` as preconditions and postconditions are named elsewhere, and as `Lynx.verify/3` names them
* `Lynx.Laws` was removed in favor of `Lynx.verify/3`
* `lynx_kernel` was renamed `lynx_concurrent_kernel`, which proves only `lhs = true` goals. Proofs use `lynx_check`, which proves a law from its statement, checking in the kernel or in compiled code as the law trusts
* Concurrent `ensures:` and `reaches:` properties are stated at some call depth (`∃ depth, …`) instead of at every depth from a bound (`∃ bound, ∀ depth, bound ≤ depth → …`), since a run that runs out of depth ends `exhausted`, which no law accepts. Proofs pick a fixed depth, as in `refine ⟨2, ?_⟩` followed by `Lynx.apply f fun_table 2`, instead of `refine ⟨2, fun depth deep => ?_⟩` and `depth + 2`. Preconditions are still assumed at every depth from a bound, so a concurrent law can no longer discharge another law's concurrent precondition
* `Lynx.reachable_of_witness` was replaced by `Lynx.reachable_of_schedule`, which takes the schedule
* `Lynx.concurrent_of_raceFree` and `Lynx.concurrent_of_advance`, which proved programs without races from one run, were removed. Laws whose inputs decide which steps the processes take are proven case by case with `lynx_check`, or with an invariant through `Lynx.concurrent_of_invariant`
* `Lynx.concurrent_of_check` takes a `Lynx.Concurrent.Checked`, such as `.everyElapsed checked`, and `Lynx.Concurrent.check` predicates receive the final configuration
* Calls by module name, including `__MODULE__.f()`, reach only exported functions, as in Erlang/OTP. Calls to unexported functions raise `undef`
* `elixir_erl_pass:no_parens_remote/2` and `parens_map_field/2` are now built into Lean, so they can no longer be cut off, and field access on atoms returns `{:badmap, atom}`
* Cut off functions are defined in `<Module>._cutoffs` under their qualified names, and `Lynx.Except.cutoff` takes the function's name. `cutoff_eq` still rewrites it to `.error .exhausted`. Termination suffixes on cut off functions are rejected
* Laws modules are named `<Module>._laws` instead of `<Module>.laws`
* `Lynx.Dispatcher` has a new `exports` field and `Lynx.FunDef` a new `exported` field, so proofs matching on or building them need the extra field
* No longer keep duplicate keys in maps and its operations. The keys are still unsorted
* Changes to the concurrency model (`Task`, `State`, `Request`, frames, and forced steps) may break proofs that unfold its definitions
* A variable matched more than once is rebound only at its first position in fallback alternatives
* A demonitor that tells whether its monitor's `DOWN` was handled, while that `DOWN` is queued, no longer returns, as OTP may handle it at any time

## v0.2.0 (2026-11-28)

* Track prelude and postlude as directories of multiple files for better caching
* Optimize proofs on function tables
* Elaborate laws in parallel by default

## v0.1.0 (2026-11-26)

* Initial release