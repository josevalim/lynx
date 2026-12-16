# CHANGELOG

## v0.4.0-dev

### Enhancements

* A `server_law` may give the same server several times in `:invariants`, `:eventually_always`, and `:infinitely_often`. Each `:infinitely_often` predicate holds on its own, and `law/2` and `server_law` raise when an option is given more than once
* Model `ets:insert_new/2`, `ets:lookup_element/3,4`, `ets:member/2`, `ets:update_element/3`, `ets:delete_object/2`, `ets:setopts/2`, and `ets:give_away/3`
* Model ETS tables of type `bag` and `duplicate_bag`, `public` and `private` tables, and heirs (`{heir, Pid}` and `{heir, Pid, Data}`). `ets:new/2` accepts and ignores options that only tune performance, such as `read_concurrency` and `write_concurrency`
* Model `lists:keysort/2`, so that `Enum.sort_by/2,3` and `List.keysort/2` translate, and state that it sorts a proper list of tuples stably by key, as core's `List.mergeSort`. `lists:sort/1` is that merge sort too, so core's lemmas on permutation, order and stability apply to both
* Add `unbounded_server_law/2` for laws over any number of clients, each taking any number of turns. Besides `:invariants`, it states `:always`, an expression over servers and clients that holds at every point of every run, proven from what each process guarantees of its own events with `Lynx.Concurrent.Always.of_traced`
* Add `Lynx.Client.update/1`, which records a client's state in the middle of a turn, so that `:always` reads it from then on
* Add the `lynx_traced` tactic, which steps through the code of servers and clients in `:always` proofs: it evaluates pure steps, follows each effect, splits on what the code matches, and judges `GenServer` calls and replies by their lemmas. A call it cannot step through is left as a goal naming it, for a lemma given with `using`
* Proofs of `:always` rely on what each run gives them: every message received was delivered earlier, no message is received more times than it was delivered, at any earlier point of the run as well, and the states servers record and clients carry are those their invariants allow
* `lynx_counterexample` searches laws that state `:always` at small bounds for a run that breaks it
* Add examples proving two-phase commit consistent and a lock server exclusive for any number of clients

### Bug fixes

* A process ending while it owns ETS tables releases them after it is no longer alive, as in Erlang/OTP, so other processes may still use its public tables after seeing it exit
* The examples in `examples/deps` build with Lynx's own Lean toolchain

### Potentially breaking changes

* `server_law` takes `turns:` (a positive integer or `:infinity`), `instances:` and `fairness:` instead of `bound:`. Laws over any number of clients are written with `unbounded_server_law/2`
* Servers record their states whenever a law states `:ensures`, `:reaches` or `:always`, and laws given to `Lynx.verify/3` no longer take `:publishes`
* What proofs of server invariants use moved from `Lynx.Servers` to `Lynx.Concurrent.Invariably`, such as `Lynx.Servers.invariably_root`, now `Lynx.Concurrent.Invariably.root`
* The concurrency model and its exploration moved to `Lynx.Concurrent.Kernel`, and laws are stated over the traces and outcomes of runs (`Lynx.Concurrent.Trace` and `Lynx.Concurrent.Ends`) instead of configurations

## v0.3.1

### Enhancements

* Introduce fairness (enabled by default) and liveness properties (`:infinitely_often` and `:eventually_always`) to `server_law` with infinite turns
* Raise when a law has the name and arity of a function defined before it in its module
* A monitor followed at once by a message to the same process is now one step, as in Erlang/OTP, which explores fewer configurations in laws over `GenServer` calls

### Bug fixes

* Fix equivariance proof for code that reach cut off functions or functions defined by `partial_fixpoint` or well-founded recursion
* Apply a group's `options` to what Lean builds on demand from imported modules, such as a function's `induct` principle and equations
* Forbid starvation on server laws with unbounded turns
* Laws over any number of turns prove functions of many clauses that match on maps equivariant in time and memory linear in their clauses, which grew exponentially
* A parked monitor signal may be sent before any step of its sender, as Erlang/OTP sends it whenever the scheduler schedules its sender out
* A receive with a positive timeout sends its process's parked monitor signal as it times out, as Erlang/OTP does, so a monitor ending later no longer gives a `DOWN` with `noproc` that Erlang/OTP never gives
* Fix Runner workers getting stuck on Linux with glibc 2.39 or later

## v0.3.0 (2026-12-12)

### Enhancements

* Add `server_law` to check GenServers together with the clients that use them. There are three types of laws:
  * Bounded laws (`bound: [turns: k, instances: n]`) explore every run of a number of clients of each role, each taking a number of turns, where clients may choose non-deterministically and laws may quantify over their arguments
  * Bounded clients, unbounded turns (`bound: [turns: :infinity, instances: n]`) explore every point of every run is safe and that no run gets stuck with work left, though not that every client makes progress
  * Unbounded laws (`bound: :infinity`) state invariants for any number of clients and turns, proven by induction with `Lynx.Servers.invariably_root`, or with `Lynx.Servers.invariably_of_receives` when they hold because of the messages servers receive
* Add `Lynx.verify/3` and `Lynx.var/1`, a data centric API for verifying laws
* Add `Lynx.translate/3`, which translates functions and their callees to Lean without laws and writes the source of every translated module to a directory
* Add `Lynx.Recorder` to translate modules compiled in memory, such as those defined in scripts
* Add `cutoff Module` and `cutoff_impls Protocol, except: [...]`
* Add `chunk_clauses: n` to termination suffixes, which splits matches of many clauses into chains of at most `n`, so that `partial_fixpoint` proves them within its heartbeats
* Add `lynx_check` tactic, which proves a concurrent or server law from its statement, at a call depth of 8 unless given as `lynx_check (depth := n)`. It checks every run in compiled code when the law trusts it (`trust: :native`) and otherwise in Lean's kernel (`trust: :kernel`, the default), finds the run a `reaches:` law needs in compiled code for the kernel to follow, and searches the closure of a law over any number of turns in compiled code. Both searches give up after 100000 visits to configurations unless given as `lynx_check (budget := n)`
* `lynx_counterexample` runs in the goal's context and lists why the runs it explored did not return, such as the depth running out, cut off functions, or features that are not modeled, and names the processes left waiting because their loop ran out of turns
* `lynx_check` fails at once, with a clear message, when compiled code finds the check false, so `first | lynx_check | lynx_counterexample` reaches the counterexample
* `simp` evaluates the type tests, such as `erlang:is_integer/1`, on terms whose constructor is known
* `simp` rewrites `erlang:min/2` and `erlang:max/2` on integers to Lean's `min` and `max`
* Automatically bound by call depth the definitions that send messages or call function values when Lean cannot prove they terminate, and report them as information
* Model `GenServer` and `gen_server` starts, calls, casts, replies, stops, and callbacks
* Model `erlang:function_exported/3`, `erlang:module_loaded/1`, `erlang:send/3`, `erlang:list_to_tuple/1`, `erlang:atom_to_list/1`, `erlang:list_to_integer/1,2`, `erlang:integer_to_list/1,2`, `erlang:integer_to_binary/2`, `erlang:iolist_size/1`, `erlang:list_to_bitstring/1`, `erlang:binary_to_list/1`, `erlang:is_record/3`, `erlang:convert_time_unit/3`, `erts_internal:cmp_term/2`, `binary:copy/1,2`, `lists:sort/1`, `lists:usort/1`, `math:sqrt/1`, `sets:add_element/2`, and `sets:del_element/2`
* Model `atomics:new/2`, `atomics:get/2`, `atomics:put/3`, `atomics:add/3`, `atomics:add_get/3`, `atomics:sub/3`, `atomics:sub_get/3`, `atomics:exchange/3`, `atomics:compare_exchange/4`, and `atomics:info/1`. Arrays are shared by every process holding their reference and outlive the process that created them
* Model ETS tables created with the default options (a protected `set`), with `ets:new/2`, `ets:insert/2`, `ets:lookup/2`, `ets:delete/1`, and `ets:delete/2`. Tables are deleted as their owner ends. Other options are reported as not modeled
* Translate the Erlang code of preloaded modules, such as `atomics:sub/3`, so that only the functions Erlang/OTP implements in C must be built into Lean
* Model `demonitor` with `flush` in a single step, and on inactive monitors as Erlang/OTP does
* State that float arithmetic, conversions, and square roots round to nearest, ties to even, with relative error bounds, exactness for representable results, and the magnitude from which they overflow
* Expose the lemmas of the exact float order
* State what `erlang:length/1`, `erlang:'++'/2` and `lists:reverse/2` return on proper lists, and that `length/1` and `++/2` return only on proper lists
* A call ascribed to `Result` elaborates whether the function translates to `Except` or `Result`, so postludes shared by groups can state its calls once
* Speed up creating, appending, comparing, and matching byte-aligned bitstrings, and add a proof equation for little-endian integer fields
* List the remote calls that reached translation errors in dependencies
* Several performance improvements

### Potentially breaking changes

Changes to the translation and to the Lean runtime may break existing proofs:

* `law` takes `ensures:` instead of `expects:`, pairing with `requires:` as preconditions and postconditions are named elsewhere, and as `Lynx.verify/3` names them
* `Lynx.Laws` was removed in favor of `Lynx.verify/3`
* `lynx_kernel` was renamed to `lynx_check`
* Concurrent `ensures:` and `reaches:` properties are stated at some call depth (`∃ depth, …`) instead of at every depth from a bound (`∃ bound, ∀ depth, bound ≤ depth → …`), since a run that runs out of depth ends `exhausted`, which no law accepts
* `Lynx.concurrent_of_raceFree` and `Lynx.concurrent_of_advance`, which proved programs without races from one run, were removed
* Calls by module name, including `__MODULE__.f()`, reach only exported functions, as in Erlang/OTP. Calls to unexported functions raise `undef`
* `elixir_erl_pass:no_parens_remote/2` and `parens_map_field/2` are now built into Lean, so they can no longer be cut off, and field access on atoms returns `{:badmap, atom}`
* Cut off functions are defined in `<Module>._cutoffs` under their qualified names
* Laws modules are named `<Module>._laws` instead of `<Module>.laws`
* `Lynx.Dispatcher` has a new `exports` field and `Lynx.FunDef` a new `exported` field, so proofs matching on or building them need the extra field
* No longer keep duplicate keys in maps and its operations. The keys are still unsorted
* Literal maps translate with their keys in term order. They followed the VM's order, which for atom keys is the order the atoms were created, so the same literal could translate differently depending on what was loaded first
* The Erlang and Elixir functions Lynx models expose their definitions, so that the kernel can evaluate the programs that call them. Proofs should prefer the lemmas their modules state to unfolding them, as their definitions change as Lynx models Erlang/OTP more closely. For example, `erlang:integer_to_binary/1` now writes its text with `Lynx.Conversions.signedRadix 10`, which the kernel evaluates, instead of `toString`
* Changes to the concurrency model (`Task`, `State`, `Request`, frames, and forced steps) may break proofs that unfold its definitions
* A variable matched more than once is rebound only at its first position in fallback alternatives
* `erlang:demonitor/1` and `erlang:demonitor/2`, except with `[flush]` alone, report not modeled (exhausted) while the monitor's DOWN is queued, as Erlang/OTP may handle that DOWN before or after the call

## v0.2.0 (2026-11-28)

* Track prelude and postlude as directories of multiple files for better caching
* Optimize proofs on function tables
* Elaborate laws in parallel by default

## v0.1.0 (2026-11-26)

* Initial release