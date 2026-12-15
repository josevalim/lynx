<div align="center">
  <img height="240" alt="Lynx logo" src="logo.png" />
</div>

# LYNX

Write proofs about Erlang/Elixir programs using Lean.

You write laws in Erlang/Elixir, which are automatically translated to
Lean, and you write proofs in Lean. The laws and proofs are assembled
together and verified by Lean's kernel.

This project uses technique known as _mixed embedding_: your Erlang/Elixir
functions become Lean functions (shallow embedding), which proofs reason
about directly, while processes are modeled explicitly as a transition system
over their states (deep embedding).

If there are no bugs in the translation, in the model of the Erlang runtime,
or in Lean's kernel, then the proofs are correct. Given the early nature of
this project, you should expect bugs and limitations (for example, we do not
yet implement all of Erlang's built-in functions). Please file bug reports
whenever you run into them!

See the documentation for [the Lynx module](https://lynx.hexdocs.pm) to get
started or ask your coding agent to run `mix help Lynx`.

> [!IMPORTANT]
> **A quick word on formal verification**
>
> Formal verification is not a silver bullet and it cannot prove your software
> is generally bug free! Instead, projects like Lynx allow you to prove that
> certain properties of a given program hold for all specified inputs. Proofs
> can be automated by coding agents, but defining the underlying properties and
> valid inputs is very likely to benefit from developer guidance.
>
> See the ["Getting started with laws"](#getting-started-with-laws) section below.

## Features

  * **Laws written in Elixir or Erlang** - use `Lynx.Case` to verify laws
    alongside your ExUnit tests, or `Lynx.verify/3` to control when they are verified

  * **Kernel-checked proofs** - each law becomes a Lean theorem, with
    `requires:` as its hypothesis and `ensures:` as its goal, and proofs
    may not rely on `sorry` or untrusted axioms

  * **Whole-program translation** - your compiled code is translated together
    with all of its dependencies, including Elixir and Erlang's standard library

  * **Exceptions and termination** - exceptions are part of a function's
    result, and proving a law also proves its computation returns. Recursive
    functions can declare their termination with `termination_suffix`, and
    `cutoff` excludes dependencies your inputs are proven to never reach

  * **Embedding levels** - every function is classified as pure, higher-order,
    sequential, or concurrent, and each law is stated in the simplest form its
    embedding in Lean allows

  * **Concurrency** - spawning, sending and receiving messages, links, monitors,
    exit signals, and timers are modeled after Erlang/OTP. Concurrent laws hold for
    every interleaving of processes and steps that commute are explored only once.
    `lynx_check` automates proofs of concrete programs and `lynx_counterexample`
    prints a failing run, one step per line. It is also possible to validate
    a given outcome in a concurrent program is possible within one of its executions
    (instead of all of its executions) by using `reaches:` instead of `ensures:`

  * **Profiling** - `LYNX_DEBUG=lean` reports the time each module and law takes
    to verify, and translated sources can be profiled with Lean's built-in profiler
    or [leanprof](https://github.com/unbalancedparentheses/leanprof)

  * **Independent checks** - `LYNX_EXPORT` exports the elaborated proofs, so
    they can be checked again by the independent checkers bundled with Lean

Lynx also supports model checking GenServers together with the clients that
use them, under the following strategies:

  * **Bounded clients and turns** (`server_law`) - explores every run of `n`
    clients of each role, taking up to `k` turns each, checking invariants
    at every step and the final states (`:ensures`), or that some run reaches
    an outcome (`:reaches`). Checked automatically `lynx_check` and
    `lynx_counterexample`

  * **Bounded clients, unbounded turns** (`server_law`) - checks that every point
    of every run is safe, however long the clients run, that no run gets stuck,
    and that   every client progresses. It may also state liveness properties
    (`:eventually_always` and `:infinitely_often`). Also checked automatically
    with `lynx_check`, although evaluated in compiled code (`trust: :native`)

  * **Unbounded clients and turns** (`unbounded_server_law`) - states invariants
    of the servers, and properties relating the states of servers and clients
    (`:always`),   for any number of clients, each taking any number of turns.
    Proved by induction over runs

## Examples

### Elixir

Use Lynx with ExUnit to run proofs alongside ordinary tests. Save this example
as `test/laws/sum_test.exs`. It defines a recursive sum and proves that the empty
list sums to zero and that, for integer lists, summing each list and adding the
results equals summing their concatenation:

```elixir
defmodule SumProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  def sum([]), do: 0
  def sum([x | xs]), do: x + sum(xs)

  laws "sum" do
    law sum_empty,
      ensures: sum([]) == 0,
      proof: ~LEAN"""
      simp [«sum_empty:ensures/0», «sum/1», Erlang.erlang.«==/2»]
      """

    law sum_append(l, r),
      requires: is_integer_list(l) and is_integer_list(r),
      ensures: sum(l) + sum(r) == sum(l ++ r),
      proof: ~LEAN"""
      have sums (input : Lynx.Term)
          (valid : «is_integer_list/1» input = .ok Lynx.Term.true) :
          ∃ value, «sum/1» input = .ok (.integer value) ∧
            ∀ right total, «sum/1» right = .ok (.integer total) →
              ∃ joined, Erlang.erlang.«++/2» input right = .ok joined ∧
                «sum/1» joined = .ok (.integer (value + total)) := by
        induction input using «sum/1».induct with
        | case1 => exact ⟨0, rfl, fun right total returned => ⟨right, rfl, by simpa using returned⟩⟩
        | case2 head tail ih =>
          cases head <;> simp [«is_integer_list/1», Erlang.erlang.«is_integer/1»] at valid
          rename_i value
          obtain ⟨subtotal, returned, append⟩ := ih valid
          refine ⟨value + subtotal, by simp [«sum/1», returned], ?_⟩
          intro right total rightReturned
          obtain ⟨joined, appended, combined⟩ := append right total rightReturned
          exact ⟨.cons (.integer value) joined, by simp [Erlang.erlang.«++/2», appended],
            by simp [«sum/1», combined, Int.add_assoc]⟩
        | case3 input notNil notCons => simp_all [«is_integer_list/1»]
      have validity : «is_integer_list/1» l = .ok Lynx.Term.true ∧
          «is_integer_list/1» r = .ok Lynx.Term.true := by
        simpa [«sum_append:requires/2»] using requires
      obtain ⟨leftSum, leftReturned, append⟩ := sums l validity.1
      obtain ⟨rightSum, rightReturned, _⟩ := sums r validity.2
      obtain ⟨joined, appended, combined⟩ := append r rightSum rightReturned
      simp [«sum_append:ensures/2», leftReturned, rightReturned, appended, combined,
        Erlang.erlang.«==/2»]
      """
  end

  defp is_integer_list([h | t]), do: is_integer(h) and is_integer_list(t)
  defp is_integer_list([]), do: true
  defp is_integer_list(_), do: false
end
```

`requires:` states the input assumptions and `ensures:` must evaluate to `true`
under those assumptions. Each `laws` block registers one ExUnit test and Lynx
verifies all its laws together. The `~LEAN` sigils contain the proofs checked
by Lean. Laws also remain callable from ordinary tests, which can be used for
fuzzing and validation.

Run the example or all law groups with:

```console
mix test test/laws/sum_test.exs
mix test --only laws
```

### Erlang

Lynx can also verify laws about Erlang modules. Laws name ordinary
predicate functions of the module:

```erlang
-module(sum_proofs).
-export([sum/1, sum_empty_ensures/0,
         sum_append_requires/2, sum_append_ensures/2]).

sum([]) -> 0;
sum([X | Xs]) -> X + sum(Xs).

sum_empty_ensures() -> sum([]) == 0.
sum_append_requires(L, R) -> is_integer_list(L) andalso is_integer_list(R).
sum_append_ensures(L, R) -> sum(L) + sum(R) == sum(L ++ R).

is_integer_list([H | T]) -> is_integer(H) andalso is_integer_list(T);
is_integer_list([]) -> true;
is_integer_list(_) -> false.
```

Then give the laws and their proofs to `Lynx.verify/3`:

```elixir
import Lynx.Lean

Lynx.verify(:sum_proofs, [
  %{
    name: {:sum_empty, []},
    ensures: :sum_empty_ensures,
    proof: ~LEAN"""
    (SAME PROOF AS ABOVE)
    """
  },
  %{
    name: {:sum_append, [Lynx.var(:l), Lynx.var(:r)]},
    requires: :sum_append_requires,
    ensures: :sum_append_ensures,
    proof: ~LEAN"""
    (SAME PROOF AS ABOVE)
    """
  }
])
```

The proof placeholders refer to the proofs above, with the generated Elixir
predicate names replaced by their Erlang equivalents.

The variables in `name`, built with `Lynx.var/1`, become Lean theorem parameters. The predicate
functions receive those arguments in order and remain callable from Erlang.
`ensures` is required, while `requires` may be omitted for an unconditional
law. Proofs may also be given as plain binaries, such as from Erlang.

## Installation

Install Elixir 1.18+ and [Elan](https://github.com/leanprover/elan), Lean's
toolchain manager, with `lake` available on `PATH`.

Now add Lynx to your application's `mix.exs` dependencies:

```elixir
defp deps do
  [
    {:lynx, "~> 0.2", only: :test}
  ]
end
```

Then add a `lean-toolchain` file to your project's root with the same Lean
version as Lynx's, so Elan builds and runs Lynx with it:

```
leanprover/lean4:v4.36.0
```

If you are using `Mix.install/2`, Mix builds dependencies outside the
current working directory, so you must explicitly set the Elan toolchain:

```elixir
Mix.install([{:lynx, "~> 0.2"}],
  system_env: [{"ELAN_TOOLCHAIN", String.trim(File.read!("lean-toolchain"))}]
)
```

For agentic usage, you can ask your agent to run `mix help Lynx` and get all
instructions to get started.

## Getting started with laws

A law states a property, `ensures:`, that must hold for every input satisfying
its assumptions, `requires:`. Several kinds of properties are straightforward
to state and often catch real bugs. Here are some examples:

  * **Totality** - the function returns for every valid input, without raising
    or looping forever. Since a law can only prove its postcondition when the
    computation returns, any `ensures:` law doubles as a proof of totality for
    every input satisfying its `requires:`. The simplest one checks the result's
    shape: `ensures: is_binary(encode(term))`.

  * **Roundtrip** - one function undoes another, as with encoding and decoding,
    serializing and parsing, or compressing and decompressing:
    `ensures: decode(encode(term)) == {:ok, term}`.

  * **Equivalence** - the function agrees with a simpler, obviously correct
    implementation, such as an optimized version against a naive one, or a
    rewrite against the code it replaces: `ensures: fast_sort(list) == naive_sort(list)`.

  * **Idempotence** - applying a function twice is the same as applying it
    once, as with normalization and formatting: `ensures: normalize(normalize(x)) == normalize(x)`.

  * **Algebraic laws** - the function interacts predictably with other
    operations, such as the `sum(l) + sum(r) == sum(l ++ r)` law in the
    examples below.

Note that a property does not necessarily imply the absence of bugs.
For example, proving that a JSON encoder roundtrips for some terms,
such as `JSON.decode(JSON.encode!(term)) == {:ok, term}`, does not
prove that it emits JSON according to its specification!

Similarly, the algebraic law written above for `sum` also holds for
`length`, so a sum implementation that simply calls `length` would
be accepted, even though it is incorrect!

It is important to state each law with care, as it states both the
required inputs and expected outcomes. Assumptions that are too strong
make a law hold vacuously, while missing assumptions make it false, and
therefore unprovable, so review `requires:` as carefully as `ensures:`.

Finally, because Lynx translates your Erlang/Elixir program to Lean, it relies
on whole program analysis. It supports both sequential and concurrent features
of the Erlang runtime, such as the process dictionary and spawning processes,
but it cannot prove anything that involves external systems, running either over
the network (sockets) or I/O (ports).

## Using it with coding agents

The growing interest in formally verifying our programs is largely driven by AI and
coding agents. Lynx embraces this trend, and we recommend the following approach:

  * Defining properties: You can use coding agents to help you explore and define properties,
    but we strongly recommend a human-in-the-loop approach, where you carefully review and
    validate each law. Luckily, laws are written in plain Erlang/Elixir, so you can leverage
    your existing knowledge to understand them.

  * Writing proofs: For the proofs themselves, you can delegate the work to coding agents.
    Unless there is a soundness bug in Lean's kernel, in our translation process, or in our
    model of the Erlang runtime, a coding agent cannot produce a valid proof of a false law
    (more precisely, Lynx rejects every axiom other than Lean's standard `propext`,
    `Classical.choice`, and `Quot.sound`, so proofs cannot be completed with `sorry` or new axioms).
    This makes proof writing particularly well suited for automation. Simply ask your coding
    agent to run `mix help Lynx` after installing Lynx, and you are good to go. Lynx can also
    check your proofs against multiple kernels.

In other words, humans are responsible for specifying what correctness means, while coding
agents can take care of proving it.

## Disclaimer

The Elixir code, the translation layer, and the overall design of the Erlang
runtime in Lean were done with full human design and review.

The transition system used for concurrent programs, modelled after Erlang/OTP,
and the proofs themselves, which are validated by Lean's kernel, were produced
by coding agents with human design guidance but limited human review.

## Contributing

The project requires Elixir 1.18+ and Lean 4.36.0+, which includes Lake.
With those installed, fetch dependencies and compile the project with:

```console
mix deps.get
mix compile
```

Run tests with:

```console
mix test          # Elixir tests
mix test.lean     # Lean tests only
mix test.all      # Elixir + Lean
```

Before committing:

```console
mix precommit
```

The Lean source code can be found in the `Lean` directory.
You can run `lake` commands from that directory whenever working
with Lean directly.
