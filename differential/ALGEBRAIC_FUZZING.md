# Algebraic equivalence fuzzer

The third fuzzer in this repository, and the one that needs no oracle.

The other two ask *is the answer right?* — the Lean model in `../lean` is the
authority and `bin/pathmap_trace` is diffed against it, and the crash fuzzer
asks only whether anything blows up. This one asks a different question:

> **Does it matter which way you compute it?**

It should not, and `pathmap` offers enough different ways that the question has
teeth. Each case is one algebraic expression over a few generated tries,
evaluated by every route that applies to it, with every answer required to
match.

```sh
cargo build --release -p differential --bin alg_fuzz

# a million cases takes about twenty seconds
cargo run --release -p differential --bin alg_fuzz -- --random 1000000 --seed 1 --jobs 8

# replay the local corpus (gitignored; sweeps save one input per signature there)
cargo run --release -p differential --bin alg_fuzz -- differential/algebraic-corpus/*.bin

# minimise a failing input, keeping one particular finding
cargo run --release -p differential --bin alg_fuzz -- --shrink input.bin --target values:nary

# the findings so far, as plain pathmap calls with no fuzzer involved
cargo run --release -p differential --bin alg_bug_repros
```

`cargo test -p differential --test algebraic` is the cheap gate: it replays the
local corpus if there is one, does a short sweep, and pins the harness's own invariants.

## Why equivalence instead of an oracle

Writing the Lean model was most of the cost of the existing differential
fuzzer, and it bought a very strong property: the model says what every call
*means*. But it has to be kept in step with the crate by hand — `harness.rs`
and `PathMapModel/Fuzz.lean` share a wire format and an operation table as a
contract — and that cost is paid again for every operation added.

The algebra is the part of `pathmap` where that trade is worst and where it is
least necessary. Worst, because the operations are the crate's most
re-implemented surface: join exists six times over. Least necessary, because
*the implementations can check each other*. If `PathMap::join`, `join_into`,
`join_map_into`, `join_into_take`, `zipper_join`, `zipper_n_join`,
`zipper_merge_dnf` and `OverlayZipper` all compute a least upper bound, then
they agree, and any disagreement is a defect without anyone having to say in
advance which answer was right.

That is the whole design. It costs nothing to maintain — a new operation gets
a new entry in a table — and it found six defects in the first few thousand
cases.

What it gives up is the ability to say *which* side is wrong. A divergence is a
fact about two implementations; deciding between them is a human judgement, and
`algebraic::KNOWN` records the ones that have been made.

## What is being compared

### Routes

A **route** is one consistent way to evaluate a whole expression. Two kinds:

**Pointwise** routes walk the expression bottom-up and evaluate each node with
a two-operand call, materialising every intermediate into a trie. Route `k`
picks strategy `k % n` for an operator with `n` strategies, so every strategy
is reached by some route and the routes mix them:

| operator | strategies |
| --- | --- |
| join `\|` | `PathMap::join`, `join_into`, `join_map_into`, `join_into_take`, `zipper_join`, `OverlayZipper` |
| meet `&` | `PathMap::meet`, `meet_into`, `meet_2`, `zipper_meet` |
| subtract `-` | `PathMap::subtract`, `subtract_into`, `zipper_subtract` |
| sym. difference `^` | `zipper_sym_diff`, `(a \| b) - (a & b)` |
| restrict `/` | `PathMap::restrict`, `WriteZipper::restrict` |
| composition `.` | `descend_to u` + `join_map_into t` per path `u`, or `PathMap::join` of grafted copies |
| `iter_c` | `val_count` below the root, or `iter` |
| `singleton` | `PathMap::single`, or `descend_to` + `set_val` |
| `wrap` | `descend_to` + `graft_map`, a materialised `PrefixZipper`, or `insert_prefix` (with the focus value moved by hand) |
| `unwrap` | `read_zipper_at_path(p).make_map()`, `descend_to` + `make_map`, or `take_map` |
| `head` | `child_mask`, or first bytes from `iter` |
| `tails_union` | a fold of `PathMap::join`, or `join_map_into` at the root |
| `tails_inter` | a fold of `PathMap::meet`, or `meet_into` |

The operators from `composition` down are the rest of Zippy's space algebra
(`formal.egg`, proved in `lean/PrunedModel/Zippy.lean`). They are in the language
so the laws below can be stated, and because they hand the algebra tries in which
a subtrie has been moved, cut out or copied — node layouts and sharing the
crate's own operators never produce from fresh operands. A Zippy space has no
dangling paths, so `head`, the tails and `iter_c` look only at children that lead
to a value. An expression using any of them gets `+zippy` on its signatures,
so a finding there cannot hide under a signature already blamed on an old defect.

**Whole-expression** routes recognise a shape and hand the entire thing to one
call. These are the routes with real independence, because no intermediate trie
is ever built:

| route | applies to | call |
| --- | --- | --- |
| `ternary` | a chain of three operands | `zipper_join3` and friends |
| `nary` | a chain of any length | `zipper_n_join` and friends |
| `nary_poly` | the same chain | `ZipperMergeF::join_n` and friends, via the `PolyZipper` enum |
| `dnf` | a join of meets | `zipper_merge_dnf` |
| `model` | anything | a flat `BTreeMap`, no trie at all |
| `subtract_zipper` | anything with a subtraction | every `-` through the lazy `SubtractZipper`, other operators through the baseline |
| `subtract_zipper_nested` | a left spine `x - y - z ...` of two or more subtractions, or `x - (y - z)` | nested `SubtractZipper`s, one reading from another; the `x`s go through the baseline |

The two `SubtractZipper` routes are routes of their own, not a fourth subtract
strategy for the pointwise routes: a new strategy would renumber which mix each
`pw#k` uses, and a new finding would land under a `pw` signature `KNOWN` already
attributes to something else. Holding the other operators at the baseline means a
divergence on them points at `SubtractZipper` or at what consumes its output.
Both walk the zipper with `to_next_step` and materialise the result; the walk
records dangling paths, so nothing is lost in the comparison.

The `model` route is the fourth opinion. Every other route goes through
`pathmap`, so a defect common to the whole algebra layer would make them agree
and still be wrong. It is also the route that found the value-bias defect
fastest, because it has no node layout to be biased by.

### Laws

Route comparison catches an implementation that disagrees with its siblings. It
cannot catch a mistake they all share. Laws are the other half: each law is two
*different expressions* that must evaluate to the same trie, so a wrong answer is
visible even when every route computes it the same wrong way.

The laws are **generated from Lean**, not written here. `lean/ZippyLaws.lean`
loads the elaborated `PrunedModel.Zippy` module, takes
every theorem that is an equation between spaces over the operators above, checks
its proof is `sorry`-free, and prints it as Rust:
`src/algebraic/zippy_laws.rs`, 70 laws. A theorem may quantify over paths and
bytes and carry hypotheses (`a ≠ b`, `p ∉ s`, `head x = empty`); each case
carries a few paths and bytes for those, mostly prefixes and first bytes of the
operands' own paths, and a law whose hypotheses are false for them is skipped.
The 74 theorems it does not export are listed at the bottom of the generated
file with the reason (membership lemmas, raw-zipper-op theorems,
function-typed binders).

```sh
cd lean
lake build
lake env lean --run ZippyLaws.lean > ../differential/src/algebraic/zippy_laws.rs
lake env lean --run PathSetLaws.lean > ../differential/src/algebraic/path_set_laws.rs
lake env lean --run StructuralLaws.lean > ../differential/src/algebraic/structural_laws.rs
```

`PathSetLaws.lean` exports the convex and path-set theorems through the same
translator. It also recognizes `Same`, inclusion and unrestricted membership
equivalences, preserving conditional laws' hypotheses. The generated file lists
every unsupported theorem and its reason. CI regenerates the three files and rejects
stale output. Derived completion and LCP product use the proved combinations of
branches, divergence, retain and union; they have no separate Rust kernel.

For structural laws, `StructuralLaws.lean` requires a proof of each emitted predicate.
The Rust probes in `algebraic/structural_probes.rs` measure the case's operand tries
directly. They reconstruct the root and children, reorder subtree edits, enumerate the
closed subsets of a closure generated by up to four marks, and measure graft rank,
Strahler witnesses, fork excess, and Kraft weight on the input, basis, and hull.
Structural predicates run on the plain, substituted, context-applied, and combined
inputs. For a numeric or logical result, the context is applied to its space arguments
and the hypotheses are checked again. Root/children reconstruction also compares
both resulting tries inside the same output context. Each failure has a replayable signature.

The stateful `lean/differential.py --convex` sweep observes the original space and
the result of each native and zipper basis, hull, and branches operation.
Selector 75 reports branch rank, tip count, fork excess, number of generating marks,
and Kraft weight compared with one.
The Lean oracle computes the scaled weight in `Nat`. Rust counts available
prefix slots by depth.

The theorems are about `PrunedMap Unit` — a set of paths — so they are checked
for `unit` only. Under `u64` or `bits` several are false for reasons that have
nothing to do with the crate (subtraction removes a path only when the values
cancel; a meet of two values can be bottom). `tests/algebraic.rs` checks every
generated law against the flat model, which is the membership lemmas read as
code; a failure there is the translation or the harness, never the crate.

Each theorem is checked in three forms, all valid without further proof:

| form | signature | what it is |
|---|---|---|
| plain | `law:<name>` | spaces bound to the operands |
| substitution | `law:<name>+subst` | some spaces bound to small expressions (`Case::law_spaces`), or two to the same operand |
| congruence | `law:<name>+ctx`, `+subst+ctx` | both sides of the plain or substitution instance put in one context `C[_]` (`Case::law_ctx`) |

Substitution holds because a theorem is about every space and any expression
denotes one; it gives a law operands the crate built — its sharing, node
layout and root values — rather than only ones the generator wrote. Congruence
holds because `l = r` gives `C[l] = C[r]`; the two sides hold the same set but
were built differently, so a failure means some operation in `C` answered
according to how its input was stored rather than what it held. That is the
question behind the layout and sharing defects (causes 1 and 2), which nothing
else asks directly. A context is applied only once the two sides have agreed,
and not when both are empty and built alike (half of all instances, and
nothing for a context to tell apart), so a defect is reported in the
simplest form that shows it. The extra forms are decoded
from bytes after everything else, so an older input that ends early decodes to
the plain laws only.

Laws are the reason a defect in the *baseline* is findable at all. When
`PathMap::join` loses a value, no route disagrees with the baseline in an
interesting way — the baseline is what everyone is compared against.
`union_comm` has no baseline to be fooled by.

### Three value types, and the difference between them is a measurement

Every case runs once per value type, and signatures are prefixed with the type
(`u64:values:pw1`, `bits:law:join-associative`). That is the fuzzer's main
discriminator:

* **`bits`** is a 64-bit set under `|`, `&` and `& !`, with an empty result
  collapsing to bottom — i.e. to an absent value, the convention `SetLattice`'s
  documentation already states. A genuine Boolean algebra, so every lattice
  identity holds and a law that fails here is a real defect. It lives in
  `src/algebraic/value.rs` rather than in `pathmap`, because a value type defined
  outside the crate is what a real caller has.

* **`unit`** is `PathMap<()>`: the set case, also lawful, since `Option<()>` is
  the two-element Boolean algebra. It earns its own slot for a reason neither of
  the others covers: `()`'s `pjoin` and `pmeet` return
  `Identity(SELF_IDENT | COUNTER_IDENT)` — *both* identity bits — on every single
  combination, where `u64` and `bits` do so only for equal values. That saturates
  the "either operand will do" path the node code uses to decide it can hand back
  an operand unchanged and keep sharing it, which is precisely the machinery
  findings 4 and 6 are about. It is also what `unit-value-optimizations` and
  `unit-size` are about; neither is on `master`, so today this covers the generic
  path, and if they land it is the only thing covering the specialised one.
  Nothing in `zipper_algebra.rs` tests `()` at all — every test there uses `u64`.

* **`u64`** is what the rest of this crate's fuzzing uses, and its instances in
  `pathmap::ring` are **not a lattice**: `pjoin` is `left_biased_pjoin`, `pmeet`
  is `Identity(SELF_IDENT)` — both return the left operand, so `a | b == a & b`
  for every pair, which in a lattice forces `a == b`. It is kept because it is
  what callers use today, and because it reaches `Identity`-heavy paths that the
  lawful type does not.

A finding under `u64` alone is an artefact. One under a lawful type is a defect. `alg_fuzz` prints the split at the end of every run:

```
by value type -- bits is lawful, u64 is not:
  finding                                       u64       bits
  law:absorb-join-meet                           82          -
  law:join-associative                         3131         12
  law:join-distributes-over-meet               2077          1
  law:meet-distributes-over-join               1603          -
  law:sym-diff-is-join-minus-meet              6684          5
  panic:build:line_list_node.replace_child.missing_child          13476      13476
  values:model                                 1258          2
  values:pw1                                  30849      36071
  ...
```

Read the counts, not just the membership. `law:join-associative` failing 3131
times under `u64` and 12 under `bits` is **one** defect amplified by the value
type: under a commutative join, picking the wrong operand is invisible except
where one operand already contains the other, so only that residue survives. And
every one of those residues shrinks to a value present on one side of the
identity and *absent* on the other — which is finding 4, a lost value, not a
misplaced one.

So far: five findings are `u64`-only, nothing is `bits`-only, and `values:model`
drops from 1258 to 2 — the flat reference model and the trie agree on values
almost everywhere once the value algebra is lawful.

### Why a bitmask and not some other lawful lattice

Lawfulness is not sufficient, and this is the part worth remembering.
`max`/`min` on a total order is a perfectly good distributive lattice, every
identity holds, and it is **useless here**: `max(a, b)` and `min(a, b)` are
always one of the operands, so they can only return
`AlgebraicResult::Identity`, and every code path that allocates and stores a
genuinely combined value stays unreachable. `a | b` is a new value, so a bitmask
reaches them. `bin/alg_lattice_check` prints the table:

```
  type           pjoin   pmeet  psubtract
  u64              NO      NO         yes     <- and PR #115 makes that NO too
  bool             NO      NO         NO
  MinMax           NO      NO         NO      <- lawful, still useless
  Bits             yes     yes        yes
  ByteMask         yes     yes        yes
```

`pathmap::utils` already implements exactly this for `[u64; 4]` and `ByteMask`,
via `bitmask_algebraic_result`; `Bits` is the same construction at 64 bits.

### Before the generated laws

Until 2026-10-31 the laws were a hand-written list in `laws.rs`, run for every
value type, with some checked on paths only for `u64` and four more only for a
lawful type. The `law:join-associative`-style signatures and the counts above
come from that list. It found finding 4 (`join-commutative`) and showed five
findings to be `u64` artefacts; the Zippy set covers its union, intersection,
subtraction and restriction identities with proofs behind them, but has no
symmetric difference and no laws for `u64` or `bits`.

### One thing the lawful type cannot do

`OverlayZipper`'s mapping has signature
`Fn(Option<&'a AV>, Option<&'a BV>) -> Option<&'a OutV>` — it returns a
*reference*, so it has nowhere to put a value it would have to create. The
module's own comment says as much. So an overlay can stand in for a join only
when the join never creates anything, and for a real lattice it cannot be a join
at all. The strategy therefore *declines* for `bits` rather than answering
wrongly, which is why `pw5` applies to fewer cases there. That is a limitation of
the zipper, not a defect, and not reported as one.

Note that declining is what keeps route numbers comparable. An earlier version
shortened the join strategy table for such types, which silently renumbered every
later route — so `pw4` and `pw5` meant different strategy mixes under the two
types, and comparing their findings compared different things.

## Generated operands

Four tries per case, over a small alphabet so they collide, with few entries
and short paths. Three details earn their keep:

* **Three distinct values.** `psubtract` on `u64` is `None` only when the two
  values are *equal*, and symmetric difference cancels on coincident paths. A
  large value space would degenerate both into set difference and set union and
  never exercise the value-combining code at all.

* **Dangling paths**, written with `create_path` and carrying no value. Whether
  one survives an operation is unsettled in the crate, so a divergence confined
  to them is reported as its own class.

* **Four build modes.** `Fresh` writes entries into a new map. `CloneOf`
  clones an earlier operand and mutates it, so the two share *allocations*
  rather than merely equal content. `ReinsertOf` writes an earlier operand's
  entries back in a different order — equal content, different node layout, no
  sharing. `MerkleizedOf` runs `merkleize` to factor equal subtries into one
  allocation.

The last three are not decoration. The value-bias defect needs operands whose
nodes are laid out differently, and the value-loss defect needs operands that
share nodes — it disappears if `b`'s entries are rebuilt into a fresh map
instead of cloned. A generator that only wrote fresh tries would find neither.

### Input format

An input is the wire header, then the bytes `decode` reads:

    "PMALGZ" 0x01 0x00 ; layout := u16 LE ; payload

It is laid out like the main harness's (`harness::WIRE_MAGIC`, then a selector
count) and the pruned harness's (`PMPRUN`, then its count), with this fuzzer's
own marker. Where those two record how many operations their table had, this
records a *layout version* (`algebraic::LAYOUT`, now 2): its decoding has no
single table, so it is the version that says which decoding the payload was
written for. Bump it, and keep the old decoding reachable, when a change to
`decode` would give an existing input a different case.

The header is optional. An input without one is layout 1, so every input written
before it existed decodes as it did; a cut-short header decodes as an empty
payload. Layout 2 adds convex meet/subtract, basis, hull, retain, divergence
and branches; layout 1 retains its original operator tables. `Rng::input`
writes the current layout, so replaying older seeds requires their original
layout header. `--shrink` reduces only the
payload and writes the result with a header, so a legacy input comes out
headered and decodes the same way.

## Divergence classes

| class | meaning | fails a run |
| --- | --- | --- |
| `values` | two routes put different values on a path, or disagree about whether a path has one | yes |
| `shape` | the routes agree on every value and differ only in dangling paths | only under `--shape` |
| `law` | an identity that must hold whatever the operands are does not | yes |
| `panic:build` | a crash while *writing the operand tries*, before any algebra ran | yes |
| `panic:eval` | a crash inside an algebraic operation | yes |

`shape` is separated because the semantics are genuinely unsettled — see
`../SPEC_WARTS.md` and the `meet_into-keeps-dangling*` corpus entries, which are
the same question. The two families answer it differently and *consistently*,
which is worth knowing because it says which side has to change once the question
is settled:

* the lockstep traversals in `experimental::zipper_algebra` **discard** dangling
  structure;
* `PathMap`'s whole-map operations and the write-zipper forms (`join_into`,
  `meet_into`, `subtract_into`) **preserve** it.

`bin/alg_bug_repros` case 7 shows three of them side by side, the sharpest being
`d ^ {}`: symmetric difference with the empty trie ought to be the identity, and
`zipper_sym_diff` returns nothing where `(d | e) - (d & e)` returns `d`. A wrong
*value* is never ambiguous.

Signatures are `class:route`, and nothing more. An earlier version appended the
operators the expression used, which looked more informative and was much
worse: one defect in `meet` produced dozens of signatures because it surfaced
under every operator combination containing a meet. The expression, the
operands and the diff all live in the saved `.txt`; the signature's only job is
to collapse a million inputs onto a handful of lines.

## Soundness limit: catching a panic in process is not safe

**A long run that catches panics can abort with heap corruption.** Reproducibly:

```
$ ./alg_fuzz --random 2000000 --seed 55 --jobs 8      # debug-assertions build
malloc(): unaligned tcache chunk detected
Aborted (core dumped)
```

Narrowed by elimination, each at 2M cases, seed 55, 8 jobs:

| build | `merkleize` in the generator | caught panics | result |
| --- | --- | --- | --- |
| debug assertions | yes | ~27k | **abort** |
| debug assertions | no | ~100 | **abort** |
| release | yes | ~27k | **abort** |
| release | no | 0 | clean, exit 0 |

So it tracks the *number of panics caught*, not the build profile, the thread
count or the value type. The cause is that `catch_unwind` resumes after a panic
that fired **mid-mutation inside `pathmap`'s node code**: unwinding out of a
half-updated node leaves a trie that is not safe to drop, and the damage shows up
later as an invalid free. Every panic the fuzzer catches is one of these — a
`debug_assert!` inside a merge, or `merkleize`'s `unwrap`, both of which are
"this cannot happen" sites rather than supported unwind paths.

That is a limitation of *this* harness, not an independent defect. The crash
fuzzer does not have it because AFL runs one input per process and so never
continues after a panic.

**Until this is fixed, treat the first panic in a run as the end of the useful
output.** Findings reported before it are valid — the signature counts and
reproducers are written as they are found — but anything after the first caught
panic is suspect, and a run that aborts has lost whatever it had not yet printed.
A release-profile run on a generator without `merkleize` catches nothing and is
unaffected.

The fix is to make panics terminal and rare, the way a crash fuzzer treats them:
stop the run on the first one, and stop generating the one panic that is already
documented with a standalone reproducer (`merkleize`, repro 5) so that the
remaining ones are rare enough for stopping to cost nothing. That needs the
corpus replay to run one input per process, so it is a design change rather than
a patch, and it is not done yet.

## Debug assertions are a separate mode

`pathmap`'s `debug_assert!`s are the sharpest instrument here, and a release
build cannot see them. Three of the findings below are visible *only* with
assertions on, and two of them are the mechanism behind a defect that the
release build can only observe as a wrong answer:

```sh
RUSTFLAGS="-C target-cpu=native -C debug-assertions=yes" \
  cargo build --release -p differential --bin alg_fuzz --target-dir target/dbgassert
./target/dbgassert/release/alg_fuzz --random 5000000 --seed 1 --jobs 8
```

Keep `-C target-cpu=native`: `.cargo/config.toml` sets it, a bare `RUSTFLAGS`
replaces rather than extends it, and `gxhash` fails to compile without the
`aes` and `sse2` intrinsics it implies.

`cargo test` is itself a debug-assertions build, which is why the corpus test
expects the `panic:eval:*` signatures.

## Findings

Six defects on `master` at `b4a6abd` (two more below), reproduced without the fuzzer in
`src/bin/alg_bug_repros.rs`, plus the unsettled dangling-path question as case 7.
`algebraic::KNOWN` maps every signature onto one of them.

1. **`join_into` drops the source's root value when the destination is empty.**
   `PathMap::new().join(&src)` keeps it; the write-zipper spelling does not.

2. **`meet_2` drops root values outright.** Two maps whose only content is a
   root value intersect to that root value; `meet_2` produces nothing.

3. **Value bias by node layout.** `PathMap::join` and `PathMap::meet` take the
   *right* operand's value at a shared path when the two operands' nodes are
   laid out differently. Every zipper route gets this right, which is why it
   surfaces as failing laws and as the `model` route disagreeing — the defect is
   in the baseline.

4. **`join` loses a value across shared structure.** With `b` a clone of `a`
   plus one extra value, `a | b` drops that value and `b | a` keeps it. A join
   is a least upper bound, so no ordering of the operands may lose a path; this
   is the one finding that needs no argument about value bias. Found by
   `join-commutative`, which is checked on paths only and so cannot be fooled by
   cause 3. The Zippy laws also reach a form with no clone at all:
   `{_, dangling 1, 2} | {_, 0000}` is `{_}` (both fixed on `fix/fvc-leftovers`).

5. **`merkleize` panics on a trie holding only dangling paths.** Not algebraic:
   it fires while the operands are still being written. Kept rather than
   generated around, because `merkleize` is how the generator produces shared
   subtries and finding 4 needs them.

6. **Join's "empty result" path is reachable from non-empty nodes.** Three
   debug assertions, one story, and the mechanism behind finding 4:
   `merge_from_list_node` returns `AlgebraicStatus::None` from nodes that are not
   empty (`line_list_node.rs:2669` and `:2720`), and a cofree `pjoin` returns
   `None` while the left side still has a non-empty onward node
   (`dense_byte_node.rs:2080`). Debug-assertions builds only, so it has no
   standalone reproducer — replay the `panic-eval-*` corpus inputs.

Two more, found once the expression language had Zippy's operators (repros 8, 9):

8. **`meet_into` keeps the destination's focus value** where both sides have one,
   instead of meeting them: `{_:1111} & {_:0001}` is `{_:1111}`. Invisible with
   `u64`, whose meet returns the left operand anyway. Found as `tails_inter`'s two
   strategies disagreeing under `bits`.

9. **`take_map` of a value-only focus returns a map that panics on write.** The
   result holds the value at its root, and the first write below it fails with
   "Attempted to make_unique on an empty sentinel node". Found as `unwrap`'s
   `take_map` strategy feeding `wrap`'s `insert_prefix` one. Fixed on
   `fix/fvc-leftovers` by f1bdca9; still present on master and on
   `focus_value_consistency`.

## Harness invariants

A harness that reports its own mistakes as crate defects is worse than no
harness. Two of the recognisers that decide which route applies were wrong when
this fuzzer was first run, and both failures looked exactly like crate defects:

* `a ^ (b ^ c)` was flattened into the n-ary call, which folds values left. For
  root values `a = 2`, `b = 1`, the nested form is `a ^ nothing = 2` and the
  fold is `(2 ^ 2) ^ 1 = 1`. Both are defensible; they are not equal, so a
  right-nested symmetric difference is not a chain.

* A DNF clause was allowed to stand in for `b & a`. A `Clause` is a *bitmask* —
  it records which zippers take part, not in what order — and `zipper_merge_dnf`
  meets a clause's members in slot order while `pmeet` is left-biased, so `a &
  b` and `b & a` carry different values and only one of them is what the clause
  computes.

Both are now pinned by tests in `tests/algebraic.rs`, along with the invariant
that every strategy index is reachable from some pointwise route. When a route
disagrees with the rest, suspect the route first.

## Layout

| file | what |
| --- | --- |
| `src/algebraic.rs` | input decoding, operand generation, the comparison, `KNOWN` |
| `src/algebraic/expr.rs` | the expression language and the shape recognisers |
| `src/algebraic/routes.rs` | the routes, and one arm per strategy |
| `src/algebraic/laws.rs` | law templates, binding, and the builders the generated file uses |
| `src/algebraic/zippy_laws.rs` | **generated** from `lean/PrunedModel/Zippy.lean`; do not edit |
| `src/algebraic/model.rs` | flat `BTreeMap` semantics, delegating to the value algebra |
| `src/algebraic/value.rs` | the `FuzzValue` trait and the lawful `Bits` type |
| `src/algebraic/shape.rs` | what "the same result" means |
| `src/bin/alg_fuzz.rs` | the driver: generation, replay, shrinking, reporting |
| `src/bin/alg_bug_repros.rs` | every cause in `KNOWN` as plain `pathmap` calls |
| `src/bin/alg_lattice_check.rs` | whether a divergence is the crate's fault or `u64`'s |
| `tests/algebraic.rs` | the corpus gate and the harness invariants |
| `algebraic-corpus/` | local and gitignored: one saved input per signature, from sweeps |

Nothing outside `differential/` is touched.

Byte decoding reuses `harness::Dec`. The wire format is *not* the one
`harness.rs` shares with `PathMapModel.Fuzz`: this fuzzer has no model to stay
in step with, so its inputs are free to be whatever generates interesting
tries.
