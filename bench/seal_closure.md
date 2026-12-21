# Dependency coverage with checked seal metadata

Run the two ordinary benchmarks first. Use the pinned exports and the same
revision of the translator for every command.

```sh
python3 -m bench.std_nat_original native.bin build/std-nat
python3 -m antt2lean rattle-lists.bin --prefix RattleLists. --with-dependencies --no-reprove --timeout 600 --out build/rattle-lists
python3 -m bench.seal_closure native.bin build/std-nat rattle-lists.bin build/rattle-lists build/seals
```

The last command writes one standalone Lean file and one JSON report per
cohort. Recheck either file with `lean -j2 -s 32768 build/seals/std-nat.lean`
or `lean -j2 -s 32768 build/seals/rattle-lists.lean`. The JSON includes every
target, its dependency count, missing non-symbol rows, symbols, missing owners,
recorded interpretations and the names of the generated certificate theorems.

## Current gates

| Cohort | Accepted | Closed | Strict | With seal evidence |
| --- | ---: | ---: | ---: | ---: |
| Direct std.Nat | 216/280 | 71/280 | 44/280 | 216/280 |
| RattleLists | 96/96 | 0/96 | 0/96 | 96/96 |

The 526-row list graph contains 255 proof terms, 141 definitions, 13
inductives, one structure and 116 symbols. All 132 seals, including 16
shared-permission users, have separately checked equations. The original
96 requested rows remain 63 proof terms and 33 definitions. The
`rattle_lists_interpretations.json` inventory records 28 core rules and
50 named mappings. Its hash pins each declaration's assignments.

These results use the default arithmetic replay. The
[opt-in arithmetic model](std_nat_quotient.md) has separate assumptions
and a separate benchmark.

## Comparison on the original 5f7f6b6 reports

| Cohort | Accepted | Closed | Strict | With seal evidence | Tokens covered |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direct std.Nat | 172/280 | 70/280 | 44/280 | 169/280 | 100 |
| RattleLists | 96/96 | 0/96 | 0/96 | 41/96 | 43 |

The last two columns are new. The first three retain the ordinary definitions.
Accepted means an audited original translation at the target. Closed requires
the same for all dependencies. Strict additionally excludes every recorded
interpretation. The separate seal measure allows validated metadata for a
symbol, keeps every dependency in the population and requires its actual
owner and unfolding to pass in the **same target closure**. This measure can
include named and core interpretations. The gate requires every
list target and each individually pinned arithmetic success to have seal
coverage. An unrelated gain cannot hide a regression.

## What the check establishes

1. Recompute the full graph from the pinned target roster and the exporter's
   dependency edges. Freeze names, digests of both messages, admissions, kinds
   and dependencies across that graph. Validate all seal triples, including
   unsuccessful translations. Check the bound, exact guard, canonical owner,
   unfolding name, level substitution, permission argument, result type and
   guarded lambda. A shared guard references an existing owner. For example,
   `Prim.Native.Nat.@{max}` belongs to `Prim.Native.Nat.max`, while the three
   reduction laws also reference the guard. Identical message pairs alone
   cannot establish identity.
2. Regenerate candidate text from the pinned export with reproof disabled.
   Use the original failure list to omit failed candidates. Require byte
   equality to the saved Lean file and replay **only the fresh source**.
   Check every reported row against the regenerated one and fresh axiom
   results. Failure diagnostics select omissions and are not independently
   reproduced. Omitted declarations cannot count toward a closure.
3. Follow the positive unsealing construction in the pinned upstream
   `antt/docs/kernel/sealed.md`. The model in `Seal.lean` proves that assigning
   true to every symbol respects each bound in the supported fragment
   (top, atom and conjunction). Under this assignment a sealed value's
   conditional equation is equivalent to equality with its opened body.
   Instantiate the equation for every counted seal using its actual Lean
   value and unfolding at all declared universes. Require empty axiom reports.
   Compare elaborated type and body expressions too. Proof irrelevance alone
   would accept two different proofs of a single proposition.

This checks a set-level interpretation of the permission fragment. It relies
on the pinned AnTT exporter and kernel, native rules and the translator's
interpretations of the surrounding terms. It does not prove general cubical
soundness, reflect equality back into AnTT, or make a symbol a Lean term
declaration. A successful seal certificate changes neither the ordinary
closure gate nor `--original-closure`.

## Additional interpreted dependencies

The translator also accepts direct unfoldings with a verified permission
binder. It checks the guard in both the interface and the lambda body and
records `core:guarded-unfolding`. Local helpers can inherit a permission from
their enclosing unfolding only when the unfolding explicitly references the
helper and the permission owner.

Two further rules address the list proofs.

- For the exact polymorphic `Prim.coerced` body, the supported rewrite fragment
  interprets an interval line by its two endpoint types and an equality between
  them. The source path supplies this equality by congruence of the translated
  motive. The generated `coeOnRewrite` theorem proves the resulting cast agrees
  with dependent transport for all motives and paths. A bare coercion or an
  arbitrary universe line is outside this fragment. The interpretation is
  disabled for this declaration in original-name mode.
- The false branch of `std.Bool.code` must live in the same universe as the
  unit branch. Lift the empty proposition with `PLift` and project out of that
  lift after transporting the original unit witness to the false endpoint.
  Lean checks both endpoint equations by reduction and audits the two
  translated disequality proofs.


## Native computation and arithmetic evidence

Some source reduction laws have a reflexive body because AnTT computes on
the first operand, while Lean computes on the second. The translator checks
the exact endpoint trees, binder count, permission and reflexive body for
eleven such laws. It transports the source proof along an explicit Lean
computation lemma and records `core:native-nat-reduction`. A different
endpoint, permission or source proof cannot select this conversion.
The rules cover addition, multiplication, subtraction, min, max and compare.

Polynomial arithmetic uses recursive data with interleaved induction
hypotheses. For propositional goals the generated Lean term reuses the
exported eliminator telescope and the checked permutation of fields and
hypotheses, specializing the motive to `Prop`. The standard ordering case
analysis also admits a predicate-valued result. Binary path congruence
carries both source witnesses through a common expression. Native order
recursion into records proceeds by recursion on the natural indices.

The internal arithmetic declarations are audited independently of their
use. At call sites the translator still records its named mappings and
the dense linear-certificate interpretation. Checking a dependency's own
body and requiring callers to use only that body are different checks.
