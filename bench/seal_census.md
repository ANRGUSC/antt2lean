# Seal coverage across the native census

Use the same pinned export as the joint original-only census. Run the second
command against the first command's output at the same checkout.

```sh
python3 -m bench.closure_census native.bin build/joint
python3 -m bench.seal_census native.bin build/joint build/joint-seals
```

The original report covers 3,654 requested declarations and their 9,010
transitive rows in one translation, with replacement proofs disabled and
original names throughout. The seal audit preserves its three scores and
adds the fourth measure below.

| Measure | Targets |
| --- | ---: |
| Individually accepted | 1,006 |
| All recorded dependencies accepted | 455 |
| Also free of recorded interpretations | 346 |
| All dependencies accepted or supported by checked seal evidence | 1,002 |

The audit rechecks the original ledgers, regenerates the retained source,
requires byte equality, and runs Lean on a fresh combined file. As in the
[cohort audit](seal_closure.md), the supplied failure diagnostics select
omissions. A failed operation never qualifies by virtue of having a symbol.
For each counted target, the metadata interpretation requires a verified
owner inside its own dependency graph, its separately audited unfolding and
the Lean seal equation. The gate requires at least 1,002 qualifying targets.

## What changes with permission evidence

The graph has 2,502 symbols. The export-level scan validates 2,534 sealed
links and 2,501 distinct owners. Only 459 symbols occur in qualifying
closures. They account for 417 of the original 1,994 symbol failures
whose own predecessors passed. The other 42 covered symbols have bounds
that refer to earlier permissions.

Lean checks 488 opened equations across the qualifying closures. The
auditor also classifies every declaration directly referencing a symbol
inside that union. These are 488 seals, 71 guarded unfoldings, 42 bounds
and four guarded helpers. An unexplained reference fails the audit.
Across the entire graph, 2,038 symbols have an unaudited owner, four have
no qualifying target closure and one has no verified owner.

## Remaining obligations

Four otherwise eligible declarations lack required owners in their own
dependency graphs. Their names and the number of missing owners are
`native.Int.Defs.computes` (40), `native.Int.computes` (54),
`native.Rat.Defs.computes` (14) and `native.Rat.computes` (83). The audit
does not import a successful declaration from elsewhere in the batch.

A further 2,648 targets have a remaining witness path. The largest groups
in this replay lead to `Prim.IsSet` (669), `Prim.∥◌∥₁` (512),
`native.Int.Defs.◌~◌` (309) and `native.Rat.Frac.Frac` (194). Each path
chooses one nearest failing leaf. Other independent failures may coexist.

Two seal declarations lie outside the verified fragment.
`Prim.Axiom.resize` depends on the assumption `Prim.Axiom.lem`, leaving
`Prim.Axiom.@{resize}` without a verified owner.
`native.Rat.Floor.floor-fraction.@unfold-1` uses a conjunction as its
guard. A conjunction as the bound of a single symbol is supported.

## Inspecting the evidence

- `Census.lean` contains the regenerated declarations and certificate
  theorems. Replay with `lean -j2 -s 32768 build/joint-seals/Census.lean`.
- `summary.json` contains the original scores, metadata coverage and digests.
- `targets.json` keeps the original witness and the remaining witness, or
  the symbols with missing owners, for every requested name.
- `symbols.json` and `seals.json` connect permissions, owners, shared users,
  unfoldings and certified theorem names.
- `rejected.json` gives the structural and trust exceptions.
  `remaining.json` groups the remaining witnesses by terminal declaration.
