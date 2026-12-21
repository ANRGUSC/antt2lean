# How far can Lean replay the original std.Nat declarations?

The benchmark asks for all 280 direct `std.Nat` declarations in the pinned
native library. It requests original bodies throughout their combined
777-declaration dependency graph and disables replacement proofs. The three
counts below are cumulative. Each column uses the same 280 targets.

| Requirement | Initial run with the original-names API | Current minimum |
| --- | ---: | ---: |
| Lean accepts the declaration and its axiom audits | 80 | 216 |
| Every exported dependency also passes | 45 | 71 |
| The entire closure also passes the strict original check | 44 | 44 |

The initial run predates support for equality motives in original recursors,
path reversal, composition, substitution and negated path types. No measurement
of this cohort was taken on the earlier project base. The gains come from
the explicitly recorded set-level treatment of paths. The strict count stays
at 44.

The step from 172 to 216 accepted targets includes modular arithmetic
and division. For a single family whose methods need no argument
permutation, the renderer can instantiate its Lean recursor directly at
a proposition-valued motive even when the family has parameters and
indices. It also uses the original empty eliminator at `PLift P` and
projects back to the equality goal `P`. Both adaptations carry explicit
`core:` labels. The generated recursor wrappers and their point equations
remain separately audited.

## Reproduce

Use Python 3.11 or later and the repository's Lean 4.19.0 toolchain from
the repository root. With the AnTT release tools built from
`anthropics/rattle` at `3237c1496bb7566637d2bacf51c67d8c984d4e56`
under `upstream/`, run

```sh
upstream/antt/target/release/antt-export --natives -o native.bin upstream/antt/lib/native/src
python3 -m bench.std_nat_original native.bin build/std-nat
python3 -m unittest discover -s tests -p test_std_nat_original.py -v
```

The first command can be skipped with the matching `native.bin` from CI.
The benchmark runs Lean on candidates, removes failures and reruns Lean
until all survivors pass together. It saves that file as `Translated.lean`,
the totals in `summary.json` and the full evidence in `report.json`.
Look up `highest_level` by source name, then inspect `items` for the
declaration digests, Lean types, axiom audits, interpretation labels and
rejection reasons.

## Read the evidence

- **Accepted** requires empty Lean axiom lists for the declaration and
  its generated eliminators and point computation laws. There are 214
  definitions and two inductives at this level or higher. Definitions can
  include proof witnesses. An exported dependency can still be missing.
  For example, Lean accepts `std.Nat.three` while the exported helper
  `std.Nat.@{three}` remains unsupported.
- **Closed** also requires acceptance of every transitive source dependency.
  This includes the 27 closures that rely on explicit `core:` interpretations,
  such as `std.Nat.add_comm` and `std.Nat.suc-ne-zero`. The resulting Lean
  terms establish the interpreted statements. They do not validate a general
  cubical semantics.
- **Strict** also applies the CLI's `--original-closure` check to every member.
  This excludes even `core:` interpretations. For a worked example see
  [the subtraction audit](original_sub.py) for `std.Nat.sub-le`.
- **Rejected** covers the remaining 64 targets at the recorded minimum.
  Lean rejected 19 candidates and the translator could not render 45.

The selector takes names starting with `std.Nat.` with exactly two dots and
no `@`. Generated helpers remain dependencies. The exporter supplies the
dependency edges and admissions. The benchmark checks each accepted
declaration's assumption set, independently of unrelated assumptions elsewhere
in the library.

[The frozen roster](std_nat_roster.json) pins a fingerprint of closure names,
kinds, admissions, message digests and dependency edges. Session identifiers
may change. Each target stores its initial level and required minimum as
`[initial, minimum]`, from 0 (rejected) through 1 (accepted), 2 (closed) and
3 (strict). Losing a required level fails the command even if another target
improves. Named substitutions and replacement proofs fail anywhere in the
graph. Review individual changes before raising the recorded minima.
