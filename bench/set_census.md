# Whole-export census under a set interpretation

Use the pinned native export, Lean version and Python environment from
[the main instructions](../README.md). Budget time for multiple Lean runs.
The command builds and checks the translation and a second file containing
the same declarations plus the opening equations.

```sh
python3 -m bench.set_census native.bin build/joint-model
```

The 3,654 requested names and all 9,010 rows come from the same graph as
the [original-only study](seal_census.md). This experiment explicitly enables
the [set interpretation](std_nat_quotient.md), including lifted paths and
quotient truncation. The eight named models occur among the targets. They
remain in the denominator and can supply dependencies. None earns credit
as a translated body. No replacement proof search runs.

| Check | Original-only | Set interpretation |
| --- | ---: | ---: |
| Translated targets with accepted direct audits | 1,006 | 1,891 |
| With checked dependency and opened seal evidence | 1,002 | 1,887 |
| Distinct opening equations | 488 | 979 |

The second column of results retains all 1,002 previously qualifying names
and adds 885. Of the 1,887 qualifying targets, 1,623 have empty direct Lean
axiom reports and 264 list only `Quot.sound`. An empty report can still
rely on set-level interpretations. The union of the qualifying dependency
graphs contains 3,970 declarations. The earlier interpretation-free score
of 346 belongs to the original-only experiment.

## Reading the evidence

- `summary.json` records the pinned export, certificate digest, dependencies,
  model names, direct audits, permission uses and unresolved seal metadata.
- `targets.json` identifies each original body, the named models in each
  qualifying closure and the missing owners or dependency path for failures.
  `rows.json` supplies the corresponding diagnostics and interpretation tags.
- `Translated.lean` contains the surviving translations. `Certificate.lean`
  adds the equations, checking the elaborated body of each pair as well as
  kernel equality. The checker also verifies the exact inventory of Lean
  axiom reports, including auxiliary declarations and model methods.

Four translated targets lack owners in their individual closures. Another
1,755 fail dependency or body checks. Common paths end at
`std.Univalence.ua`, `std.Circle.S¹` and `native.Rat.Frac.Frac`. Each target
reports one witness. Eliminating that witness may expose other blockers.

The result concerns the explicitly interpreted terms with seals opened.
A semantics-preserving treatment of general higher paths, univalence and
opacity is still open.
