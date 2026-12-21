# Standard arithmetic with explicit set-level interpretations

Lean checks all **280 exported std.Nat target bodies** in this configuration.
The benchmark disables replacement proofs. It uses the same 777 declarations
and dependency fingerprint as [the original benchmark](std_nat_original.md).
The other benchmark still requires empty axiom reports and prohibits named
interpretations. Its three scores remain separate.

| What Lean checks in this configuration | Count |
| --- | ---: |
| Target bodies with an empty axiom report | 249 |
| Target bodies using only `Quot.sound` | 31 |
| Exported definitions, including dependencies | 555 |
| Original data families and records | 6 + 1 |
| Named interpretations outside std.Nat | 8 |
| Permission symbols accounted for by opened seal equations | 207 |

All 777 entries fall into the last four rows. A permission symbol remains
metadata in the translation report. Each target's dependency tree must include
the owner of every symbol it uses. [The seal checker](seal_closure.md) verifies
the owner and unfolding messages. Lean checks the 207 opened equations and
compares each pair of elaborated bodies. This uses the all-open interpretation
of permissions. There is no assertion of preservation of opacity.

## Reproduce

Use the same pinned export and Lean toolchain as the original benchmark.
From the repository root run

```sh
python3 -m bench.std_nat_quotient native.bin build/std-nat-quotient
lean -j2 -s 32768 build/std-nat-quotient/Semantics.lean
```

The command replays the full graph, writes `Translated.lean` and `report.json`,
then checks `Semantics.lean` with the seal and arithmetic obligations appended.
`targets.json` lists each target's direct axiom audit, named interpreted
dependencies and permission symbols. `seals.json` lists the seal audits.
`summary.json` records the certificate digest and arithmetic audits.
A missing target body, an extra named interpretation, an unowned permission,
a changed dependency fingerprint, an unapproved axiom or a new quotient
dependency for a previously axiom-free target fails the run.

The checker trusts the exporter for the pairing of interfaces with bodies,
dependency edges, admissions and the meaning of core tags. The roster pins
the resulting messages and graph. An incomplete or reordered dependency
chain fails before rendering in lifted-path mode. The gate accepts only
the twelve recorded core rules and the eight named dependencies in their
own closures. Neither the registry's general mappings nor a standalone
`Prim.coerced` cast is part of this certificate.

## The eight named interpretations

The optional [quotient model](../antt2lean/truncation.py) interprets
`Prim.∥◌∥₁` as the quotient by the total relation. The point is quotient
introduction. The squash path follows from `Quot.sound`. Nondependent
elimination uses the exported point and coherence methods. Lean checks point
computation by reflexivity, coherence and equivalence of inhabitation with
`Nonempty`. The interpreter rejects a dependent motive. It cannot project
a representative. A negative test attempts to recover an arbitrary natural
number from a truncated one.

[The path carrier](../antt2lean/set_model.py) places equality evidence back
in the universe of its endpoints, so exported type-valued motives and
decidability sums accept it. Lean checks that the carrier is a subsingleton
and is inhabited exactly when the endpoints are equal. The renderer labels
this use and the reductions of core terms. Pointwise extensionality uses
Lean's `funext`.

[The boundary module](../antt2lean/boundary.py) pins both interface and body
digests for seven further declarations. It supplies the following explicit
interpretations in place of their cubical bodies. None is counted as an
exported definition.

| Declarations | Set-level meaning |
| --- | --- |
| `std.Path.PathP`, `std.Path.Σ_path` | A dependent path compares the transported left endpoint with the right one. Pair equality follows by eliminating the base equality. |
| `std.Path.conn`, `std.Path.path_j` | A connection is a path in the dependent total space. Transport gives path induction. Lean also checks the reflexivity computation. |
| `std.HLevel.is_prop→PathP` | Given subsingleton evidence at both ends of a line, use the right endpoint's witness after transport. |
| `std.HLevel.prop→set`, `std.HLevel.collapsible→set` | All parallel paths coincide in this model. The distinct hypotheses of the exported operations are still required at call sites. |

These interpretations discard higher-dimensional information. The certificates
establish statements in the displayed set model. General Kan filling,
univalence, and faithfulness to arbitrary cubical programs remain open.

## Arithmetic meaning

[The arithmetic checks](std_nat_semantics.py) define conversions between
the generated natural numbers and Lean `Nat`, prove both round trips and
compare exported operations on arbitrary operands. The division and
remainder proof uses the exported `mod-lt` and `mod-add-div` witnesses and
handles divisor zero separately. Divisibility is equivalent in both directions
to Lean divisibility under the conversion. These supplemental proofs are
audited separately and can use `propext`. They contribute no target bodies.
