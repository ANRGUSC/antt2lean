# Natural-number structures over an equivalence

This additional audit checks the twelve exported field applications of
`native.Str.nat_over` in an **equivalence graph interpretation**. Its Lean
consumer has an empty axiom report. The original native interface benchmark
stays at 266/268. Neither its general cubical path nor the original
`native.Nat.Mathlibℕ≡Nativeℕ` proof is counted as replayed there.

## Run

With the pinned native export and Lean 4.19.0, run from the repository root

```sh
python3 -m bench.native_nat_over native.bin build/native-nat-over
python3 -m unittest discover -s tests -p test_native_nat_over.py
```

`NatOver.lean` contains the generated graph consumer, its opened seal
certificate, both round trips, the concrete comparison and a counterexample.
`report.json` records the 26-item source graph, every field's glue operation,
the separate endpoint mappings, 63 Lean dependency audits and the output
digest. The exporter supplies the graph and admissions. The benchmark pins
the declaration and dependency fingerprint and checks the exact path
signature, dimension binder, endpoint operations and homomorphism projections.
Mutation tests change each of the six arguments in a binary glue application.

## What the graph retains

For a supplied equivalence `e`, relate inputs `x` and `y` when `e.fst x = y`.
The zero field has to be related. Unary and binary operations must preserve
related arguments. The order field must provide **an equivalence of evidence
types** for every pair of related inputs. It keeps both the map and its
contractible-fiber witness. The checked round trips recover the entire
`IsNatHom` record from this relation and vice versa. The reverse round trip
uses function extensionality, audited as `Quot.sound`.

Lean uses nine exported support declarations, including the original
structures and definitions of equivalence. The universe-preserving path
prelude also contains the separately audited truncation model. It is
infrastructure outside the source graph. The interpretations of `ua`,
`PathP` and the four glue operations are specific to this record fragment.
The consumer audit checks its own seal and exact unfolding body. The glue
helpers' cubical implementations and sealed equations remain outside that
claim.

## When the graph gives an equality

`Realization e` requires an actual Lean equality of carrier types and proof
that the forward map agrees pointwise with its cast. The `realizedFields`
and `realizedNumbers` proofs also require realizations of the order
equivalences. They then construct a dependent path by transport and a path
between the bundled structures. `swapNotRealized` proves this condition
cannot hold for the Boolean negation equivalence. No univalence axiom or
arbitrary conversion from an equivalence to a type equality is assumed.

The **separate concrete example** renders the exported `Mathlibℕ` and
`Nativeℕ` values with the existing native operation mappings, so both
carriers are Lean `Nat`. The identity equivalence and identity casts suffice.
The comparison uses the checked graph consumer and the realization theorem.
This checks agreement of these mapped values. The source's structure
identity principle, its original bridge and the transfer of the full law
record remain open.
