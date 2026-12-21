# antt2lean

Experimental AnTT → Lean 4 interoperability. The input is a checked
[AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt)
export. Working from resolved kernel names and de Bruijn indices keeps
notation, implicit arguments and shadowing out of the translation.

We distinguish decoded declarations, translated types, executable definitions,
and theorems proved in Lean. A Lean proof certifies its emitted statement.
The interpretation of AnTT in Lean remains a separate proof obligation.
Unsupported cubical constructions must stay visible in coverage reports.

## Run after installing the pinned Lean toolchain

```sh
python -m pip install .
antt2lean checked.bin --prefix MyModule. --with-dependencies --out build/my-module
lean build/my-module/Translated.lean
```

The report separates requested declarations from imported prerequisites. It
records the Lean kernel's axiom audit and a summary of interpreted names,
rejects unsupported declarations by default, and distinguishes source proof
terms from proofs rebuilt by Lean.
Use `--partial` to explicitly accept a checked subset and inspect rejected rows.
Use `--no-reprove` when you need to rule out replacement-proof synthesis.
For direct source input, `antt2lean examples/PacketLabel.antt --root /path/to/rattle/antt --native-extension string --both --no-reprove`
checks both AnTT kernels before replaying the proof of the UTF-8 byte count.

Ordinary recursive, indexed and mutually recursive inductives can supply a Lean
eliminator. Its signature is rendered from the actual exported eliminator
interface; the adapter reconciles different method argument and constructor orders. Lean
checks the wrapper against that signature and separately replays each exported
point computation rule. Such wrappers and definitions
depending on them are kernel-reducible but currently not native-executable.
This is not an interpretation of higher-inductive constructors or univalence.

## Reproducible evidence and coverage

The source toolchain is pinned to Rattle's upstream AnTT revision
`3237c1496bb7566637d2bacf51c67d8c984d4e56`; Lean is pinned by
`lean-toolchain`. Given a built checkout of this AnTT revision:

```sh
ANTT_ROOT=/path/to/rattle/antt python -m unittest discover -s tests -v
"$ANTT_ROOT/target/release/antt-export" --natives -o native.bin "$ANTT_ROOT/lib/native/src"
python -m bench.census native.bin build/native
python -m bench.upstream "$ANTT_ROOT" build/upstream
# Optional broader stress sweep:
python -m bench.upstream "$ANTT_ROOT" build/upstream-all --all
```

The unchanged upstream fixtures include dependent records, ordinary
single-family and mutually recursive indexed data, higher constructors
and cubical primitives. The evidence reports source declaration
outcomes separately from generated eliminators and their beta laws.
The feature inventory counts occurrences of a core form, not independent
successes translating that form. A whole-item Lean audit never by itself
establishes fidelity to AnTT.

Named first-order signed integer and rational operations have explicit Lean
interpretations. Constant-family paths with both fixed endpoints have a
set-level equality interpretation; proof terms that depend on a varying cube
are not erased. Only known definitional cuts such as equal-endpoint coercion
and composition, literal glue endpoints, and statically true system faces
are reduced here. General coercion is not treated as identity, and dead
branches of a checked endpoint expression are not translated.
The report records these translations. Native
text uses Unicode scalar lists with UTF-8 byte bounds, including the upstream
cut-character and not-found rules. Prefix/suffix witnesses are preserved as
dependent pairs, not discarded into Lean's propositional relations.
The recognized primitive propositional truncation type is interpreted as
universe-lifted Lean `Nonempty`: type formation is supported without giving
computational access to a witness. Its higher constructor and eliminator
are not translated. The report marks the interpretation explicitly.
AnTT's general decidability sum remains a sum with evidence on either
side, not a Boolean. Native execution of arbitrary translated Lean
definitions, proof transport through a general model of AnTT, full
dependent record coverage, general HITs, and univalent computation are
not established by these checks.

### Coverage is not one percentage

| Feature family | Evidence exposed by the tool | Deliberate limit |
| --- | --- | --- |
| Resolved names, binders, application and universes | Lean elaboration and axiom audit of the emitted declaration | Not a verification of the entire AnTT kernel |
| Ordinary data, including mutual/indexed recursion | Exported eliminator telescope, point computation laws and each sort's axiom report | Kernel reduction is not native executable code |
| Named and dependent records | Label-checked structural rows, nominal records, and dependent-pair beta/eta replay | Flag ill-typed or unsupported field constraints rather than erase them |
| Native integer, rational and Unicode operations | Explicit substitutions, closed arithmetic tests, UTF-8 byte-offset tests and original source examples | Library correspondence is not a whole-program theorem |
| Equality-like paths | Recognized constant-family boundary, pointwise constant abstraction and endpoints | Variable-dimensional paths, coercion/composition, higher constructors and univalence are not implemented generally |
| Checked source proof bodies | Separate from Lean reproofs; disable synthesis with `--no-reprove` | Named set-level/library interpretations still appear in the ledger |

A full-fidelity treatment of the higher forms needs a cubical interpretation
or a checked source calculus inside Lean. Upstream's `UaNot.core.antt`
computes the flip by transport along a universe loop. The checked
[`CubicalBoundary.lean`](tests/CubicalBoundary.lean) control shows that
ordinary Lean `Eq` and `cast` cannot preserve this particular reduction:
a transport across any `Bool = Bool` equality leaves `true` unchanged.
This rules out that shallow correspondence, not a richer embedding.
The translator refuses the original univalent computation instead of
silently erasing it.
