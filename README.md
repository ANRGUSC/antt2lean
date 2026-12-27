# antt2lean

Experimental AnTT → Lean 4 interoperability. The input is a checked
[AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt)
export. Working from resolved kernel names and de Bruijn indices keeps
notation, implicit arguments and shadowing out of the translation.

We distinguish decoded declarations, translated types, executable definitions,
and theorems proved in Lean. A Lean proof certifies its emitted statement.
The interpretation of AnTT in Lean remains a separate proof obligation.
Unsupported cubical constructions must stay visible in coverage reports.

## Trust Boundary & Known Limitations

Start with a checked AnTT export. The [reader](antt2lean/export.py) checks
framing, references and message digests. These checks detect damage. They
cannot authenticate the exporter or establish that names, admissions,
dependency lists and interface/body pairings describe the intended program.

The [translator](antt2lean/translate.py) chooses the Lean statement, its
dependencies and any interpretation. Lean independently checks the emitted
terms against their Lean types. A mistranslated statement can still have a
valid Lean proof. For example, a set-level equality interpretation does not
by itself recover cubical path semantics. Check which dependencies were
interpreted and whether a proof was replaced before claiming original replay.

The [screen](antt2lean/check.py) requests axiom reports for candidate names
and additional audit targets. It removes candidates with errors, missing
reports or dependencies beyond `propext`, `Classical.choice` and `Quot.sound`,
then reruns Lean on survivors until the selection stabilizes. This relies on
the selected Lean installation, the audit target list and diagnostic parsing.
A decoded term can still be out of scope or outside the supported fragment.
Count those rejections separately from Lean failures.

## Compositional contract verification (Campaign 5)

The [contract bridge](campaign5/contract-bridge/README.md) checks a dependency-closed original AnTT clause evaluator and its proof witness with both pinned AnTT kernels, then replays nine original declarations and 12 computation laws in Lean without replacement proofs. A reusable reflection theorem covers arbitrary finite propositional formulas under explicitly established atom correspondence. A changed connective is independently rejected.

A [pinned Rattle2Rust integration](https://github.com/ANRGUSC/rattle2rust/tree/main/contracts/campaign5) combines this reflection with the independently proved ELF validator. For an actual compiled `equal_sub` program, `actual_equal_sub_contract` proves that every equal pair of 32-bit arguments returns zero in the restricted machine model. QEMU independently checks 64 admissible inputs. [Both CI jobs and artifacts](https://github.com/ANRGUSC/antt2lean/actions/runs/51309420922) passed after merge.

The source is a new standalone AnTT clause language; the fixed Rattle header uses an explicit equality-atom interpretation. Whole-crate elaboration, a general Rattle MIR semantics, and general AnTT interpretation are not yet established.

## First proof

From the checkout, use Python 3.11 or newer and Lean 4.19.0. With these
tools installed the first example runs offline and needs no AnTT build.

```sh
python -m pip install --no-deps .
antt2lean-demo
lean build/frames/FrameProof.lean
```

A sensor frame has a count in its type. The [AnTT program](antt2lean/demo/Frames.core.antt)
walks the payload and constructs a witness that its count always matches
the type. The standalone Lean file uses that witness to prove
`length_matches` for every frame. It also evaluates a two-reading example.
Inspect `build/frames/report.json` for the seven declarations and their
axiom audits. The packaged export was checked with both pinned AnTT kernels.

To check the source yourself, set `ANTT_ROOT` to the upstream
`antt` directory containing the three built tools. Run
`antt2lean-demo --both` to check the source in both kernels and compare
every declaration with the packaged export before Lean runs.

## What checks today

These runs use the [pinned upstream source](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56)
and disable replacement proofs. Each row measures a separate population.

| Library | Checked declarations | What the result means |
| --- | ---: | --- |
| [Rattle compiler lists](#the-compilers-list-library) | 96 / 96 | 63 proof terms and 33 definitions, with interpreted dependencies |
| [Native natural-number interface](#replaying-the-native-natural-number-interface) | 266 / 268 | Includes 254 projections from records supplied as inputs |
| [Standard-library natural numbers](bench/std_nat_original.md) | 216 / 280 | 71 pass with every dependency, including 44 with no recorded interpretations |

An [optional set model](bench/std_nat_quotient.md) checks the 280 arithmetic
bodies with eight explicitly interpreted dependencies. Of these, 249 have
empty axiom reports and 31 use `Quot.sound`. The
[seal audit](bench/seal_closure.md) records permission symbols separately
and checks each opened equation in Lean. For RattleLists this covers 96 of 96
targets with checked seal metadata. Ordinary closure and interpretation-free
closure are both 0 of 96. The [joint census](bench/closure_census.md)
retains all 3,654 targets and gives a dependency path to a blocking example
for each unclosed target. Lean checks 1,006 original bodies, 455
ordinary dependency closures and 346 interpretation-free closures. With
[checked seal evidence](bench/seal_census.md), 1,002 targets qualify.
A separate [set interpretation of the same graph](bench/set_census.md)
qualifies 1,887 original bodies with opened seal evidence. Its eight named
models are excluded from that count.
The [native equivalence graph](bench/native_nat_over.md) checks the twelve
field applications of `nat_over` separately. These results leave general
higher paths and opacity preservation open.

For a complete example of the strictest check, follow the
[subtraction proof](#replay-a-proof-with-its-own-arithmetic). It uses the
original types, order witnesses, recursive operations and proof dependencies.

## Translate your own export

```sh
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

### Replay a proof with its own arithmetic

AnTT's proof of `n - m ≤ n` uses an indexed order whose inhabitants
are witnesses. The following command brings that order, the natural numbers,
their recursion principles, and the proof itself into Lean. The second
invocation checks what another user would receive.

```sh
# ANTT_ROOT points at the built, pinned upstream antt directory.
"$ANTT_ROOT/target/release/antt-export" --natives -o native.bin "$ANTT_ROOT/lib/native/src"
antt2lean native.bin --name std.Nat.sub-le --original-closure --out build/sub
antt2lean native.bin --name std.Nat.sub-le --original-closure --verify build/sub
python -m bench.original_sub build/sub/report.json
```

The pinned example checks 17 declarations, three eliminators and five
computation laws. Each has an empty Lean axiom report. The result of
`std.Nat.sub-le` appears as a definition because the exported order
is Type-valued. The last command checks the original declaration digests
against the repository's roster. Run it from the checkout.

* `--original-closure` follows all recorded dependencies and forbids
  replacement proofs and recorded set-level substitutions. Any refused
  dependency or failed generated law makes the command fail. Some
  exports contain internal symbols that cannot be emitted independently.
* `--prefer-original NAME` requires just the specified declaration to
  use its exported body. Repeat the option as needed and include those
  names in the selection or its dependency closure.
* `--verify DIR` runs the same checks on inputs you supply and compares
  both files byte for byte. It never executes the saved Lean text.
  Use the same options, input and tool builds. A mismatch can also mean
  the exporter, Lean version or diagnostic formatting changed.
* `--require-clean` checks the entire AnTT session flag and admissions.
  Libraries normally include built-in axioms even when the selected
  declarations are independent of them. This stricter option is useful
  for standalone core files.

### Start from an original core file

```sh
core="$ANTT_ROOT/fixtures/accept/indexed-families/TreeForest.core.antt"
antt2lean "$core" --both --require-clean --no-reprove --out build/tree
antt2lean "$core" --both --require-clean --no-reprove --verify build/tree
```

The default core selection skips the seven built-in prelude declarations.
The report records the source and Lean file hashes, full export digest,
session flag, source build, Lean version, and per-item audits. Stored
exports still rely on a trusted producer for the association between
names, proof bodies and admissions. For independent source replay, supply
a source file and `--both`. Agreement cannot establish the general
soundness of the translation.

### Interpreting the output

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
python -m bench.std_nat_original native.bin build/std-nat
python -m bench.native_nat_type native.bin build/native-nat-type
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
universe-lifted Lean `Nonempty` by default. This supports type formation
without giving computational access to a witness. The
[additional std.Nat benchmark](bench/std_nat_quotient.md) explicitly
selects a quotient with point and squash constructors, a nondependent
eliminator, and seven named interpretations of path operations. It checks
all 280 direct target bodies in this model, with 249 empty axiom reports
and 31 using `Quot.sound`. Its coverage is separate from the stricter
standard-library counts above.
AnTT's general decidability sum remains a sum with evidence on either
side, not a Boolean. Native execution of arbitrary translated Lean
definitions, proof transport through a general model of AnTT, full
dependent record coverage, general HITs, and univalent computation are
not established by these checks.

### Replaying the native natural-number interface

The native NatType benchmark fixes 268 exported declaration names and digests.
It requests each declaration with its imports, disables replacement proofs
and asks Lean to recheck the accepted file. Its denominator differs from the
namespace census, where namespaces are intentionally isolated.

On the pinned export, **266 of 268** requested declarations check with
empty Lean axiom reports. These include 150 proof terms, 114 definitions
and two structures. All 242 projections of `CoreNatLaws` and all 12 of
`IsNatHom` are included. The gate checks every accepted name individually,
including its original digest. The two open cases are `native.Str.nat_over`
(dependent path) and `native.Nat.Mathlibℕ≡Nativeℕ` (structure identity).
The report lists imported declarations separately, including failed imports
and any named interpretations used instead.

An abstract natural-number structure can store order evidence in `Type`.
For instance, `suc-le-suc_iff` must carry maps in both directions between
order witnesses. AnTT's `↔` becomes a pair of functions when either operand
can carry data. The same distinction sends `∨₁` to the truncation of a sum.
The Lean `Iff` and `Or` shortcuts apply only to known propositions. A bare
natural-order operation stored in the corresponding record field uses
`PLift` to retain its proof at the required universe. A dependent pair such
as the fiber of a function between two universes keeps both universe levels
even when its second component becomes an equality proof in Lean.

The separate `Concrete.lean` file checks the two translated structure values
against Lean natural-number operations. For each value it checks zero,
successor, predecessor, addition, multiplication, subtraction, division,
remainder, exponentiation, minimum and maximum. Three further theorems per
value relate inhabitance of `≤`, `<` and divisibility to the corresponding
Lean predicates for all inputs. These 28 checks audit the emitted
interpretation and are excluded from the 268 original declarations.
As a negative control the benchmark substitutes addition for one
subtraction field and requires the corresponding Lean theorem to fail.

A projection like `CoreNatLaws.add_comm` takes a law record as input.
Checking its original body shows how to recover the field from that input.
It does not construct an instance satisfying all the laws. The original
univalence-based transfer between the two number structures remains open.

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

### The compiler's list library

With the same upstream export and replacement proofs disabled, the
translator at [eabbf4c](https://github.com/ANRGUSC/antt2lean/commit/eabbf4c)
accepted 26 of 96 declarations under `RattleLists.`. The current run
checks **all 96** with empty Lean axiom reports. The 63 original proof
terms and 33 definitions include recursive list operations, membership
witnesses and arithmetic decisions. The gate fixes each name, the type
and body digests, the available unfolding digests and the kind of result.

```sh
"$ANTT_ROOT/target/release/antt-export" --natives -o lists.bin \
  "$ANTT_ROOT/../rattle/compiler/base/lists/src"
antt2lean lists.bin --prefix RattleLists. --with-dependencies \
  --no-reprove --timeout 600 --out build/rattle-lists
python -m bench.rattle_lists_gate build/rattle-lists/report.json
lean build/rattle-lists/Translated.lean
```

This count covers the requested library. The dependency report includes
refused translations and named interpretations, including natural-number
comparisons. Use `--original-closure` to require a complete translation
without interpretations, as in the subtraction example above.

#### The 15 case-analysis declarations within the library

The pinned [compiler list cases](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/base/lists/src/Cases.antt)
exercise Boolean branches, option elimination, constructor discrimination
and arithmetic alternatives. All 15 requested declarations check with
replacement proofs disabled, including six Lean proof terms and nine
definitions. The 15 Lean axiom reports are empty. The gate checks each
name and requires the arithmetic and constructor evidence to remain visible.

```sh
"$ANTT_ROOT/target/release/antt-export" --natives -o lists.bin \
  "$ANTT_ROOT/../rattle/compiler/base/lists/src"
antt2lean lists.bin --prefix RattleLists.Cases. --with-dependencies \
  --no-reprove --out build/cases
python -m bench.rattle_gate build/cases/report.json
```

Two arithmetic decisions carry native linear certificates. Lean
checks their factors, expressions, premises and final inequality using
[a proved linear evaluator](antt2lean/linear.py). This covers explicit
linear combinations, including scalar multiplication by a literal. The
interpreter rejects unsupported products. The replay still uses named
interpretations such as natural-number comparison. The count covers
this module's 15 requested cases. It excludes the dependency inventory
and the rest of the compiler.

## License

Original project code is available under the [BSD 3-Clause License](LICENSE). Third-party material retains its own terms.
