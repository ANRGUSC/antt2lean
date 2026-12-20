# Coverage checkpoint: exact upstream input, matched baseline

This report uses upstream AnTT
`3237c1496bb7566637d2bacf51c67d8c984d4e56`, Lean 4.19.0
(`6caaee842e94`), baseline translator
[`a8226cc`](https://github.com/ANRGUSC/antt2lean/commit/a8226ccf33b75f8d422d927c6a7514460afdd1bd)
and expanded translator
[`63441a7`](https://github.com/ANRGUSC/antt2lean/commit/63441a7956e291e590da54ba826c7ae7dd1e9cd7).
Later workflow and CLI improvements are not included in these scores.

| Corpus and outcome | Baseline | Expanded |
| --- | ---: | ---: |
| Native export, accepted selected declarations | 1,118 / 3,654 | 1,550 / 3,654 |
| Native: definitions | 140 | 260 |
| Native: declared inductive/data blocks | 26 | 27 |
| Native: named structures | 10 | 17 |
| Native: emitted proof terms | 192 | 253 |
| Native: replacement Lean proofs | 750 | 993 |
| Native: unsupported before Lean | 2,280 | 1,627 |
| Native: rejected during Lean checking | 256 | 477 |
| Original core fixtures, accepted declarations | 394 / 1,544 | 638 / 1,544 |
| Core: definitions | 79 | 291 |
| Core: data blocks / named structures | 295 / 20 | 311 / 20 |
| Core: emitted proof terms / replacement proofs | 0 / 0 | 11 / 5 |
| Core: original point computation rules proved separately | not emitted | 507 / 536 |

All 432 new native and 244 new core acceptances are net gains: no
previously-accepted row was lost under the matched setup. The native output
uses the unchanged namespace isolation policy of the published baseline,
not dependency closure. Nine of 147 namespaces were complete versus zero.
The single checked native export has 9,270 total items including internal
ones; its local digest is
`3cbab34978e0d5b22a6fc4fefe2c9e2aa418d6eca3f4aab981913e656daf47d0`.
Its exporter build ID is
`src-48c675364280d9d3a7b1a46e9802bff3a4446467bff9c5cf0eb9d92c7d173ee8`.
The export header includes build identity and invocation paths, so fresh
rebuilds in another directory need not share this outer digest. The
original published CI independently reported the same baseline counts:
[baseline run](https://github.com/ANRGUSC/antt2lean/actions/runs/50577901029).

The core corpus comprises all 278 `*.core.antt` fixtures in upstream
`fixtures/accept/{eliminators,indexed-families,signatures,universe}`;
the core exporter had no failures. A mutually recursive block is one
source declaration row, with separate audit records for all its sorts,
its generated eliminators and its computation laws. The 507 laws do
not increase the 638 source-declaration numerator.

## Independent usability and scope checks

- A wheel built from the same scored revision installed in a fresh
  virtual environment outside the checkout. All six unchanged declarations
  from upstream `text.TextExamples` translated with `--no-reprove`;
  the emitted `Translated.lean` replayed independently. Three are emitted
  proof bodies with documented library interpretations; three are
  definitions that preserve prefix/suffix witnesses.
- A clean dependency-closed translation of original `native.Str.NatType`
  checked the real dependent pair and `NatStr` record without axioms.
  Requesting the entire `native.Str` prefix produced 15 accepted, 18
  unsupported/rejected selected rows. That smaller dependency-closure test
  is not mixed into the native corpus totals.
- Both AnTT kernels admitted the original mutual Tree/Forest, interleaved
  constructor, dependent Sigma and equality-like path examples used by
  the targeted tests. Lean replay rejects a changed expected result and
  deliberately does not treat the variable-dimensional/coercion controls
  as ordinary equality proofs.
- The direct-source example `examples/PacketLabel.antt` checks a real
  UTF-8 byte count through the installed command's source interface and
  has no axioms in Lean. It is a demonstration, not a corpus item.

## Why this does not establish full AnTT coverage

Native-library set-level substitutions are recorded, not silently treated
as a theorem relating all source and target semantics. A reproof checks the
emitted statement but cannot certify its fidelity to the source. Native
executability of every translation is not claimed; generated ordinary
recursors currently use Lean's kernel reduction. General higher inductives,
univalence, dimension-dependent coercion/composition and higher-dimensional
normalization remain open. The CLI reports unsupported and rejected
items explicitly rather than treating a successful partial run as complete.

Reproduce the per-declaration and per-feature ledgers with the commands
in the [README](../README.md). For a strict comparison, make a second
checkout of the baseline and reuse exactly the same stored native export
and pinned Lean executable.


## Additional original compiler and deep-input checks

Re-run the actual upstream Rattle compiler's list-case library:

```sh
RATTLE=/path/to/pinned/rattle
"$RATTLE/antt/target/release/antt-export" --natives -o rattle-lists.bin "$RATTLE/rattle/compiler/base/lists/src"
python -m antt2lean rattle-lists.bin --prefix RattleLists.Cases. \
    --with-dependencies --no-reprove --partial --out build/rattle-cases
lean build/rattle-cases/Translated.lean
```

On the very same 7,980-item export and dependency selection, the original
translator accepted 9 of 15 requested declarations, five through
synthesized reproof. The broadened translator accepted 11 of 15 with
synthesis disabled (7 definitions, 4 emitted proof terms). In particular
the actual source bodies of `same_some` and `same_found` now translate via
the generic pointwise congruence rule. The four remaining requests are
reported rather than replaced: they depend on the source arithmetic
certificate layer, a genuine cross-endpoint coercion, or a lemma that
does. This checks source-library interoperability, not deployed firmware.

The broad upstream sweep uncovered a real parser stack-limit failure in
`AClosureOverHundredsOfVariablesKeepsEachTwin.core.antt`. The iterative
reader and flat binder emission now decode all 88 original declarations.
Lean accepts 87; the remaining lemma is reported as an unsupported
interval term, rather than dropping the entire fixture from measurement.

## Preserving the source split between parameters and indices

The point-rule failures in the first core scan exposed a translation
rather than a source proof problem: Lean was automatically promoting
some uniform indices to parameters. Such a recursor cannot accept AnTT's
original general motive. Disabling that promotion preserves the source
partition. A targeted rerun of every one of the 29 failed original rule
rows recovered 27 kernel proofs; the two remaining cases depend on
datatype translations that still fail (a phantom level and a very large
universe). This targeted result is separate from the 507/536 frozen
whole-corpus statistic above.

## Frozen native follow-up and a recovered proof dependency regression

The larger follow-up is pinned to Git tree
`9b595954e954ede6668975edec23fba2b03e31c9`. The same 3,654 declarations
match by name and source declaration digest against the 1,118-acceptance
baseline. Lean accepted 1,587 on that snapshot: 987 synthesized reproofs,
265 translated proof terms, 291 definitions, 27 inductive groups, and
17 records. That is 471 new acceptances and two prior acceptances lost
in that particular frozen run. These are separate classifications, not
a full-language coverage percentage or a semantic preservation theorem.

The two losses, `std.Nat.mod-suc` and `std.Nat.mul-add-div_right`,
both occur when a source proof body references a theorem that takes a
later replay pass to establish. Once the dependency's replacement proof
has passed Lean, the translator now gives the original dependent body
one further attempt, without discarding other accepted rows. Both
original source proofs replay on the same stored export in a focused
`--prefix std.Nat` rerun. The 1,587 figure remains the unadjusted
result of the identified snapshot, not a count extrapolated from the
focused rerun.


## All original upstream accepted core fixtures

A separate stress sweep used the original pinned exporter for all 1,116
fixtures, with no source export failures on either revision. On translator
tree `cae00eaba684df01bc6f0d09492aaa79bc435489`, 5,168 rows match the
baseline by fixture, declaration name and source digest. Accepted rows
rose from 1,198 to 1,905, with 707 gains and no losses on those matched
rows. Lean also accepted 1,299 of 1,341 separately emitted original point
computation rules. These rules do not increase the declaration totals.

The shared comparison has two explicit exclusions. The baseline and
that intermediate tree could not decode the deep closure fixture; it now
has 87 accepted rows out of 88 (one unsupported interval). The
intermediate tree also overflowed Lean's default worker stack on the
original dependent-twin fixture (baseline 7 of 13). A focused replay of
the updated translator accepts all 13 on an explicitly bounded 32 MiB
Lean worker stack. Both original stress fixtures also pass the two AnTT
checker kernels; no source or theorem was edited. Replay a generated
large Lean file with `lean -s 32768 Translated.lean` if the default worker
stack does not suffice.

### Full native rerun after proof recovery

The full census on translator commit
[`f23e9b5d`](https://github.com/ANRGUSC/antt2lean/commit/f23e9b5dab5c26fe3618ad651a6ce8bc12c028eb)
completed. All 3,654 names and source declaration digests match the
baseline. **1,589 accepted** (471 newly accepted, zero prior acceptances
lost): 291 definitions, 27 datatype groups, 17 records, 267 emitted
proof terms, and 987 checked reproofs. The other 2,065 declarations
comprise 1,581 unsupported entries and 484 Lean rejections. These are
results for the exact native corpus under its namespace isolation policy,
not a claim about the fraction of AnTT language features supported.
