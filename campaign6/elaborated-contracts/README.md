# Campaign 6: bind actual compiler headers to the Lean scalar bridge

Campaign 5 demonstrated a reusable reflection theorem over a standalone AnTT
clause evaluator. This campaign targets the 14 original scalar Rattle declarations
from the existing pinned Rattle2Rust contract study, including mixed Bool/Nat
arguments, arithmetic, comparisons, conjunction, equivalence and conditionals.

## Exact evidence chain

1. Recover the original Rattle declarations and crate attributes from pinned Git
   objects, with the existing Rattle2Rust grammar, source and cohort checks.
2. Build the pinned compiler's real description-builder methods and the unmodified
   AnTT façade via Rattle2Rust's isolated header host. Add a separate scalar
   library to that host. For every declaration, prove that the actual generated
   `Requires` and `Ensures` fields are equivalent to the corresponding scalar
   predicate, for arbitrary ownership-model arguments (and candidate results),
   context, regions and call. Check all statements with both AnTT kernels;
   match every generated header’s interface/body hashes to the exact original
   header identities archived with the pinned Rattle2Rust contract certificates.
3. Independently export the scalar library via `antt-export`. Match its named item
   interface/body hashes, and the export's reachable dependencies, to the
   fresh compiler-host kernel audit. Reject mismatches and unchecked dependencies.
   A full native library export contains the pinned AnTT prelude’s built-in
   axioms; its full-session trust flag is therefore not clean. The evidence
   concerns the checked, assumption-free closure of the 28 predicate roots,
   not all unrelated declarations in the exported library.
   The pinned kernel's seven internal definitions are not printed by `antt-core`;
   they are fixed by the upstream revision, not by the export.
4. Translate only these matched scalar definitions through AnTT2Lean. Lean checks
   agreement with the portable evaluator for every typed input and candidate
   output; it does not trust the earlier handwritten equality-atom instantiations.
5. In the pinned RV2Lean certificates, compose each predicate equivalence
   with `portableCorrect` for all 14 archived RV32IM and RV32IMC machine-byte
   images. Boolean arguments retain their ABI validity conditions, results
   retain their machine bounds. The machine-code theorem quantifies over all
   admissible inputs and initial states and concludes the translated original
   scalar relation of the return value. This rechecks archived byte images,
   not an actual fresh ELF build or hardware execution.
6. Run negative controls: an altered compiler header must fail its fixed projection
   proof in a new cache; an independently valid altered scalar export must fail
   the content-identity gate, not a parser or compilation step.

The replay is intentionally fail-closed. This is a split proof over an isolated
scalar header fragment, using AnTT native extensions and AnTT2Lean's existing
Lean primitive interpretations. It is **not** whole-crate resolution, an
interpretation of all ownership/effects or a verified Rattle compiler. The export
is tied to the compiler-generated header by checked propositions; the full Rattle
header and ownership logic are not translated into Lean. The content-hash
comparison uses the pinned kernel's public API and export serializer, not a
kernel-authenticated signature.

## Replay

Check out the exact revisions in the workflow, build AnTT with its pinned
Rust nightly, and build `RV2Lean.Rules` from the pinned RV2Lean revision. Use Lean 4.37.1 (the existing Rattle2Rust proof version), rather than
the AnTT2Lean repository's default Lean 4.19.0 for the standalone bridge.

```sh
PYTHONPATH=. python3 -m unittest discover -s campaign6/elaborated-contracts
PYTHONPATH=. python3 campaign6/elaborated-contracts/replay.py \
  --upstream upstream --rattle2rust rattle2rust --rv2lean rv2lean --out build/elaborated-contracts
```

A fresh output directory is mandatory. The success marker is `report.json`;
inspect the raw host proof, kernel audit, exact export, generated Lean proof,
Lean diagnostics and negative controls in the artifact. No proof-count claim is
made until that complete replay succeeds.

## Local replay (2026-12-23)

The fresh local replay completed with 14 generated header identities matching
the original archive, 28 axiom-free direct AnTT header equivalences (both
kernels), 59 exactly matched exported items, 28 Lean predicate equivalences,
28 machine compositions (14 RV32IM and 14 RV32IMC) and both negative controls.
The Lean audit found only the ordinary `propext`, `Classical.choice` and
`Quot.sound` dependencies. See the actual [audit excerpts](evidence/local-audit.txt)
and [replay report](evidence/local-replay.json) for named statements, exact item
content hashes, raw transcript digests, source pins and theorem audits. These
are local observations; CI independently reruns the complete pipeline.
