# Campaign 7: original compiler-elaborated contracts for an annotated RV32 clamp

This is the AnTT header stage of one practical application: a power-setpoint
clamp with a positive ceiling, `clamp(x, limit) = min(x, limit)`. The single
[exact source fixture](https://github.com/ANRGUSC/rattle2rust/blob/b99002b8525b6c083ae1e30391d05e4adfd16f63/frontends/campaign7-clamp/clamp.rt)
is shared with the compiler-MIR and fresh-linked-ELF workstreams. We do not copy
or manually rewrite the contract or body here. Its complete source SHA-256 is
`92ee72bfcb6f537005da025cbf5459c2b73e7549d8a28afc2f775a1572c2cc49`.

The actual Rattle clauses are:

```text
requires { 0 < limit }
ensures { (result ≤ limit) × (((result ≡ x) ↔ (x ≤ limit)) × ((result ≡ limit) ↔ (limit ≤ x))) }
```

1. Recover the exact signature, attributes and contract clauses from the
   pinned bytes. The existing Rattle2Rust grammar is used for the *header only*,
   with a typed dummy body; the true source body (including early return) is
   interpreted independently by the compiler-MIR workstream, **not this parser**.
2. Execute the pinned Rattle compiler's actual description-builder methods with
   its unmodified AnTT façade in the isolated scalar-header host. Prove its real
   `Requires` and `Ensures` fields are equivalent to the projected scalar
   predicates for arbitrary context, regions, call, ownership-model arguments
   and candidate output, and explicitly for packed two-word arguments in source
   order. Prove u32/u32 signature and total/never-panic *declared header effects*.
3. Replay all six named header proofs in both AnTT kernels, then match interface
   and body hashes for the exact scalar export and all reachable dependencies.
   The complete native library may contain unrelated built-in axioms; the
   selected predicate closure is checked and assumption-free.
4. Translate the matched predicates into Lean, prove agreement with the portable
   evaluator, and prove a stronger exact characterization of the *original*
   relation for all natural arguments and candidate outputs:

   ```lean
   CompilerElaborated.post_characterizes (v x limit : Nat) :
     CompilerElaborated.post v x limit ↔ v = (if x < limit then x else limit)
   ```

5. Emit `HeaderContracts.lean` and a kernel-checked `HeaderContracts.olean`
   that the integration proof imports. Strict source SHA and separately
   recorded upstream MIR digest/function ID allow the integration replay to
   check both sides refer to the same source fixture and unique selected body.
   The AnTT isolated host's header does not itself encode a MIR item ID.
6. Negative controls change the actual compiler-host precondition while keeping
   the exported projection fixed, and separately elaborate a changed but valid
   scalar relation that must fail the content-hash gate.

## Replay and integration interface

With the pinned source checkout, the pinned Rattle2Rust helper checkout and the
pinned upstream Rattle checkout (AnTT built using its nightly toolchain):

```sh
PYTHONPATH=. python3 campaign7/annotated-clamp/replay.py \
  --source clamp-source/frontends/campaign7-clamp/clamp.rt \
  --upstream upstream --rattle2rust rattle2rust --out build/annotated-clamp
```

Use Lean 4.37.1. The fresh output includes `HeaderContracts.lean`, its importable
module, `report.json` on full success, the original bytes, exact extracted
header, actual AnTT proof text, both-kernel audit, scalar binary export, Lean
axiom audits and negative controls. The integration proof can import
`HeaderContracts` and refer to `CompilerElaborated.pre`, `.post`, `.pre_iff`,
`.post_iff`, `.post_characterizes`, `.clamp_spec`, and the exact source digest,
expected MIR digest and expected function ID. The portable evaluator
correspondences `Bridge.clamp_domain_agrees` and `Bridge.clamp_relation_agrees`
are included in the same checked module.

Scope: this stage proves actual compiler-builder-elaborated scalar header
predicates, **not** whole-crate header resolution or source-to-MIR compiler
correctness, memory safety, execution or the behavior of the Rust compiler.
AnTT native extensions, the pinned export reader/serializer, primitive
interpretations, header input reconstruction and exact metadata binding remain
part of the evidence/trust boundary. The linked machine code is certified in
the separate MIR/ELF integration stage. No physical hardware is used.

## Local result (2026-12-23)

The fresh replay passed six dual-kernel compiler-header statements, seven
exact hash-bound scalar dependency items, two Lean predicate equivalences,
four original-clause laws and both semantic negative controls. The direct
`pre_iff` and `post_iff` theorems are axiom-free; `post_characterizes` and
`clamp_spec` use only the standard Lean axioms. See the [local audit](evidence/local-audit.txt),
[exact replay report](evidence/local-replay.json), [original AnTT projection proofs](evidence/Elaborated.antt)
and [generated Lean module](evidence/HeaderContracts.lean). These are local
replay artifacts for review, not substitutes for the fresh CI or integrated
source/MIR/ELF replay.
