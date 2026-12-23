# Campaign 5: compositional interpretation of a small contract language

A new, dependency-closed AnTT core program defines explicit Boolean truth,
unbounded atom identifiers, finite propositional clauses and their evaluator.
It includes a Type-valued proof of conjunction idempotence. The existing
translator checks the source with both AnTT kernels, exports the declarations,
and reconstructs their original definitions without replacements or named
interpretations. The checked computation laws remain in the report.

The separate Lean file adds:

* `eval_reflects`, for all formulas and all atom valuations; it proves the
  original evaluator agrees with a structural logical interpretation under
  atom correspondence, rather than assuming connective correctness;
* `source_and_self`, consuming the original exported source witness;
* `transport_contract`, composing this reflection with an actual source
  proof and independently supplied execution equality on the input domain;
* a concrete arithmetic example, and wrong connective/atom controls.

Run with the pinned Lean version and upstream AnTT checkout built as in the
main repository CI, from the checkout root:

```sh
export ANTT_ROOT=/path/to/rattle/antt
PYTHONPATH=. python3 campaign5/contract-bridge/replay.py --out build/contract-bridge
```

The runner also changes conjunction to disjunction in the source evaluator.
Both AnTT kernels must accept the changed source and Lean must accept the
original-closure translation, but the independent intended reflection
theorem must then fail. A syntax error or a tool failure is not sufficient.

This bridges a **new explicit fragment**; atoms can represent arithmetic tests
on scalar arguments/results with an independent proof of correspondence.
It does not yet parse arbitrary existing Rattle header exports into this
fragment, prove native word operations correct, prove any Rust/RV32 compiler,
or handle failures or partial machine execution. The execution correspondence
is a named, separate obligation for the binary certification workstream.
In particular, the generic transport theorem does not establish that the
source program is valid on any input without a source proof and established
atomic interpretation. A complete downstream pipeline must bind the actual
source and machine certificates, not merely retype their intended predicates.

The evidence records source/Lean digests, original declaration digests,
kernel/axiom audits and the specific failed mutation. One theorem is reusable
across unbounded formula depth and arbitrary atom valuation functions, not a
claim about the coverage of the full AnTT language.

Cross-repository campaign tracker: ANRGUSC/rattle2rust#6.

## Cross-repository linked-image consumer

The second CI job pins Rattle2Rust at
`3e0faf1930da2b0e3fcac2c6fad59b8b5b0ee66a`, downloads only the accepted
source replay from the first job in the same workflow, and checks the generated
proof together with the machine validator under Lean 4.37.1. It compiles the
canonical `equal_sub` Rattle program through the pinned Rattle2Rust translator,
passes 64 QEMU cases on its admissible diagonal and checks the full installed
ELF bytes with `validateElf`. The universal theorem `actual_equal_sub_contract`
concludes that on every equal pair of 32-bit inputs the modeled linked image
returns zero. It uses the original-source Boolean clause evaluator and
the source conjunction witness, the specific source-domain/result atom
interpretation, the Rattle2Rust source contract theorem, and the separately
proved machine validator. The fixed original Rattle header text is checked
with `actual_source_recognized`. The mapping of those exact header clauses
to the selected equality atoms is explicit, not a proof about arbitrary
Rattle header elaboration. The AnTT source here is the new clause language,
not a purported whole-crate exported proof-bearing Rattle MIR.
