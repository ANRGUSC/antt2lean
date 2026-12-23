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
