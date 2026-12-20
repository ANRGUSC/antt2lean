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
records the Lean kernel's axiom audit, rejects unsupported declarations by
default, and distinguishes source proof terms from proofs rebuilt by Lean.
Use `--partial` to explicitly accept a checked subset and inspect rejected rows.

Ordinary single-family recursive and indexed inductives can supply a Lean
eliminator. Its signature is rendered from the actual exported eliminator
interface; the adapter reconciles different method argument orders. Lean
checks the wrapper against that signature. Such wrappers and definitions
depending on them are kernel-reducible but currently not native-executable.
This is not an interpretation of higher-inductive constructors or univalence.
