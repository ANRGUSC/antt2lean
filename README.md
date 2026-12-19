# antt2lean

Experimental AnTT → Lean 4 interoperability. The input is a checked
[AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt)
export. Working from resolved kernel names and de Bruijn indices keeps
notation, implicit arguments and shadowing out of the translation.

We distinguish decoded declarations, translated types, executable definitions,
and theorems proved in Lean. A Lean proof certifies its emitted statement.
The interpretation of AnTT in Lean remains a separate proof obligation.
Unsupported cubical constructions must stay visible in coverage reports.
