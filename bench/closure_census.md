# One original-only replay of the native export

Run `python3 -m bench.closure_census native.bin build/joint` on the same
pinned export used for the namespace census. This asks about all 3,654
public-facing names at once. The union of their transitive dependencies
contains 9,010 declarations including the targets. The census excludes
names containing `@` only from the targets. It retains private helpers,
symbol interfaces and unfoldings in dependency order.

The isolated namespace study permits replacement proofs and measures
how much can be checked in each namespace on its own. The joint study
disables those proofs, requests original terms at every node and rechecks
the surviving translations together. The two studies have different
acceptance criteria. Never subtract the scores to count regressions.

- `summary.json` records the input and Lean file digests and totals.
- `rows.json` records each status, source message digests, interpretation
  labels, audits and Lean or translation diagnostics.
- `targets.json` gives the graph results and a shortest dependency path
  from each unclosed target to a failure whose own dependencies passed.
  Ties follow export order. A path with one entry identifies a problem
  in the requested declaration itself.
- `blockers.json` gives the corresponding first diagnostics. A single
  witness does not enumerate every reason a declaration could fail.
- `Translated.lean` contains the surviving declarations and their audits.
  Recompile it with the pinned Lean version.

Accepted means the selected body and its emitted auxiliaries passed the
empty-axiom checks. Closed adds the same requirement for every recorded
dependency. Strict excludes recorded interpretations throughout the
closure. This census does not award credit for seal metadata. The smaller
[seal experiments](seal_closure.md) count and justify those permissions
separately.
