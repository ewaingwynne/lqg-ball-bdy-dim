## Hard rules (repeat verbatim in every worker brief; copy in `briefs/_hard_rules.md`)

1. Never edit a file under `LQGBallBdyDim/Frozen/`, `frozen-anchor-manifest.json`, `DEPGRAPH*.md`,
   `STATUS.md`, `ERRATA.md`, `PLAN.md`, `CLAUDE.md`, `PROVENANCE.md`, `lakefile.lean`, `lean-toolchain`,
   `lake-manifest.json`, or anything under `.lake/packages/`. If a frozen declaration looks wrong, stop
   and report.
2. No `sorry`, `admit`, `axiom`, `opaque` placeholders, `native_decide`, `implemented_by`, `@[extern]`,
   `unsafe`, or `set_option maxHeartbeats` (or any other heartbeat / recursion / debug override) anywhere
   in tracked files — never, not even for one command in a tracked file. Draft with `sorry` only in
   `.lake/probes/`. Unfinished work stays out of `LQGBallBdyDim/` or is reported as unfinished.
3. Never add a hypothesis to a source-facing statement to make a proof go through. A needed intermediate
   result is proved, not assumed. Conditional helpers get distinct names. A `Prop` package you define
   must come with a satisfiability (non-vacuity) lemma for the real objects.
4. Never import a frozen anchor that is in state `DRAFT_SORRY`, nor its provider module (see the
   manifest). Consume only sealed anchors, your own files, the dependencies (base, KPZ), and Mathlib.
5. Plain Lean files (no `module` header). Start with imports, then a module docstring `/-! … -/`.
   `autoImplicit` and `relaxedAutoImplicit` are off project-wide.
6. At most 1500 lines per file. Split larger files.
7. Do not run `lake clean`, delete anything under `.lake/` except your own probes, or modify Mathlib or
   the dependency.
8. Do not commit; the orchestrator commits. Do not touch files you were not given.
9. Scratch and probe files go in `.lake/probes/` and are deleted after use.
10. Report exactly: files changed, approach, the exact commands run and their output, `#print axioms`
    for every new public theorem, and anything unproved or uncertain.
11. Do not spawn subagents.
12. Before defining a new global name, check it is not already used in this project or the imported
    dependency modules (duplicate names across modules block joint imports). Put new declarations in
    the `LQGBallBdyDim` namespace.
13. Objects defined in the base statement layer (`LQGMetric/Statement/`) or the KPZ frozen definitions
    (`LQGMetricKPZ.dimQ`, `LQGMetricKPZ.thickPts`) are reused, never redefined.
    Base theorems may be used only if they are unconditional (no `Prop`-node hypotheses left open) or
    their open hypotheses are discharged by named base theorems; report which.

Gate note: no line of a tracked file may begin with the lowercase word `axiom`, `unsafe` or `opaque`,
even inside a docstring — `tools/check.sh` greps `^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]`.
