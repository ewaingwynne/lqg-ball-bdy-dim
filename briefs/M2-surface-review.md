# M2 statement-surface review (fresh reviewer, refute-first)

Project `~/lqg-ball-bdy-dim`: Lean formalization of Gwynne, *The dimension of the boundary of an LQG metric
ball* (arXiv:1909.08588). Read `CLAUDE.md`, `PLAN.md` §5, `ERRATA.md` (rulings R1–R4) and the source audits
`review/source-audit/S1.md` (§1–2, Thm 2.9 transcription; especially S1-05/06/10/13b/30–38/41), `S3.md`
(§5; R2 measurable lower-bound event). Source: `source/arxiv-src/lqg-ball-bdy-final.tex` (authoritative)
and `source/paper.txt` (PDF numbering). Dependency definitions: base statement layer
`.lake/packages/lean-formalizations/LQGMetric/Statement/*.lean`, `LQGMetric/Blueprint/M2Defs.lean`
(`fieldSigmaClosed`, `AEEventIn`), KPZ `.lake/packages/lqg-metric-kpz/LQGMetricKPZ/Frozen/Defs/*.lean`
(`dimQ`, `thickPts`) and `DFGPS.IsCircleAvgVersion` (grep the base).

Candidate surface (UNTRACKED probe, do not edit): `.lake/probes/surface/Surface.lean` — 5 definitions
(`ballBdy`, `supDistBall`, `metricThickPts`, `esssupP`, `genBdySet`) and 25 theorems with `sorry` bodies.
It elaborates: `lake env lean .lake/probes/surface/Surface.lean`
(env `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`).

## Task

For EVERY declaration, compare the exact Lean command directly with the source (give `tex:Lx` locators)
and the rulings, and try to refute it:
- definitions: does the body mean the source object on its whole carrier (no junk branches that matter;
  e.g. `⨆` in ℝ of a bounded/unbounded family, `Real.log` of 0 or negative, `frontier` vs the paper's ∂,
  `esssupP` vs (1.4) with an outer measure and ℝ≥0∞ values, `ratPt`/rational parameters in 𝒴_s)?
  Prove or refute the side facts the semantics relies on (e.g. supDistBall is finite and positive for
  ε > 0 because D is continuous and ball closures compact).
- theorems: every explicit/implicit/instance binder classified as source premise, standing setting
  (whole-plane GFF normalized h₁(0) = 0, γ ∈ (0,2), strong LQG metric), typing data, or ruling. Reject any
  extra premise. Check quantifier order (s, α fixed before ∀ᵐ; Thm 2.9 rate dependencies), constants,
  intervals (open/closed), formulas (re-derive from the TeX), the R2 companions (are they exactly what
  R2 says?), R3 (√(8/3)), R4 (Thm 2.9: compare with S1's transcription and its Q items S1-32/33/34;
  `thm_2_9_full` uses an α-UNIFORM rate (a strengthened hypothesis, to be put to the author), `thm_2_9_alpha`
  states ∀ α, ∀ᵐ ω (the paper says "a.s. for each α")), the re-export `thm_1_5` vs Thm 1.5 and the base,
  and the non-vacuity theorems (are they meaningful, not trivially true for a wrong reason?).
- check that the T^α anchors quantifying over every circle-average version `H` follow the KPZ convention
  (KPZ AUTO-3) and that nothing weaker than the source is stated without being flagged.
- note missing results: is every numbered theorem of the paper (and the √(8/3) values) represented?

Output `review/M2-surface-review-<A|B>.md` (your letter is given in the launch message): per declaration
ACCEPT / ACCEPT-WITH-NOTE / REJECT with reasons and exact proposed Lean replacements for rejections;
then a list of items that need an AUTHOR ruling versus items the orchestrator can fix.

Rules: read-only except your report and transient probes in `.lake/probes/review-<letter>/` (delete them
after use). Hard rules in `briefs/_hard_rules.md` apply. Do not spawn subagents. Use the full budget.
Reply with the path and a 15-line summary.
