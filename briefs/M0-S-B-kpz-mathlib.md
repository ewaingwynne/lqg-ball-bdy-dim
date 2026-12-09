# M0 survey S-B — KPZ formalization, Mathlib and other reusable code (read-only)

Project: Lean formalization of E. Gwynne, *The dimension of the boundary of an LQG metric ball*
(arXiv:1909.08588), in `~/lqg-ball-bdy-dim`. Read `CLAUDE.md` and `PLAN.md` first (§2, §3, §5, §6).
Paper: `source/arxiv-src/lqg-ball-bdy-final.tex` (PDF numbering in `source/paper.txt`).

Dependencies (read-only, compiled — do not rebuild): `.lake/packages/lqg-metric-kpz` (our formalization of
Gwynne–Pfeffer *KPZ formulas for the LQG metric*, arXiv:1905.11790, namespace `LQGMetricKPZ`; read its
`RESULTS.md`, `DEPGRAPH.md`, `ERRATA.md` for orientation), `.lake/packages/lean-formalizations` (leobon12
base), `.lake/packages/mathlib` (Mathlib a4c8ef0a). Survey S-A covers the base's GFF/metric API; you cover
KPZ, Mathlib and generic tools.

You may run read-only Lean probes in `.lake/probes/` with `lake env lean .lake/probes/X.lean`
(env: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`). Delete probes after use.

## Goal

Write `review/M0-survey-kpz-mathlib.md`: for each item, FOUND / PARTIAL / MISSING with fully qualified name,
file:line, verbatim signature (for KPZ: sealed anchor vs internal lemma, and its exact hypotheses), and one
line on how our paper would use it (cite the paper's lemma number). End with a ranked list of gaps.

## Items

K1. KPZ frozen definitions and anchors: `dimQ`, `thickPts`, `DFGPS.IsCircleAvgVersion`,
    `exists_circleAvgVersion`, `hypotheses_satisfiable`, `thm_1_3`, `prop_2_5` (our quantum lower bound,
    [GP19b Prop 2.5]), `remark_1_9`, and the dimH/ball-content agreement (AUTO-2/AUTO-19 there).
K2. KPZ internals usable for our §2: Lemma 2.1 (thick blocks / countable stability — template for our
    Lemma 2.8 with metric thick points), Lemma 2.4 / Lemma 3.1 (moments of D_h-diameters of B_ε(z) from DFGPS
    Prop 3.9, with circle-average normalization), Lemma 2.7 (DFGPS Prop 3.1), Thm 1.5 upper bound (covering
    + Markov + Borel–Cantelli pattern), Weyl/normalization reductions, the a.s. dim^γ ≤ d_γ bound.
K3. KPZ internals usable for our lower bound §5.3: Frostman for Borel sets, energy method
    (`ofReal_le_dimH_of_energy_lt_top`, = [MP10 Thm 4.27]), HMP perfect points, one/two-point estimates,
    weak limits of random measures with energy bounds (`T2-energy-weak-limit` / `Internal/Thick/`), 0–1 law
    machinery, circle-average modulus ([GHM15 Lemma 3.13/3.15] ≈ [HMP10 Prop 2.1]). Describe the exact
    interface a "one-point + two-point estimate ⇒ positive-probability Frostman measure ⇒ dim ≥ Δ" argument
    would need, and whether KPZ already has it in reusable generality (the analogue of [MWW16 Prop 4.8]).
K4. Mathlib for §2.1 and §5: absolutely continuous / locally Lipschitz functions on ℝ and a.e.
    derivatives, monotone functions and their derivatives, change of variables / pushforward density bounds
    (P[θ(X) ∈ I] ≤ |I| / inf θ′ for X uniform on [0,R]), Lebesgue differentiation; conditional
    probability given a σ-algebra / given h with an independent variable (Fubini on product spaces,
    `condexp`, `Kernel`), mutual absolute continuity and `rnDeriv` bounds transferring probability bounds.
K5. Mathlib for the dimension statements: `dimH`, `frontier`, `essSup` / `limsup` of measurable functions,
    outer measure of non-measurable sets, `Real.log` limits (for metric thick points
    log diam / log ε → c), `Metric.diam` / iSup of a continuous function over balls.
K6. Other leobon12 libraries (`LQGDimension`, `SmallGammaGeodesics` in `LQGMetric`, `GaussianLQG`, …):
    anything on geodesics, metric balls and their boundaries, θ(x) = D_{h+xφ}(K₁,K₂) type monotonicity, or
    Frostman/energy arguments.

## Rules

Read-only except `review/M0-survey-kpz-mathlib.md` (and transient probes in `.lake/probes/`). Hard rules
(verbatim in `briefs/_hard_rules.md`) apply. Do not spawn subagents. Use the full budget; do not stop early;
long is fine. Report when done: the path and a 20-line summary of the most important findings and gaps.
