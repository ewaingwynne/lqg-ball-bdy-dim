# M0 survey S-A — base API map for GFF and metric tools (read-only)

Project: Lean formalization of E. Gwynne, *The dimension of the boundary of an LQG metric ball*
(arXiv:1909.08588), in `~/lqg-ball-bdy-dim`. Read `CLAUDE.md` and `PLAN.md` first (§2, §3, §5, §6).
Paper: `source/arxiv-src/lqg-ball-bdy-final.tex` (PDF numbering in `source/paper.txt`). Cited inputs in
`source/secondary/` (DFGPS 1905.00380, MS17 1302.4738, GMS19 1807.07511, DMS14 1409.7055, DS11 0808.1560).

Dependencies (read-only, already compiled — do not rebuild): `.lake/packages/lean-formalizations`
(leobon12 @ d9e0f7d; libraries `LQGMetric/`, `QuantumZipper/`, `MatedCRTHarmonic/`, `LQGDimension/`,
`GaussianLQG/`, `BrownianMotion/`, `MathFin/`, …) and `.lake/packages/lqg-metric-kpz` (our KPZ formalization;
survey S-B covers it, you need not).

**Prior work to reuse, not redo:** `~/lqg-metric-kpz/review/M0-survey-base-api.md` already maps the
statement layer (DistC, circleAvg, IsWholePlaneGFF, IsNormalizedWPGFF, IsStrongLQGMetric, xiGamma, dGamma,
Q, theorem12_proved), parameter facts, strong ⇒ weak, and the unconditional DFGPS chain (Prop 3.1, 3.9,
3.10, Lemma 3.19, 3.21, DFGPSScaling, Prop 3.18). Read it; cite it; only re-verify what this paper needs in
a new form. Focus on the NEW needs below.

You may run read-only Lean probes in `.lake/probes/` (e.g. `#check`, `#print axioms`) with
`lake env lean .lake/probes/X.lean` (env: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`).
Delete probes after use.

## Goal

Write `review/M0-survey-base-api.md`: for each item, FOUND / PARTIAL / MISSING with fully qualified name,
file:line, verbatim signature, and whether it is **unconditional** (if a theorem takes open `Prop`-node
hypotheses, exhibit the named terms discharging them, or say it is conditional). One line on how our paper
would use it (cite the paper's lemma number). End with a ranked list of gaps we must build.

## Items

G1. Whole-plane Markov property (paper Lemma A.1 = [GMS19 Lemma 2.2]): general open V (not only V disjoint
    from ∂𝔻; base has `MarkovFinal.lmLem2_1`). Also: is there a zero-boundary GFF on a domain V as an
    object (`QuantumZipper`?) and is the zero-boundary part identified with it in law?
G2. Absolute continuity / Cameron–Martin (paper Lemma A.2 = [MS17 Prop 2.9]): laws of h and h + f mutually
    absolutely continuous with RN derivative exp((h,f)_∇ − ½(f,f)_∇), for which class of f (smooth
    compactly supported? continuous with finite Dirichlet energy, mean zero on ∂𝔻?). Also the
    zero-boundary-GFF version, and restriction to a sub-domain (law of h|_{B_s(0)} vs (h̊ + f)|_{B_s(0)},
    paper Lemmas 6.4–6.5).
G3. Radial/lateral decomposition (paper Lemma 6.7, [DMS14 Lemma 4.9]): h_{|·|}(0) and h − h_{|·|}(0)
    independent; t ↦ h_{e^{-t}}(0) a standard Brownian motion; circle average process as BM in t for fixed z
    (any centre). Check quantum-cone / zipper libraries.
G4. σ-algebras of field restrictions: σ(h|_U) for open U, σ(h|_K) := ⋂_ε σ(h|_{B_ε(K)}) for closed K
    (`fieldSigmaClosed`?), "a.s. determined by h|_K", measurability of `restrictTo`, of D_h(·,·;V) w.r.t.
    σ(h|_V) (locality), and of circle averages. These are needed for paper Lemmas 4.3, 4.5, 4.6 and Thm 2.9
    condition 2.
G5. Harmonic functions: harmonic extension / Poisson kernel, sup and gradient bounds on sub-discs, harmonic
    part of the Markov decomposition as a continuous/harmonic function on V (paper Lemma 4.4: Jordan domain
    U ⊂ 𝔻, deterministic harmonic f).
G6. Gaussian tools: Borell–TIS (`Gaussian/SupTailField`), expected supremum bounds (Dudley/Fernique,
    [AT07 Thm 2.1.1]), Gaussian tails for circle averages, independence of increments of circle averages
    across disjoint annuli.
G7. Metric tools: Weyl scaling for non-constant continuous f (e^{ξf}·D_h = D_{h+f}) and monotonicity in f;
    D_h-geodesics between compact sets / points (existence: DFGPS Lemma 3.8, `SmallGammaGeodesics`);
    D_h(K₁,K₂) set distances, D_h(∂_in A, ∂_out A) across annuli; internal metrics on annuli; DFGPS
    Lemma 3.20 (internal diameter of squares, used for paper Lemmas 6.2–6.3); DFGPS Thm 1.7 / Prop 3.18
    (Hölder event 𝓗^ε of paper (2.20) with P → 1); "D_h induces the Euclidean topology"; scale/translation
    invariance of the law of D_h (Axiom IV coordinate change in the base's form).
G8. Anything in any leobon12 library about: metric balls / ball boundaries, metric thick points, Frostman
    measures from one- and two-point estimates ([MWW16 Prop 4.8]), essential suprema of random variables,
    conditional laws given h (regular conditional probability / kernels) used with an independent auxiliary
    uniform variable X (paper §2.1 and §5: P[· | h] with h + Xφ).

## Rules

Read-only except `review/M0-survey-base-api.md` (and transient probes in `.lake/probes/`). Hard rules
(verbatim in `briefs/_hard_rules.md`) apply. Do not spawn subagents. Use the full budget; do not stop early;
the file is a reference document, long is fine. Report when done: the path and a 20-line summary of the
most important findings and gaps.
