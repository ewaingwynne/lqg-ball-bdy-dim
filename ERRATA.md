# Errata, author rulings (R-n) and orchestrator decisions (AUTO-n)

AUTO decisions are logged here with a retroactive veto for the author. Rulings R-n record the author's
answers to approval packets.

## Author rulings

Answered 2026-12-09 (one question set, PLAN.md §11); the author took every recommended default.

- R1 (Q1): the KPZ formalization `ewaingwynne/lqg-metric-kpz` @ `608463d` is a Lake git dependency; its
  build artifacts are hard-linked from `~/lqg-metric-kpz/.lake`, which stays at that commit, uncleaned.
- R2 (Q2): esssup is the literal (1.4) with `P` as outer measure (frozen definition), plus companion
  anchors: a.s. dim ≤ c, and for every Δ < c a measurable event of positive probability on which dim ≥ Δ.
- R3 (Q3): the γ = √(8/3) values are conditional statements, hypothesis `dGamma (√(8/3)) = 4`, under
  distinct names.
- R4 (Q4): Thm 2.9 is in scope, o(1) clauses as explicit rate functions with the stated dependencies.

Statement packet `review/approvals/M1-M2.md` (commit e71f637), answered 2026-12-09, all recommended options:

- R5 (D3): the statement surface (5 definitions, 26 theorems) is approved as drafted and frozen. The only
  byte change from the packet is one blank line inserted between `hypotheses_satisfiable` and
  `thm_1_1_euclid` (formatting, needed by the freeze tool's paragraph splitter).
- R6 (D1): Thm 2.9 (2.43) is stated "for each α, almost surely" (`thm_2_9_alpha`).
- R7 (D2): Thm 2.9 (2.44) is stated with the o_ζ(1) rate uniform in α (`thm_2_9_full`, strengthened
  hypothesis); (2.43) keeps the paper's α-dependent rate.

## AUTO decisions

- AUTO-1 (2026-12-09): non-module project, base pins `v4.34.0-rc2` / Mathlib `a4c8ef0a` (the base and the
  KPZ formalization are not modular; same as the KPZ campaign).

- AUTO-2 (2026-12-09): T^α is KPZ `thickPts` of a continuous circle-average version `H`
  (`DFGPS.IsCircleAvgVersion`), anchors quantify over every such `H` (follows KPZ AUTO-3).
- AUTO-3 (2026-12-09): the scale sequence of §4 is shifted to ε₀ = 1/3, ε_j = 1/(100 (j+18)!) (S2-F1: with
  ε_j = 1/(100 j!) the annuli of E_{z,j} are empty or too thin for j ≤ 18). Internal definition only.
- AUTO-4 (2026-12-09): condition 6 of E_{z,j} is weakened by the factor exp(ξ A (log(ε_{j−1}/ε_j))^{3/4}) (repair
  R-a of S2-F2: the proof of Prop 4.8 does not give condition 6 as printed); absorbed in Lemma 4.15 and §5.
  Internal definition only.
- AUTO-5 (2026-12-09): Lemma 2.5 is proved with near-minimizing paths and weighted lengths instead of
  geodesics (S1-20); the region A is a round closed annulus.
- AUTO-6 (2026-12-09): the Hölder event 𝓗^ε (PDF (2.23)) is read in sup form over B_ε(z), z ∈ V (S1-25: empty
  as printed since D_h(u,u) = 0).
- AUTO-7 (2026-12-09): Lemma 6.1's shift is ξ⁻¹ log(δ/C²) φ with the bump φ (S4-01: as printed a constant,
  laws mutually singular); φ supported away from ∂𝔻 (S4-02).
- AUTO-8 (2026-12-09): Prop 5.20's reduction to large s uses h + ξ⁻¹ log(2S/s) (S3: sign error); the
  two-point estimates are stated for m ≥ 5 with 𝒵_n ⊂ B_{ε_6}(z₀) (S3, Lemma 5.13 disjointness).

- AUTO-9 (2026-12-09, M3 global graph review, `graph/reviews/global.review.md` §5): the four questions the global
  reviewer left open are settled by existing rulings or dependency results. (1) d_γ > 2 (`ext:dg-dgamma-gt-two`) stays a
  dependency input: it is proved unconditionally in the KPZ dependency (`LQGMetricKPZ.Internal.Cor.two_lt_dGamma`,
  `Internal/Cor/Params.lean:31`), so no surface hypothesis is needed. (2) The measurable positive-probability event of the
  `_lower` companions is the approved surface (R2, R5); supplying it is a proof obligation (`thm:1.2#proof-lower-event`).
  (3) R7's α-uniform rate is a hypothesis of `thm_2_9_full`; using it at the grid points in the re-run of Prop 2.10 is a
  proof step under that hypothesis, not a new assumption. (4) The literal geodesic route `lem:2.5#route-paper` stays as a
  `KIND: route` alternative beside the adopted AUTO-5 route (one route suffices; the Lean proof follows AUTO-5).
- AUTO-10 (2026-12-09, M3): after the slice-A review the combined assemblies `thm:1.1#proof-upper`, `thm:1.2#proof-upper`,
  `thm:1.1#proof-lower`, `thm:1.2#proof-lower` (pure conjunctions) were removed; the roots consume the Euclidean /
  quantum sub-assemblies (departure from the assembly list of `graph/EXTRACTION_SPEC.md` §9; checked by the global review).

## Source errata

Full lists with locators: `review/source-audit/S1.md`–`S4.md` (S1: 42 findings, S2: 39, S3: 26, S4: 32).
Repairs that change no source statement are applied in the proofs and logged above or in the audits.

- Bibliography: [MWW16] is arXiv:1401.0217 (not 1401.0218); [DS11] is arXiv:0808.1560 (not 1206.0212).
  Pinned sources use the correct IDs.
