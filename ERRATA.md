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
- AUTO-11 (2026-12-09, M4): condition 3 of `E_{z,j}` (paper.txt:L1299) is re-routed from "a path in `A_{5ε_j,6ε_j}(z)`
  disconnecting its boundaries with `D_h`-length ≤ (1/100) `D_h(∂B_{4ε_j}(z), ∂B_{5ε_j}(z))`" to the internal-diameter form
  `Blueprint.internalDiam (D_h) (∂B_{11ε_j/2}(z)) (A_{5ε_j,6ε_j}(z)) ≤ (1/100) D_h(∂B_{4ε_j}(z), ∂B_{5ε_j}(z))`.
  Reason: the printed form needs planar winding/separation topology absent from Mathlib (M2 report) and has a measurability
  gap (S2-G1c). Every use survives: Lemma 5.15 (∗) — `P` crosses `∂B_{11ε_m/2}(z)` before `τ` and after `σ` (IVT on `|P−z|`),
  and the two crossing points are joined inside `A_{5ε_m,6ε_m}(z)` by a path of `D_{h+g}`-length ≤ `e^{4ξ}/100 ·
  D_{h+g}(∂B_{4ε_m},∂B_{5ε_m}) + o(1)` (Weyl scaling of internal metrics); Lemma 6.1 becomes: for `0<a<b<r<c`, `δ>0`, with
  positive probability `internalDiam (D_h) (∂B_r(0)) (A_{b,c}(0)) ≤ δ D_h(∂B_a(0),∂B_b(0))` (proof as printed with
  `b<r_1<r<r_2<c`, the bump `≡1` on `A_{r_1,r_2}`, a.s. finiteness from continuity of the internal metric on the compact circle);
  Lemma 6.8 (scale/translation invariance) and the locality (6.22) are unchanged; (6.35) is by definition. `E_{z,j}` is an
  internal definition: no frozen statement changes. The source graph nodes `def:E-zj`, `lem:5.15#circle-path`, `lem:6.1*`,
  `lem:6.8` keep their source text; the Lean proof follows AUTO-11.
- AUTO-12 (2026-12-09, M4): the Lean Lemma 6.1 (AUTO-11 form) carries `r ≠ 1` (circle radius ≠ 1): the bump must vanish on
  ∂𝔻 so that adding it keeps the normalized field's law mutually absolutely continuous (S4-02, the same repair as Lemma A.2).
  Internal lemma only; every application (Lemma 6.8 after rescaling, radii 4, 5, 11/2, 6 in units of ε_j) has r ≠ 1.
- AUTO-13 (2026-12-10, M4): condition 10 of `E_{z,j}` (paper.txt L1380s; "conditional probability given
  (h − h_{ε_{j−1}}(z))|_{A_{ε_j, ε_{j−1}/3}(z)}") is realised as the conditional probability given the **boundary traces** of the
  centred field on ∂B_{ε_j}(z) and ∂B_{ε_{j−1}/3}(z) (σ-algebra generated by the circle averages and Fourier modes there;
  `cond10Zero` already used the one-circle trace σ-algebra), with a fixed version factored through the traces (Doob–Dynkin).
  By the Markov property this agrees a.s. with the paper's conditional probability given the annulus field (S2-Q1, S2-G12);
  the trace form is invariant under adding a function that vanishes near the two circles (needed for Lemma 5.6 / §5, where
  E_{z,1} is applied to h + xφ_{z,1}), which the canonical version of the annulus conditional expectation is not. Internal
  definition only; no frozen statement changes.

## Source errata

Full lists with locators: `review/source-audit/S1.md`–`S4.md` (S1: 42 findings, S2: 39, S3: 26, S4: 32).
Repairs that change no source statement are applied in the proofs and logged above or in the audits.

- Bibliography: [MWW16] is arXiv:1401.0217 (not 1401.0218); [DS11] is arXiv:0808.1560 (not 1206.0212).
  Pinned sources use the correct IDs.
