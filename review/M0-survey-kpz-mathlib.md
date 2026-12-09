# M0 survey S-B: KPZ formalization, Mathlib and other reusable code

Date 2026-12-09. Read-only survey for `~/lqg-ball-bdy-dim` (Gwynne, *The dimension of the boundary of an LQG
metric ball*, arXiv:1909.08588). Paper numbering follows the PDF (`source/paper.txt`), TeX lines `tex:Lx`.
Everything below was read in the sources; the K4-K6 Mathlib/base signatures were re-read from source on the
date of the final edit, and a selection of KPZ anchors/internals and the geodesic composition and two mini-proofs
were compiled in probes earlier (probes deleted). The blanket claim that a fixed number of declarations had
been re-checked with `#print axioms` was removed: it was not re-run for this final version, so treat axiom
status as `#print axioms`-verified only for the KPZ anchors (sealed per `RESULTS.md`) and re-check any
internal before relying on it. Status words: FOUND = usable
as is (possibly after a trivial wrapper), PARTIAL = right shape but needs adaptation or only a pattern,
MISSING = nothing usable.

Path prefixes used below:
`KPZ/` = `.lake/packages/lqg-metric-kpz/LQGMetricKPZ/`, `BASE/` = `.lake/packages/lean-formalizations/LQGMetric/`,
`MATHLIB/` = `.lake/packages/mathlib/Mathlib/`.

## 0. Orientation and cross-cutting facts

* **KPZ is sealed and clean.** `KPZ` has 178 files, about 20,400 lines; 18 theorem anchors + 2 definitions
  `PROVED`, standard axioms only (`RESULTS.md`, `STATUS.md`). Its `ERRATA.md` records R1-R7 and AUTO-1..26; the ones
  that bear on us: R1 (whole plane, `IsGFFPlusCont`), R2 (random X independent of h = product space), AUTO-3 (thick
  points from a continuous circle-average version `H`), AUTO-2/19 (`dimH` = paper's ball-content dimension, needs
  `[Nonempty X]`), AUTO-24/25/26 (re-routes: circle-average modulus by Kolmogorov-Chentsov, Prop 2.5 without
  (2.21) and without DFGPS Thm 1.7).
* **Namespace trap.** Files under `KPZ/Internal/` sit in *two* namespaces: `LQGMetricKPZ.Internal.*` (Sec2, KPZ,
  Reduction, CircleAvg, most of Thick) but also plain `LQGMetricKPZ.*` (`Internal/Thick/Nu*.lean`,
  `LowerPos*.lean`, `ZeroOne.lean`, `Reduce.lean`, `Internal/Holder/*.lean`), and `Infrastructure/*` is in
  `LQGMetricKPZ` (not `LQGMetricKPZ.Infrastructure`), `LQGMetricKPZ.Base.prop3_9` for the base wrapper. The FQNs
  in this file were computed by a namespace scan and checked by probes earlier (not re-run for this final edit); use them verbatim.
* **Import cost (closure measured with `tools/closure/clos.py`).**
  `Frozen.Defs.DimQ`: 4 modules / 499 lines; `Frozen.Defs.ThickPts`: 1 / 24;
  `Infrastructure.Energy.WeakLimit`: 4 / 652; `Infrastructure.Energy.Method`: 3 / 449;
  `Infrastructure.Frostman.Borel`: 14 / 2,309; `Infrastructure.BallContent`: 4 / 704;
  `Internal.Sec2.Lem21`: 6 / 600; `Internal.Thick.NuMoments`: 125 / 30,902; `Internal.Thick.LowerAS`: 179 / 38,898;
  `Internal.Sec2.Lem27`: 424 / 85,654; every module that touches `IsStrongLQGMetric` and the DFGPS moment bounds
  (`Frozen.Anchors.*`, `Internal.Sec2.UpperCover`, `UpperEvent`, `KPZ.Lem31`) is 3,300-3,400 modules / about 600k
  lines (the base closure; it is built and hard-linked, so cost is import time only; a probe importing 20 KPZ
  modules compiled in 3 s).
* **Only four base libraries are built**: `LQGMetric`, `LQGDimension`, `QuantumZipper`, `BrownianMotion`
  (`.lake/packages/lean-formalizations/.lake/build/lib/lean/`). `SmallGammaGeodesics`, `GaussianLQG`, `MeshOnly`,
  `HigherDim*`, ... are **not built**: `import` of them fails, and building them is forbidden (rule 7 / brief).
  So K6 items living there are unusable without a rebuild or copying (needs orchestrator + `PROVENANCE.md`).
* **Rule-13 hazard.** The base statement-layer object `LQGMetric.IsStrongLQGMetric` is a plain structure (Axioms
  I-IV, locality in measurability form, Axiom IV with positive dilations/translations only). KPZ's anchors all
  take it as a hypothesis. Several base theorems are conditional (e.g. `GM.gm_S1_1` takes `DFGPSLem3_8`); KPZ's
  `LQGMetricKPZ.Base.{dgThm1_5KU, dgProp3_21, dfgpsProp3_18, prop3_9}` (`KPZ/Internal/BaseInputs.lean`,
  `KPZ/Internal/KPZ/Moment.lean:25`) discharge the usual ones; see the geodesic wrapper in K6.

## K1. KPZ frozen definitions and sealed anchors

All `Frozen/` files are one-declaration files; imports are `LQGMetricKPZ.Frozen.Defs.*` and
`LQGMetricKPZ.Frozen.Anchors.*`. Every anchor takes the whole-plane setting of R1:
`{D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D) {Ω} [MeasurableSpace Ω] (P : Measure Ω)
[IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)` with `0 < γ < 2`.

### K1.1 `LQGMetricKPZ.dimQ` (FOUND) `KPZ/Frozen/Defs/DimQ.lean:21`

```lean
def dimQ (D : ContMetric) (X : Set ℂ) : ℝ≥0∞ := dimH (D.pt '' X)
```
Hausdorff dimension in the metric space `(ℂ, D)` (`D.Space := ℂ` with the instance `MetricSpace D.Space`,
`BASE/Statement/Metric.lean:73-82`). Use: dim^γ of every set in Thm 1.1/1.2 (quantum versions), Lemma 2.8, Prop 5.20.

### K1.2 `LQGMetricKPZ.thickPts` (FOUND) `KPZ/Frozen/Defs/ThickPts.lean:19`

```lean
def thickPts (H : ℝ → ℂ → ℝ) (α : ℝ) : Set ℂ :=
  {z | Tendsto (fun ε => H ε z / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 α)}
```
Use: T^α_h of (1.9), always as `thickPts (fun ε z => H ε z ω) α` with `DFGPS.IsCircleAvgVersion h P H`. Note the
metric thick points T̂^α of (1.10) have no counterpart anywhere (we define them; PLAN §5). KPZ does **not** prove
`MeasurableSet (thickPts …)` (grep: no hit), which anchors such as `prop_2_5` quantify over via "X measurable".

### K1.3 `LQGMetric.DFGPS.IsCircleAvgVersion` (FOUND; base) `BASE/Papers/DFGPS/L2_3Tail.lean:41`

```lean
structure IsCircleAvgVersion (h : Ω → DistC) (P : Measure Ω) (H : ℝ → ℂ → Ω → ℝ) : Prop where
  cont : ∀ ω, ContinuousOn (fun p : ℝ × ℂ => H p.1 p.2 ω) (Ioi 0 ×ˢ univ)
  ae_eq : ∀ r, 0 < r → ∀ z, (fun ω => H r z ω) =ᵐ[P] fun ω => circleAvg (h ω) r z
```
Also `LQGMetric.DFGPS.exists_isCircleAvgVersion (hh : IsWholePlaneGFF h P)` (L47, whole-plane GFF only).

### K1.4 `LQGMetricKPZ.exists_circleAvgVersion` (FOUND) `KPZ/Frozen/Anchors/exists_circleAvgVersion.lean:24`

```lean
theorem exists_circleAvgVersion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∃ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H
```
Use: defines T^α in our Thm 1.2 anchors (we quantify over all `H` as KPZ does; this lemma is the well-posedness).

### K1.5 `LQGMetricKPZ.hypotheses_satisfiable` (FOUND) `KPZ/Frozen/Anchors/hypotheses_satisfiable.lean:24`

```lean
theorem hypotheses_satisfiable (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ D : DistC → ContMetric, IsStrongLQGMetric γ D ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → DistC), IsGFFPlusCont h P ∧ ∃ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H
```
Use: our non-vacuity anchor. **Gap**: it gives `IsGFFPlusCont h P`, not `IsNormalizedWPGFF h P` (the paper's
setting). A normalized witness needs one more step (existence of a normalized GFF: base `GaussianLQG` has one but
is unbuilt; `KPZ.Internal.exists_normalized_decomp` (below) goes the other way, GFF+cont → normalized). To be
checked by S-A / M2 whether a built existence theorem for `IsNormalizedWPGFF` exists.

### K1.6 `LQGMetricKPZ.thm_1_3` (FOUND) `KPZ/Frozen/Anchors/thm_1_3.lean:24`

```lean
theorem thm_1_3 (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    (∃ D : DistC → ContMetric, IsStrongLQGMetric γ D) ∧
    ∀ D D' : DistC → ContMetric, IsStrongLQGMetric γ D → IsStrongLQGMetric γ D' →
      ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC), IsGFFPlusCont h P →
          ∀ᵐ ω ∂P, ∀ u v : ℂ, (D (h ω)).1 (u, v) = C * (D' (h ω)).1 (u, v)
```
Re-export of the base `theorem12_proved`; our Thm 1.5 re-export can restate it (PLAN §5). Same non-normalized
carrier as above (`IsGFFPlusCont`); for `IsNormalizedWPGFF h P` use
`LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' (hh.1)` (`KPZ/Internal/Reduction/Normalize.lean:30`,
`IsWholePlaneGFF h P → IsGFFPlusCont h P`; probed: `prop_2_5` applies to a normalized `h` through it).

### K1.7 `LQGMetricKPZ.prop_2_5` (FOUND, sealed) `KPZ/Frozen/Anchors/prop_2_5.lean:25`

```lean
theorem prop_2_5 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ} (hα : α ∈ Icc (-2 : ℝ) 2) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      dimH (X ∩ thickPts (fun ε z => H ε z ω) α) / ENNReal.ofReal (xiGamma γ * (Q γ - α)) ≤
        dimQ (D (h ω)) (X ∩ thickPts (fun ε z => H ε z ω) α)
```
Hypotheses: α ∈ [-2,2]; `X` Borel (quantified inside the `∀ᵐ`, i.e. simultaneously). This is [GP19b Prop 2.5],
exactly what our Thm 1.1/1.2 lower bounds for quantum dimension use (paper `L3115-L3121`:
`dim^γ(X ∩ T^α) ≥ dim⁰(X ∩ T^α)/(ξ(Q−α))`). **Caveat to exploit**: the provider is stronger than the anchor.
`LQGMetricKPZ.Internal.prop25_normalized` (`KPZ/Internal/Sec2/Prop25.lean:41`) proves it for **all** `X : Set ℂ`
(no measurability), for `IsNormalizedWPGFF h P`, `α ≤ 2`; and `Internal.prop_2_5`'s own proof ignores `hX`
(`fun X _`). If T̂^α ∩ ∂𝓑_s turns out not to be provably Borel cheaply, compose
`Internal.exists_normalized_version` + `prop25_normalized` as the provider does (3 lines) to drop the Borel hypothesis.
Our application is X = ∂𝓑_s ∩ T̂^α_h; the paper intersects with `T^α` then applies the proposition to X = ∂𝓑_s ∩ T̂^α
(paper.txt `L3115-L3121`; PDF Thm 1.2 lower bound), so we need either `MeasurableSet (∂𝓑_s ∩ T̂^α)` or the
all-X variant. Nothing in KPZ/base proves measurability of metric thick points.

### K1.8 `LQGMetricKPZ.remark_1_9` (FOUND) `KPZ/Frozen/Anchors/remark_1_9.lean:24`

```lean
theorem remark_1_9 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, MeasurableSet X →
      dimH X / ENNReal.ofReal (xiGamma γ * (Q γ + 2)) ≤ dimQ (D (h ω)) X ∧
      dimQ (D (h ω)) X ≤ dimH X / ENNReal.ofReal (xiGamma γ * (Q γ - 2))
```
The Hölder comparison dim⁰ ↔ dim^γ for all Borel X. Use: pairing of the two Thm 1.1 identities for the cheap
inequalities (e.g. finiteness / a priori bounds, the `(Q ± 2)` range of α in Thm 1.2 where T̂^α is non-empty;
paper Remark after (1.4), "Hölder exponent range of T̂^α" in PLAN §6 front F). The pathwise-for-all-X version is
`LQGMetricKPZ.holder_dim_bounds_ae` (`KPZ/Internal/Holder/Dimension.lean:117`, `IsNormalizedWPGFF`, no measurability)
and the local-Hölder form `LQGMetricKPZ.holder_local_ae` (`KPZ/Internal/Holder/Pathwise.lean:75`):
`∀ᵐ ω, ∀ n : ℕ, ∃ ε>0, ∀ u v ∈ closedBall 0 n, ‖u-v‖ ≤ ε → ‖u-v‖^χ' ≤ D(u,v) ∧ D(u,v) ≤ ‖u-v‖^χ`
for `χ < ξ(Q-2)`, `ξ(Q+2) < χ'` (this is our 𝓗^ε-type input for Lemma 2.6 / Prop 2.7; see K2 gaps).

### K1.9 dim^γ ≤ d_γ a.s. for all X (FOUND, internal) `LQGMetricKPZ.Internal.ae_forall_dimQ_le_dGamma`
`KPZ/Internal/KPZ/DimUniv.lean:28`:
```lean
theorem ae_forall_dimQ_le_dGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ X : Set ℂ, dimQ (D (h ω)) X ≤ ENNReal.ofReal (dGamma γ)
```
Use: the "≤ d_γ" branch of Thm 1.1 (`dim^γ ∂𝓑_s ≤ d_γ - 1 < d_γ`, used only as a priori bound) and as the cap in the
worst-case-α optimisation (paper (1.14) analog in KPZ: `thm_1_8_quantum` `KPZ/Frozen/Anchors/thm_1_8_quantum.lean:24`).

### K1.10 dimH vs ball-content (FOUND) `KPZ/Infrastructure/BallContent.lean`
(AUTO-2/AUTO-19). Namespace `LQGMetricKPZ`:
```lean
noncomputable def ballContent {X : Type*} [PseudoMetricSpace X] (Δ : ℝ) (A : Set X) : ℝ≥0∞        -- :29
noncomputable def ballDim {X : Type*} [PseudoMetricSpace X] (A : Set X) : ℝ≥0∞                    -- :34
theorem ballDim_eq_dimH {X : Type*} [MetricSpace X] [Nonempty X] (A : Set X) : ballDim A = dimH A  -- :213
theorem dimH_eq_ballDim_complex (X : Set ℂ) : dimH X = ballDim X                                  -- :220
theorem dimH_image_eq_ballDim (D : LQGMetric.ContMetric) (X : Set ℂ) :
    dimH (D.pt '' X) = ballDim (D.pt '' X)                                                      -- :225
theorem ballContent_eq_zero_iff [Nonempty X] {Δ : ℝ} (hΔ : 0 < Δ) (A : Set X) :
    ballContent Δ A = 0 ↔ μH[Δ] A = 0                                                           -- :177
```
Use: only needed if a proof wants the paper's (1.8)-(1.9) literally (covers by open balls). Our plan is `dimH`; this
is the bridge for the PLAN §5 statement ("KPZ proved agreement with the paper's ball-content definition").

### K1.11 Other sealed anchors worth knowing (FOUND)
`thm_1_5_det/_indep` (dim^γ(X ∩ T^α) = (ξ(Q-α))⁻¹ max(dim⁰ X − α²/2, 0), α ∈ [-2,2]; `thm_1_5_det.lean:25`),
`thm_1_4_det/_indep`, `cor_1_6_*`, `cor_1_7` (`dim^γ ℂ = dim^γ T^γ = d_γ`; `cor_1_7.lean:25`),
`thm_1_8_quantum/_euclid` (worst-case bounds). Template for our anchors' `*_indep` forms (product space R2).

## K2. KPZ internals usable for our §2 (upper bounds)

(All consumed by `import LQGMetricKPZ.Internal.…`; hypotheses written exactly as in source.)

### K2.1 Lemma 2.1 (thick blocks, countable stability) `KPZ/Internal/Sec2/Lem21.lean` (PARTIAL: template + one general lemma)
* `LQGMetricKPZ.Internal.thickBlock (H : ℝ → ℂ → ℝ) (α ζ : ℝ) (n : ℕ) (X : Set ℂ) : Set ℂ` (L26) =
  `{z | z ∈ X ∧ ‖z‖ ≤ n ∧ ∀ ε, 0 < ε → ε ≤ 1/(n+1) → α-ζ ≤ H ε z / log ε⁻¹ ∧ H ε z / log ε⁻¹ ≤ α+ζ}`;
  `thickBlock_mono`, `inter_thickPts_subset_iUnion` (L41): `X ∩ thickPts H α ⊆ ⋃ n, thickBlock H α ζ n (X ∩ thickPts H α)`.
  These are tied to circle averages; for T̂^α(δ) = `{z | ∀ r ∈ (0,δ], sup_{B_r(z)} D ∈ [r^{ξ(Q-α)+ζ}, r^{ξ(Q-α)-ζ}]}`
  (paper `tex` Lem. 2.8 proof, L912-950 area) the same 10-line pattern must be rewritten for the metric sup.
* **General, reusable as is**: `LQGMetricKPZ.Internal.dimQ_iUnion_eq {ι} [Countable ι] (D : ContMetric) (Z : ι → Set ℂ) :
  dimQ D (⋃ i, Z i) = ⨆ i, dimQ D (Z i)` (L60), `dimH_iUnion_eq` (L57),
  `dimH_le_mul_dimQ_of_levels (D) {Y} {Z : ℕ → Set ℂ} (hZ : Y ⊆ ⋃ n, Z n) (hZY : ∀ n, Z n ⊆ Y) (c : ℝ≥0∞)
  (h : ∀ n, dimH (Z n) ≤ c * dimQ D (Z n)) : dimH Y ≤ c * dimQ D Y` (L67). For our Lemma 2.8
  (dim^γ ≤ dim⁰/(ξ(Q−α))) the direction is reversed; the covering step is
  `LQGMetricKPZ.Internal.dimH_le_of_covers` below.

### K2.2 Lemma 2.4 / Lemma 3.1 / DFGPS Prop 3.9 (diameter moments) (FOUND for the upper tail; see K2.8 for the lower tail)
Our Lemma 2.3 positive part ((2.diam-tail-pos), proof uses [DFG+19 Prop 3.9] with `r = ε`, `K = B̄₁(0)`,
`U = B₂(0)`) is exactly the KPZ Lemma 2.4:
```lean
-- KPZ/Internal/Sec2/Lem24.lean:23
theorem LQGMetricKPZ.Internal.lem_2_4 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {p : ℝ} (hp0 : 0 < p) (hp : p < 4 * dGamma γ / γ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ r : ℝ, 0 < r → ∀ z : ℂ,
        AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) (2 * r) z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) P ∧
        ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(xiGamma γ * circleAvg (h ω) (2 * r) z))) *
          internalDiam (D (h ω)) (Metric.ball z r) (Metric.ball z (2 * r))) ^ p ∂P ≤
        ENNReal.ofReal (r ^ (xiGamma γ * Q γ * p) * C)
```
(Note `r^(ξQp)`, circle average at `2r`; paper's (eqn-use-diam-moment) is the same with `ε^{-ξQ}` moved.)
The **unit-scale / h₁(z) form** the paper actually integrates in (eqn-diam-moment-scaled):
`LQGMetricKPZ.Internal.moment_unit` (`KPZ/Internal/KPZ/Moment.lean:38`): for `ρ ∈ (0,1]`,
`∫⁻ (e^{-ξ h_1(z)} internalDiam D (ball z (ρ/2)) (ball z ρ))^p ≤ ρ^{ξQp − ξ²p²/2} C` for `0 ≤ p < 4d_γ/γ²`.
And the Lemma 3.1 version with `h_1` removed (precisely the paper's (eqn-diam-moment-unscaled), including the
Hölder step with δ → 0):
```lean
-- KPZ/Internal/KPZ/Lem31.lean:193   (K compact, η > 0, 0 < p < 4 d_γ/γ², D strong, h normalized)
theorem LQGMetricKPZ.Internal.lem_3_1 … (hp0 : 0 < p) (hp : p < 4 * dGamma γ / γ ^ 2)
    {K : Set ℂ} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {Ω} [MeasurableSpace Ω] (P) [IsProbabilityMeasure P] (h : Ω → DistC),
      IsNormalizedWPGFF h P → ∀ r, 0 < r → r < r₀ → ∀ z ∈ K,
        ∫⁻ ω, Metric.ediam ((D (h ω)).pt '' Metric.ball z r) ^ p ∂P ≤
          ENNReal.ofReal (r ^ (xiGamma γ * Q γ * p - xiGamma γ ^ 2 * p ^ 2 / 2 - η))
```
(`lem_3_1_internal` L93 is the same with `internalDiam … (ball z (2r))`; `lintegral_ediam_le_holder` L43 is the
Hölder step; `ediam_ball_le_internalDiam` L24 the comparison.) This is `E[(sup_{u,v∈B_ε(z)} D_h(u,v))^p] ≤ ε^{ξQp −
ξ²p²/2 − η}` uniformly for z in a compact (the paper's V is bounded), exactly (eqn-diam-moment-unscaled) as an
inequality (the paper's "=" is not needed). **Use**: the Markov/Chebyshev step of Lemma 2.3, (eqn-diam-moment-p-upper):
`P[sup > ε^{ξ(Q−α)}] ≤ ε^{−ξ(Q−α)p} · ε^{ξQp − ξ²p²/2 − η}` with `p = α/ξ`, `p < 4d_γ/γ²` iff `α < 4/γ·…`
(the paper's check `α/ξ ∈ [0, 4d_γ/γ²)` for α ∈ [0,2]). Needs only a 10-line Markov wrapper.
Constraint: statements are for `IsNormalizedWPGFF` (our setting), `p > 0`.
The upper-bound consumer that already uses this in the **joint-event** form of Prop 2.2:
`LQGMetricKPZ.Internal.ball_event_bound` (`KPZ/Internal/Sec2/UpperEvent.lean:98`):
```lean
theorem ball_event_bound … {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ < 4 * dGamma γ / γ ^ 2)
    (m M K ν : ℝ) (hν : ν = 0 ∨ (0 < m ∧ ν ≤ m ^ 2 / 2) ∨ (M < 0 ∧ ν ≤ M ^ 2 / 2)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ z : ℂ,
        ∫⁻ ω, (ballEvent h m M K s z).indicator (fun ω => internalDiam (D (h ω))
            (Metric.ball z s) (Metric.ball z (2 * s)) ^ ℓ) ω ∂P ≤
          ENNReal.ofReal (C₂ * s ^ (xiGamma γ * (Q γ - M) * ℓ + ν))
```
with `ballEvent h m M K s z := {ω | m·log(2s)⁻¹ ≤ h_{2s}(z) ≤ M·log(2s)⁻¹ ∧ |h_1(z)| ≤ K}` (`UpperEvent.lean:25`,
`measurableSet_ballEvent` L29). This is the circle-average-on-a-ball analogue of the Gaussian tilt; our Lemma 2.3 /
Prop 2.2 need the *plain* tail (no circle-average event), so only `lem_3_1_internal` is needed there.

### K2.3 Lemma 2.7 = DFGPS Prop 3.1 lower tails (FOUND for annulus crossing)
`LQGMetricKPZ.Internal.lem27` (`KPZ/Internal/Sec2/Lem27.lean:32`):
```lean
theorem lem27 … (hp : 0 < p) :
    ∃ C A₀ : ℝ, ∀ A : ℝ, A₀ < A → ∀ {Ω} [MeasurableSpace Ω] (P) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ {H}, DFGPS.IsCircleAvgVersion h P H → ∀ s, 0 < s → ∀ z,
      P {ω | ¬ (ENNReal.ofReal (A⁻¹ * (s ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * H s z ω))) ≤
            DFGPS.setDistIn (D (h ω)) (closedBall z (3 / 4 * s)) (sphere z (3 / 2 * s)) (ball z (2 * s)))}
        ≤ ENNReal.ofReal (C * A ^ (-p))
```
Use: the lower-tail half of our Lemma 2.3 ((diam-tail-neg), via `D_h(·,∂B_ε(z)) ≤ sup_{B_ε(z)} D_h`) — note the
annulus is `B̄_{3s/4} → ∂B_{3s/2}` rather than `B_ε`/`∂B_ε`; since `sup_{u,v∈B_{2ε}(z)} D ≥ D_h(B̄_{3ε/4}(z), ∂B_{3ε/2}(z))`
one just rescales (α ↦ α, ε ↦ 2ε/…); the version with `h_s(z)` at the *circle average* needs the `H` hypothesis.
Also the **negative moments** our Lemma 2.4/2.6 need (`E[D_h(0,∂O)^{−p}] < ∞` for all p, paper tex L702):
`LQGMetric.DFGPS.L321.cross_neg_moment (h31 : Prop3_1) …` (`BASE/Papers/DFGPS/L3_21Proof2.lean:67`) gives
`∫⁻ ((𝔠⁻¹ e^{-ξ h_{3ρ}(z)} setDistIn D (ball z ρ) (sphere z (2ρ)) (ball z (3ρ)))⁻¹)^p ≤ Cp` uniformly in ρ, z
(unconditional with `DFGPS.prop3_1 LM.lmLem3_1a`, as used by `Base.prop3_9`; S-A to confirm the exact wiring).
Prop 3.1 itself is `LQGMetric.DFGPS.Prop3_1` (`BASE/Papers/DFGPS/Nodes.lean:32`, `SuperPolyHighProbA`), unconditional
via `DFGPS.prop3_1 LM.lmLem3_1a`.

### K2.4 Lemma 2.6 (circle-average modulus + lattice bound) / Lemma 2.2 (FOUND, but different statements)
* `LQGMetricKPZ.Internal.lem26_ae` (`KPZ/Internal/Sec2/Lem26.lean:100`): a.s. for all `R` eventually in `n`,
  all lattice points `latticePt n a b` in `B_R` satisfy `LatBound`: `D(B̄_{3/(4n)}(z), ∂B_{3/(2n)}(z); B_{2/n}(z)) ≥
  n^{-τ} n^{-ξQ} e^{ξ H(1/n, z)}`. This is the lower-bound-on-annulus-distances-at-lattice-points input of KPZ
  Prop 2.5; our paper's Lemma 2.6/Prop 2.7 (`L715`, `L804`) need a Hölder-type event `𝓗^ε` (2.20) (DFGPS Thm 1.7);
  KPZ **re-routed around Thm 1.7** (AUTO-26), so it does not contain `P[𝓗^ε] → 1`. The base has the ingredient:
  `LQGMetricKPZ.holder_local_ae` above and `Base.dfgpsProp3_18` (`KPZ/Internal/BaseInputs.lean:36`, DFGPS Prop 3.18
  uniform Hölder), both pathwise a.s. (not "with probability → 1 as ε → 0" but implying it).
* `LQGMetricKPZ.Internal.lem22` (`Lem22.lean:41`) + `Lem23Event` (L35) + `lem23_circleAvg_continuity`
  (`KPZ/Internal/CircleAvg/Lem23.lean:46`, `IsWholePlaneGFF`, `ρ ∈ (0,1/2)`, a.s. `∀ R, ∃ δ, ∀ r<δ, ∀ z w ∈ B_R,
  ‖z−w‖ ≤ 2r → |H r w − H (r^{1−ρ}) z| ≤ 3√(10ρ) log r⁻¹`): uniform control of circle averages near a thick block,
  the exact input for the "if `E_α^ε` implies the circle-average ratios are close" step. Used in our §2.2 and Lemma 4.x
  only if we need `h_r` control (T^α); not for the metric part.
* `circleAvg_modulus_ae` (`CircleAvg/Modulus.lean:236`), `circleAvg_modulus_prob` (`ModulusProb.lean:103`).

### K2.5 Thm 1.5 upper bound pattern (covering + Markov + Borel–Cantelli) (PARTIAL: pattern only)
`LQGMetricKPZ.Internal.thm_1_5_upper` (`KPZ/Internal/Sec2/Upper.lean:28`):
`∀ᵐ ω, dimQ D (X ∩ thickPts H α) ≤ ofReal ((ξ(Q−α))⁻¹ · max((dimH X).toReal − α²/2, 0))` for `X` Borel, `α ∈ [-2,2]`;
built from `ae_block_dimQ_le` (`UpperCover.lean:34`, hypotheses `0<ζ<1, 0<ℓ<4d_γ/γ², dimH X < ofReal x,
hν…`, `∀ W ⊆ X`, a.s. on `Lem23Event` ∩ `{|H 1 z| ≤ K on B_n}`), `ae_dimQ_thick_le` (L193), and
`ball_bound`/`ball_event_bound`. The generic ingredients (reusable with a different event):
* `LQGMetricKPZ.Internal.dimH_le_of_covers {M} [MetricSpace M] {A} {ℓ} (hℓ : 0 < ℓ) (t : ℕ → ℕ → Set M)
  (hcov : ∀ n, A ⊆ ⋃ j, t n j) (hsmall : ∀ᶠ n in atTop, ∑' j, ediam (t n j) ^ ℓ ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
  dimH A ≤ ofReal ℓ` (`KPZ/Internal/KPZ/LowerCover.lean:71`; note the namespace: — the file's namespace is `LQGMetricKPZ.Internal`, confirmed by grep; the FQN is
  `LQGMetricKPZ.Internal.dimH_le_of_covers`);
* `exists_ball_cover_centres {Y : Set ℂ} (hY : Y.Nonempty) {x} (hx : dimH Y < ofReal x) {ε} (hε : 0 < ε) :
  ∃ z s, (∀ j, z j ∈ Y) ∧ (∀ j, 0 < s j) ∧ Y ⊆ ⋃ j, ball (z j) (s j) ∧ ∑' j, ofReal (s j) ^ x < ε`
  (`LowerCover.lean:23`): the "balls centred in the set" cover the paper uses in Lemma 2.8 (tex L930 "We can arrange
  that each B_j is centered at a point of X^α(δ)") — **FOUND exactly for Lemma 2.8**, together with
  `Internal.dimQ_le…` for ediam in the quantum metric (`ediam_ball_le_internalDiam`).
* the Borel–Cantelli summation over scales is done explicitly in `UpperCover.lean`/`Upper.lean` (n-indexed
  scale `2^{-j}`), not as a generic lemma; Mathlib `measure_limsup_atTop_eq_zero (∑' μ (s i) ≠ ⊤)` is the generic
  tool (checked: `@measure_limsup_atTop_eq_zero : ∑' i, μ (s i) ≠ ⊤ → μ (limsup s atTop) = 0`).

### K2.6 Weyl / normalization reductions (FOUND)
* `LQGMetricKPZ.Internal.exists_normalized_version` (`KPZ/Internal/Reduction/Thick.lean:62`):
  from `hD : IsStrongLQGMetric γ D`, `hh : IsGFFPlusCont h P`, `hH : IsCircleAvgVersion h P H`,
  `∃ g Hg, IsNormalizedWPGFF g P ∧ IsCircleAvgVersion g P Hg ∧ (∀ᵐ ω, ∀ X, dimQ (D (h ω)) X = dimQ (D (g ω)) X) ∧
  ∀ ω α, thickPts (H · · ω) α = thickPts (Hg · · ω) α`. Not needed when `h` is already normalized (our setting).
* `exists_normalized_decomp`, `exists_normalized_ae_dimQ_eq` (`Normalize.lean:47,84`).
* `dimH_image_weyl_eq`, `dimH_image_smul_eq` (`KPZ/Internal/Reduction/WeylDim.lean:116,133`): dimension in `D` and in
  `e^{ξ f}·D` / `C·D` agree (`D.IsLength` + `f` continuous). Relevant to our Prop 5.19→5.20 transfer "s > S → s ≤ S"
  (paper tex L2640: `h̃ = h + ξ⁻¹ log(s/2S)`): **only the dimension statement transfers here**; the identity
  `𝓑_s(D_h) = 𝓑_{2S}(D_{h̃})` and the local absolute continuity step are not in KPZ (see K4/gaps).

### K2.7 Wiring that is deterministic-in-ω already (FOUND)
`thickPts_congr_of_bounded_diff` (`Reduction/Thick.lean:30`), `isWholePlaneGFF_translate`,
`isCircleAvgVersion_translate`, `isWholePlaneGFF_neg`, `isCircleAvgVersion_neg`, `thickPts_neg`
(`KPZ/Internal/Thick/FieldOps.lean:38,42,54,74,83`): translation/negation of a GFF with its circle-average version.

### K2.8 What is **not** in KPZ for §2
1. No metric thick points `T̂^α`, no `E_α^ε(z)` events, no `D_h(0,z)`-conditioned statements, no θ-function (K6).
2. No lower-tail lemma for `sup_{B_ε(z)} D_h` as such (`lem27` is annulus distance; derive).
3. No Lemma 2.8 itself, no Thm 2.9 / Prop 2.10, no `P[𝓗^ε] → 1` (DFGPS Thm 1.7) in the form of (2.20).

## K3. KPZ internals for the lower bound §5.3 (Frostman / energy / perfect points)

### K3.1 Frostman's lemma and the energy method (FOUND; general)
All in namespace `LQGMetricKPZ`:
```lean
-- KPZ/Infrastructure/Frostman/Borel.lean:29
theorem frostman_borel {d : ℝ} (hd : 0 < d) {A : Set ℂ} (hA : MeasurableSet A) (h : μH[d] A ≠ 0) :
    ∃ μ : Measure ℂ, IsFiniteMeasure μ ∧ μ Aᶜ = 0 ∧ μ A ≠ 0 ∧
      ∃ C : ℝ≥0, ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d
-- Borel.lean:17 frostman_analytic (AnalyticSet), :36 frostman_borel_of_lt_dimH (hlt : ofReal d < dimH A);
-- Compact.lean:114 frostman_compact (IsCompact K), :180 frostman_compact_of_lt_dimH;
-- Capacitability.lean:137 exists_compact_hausdorffMeasure_ne_zero (analytic A, μH[d] A ≠ 0 → ∃ K ⊆ A compact, μH[d] K ≠ 0)
-- MassDistribution.lean:51
theorem le_dimH_of_frostman (μ : Measure ℂ) {d : ℝ≥0} {C : ℝ≥0}
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ (d : ℝ))
    {A : Set ℂ} (hA : μ A ≠ 0) : (d : ℝ≥0∞) ≤ dimH A
-- KPZ/Infrastructure/Energy/Basic.lean:56
noncomputable def energy (b : ℝ) (μ : Measure ℂ) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, rieszKernel b (x - y) ∂μ ∂μ
-- Energy/Basic.lean:155
theorem energy_lt_top_of_frostman [IsFiniteMeasure μ] (hd' : 0 ≤ d') (hd : d' < d)
    (h : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ C * ENNReal.ofReal r ^ d) : energy d' μ < ⊤
-- Energy/Method.lean:164   (= [MP10, Thm 4.27], F arbitrary, outer measure)
theorem ofReal_le_dimH_of_energy_lt_top [IsFiniteMeasure ν] {F : Set ℂ} (hF : ν F ≠ 0)
    (hE : energy b ν < ⊤) : ENNReal.ofReal b ≤ dimH F
```
Note `rieszKernel b z = ‖z‖₊^(-b)` in `ℝ≥0∞` with `0^{-b} = ⊤` for `b > 0`. `ofReal_le_dimH_of_energy_lt_top` needs
`b` implicit with `0 < b` (variable) — see source, `Method.lean:22,164`. Use: Prop 5.19 final step
("Frostman's lemma [MP10 Thm 4.27]: nontrivial ν on a closed X with I_Δ(ν) < ∞ ⇒ dim X ≥ Δ"; paper tex L2549-2552),
applied with F = `𝒫`; no closedness of F needed. Also `Energy/Measurability.lean:57 measurable_energy`
(`ω ↦ energy b (ν ω)` measurable for a Giry-measurable finite-measure-valued `ν`), `Energy/Limit.lean:115`
`exists_weakLimit_measure_energy`.

### K3.2 One-point + two-point ⇒ positive-probability measure with finite energy
This is the analogue of [MWW16 Prop 4.8] used in Prop 5.19; the machinery exists in three layers.

**Layer A: abstract random measures (FOUND, fully general in the events).** `KPZ/Internal/Thick/Nu.lean`, namespace
`LQGMetricKPZ`:
```lean
def nuCoeff (P : Measure Ω) (E : ℂ → Set Ω) (z : ℂ) (ω : Ω) : ℝ≥0∞ := (E z).indicator (fun _ => (P (E z))⁻¹) ω
def nuMeasure (P : Measure Ω) (E : ℂ → Set Ω) (S : ℂ → Set ℂ) (D : Finset ℂ) (μ : Measure ℂ) (ω : Ω) : Measure ℂ :=
  ∑ z ∈ D, nuCoeff P E z ω • μ.restrict (S z)                                      -- Nu.lean:32,36
theorem lintegral_nuMeasure_double_le [IsProbabilityMeasure P] [IsFiniteMeasure μ]   -- Nu.lean:185
    (hE : ∀ z ∈ D, MeasurableSet (E z)) (hS : ∀ z ∈ D, MeasurableSet (S z))
    (hdisj : (D : Set ℂ).PairwiseDisjoint S) (hP : ∀ z ∈ D, P (E z) ≠ 0)
    {g B : ℂ → ℂ → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hBg : Measurable (Function.uncurry fun x y => B x y * g x y))
    (hpair : ∀ z ∈ D, ∀ w ∈ D, ∀ x ∈ S z, ∀ y ∈ S w, P (E z ∩ E w) ≤ B x y * (P (E z) * P (E w))) :
    ∫⁻ ω, ∫⁻ x, ∫⁻ y, g x y ∂(nuMeasure P E S D μ ω) ∂(nuMeasure P E S D μ ω) ∂P ≤ ∫⁻ x, ∫⁻ y, B x y * g x y ∂μ ∂μ
```
plus `measurable_nuMeasure` (L70), `lintegral_nuMeasure_univ` (L92: `E ν(ℂ) = μ(⋃ S z)` when `S` covers), support lemmas,
`isFiniteMeasure_nuMeasure`. Note the cells `S z` must be **pairwise disjoint measurable** (hdisj): the paper's
`ν_n = Σ 1_{G^n(z)}/P[G^n(z)] 1_{u ∈ B_{ε_{n−3}}(z)} du` uses overlapping *balls*; replace by half-open squares of
side `ε_{n−3}` (AUTO-class change; KPZ did the same, S3 finding P4).

**Layer B: abstract weak-limit lemma (FOUND; two hypotheses to adapt).** `KPZ/Infrastructure/Energy/WeakLimit.lean:136`:
```lean
theorem exists_event_weak_limit {K : Set ℂ} (hK : IsCompact K) {F : ℕ → Ω → Set ℂ}
    (hF : ∀ j ω, IsClosed (F j ω)) {b : ℝ} (hb : 0 < b) {M : ℝ≥0}
    (ν : ℕ → Ω → Measure ℂ) (hfin : ∀ n ω, IsFiniteMeasure (ν n ω)) (hmeas : ∀ n, Measurable (ν n))
    (hsuppK : ∀ n ω, ν n ω Kᶜ = 0) (hsuppF : ∀ j n ω, j ≤ n → ν n ω (F j ω)ᶜ = 0)
    (hmean : ∀ n, ∫⁻ ω, ν n ω Set.univ ∂P = 1) (hsq : ∀ n, ∫⁻ ω, (ν n ω Set.univ) ^ 2 ∂P ≤ M)
    (hen : ∀ n, ∫⁻ ω, energy b (ν n ω) ∂P ≤ M) :
    ∃ G : Set Ω, MeasurableSet G ∧ ((8 : ℝ≥0∞) * ((M + 1 : ℝ≥0) : ℝ≥0∞))⁻¹ ≤ P G ∧
      ∀ ω ∈ G, ∃ π : Measure ℂ, IsProbabilityMeasure π ∧ π Kᶜ = 0 ∧ π (⋂ j, F j ω) = 1 ∧ energy b π < ⊤
```
(`[IsProbabilityMeasure P]` is a section variable.) It contains Paley–Zygmund (`paley_zygmund`, L37), Prokhorov and
the lower-semicontinuity step (`Energy/Limit.lean:115`). **Two mismatches with Prop 5.19**: (i) `hmean` is mean
**exactly 1**, whereas the paper's first moment is `E[ν_n(B)·1_{F_C}] ≳ 1` (Prop 5.3 + the extra event
`F_C = {D_h(∂B_{5/6}, ∂B_{7/8}) ≥ C}`); (ii) there is no clause "`ω ∈ F_C` on `G`". Both are removed by feeding
`ν'_n := (c_n)⁻¹ · 1_{F_C} ν_n` with `c_n = E[1_{F_C} ν_n(ℂ)] ∈ [c, 1]` (c from Prop 5.3), which keeps measurability and
support in `F_j`, and the moment bounds up to constants, and then reading `G ⊆ limsup{…}` — but the clause
"`F_C` occurs on `G`" is **not exported**; it follows from `ν'_n ≠ 0 ⇒ F_C` for the *normalized* measures only if the
event is recorded in the support hypothesis. Cleanest: apply the lemma to `ν_n·1_{F_C}`-normalized after intersecting
`Ω` with `F_C` via `P.restrict`/`condCount`, or re-prove the 70-line glue (see Layer C) with `F_C` as an extra
conclusion. Rank: small.

**Layer C: glue specialised to perfect points (PARTIAL: specialised).**
```lean
-- KPZ/Internal/Thick/LowerPosAbs.lean:42  (namespace LQGMetricKPZ)
theorem exists_event_perfect_measure {P : Measure Ω} [IsProbabilityMeasure P]
    {H : ℝ → ℂ → Ω → ℝ} {α : ℝ} {K : Set ℂ} (hKc : IsCompact K) (hK : K ⊆ perfUnitHalfOpen)
    {μ : Measure ℂ} [IsProbabilityMeasure μ] (hμK : μ Kᶜ = 0) {d : ℝ} {Cμ : ℝ≥0}
    (hμF : ∀ (x : ℂ) (r : ℝ), 0 < r → μ (closedBall x r) ≤ Cμ * ENNReal.ofReal r ^ d)
    {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (hcb : c + b < d) {C : ℝ} (hC : 0 < C) {N : ℕ}
    (hEm : ∀ n z, MeasurableSet (perfEn H α n z))
    (hone : ∀ n ≥ N, ∀ z, ENNReal.ofReal (perfEps n ^ c) ≤ P (perfEn H α n z))
    (hpair : ∀ n ≥ N, ∀ z ∈ perfGrid n, ∀ w ∈ perfGrid n, ∀ x ∈ perfSqC n z, ∀ y ∈ perfSqC n w,
      P (perfEn H α n z ∩ perfEn H α n w) ≤
        ENNReal.ofReal C * (rieszKernel c (x - y) + 1) * (P (perfEn H α n z) * P (perfEn H α n w))) :
    ∃ G : Set Ω, MeasurableSet G ∧ 0 < P G ∧ ∀ ω ∈ G, ∃ π : Measure ℂ, IsProbabilityMeasure π ∧
      π Kᶜ = 0 ∧ π (perfectPts H α K ω) = 1 ∧ energy b π < ⊤
```
Specialised to the GHM/HMP events `perfEn` (`ε_n = 1/n!`, closed squares `perfSqC n z`, half-open `perfSqH`, grid
`perfGrid n ⊂ [0,1]²`, `perfectPts H α K ω = ⋂_N closure ⋃_{m ≥ N} ⋃_{z ∈ perfDstar m} perfSqC m z`,
`KPZ/Internal/Thick/Defs.lean:45-82`) and to the moment bounds `perfNu_second_moment_le`, `perfNu_energy_le`
(`NuMoments.lean:134,162`: `∫⁻ (perfNu … univ)² ≤ ofReal C (energy c μ + 1)`,
`∫⁻ energy b (perfNu …) ≤ ofReal C (energy (c+b) μ + energy b μ)`). Its 60-line proof is a verbatim template: the
steps are (1) positivity `P(E z) ≠ 0` from the one-point lower bound, (2) `energy_lt_top_of_frostman` three times,
(3) `exists_event_weak_limit`, (4) `⋂_j perfFj ⊆ perfectPts` (`iInter_perfFj_subset`, L30). The dimension step
`exists_event_dimH_thick_of_events` (`LowerPosEv.lean:24`, null-measurable events + continuous version, hypotheses
`hone`/`hpair` exactly as above) and `exists_positive_event_dimH_thick` (`LowerPos.lean:34`) then give
`∃ G, MeasurableSet G ∧ 0 < P G ∧ ∀ ω ∈ G, ofReal b ≤ dimH (K ∩ thickPts H α)`.

**Interface a general "one-point + two-point ⇒ Frostman" lemma for us needs** (shape for `LQGBallBdyDim/Infrastructure`):
inputs: a probability space; compact `K` (here `closedBall z₀ ε₄`) inside a disjoint-cell grid; for each level `n` a finite
index set `Z_n ⊂ ℂ` with disjoint measurable cells `S_n(z)` of side `ε_{n−3}`; measurable events `G^n(z)` (for the
paper: measurable w.r.t. `h` restricted to an annulus; measurability of `E_{z,j}` is Lemma 4.3); a measurable event `F`
(= `F_C`); one-point lower bound `P[G^n(z)] ≥ ε_n^{α²/2+β+η}`, truncated one-point `P[G^n(z) ∩ F] ≥ c P[G^n(z)]`
(Prop 5.3), two-point upper bound `P[G^n(z)∩G^n(w)] ≤ C (‖x−y‖^{−c'} + 1) P[G^n(z)]P[G^n(w)]` for `x ∈ S(z), y ∈ S(w)`
(Prop 5.2: the `o_m(1)` in the exponent absorbed by `c' = α²/2 + ξ(Q−α) + η`, with a separate constant for far pairs as
KPZ does in `perfEn_pair_kernel_le`, `PairBound.lean:61`); `c' + b < 2`. Output: `∃ G measurable, 0 < P G, ∀ ω ∈ G,
∃ π prob. on K, energy b π < ⊤, π(⋂_N closure ⋃_{n≥N,z∈Z'_n(ω)} S_n(z)) = 1, ω ∈ F`. KPZ has Layers A, B, the energy
method, and a specialised C; **missing** is the generic C with `F` and mean `≥ c` (about 150-250 lines, mostly a copy of
`exists_event_perfect_measure`'s proof with `perfFj` replaced by an abstract closed-set family and the `F_C`
normalisation), plus the identification `⋂_j F_j ω ⊆ 𝒫` and `π`-support ⊆ `∂𝓑_s ∩ T^α ∩ T̂^α` (our Lemma 5.18).

### K3.3 HMP perfect points, one-/two-point estimates, Brownian tube (FOUND; events not ours)
`LQGMetricKPZ.Internal.perfEn_prob_ge` (`OnePoint.lean:84`): `∀ η>0, ∃ N, ∀ n ≥ N, ∀ α ∈ [0,2], ∀ z,
ofReal (ε_n^{α²/2+η}) ≤ P (perfEn H α n z)`; `perfEn_pair_le` (`TwoPoint.lean:120`, near pairs, `‖z−w‖^{−α²/2−η}`),
`perfEn_pair_far_le` (`FarPair.lean:65`), `perfEn_pair_kernel_le` (`PairBound.lean:61`, the combined kernel form);
`perfectPts_subset_thick` (`Perfect.lean:225`): `IsClosed A → ContinuousOn (H · · ω) → perfectPts H α A ω ⊆ A ∩
thickPts (H · · ω) α` (pathwise); product laws over separated annuli `annEv_prod` (`FieldBlocks.lean:131`),
`perfEvs_prob_eq`, `perfEvs_pair_prob_eq` (`PerfKeys.lean:192,205`); Brownian tube `CtsBM.tube_lemma`
(`BMTube.lean:186`) with `perfE_prob_ge`/`perfF_prob_ge` (`FieldBM.lean:188,213`); null measurability
`nullMeasurableSet_perfEn` (`NullMeas.lean:55`; **`H ε z` is only a.s. equal to a measurable map, so KPZ events are
`NullMeasurable` and the glue is run on the completed measure** — relevant if our events are expressed through
the continuous version `H`: use circle averages `circleAvg (h ω) r z` directly (measurable) for `E_{z,j}`).
For our events (Lemmas 4.9-4.15, 5.x) none of the estimates transfer, only the *proof patterns* (telescoping
`perfSum`, annulus independence `annEv_prod` from `IsGaussianProcess` increments + `incCov_annuli_zero`, `AnnSep`).
`annEv_prod` is the reusable independence lemma for events measurable w.r.t. increments of circle averages over
**separated radius ranges around one centre** (and `AnnSep` for two centres), i.e. a ready-made form of the
"independent annuli" step in Lemmas 4.12-4.13 for the *radial* part; the lateral part (field restricted to
annuli) is not covered (see S-A: Markov property, Lemma A.1).

### K3.4 0-1 law and circle-average modulus (FOUND)
`LQGMetricKPZ.thick_lower_ae_unit` (`ZeroOne.lean:32`) uses the base's Cameron–Martin 0-1 law
`QuantumZipper.ZeroOneCM.measure_preimage_eq_zero_or_one_of_ratShift` (`QuantumZipper/Proofs/LQG/ZeroOneCM.lean:287`):
```lean
theorem measure_preimage_eq_zero_or_one_of_ratShift (hA : MeasurableSet A)
    (hinv : ∀ (i : I) (q : ℚ), (fun x : I → ℝ ↦ x + (q : ℝ) • fun j ↦ covK X P j i) ⁻¹' A =ᵐ[P.map fun ω j ↦ X j ω] A) :
    P ((fun ω j ↦ X j ω) ⁻¹' A) = 0 ∨ P ((fun ω j ↦ X j ω) ⁻¹' A) = 1
```
Our paper needs only *positive probability* (esssup), so this is **not** required; recorded for companion anchors
"a.s." only where an `∀ᵐ` upgrade is wanted (it would apply to events invariant under rational Cameron–Martin shifts,
which `∂𝓑_s`-events are not obviously; skip).
Circle-average continuity [HMP10 Prop 2.1]/[GHM15 Lemma 3.13, 3.15] needed by Lemma 5.18 / "perfect ⊂ thick":
`circleAvg_modulus_ae`, `circleAvg_modulus_prob`, `lem23_circleAvg_continuity` (K2.4); the Kolmogorov-Chentsov
engine is `BrownianMotion/Continuity/KolmogorovChentsov.lean` (`countable_kolmogorov_chentsov`), built.

### K3.5 What KPZ cannot give for §5.3
* A.s. lower bound `thick_lower_ae_gffPlusCont` (`LowerAS.lean:83`: `∀ᵐ ω, ofReal((dimH A).toReal − α²/2) ≤
  dimH (A ∩ thickPts H α)`, `A` Borel, `α ∈ [-2,2]`) is for **T^α only** (no ∂𝓑_s, no distances). It is the
  Euclidean thick-point dimension (1.11), not needed in our proofs except as a sanity/benchmark.
* Nothing about `D_h`-distances in `E_{z,j}`/`G_{z,n}`, geodesics avoiding bumps (Lemma 5.12/5.13), the
  `D_h(0, B_{ε_n}(z)) ∈ [s, s + ε_n^{…}]` constraint (Lemma 5.18), or `T̂^α` containment of perfect points
  (Lemma 4.15 / (perfect-contain-diam)).

## K4. Mathlib: absolute continuity, differentiation, conditioning (for Lemma 2.4/2.5 and the Markov/RN steps)

Pin: Mathlib a4c8ef0a. Signatures read from source (file:line in `MATHLIB/`).

* FOUND `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` (`MeasureTheory/Integral/IntervalIntegral/AbsolutelyContinuousFun.lean:225`):
  `{f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) : ∫ x in a..b, deriv f x = f b - f a`.
  Use: Lemma 2.5 (θ is Lipschitz, hence AC; θ(b)-θ(a) = ∫θ' ≥ c(b-a) when θ' ≥ c a.e.).
* FOUND `AbsolutelyContinuousOnInterval.ae_differentiableAt` (`MeasureTheory/Function/AbsolutelyContinuous.lean:443`):
  `(hf : AbsolutelyContinuousOnInterval f a b) : ∀ᵐ x, x ∈ uIcc a b → DifferentiableAt ℝ f x`.
  Also (names probed earlier) `LipschitzOnWith.absolutelyContinuousOnInterval`, `.intervalIntegrable_deriv`.
* FOUND `LipschitzWith.ae_differentiableAt_real` (`Analysis/BoundedVariation.lean:269`): `(h : LipschitzWith C f) : ∀ᵐ x, DifferentiableAt ℝ f x`.
* FOUND `Monotone.ae_hasDerivAt` (`Analysis/Calculus/Monotone.lean:133`):
  `(hf : Monotone f) : ∀ᵐ x, HasDerivAt f (rnDeriv hf.stieltjesFunction.measure volume x).toReal x`.
* FOUND `lintegral_image_eq_lintegral_abs_deriv_mul` (`MeasureTheory/Function/JacobianOneDim.lean:44`):
  `(hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x) (hf : InjOn f s) (g : ℝ → ℝ≥0∞) :
  ∫⁻ x in f '' s, g x = ∫⁻ x in s, ENNReal.ofReal |f' x| * g (f x)`. Use: density of θ-pushforward if strict monotonicity is available.
* FOUND (names, probed to exist): Lebesgue differentiation `IsUnifLocDoublingMeasure.ae_tendsto_average`,
  `VitaliFamily.ae_tendsto_lintegral_div`; product/conditioning `Measure.prod_apply`, `lintegral_prod`,
  `Measure.ae_ae_of_ae_prod`, `lintegral_lintegral_swap`, `IndepFun.measure_inter_preimage_eq_mul`, `condExp`,
  `condExp_indep_eq`, `condExpKernel`, `condDistrib`, `Measure.compProd`; Radon-Nikodym `Measure.rnDeriv`,
  `withDensity_rnDeriv_eq`, `setLIntegral_rnDeriv`, `AbsolutelyContinuous.ae_le`, `withDensity_apply`.
* PARTIAL/MISSING: no packaged "bounded RN derivative => P(A) <= C P'(A)" lemma (two lines via `withDensity_apply`).
  No packaged "density of a monotone bi-Lipschitz-from-below image": compiled mini-proofs (probes, deleted) of
  (i) `c*(b-a) <= θ b - θ a` from AC plus `c <= deriv θ` a.e., and (ii) `volume {x | θ x ∈ Icc s t} <= ofReal ((t-s)/c)` from
  `∀ x y, x ≤ y → c*(y-x) ≤ θ y - θ x` (via `Real.volume_le_diam`, `Metric.ediam_le`). Each about 10-25 lines. These support paper
  Lemma 2.4's bounded density of the scaled field.

## K5. Mathlib: dimension, essSup, null sets, frontier

* FOUND `dimH_le_of_hausdorffMeasure_ne_top {s} {d : ℝ≥0} (h : μH[d] s ≠ ∞) : dimH s ≤ d` (`Topology/MetricSpace/HausdorffDimension.lean:123`).
* FOUND `le_dimH_of_hausdorffMeasure_ne_zero {s} {d : ℝ≥0} (h : μH[d] s ≠ 0) : ↑d ≤ dimH s` (same file :142).
* FOUND (names verified earlier): `dimH_mono`, `dimH_iUnion`, `dimH_countable`, `hausdorffMeasure_of_lt_dimH`, `hausdorffMeasure_of_dimH_lt`,
  `dimH_le`, `Real.dimH_of_nonempty_interior`, `Real.dimH_univ_eq_finrank`, `HolderOnWith.dimH_image_le`, `LipschitzWith.dimH_image_le`,
  `AntilipschitzWith.le_dimH_image`.
* PARTIAL `essSup_eq_sInf (μ) (f) : essSup f μ = sInf {a | μ {x | a < f x} = 0}` (`MeasureTheory/Function/EssSup.lean:238`; root namespace).
  Strict inequality, versus paper (1.4) `sup{x : P[X ≥ x] > 0}`. Also found: `ae_le_essSup`, `ae_lt_of_essSup_lt`, `meas_essSup_lt`,
  `essSup_le_of_ae_le`, `essSup_congr_ae`, `essSup_mono_ae`. MISSING (not found): `lt_essSup_iff`, `essSup_le_iff`.
  Use: Thm 1.1/1.2 and Props 5.19-5.20 are esssup statements; a bridge lemma is needed (small, expected under 30 lines).
* FOUND `measure_limsup_atTop_eq_zero {s : ℕ → Set α} (hs : ∑' i, μ (s i) ≠ ∞) : μ (limsup s atTop) = 0` (`MeasureTheory/OuterMeasure/BorelCantelli.lean:62`). Use: Prop 2.2 and Lemma 2.6 summation over scales.
* FOUND null/outer-measure tools: `measure_toMeasurable`, `NullMeasurableSet.exists_measurable_subset_ae_eq`, `measure_mono_null`, `measure_iUnion_null`
  (P of a non-measurable set is the outer measure, which matches esssup over non-measurable events).
* PARTIAL frontier: `frontier_ball_subset_sphere`, `frontier_lt_subset_eq`, `frontier_le_subset_eq`, `frontier_eq_closure_inter_closure`,
  `frontier_closure_subset`. The identity ∂𝓑_s = {D_h = s} (length space, radius not attained) is MISSING; needs a project lemma.
* FOUND analysis: `Real.tendsto_log_nhdsGT_zero`, `Real.isLittleO_log_id_atTop`, `Metric.ediam_closure`, `Metric.ediam_le`,
  `IsCompact.exists_isMaxOn`, `lowerSemicontinuous_iSup`, `Measurable.iSup`, `Measurable.limsup`.
* MISSING: any measurability of `thickPts` or of metric thick points (needed if Thm 1.1 is stated for T̂^α ∩ ∂𝓑_s with Borel X).

## K6. Other libraries in the base package (base path `.lake/packages/lean-formalizations/LQGMetric/`)

* PARTIAL a.s. geodesic existence. `LQGMetric.GM.gm_S1_1` (`Papers/GM/S2/Geodesics.lean:114`):
  `(h38 : DFGPSLem3_8) (hγ : 0 < γ) (hγ2 : γ < 2) (hD : IsWeakLQGMetric γ D c) {Ω} [MeasurableSpace Ω] (P) [IsProbabilityMeasure P] (h : Ω → DistC)
  (hh : IsWholePlaneGFF h P) : ∀ᵐ ω ∂P, ∀ z w : ℂ, ∃ η, IsGeod01 (D (h ω)) z w η`.
  It is conditional on `DFGPSLem3_8`. The composition `GM.gm_S1_1 (CONFW.dfgpsLem3_8_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21)
  hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) P h hh` compiled in a probe earlier and discharged the hypothesis (needs imports
  `LQGMetricKPZ.Internal.BaseInputs`, `LQGMetric.Papers.GM.S2.Geodesics`, `LQGMetric.Papers.CONF.S3Sec3W1`). Axioms of the composition were
  checked in that probe and printed only the standard three. Use: geodesics for Lemmas 2.5, 2.6, Prop 2.7 and Sections 4-5.
* FOUND `LQGMetric.MetricGeometry.exists_shortest_path [ProperSpace X] (hX : IsLengthSpace X) (x y : X)` (`Metric/LengthGeodesic.lean:108`);
  `exists_pathLength_eq_edist` (:44); `setEDist`, `IsCompact.exists_setEDist_eq_edist` (`Metric/SetDist.lean:31,81`); `GM.properSpace_of_bcpt`, `GM.exists_isGeod01_of_bcpt` (`Papers/GM/S2/Geodesics.lean:40,56`); `CONF.exists_geodL_frontier` (`Papers/CONF/L2_4B.lean:53`); `DFGPS.P43.exists_cross_times` (`Papers/DFGPS/P4_3Cross.lean:29`).
* FOUND measurability: `GM.measurable_setDist (A B : Set ℂ) : Measurable fun d : ContMetric => setDist d A B` (`Papers/GM/S3/GoodAnnulusMeas4a.lean:175`);
  `GM.measurable_setDist_sphere` (`Papers/GM/S5/Event5Link.lean:55`). `measurable_internal` also exists (S-A territory).
* PARTIAL Weyl scaling / θ monotonicity: `weylScale_mono (hfg : ∀ x, ξ * f x ≤ η * g x) : weylScale ξ f D z w ≤ weylScale η g D z w`
  (`Metric/WeylBasic.lean:124`), `weylScale_mono_of_le` (:129), `dist_addFun_mem_Icc_of_weyl` (`Metric/WeylLQG.lean:49`),
  `IsStrongLQGMetric.ae_dist_addConst`, `curveLength_weyl_le`, `le_curveLength_weyl` (`Metric/WeylLength.lean`).
  These give monotone, Lipschitz θ(x) = D_{h+xφ}. MISSING: the quantitative lower bound on θ' (paper Lemma 2.5).
* PARTIAL ball boundaries: `Blueprint.ballM` (`Blueprint/M2Defs.lean:69`), `Blueprint.filledBall` (:74), `GM.jb_frontier_subset_closure` (`Papers/GM/S4/JordanBasic.lean:175`). No proof of ∂ball = sphere.
* MISSING/UNUSABLE: `SmallGammaGeodesics`, `GaussianLQG` (unbuilt, cannot be imported). `LQGDimension` concerns d_γ only. `QuantumZipper` Frostman lemmas are GFF-regularity, not dimension. `BrownianMotion` has Kolmogorov-Chentsov (`countable_kolmogorov_chentsov`), already used by KPZ.

## Ranked gap list (most blocking first)

1. Generic "events => positive-probability finite-energy measure" glue (Prop 5.19): KPZ's `exists_event_perfect_measure` is perfect-point-specific; we need
   abstract events/cells, the truncation F_C (mean >= c, not exactly 1), disjoint cells instead of overlapping balls, near/far pair kernel. Medium (150-250 lines, pattern known).
2. Lemma 2.5 (θ' lower bound from geodesic crossing the annulus under h + xφ): absent from base and KPZ. Mathlib AC/FTC part is cheap (K4).
3. Metric thick points T̂^α: no definition, no measurability, no Lemma 2.1 analogue, no Lemma 2.8, and the new Lemma 5.18 (perfect points lie in T̂^α). Cover lemmas reusable (K2.5).
4. Assembly of Lemma 2.3 and Prop 2.2 from `lem_3_1_internal`, `lem27` and base negative moments (normalisations differ: sup over balls, annulus form, alpha-dependent exponents).
5. Negative moments of D_h(0,∂O): need base `cross_neg_moment` via Prop3_1 (wiring not confirmed here).
6. essSup bridge (K5) between Mathlib `essSup` and the paper's (1.4).
7. ∂𝓑_s = {D_h = s} and filledBall vs ball.
8. Measurability of random sets (thickPts, T̂^α, ball boundary); mitigated by the all-X variant `prop25_normalized` (K1.7).
9. Non-vacuity witness for a normalized whole-plane GFF (`hypotheses_satisfiable` gives only `IsGFFPlusCont`); RN-bound => probability-bound packaging; whole-plane Markov and Cameron-Martin lemmas (S-A's domain).
