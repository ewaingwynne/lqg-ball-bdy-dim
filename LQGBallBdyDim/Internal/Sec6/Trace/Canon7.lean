import LQGBallBdyDim.Internal.Sec6.Trace.Cond7TLocal
import LQGBallBdyDim.Internal.Sec6.Lemma63Version
import LQGBallBdyDim.Internal.Sec4.Lemma43
import LQGBallBdyDim.Infrastructure.GFF.WholePlaneMarkov
import LQGMetric.Field.ExistGFF
import LQGMetric.Field.ZeroBoundaryLaw

/-!
# Canonical condition 7 (a single choice of `lo, hi` depending only on the law of the field)

Gwynne, arXiv:1909.08588, condition 7 of `E_{z,j}` (`source/paper.txt` L1365-L1372), Lemma 4.3
(L1441-L1457), Lemma 6.4 (L3246-L3262), (4.17), and Lemma 6.11 (L3560-L3600).

`Trace.lemma_6_4_trace` produces `lo, hi, mv` per triple `(P, h, H)`.  Here one choice is fixed for all
triples: the output of `lemma_6_4_trace` for a reference normalized field (built from
`GFFExist.exists_wholePlaneGFF` and `exists_markovDecomp`).  By law uniqueness of the normalized
whole-plane GFF (`GFFLaw.map_eq_of_normalized_ae`) and of the zero-boundary GFF
(`IsZeroBoundaryGFF.map_eq`) every statement of `lemma_6_4_trace` that only involves laws holds for every
other normalized field with a Markov decomposition on `𝔻`.

* `Canon7Spec A lo hi mv` : the Prop-package; `exists_canon7 A` is its satisfiability lemma.
* `canLo A`, `canHi A`, `canMv A`, `c7can A L := cond7T (canLo A) (canHi A) L`.
* `prob_cond7Ev_can` : `P[h ∈ cond7Ev (c7can A L) z j] ≥ 1 - ε` for `L ≥ L₀(A, ε)`, every whole-plane GFF
  `h`, `z`, `j` (Lemma 6.4 applied to the rescaled field, which is normalized).
* `comparison_4_17_can` : (4.17) at unit scale with the canonical `c7can`.
* `aeEventIn_cond7Ev_can` : locality (the hypothesis `h7` of `lemma_4_3_of_cond7`).
* `lemma_4_3` : Lemma 4.3 for `c7 := c7can p.A L`, unconditional.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal
open TopologicalSpace
open LQGMetric
open LQGMetric.Blueprint (ballO AEEventIn fieldSigmaClosed)

namespace LQGBallBdyDim

namespace Trace

/-- two normalized whole-plane GFFs have the same law -/
theorem map_eq_of_isNormalized {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {h : Ω → DistC}
    {h' : Ω' → DistC} (hh : IsNormalizedWPGFF h P) (hh' : IsNormalizedWPGFF h' P') :
    P.map h = P'.map h' :=
  GFFLaw.map_eq_of_normalized_ae (GFFLaw.integral_bumpTest 0 0) (measurable_circleAvg_left 1 0) hh.1 hh'.1
    (CircleAvg.ae_circleAvg_addConst hh.1 0 one_pos) (CircleAvg.ae_circleAvg_addConst hh'.1 0 one_pos)
    hh.2 hh'.2

/-- the law of `h|_{B_{1/3}}` as a statement about `P.map h` -/
theorem map_restrict_eq {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {h : Ω → DistC}
    {h' : Ω' → DistC} (hh : IsNormalizedWPGFF h P) (hh' : IsNormalizedWPGFF h' P') (V : Opens ℂ) :
    P.map (fun ω => restrictTo V (h ω)) = P'.map (fun ω => restrictTo V (h' ω)) := by
  have e := map_eq_of_isNormalized hh hh'
  have hm := (measurable_restrictTo V)
  rw [show (fun ω => restrictTo V (h ω)) = restrictTo V ∘ h from rfl,
    show (fun ω => restrictTo V (h' ω)) = restrictTo V ∘ h' from rfl,
    ← Measure.map_map hm hh.1.measurable, ← Measure.map_map hm hh'.1.measurable, e]

/-- the package `lo, hi, mv` of Lemma 6.4 at the trace level, valid for every normalized field with a
Markov decomposition on `𝔻` (all statements are about laws). -/
def Canon7Spec (A : ℝ) (lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞)
    (mv : harmClass A → (ℕ × Bool → ℝ) → ℝ≥0∞) : Prop :=
  Measurable lo ∧ Measurable hi ∧ (∀ f, Measurable (mv f)) ∧ (∀ f y, lo y ≤ mv f y ∧ mv f y ≤ hi y) ∧
  (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC},
      IsNormalizedWPGFF h P →
      P ((fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' (cond7T lo hi L)ᶜ) ≤ ε) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h hz : Ω → DistC},
    IsNormalizedWPGFF h P →
    IsZeroBoundaryGFF (ballO 0 1) (fun ω => restrictTo (ballO 0 1) (hz ω)) P →
    ∀ f : harmClass A,
      (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity
          (fun x => mv f (traceIn (1 / 3) x)) =
        P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
          (restrictTo (ballO 0 1) (hz ω) + shiftDist f.1 f.2.1)

/-- **Satisfiability of `Canon7Spec`.** -/
theorem exists_canon7 (A : ℝ) :
    ∃ (lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞) (mv : harmClass A → (ℕ × Bool → ℝ) → ℝ≥0∞),
      Canon7Spec A lo hi mv := by
  obtain ⟨Ω₀, m₀, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  have hn₀ := isNormalizedWPGFF_rescaledField hh₀ one_pos (0 : ℂ)
  set g₀ : Ω₀ → DistC := fun ω => rescaledField 1 0 (h₀ ω) with hg₀
  obtain ⟨hhar₀, hz₀, H₀⟩ := exists_markovDecomp P₀ hn₀ (ballO 0 1) (by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : ‖x‖ < 1 := by simpa [ballO] using hx
    have h2 : ‖x‖ = 1 := by simpa using hx'
    linarith)
  obtain ⟨lo, hi, mv, h1, h2, h3, h4, h5, h6⟩ := lemma_6_4_trace A hn₀ H₀
  refine ⟨lo, hi, mv, h1, h2, h3, h5, ?_, ?_⟩
  · intro ε hε
    obtain ⟨L, hL, hLε⟩ := h6 ε hε
    refine ⟨L, hL, fun L' hL' Ω _ P _ h hh => ?_⟩
    have hmeas : MeasurableSet (cond7T lo hi L')ᶜ := (measurableSet_cond7T h1 h2 L').compl
    have hlaw := map_restrict_eq hh hn₀ (ballO 0 (1 / 3))
    have hm1 : Measurable fun ω => restrictTo (ballO 0 (1 / 3)) (h ω) :=
      (measurable_restrictTo _).comp hh.1.measurable
    have hm0 : Measurable fun ω => restrictTo (ballO 0 (1 / 3)) (g₀ ω) :=
      (measurable_restrictTo _).comp hn₀.1.measurable
    have e1 : P ((fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' (cond7T lo hi L')ᶜ) =
        P₀ ((fun ω => restrictTo (ballO 0 (1 / 3)) (g₀ ω)) ⁻¹' (cond7T lo hi L')ᶜ) := by
      rw [← Measure.map_apply hm1 hmeas, ← Measure.map_apply hm0 hmeas, hlaw]
    rw [e1]
    refine le_trans (measure_mono ?_) (hLε)
    intro ω hω hω'
    exact hω (RN.goodSet_mono (by linarith) hL' hω')
  · intro Ω _ P _ h hz hh hZ f
    rw [map_restrict_eq hh hn₀]
    have hz1 := hZ.map_eq H₀.zeroBoundary
    have hmap : ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') (z' : Ω' → DistC),
        Measurable (fun ω => restrictTo (ballO 0 1) (z' ω)) →
        Q.map (fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (restrictTo (ballO 0 1) (z' ω) + shiftDist f.1 f.2.1)) =
          (Q.map fun ω => restrictTo (ballO 0 1) (z' ω)).map
            (fun y => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + shiftDist f.1 f.2.1)) := by
      intro Ω' _ Q z' hm
      have hmm : Measurable fun y : DistOn (ballO 0 1) =>
          GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + shiftDist f.1 f.2.1) :=
        (GM.measurable_distRes _ _).comp (measurable_distOn_iff.2 fun φ =>
          (measurable_distOn_apply φ).add_const _)
      rw [Measure.map_map hmm hm]; rfl
    rw [hmap P hz hZ.measurable, hz1, ← hmap P₀ hz₀ H₀.zeroBoundary.measurable]
    exact h4 f

/-! ### The canonical choice -/

/-- the canonical lower bound of the sandwich (depends only on the class parameter `A`) -/
def canLo (A : ℝ) : (ℕ × Bool → ℝ) → ℝ≥0∞ := (exists_canon7 A).choose

/-- the canonical upper bound of the sandwich -/
def canHi (A : ℝ) : (ℕ × Bool → ℝ) → ℝ≥0∞ := (exists_canon7 A).choose_spec.choose

/-- the canonical versions of the densities -/
def canMv (A : ℝ) : harmClass A → (ℕ × Bool → ℝ) → ℝ≥0∞ :=
  (exists_canon7 A).choose_spec.choose_spec.choose

theorem canon7_spec (A : ℝ) : Canon7Spec A (canLo A) (canHi A) (canMv A) :=
  (exists_canon7 A).choose_spec.choose_spec.choose_spec

theorem measurable_canLo (A : ℝ) : Measurable (canLo A) := (canon7_spec A).1

theorem measurable_canHi (A : ℝ) : Measurable (canHi A) := (canon7_spec A).2.1

/-- **The canonical condition 7** (unit scale): a measurable set of fields on `B_{1/3}(0)`, depending only
on `(A, L)`. -/
def c7can (A L : ℝ) : Set (DistOn (ballO 0 (1 / 3))) := cond7T (canLo A) (canHi A) L

theorem measurableSet_c7can (A L : ℝ) : MeasurableSet (c7can A L) :=
  measurableSet_cond7T (measurable_canLo A) (measurable_canHi A) L

theorem c7can_eq (A L : ℝ) : c7can A L = traceIn (1 / 3) ⁻¹' RN.goodSet (canLo A) (canHi A) L := rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- **Lemma 6.4 / Lemma 6.11 condition a, canonical form**: for every `A` and `ε ≠ 0` there is `L₀ ≥ 1`
such that for all `L ≥ L₀`, every whole-plane GFF `h` (any additive constant), `z` and `j`:
`P[h ∈ cond7Ev (c7can A L) z j] ≥ 1 - ε`.  (The rescaled field `h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)` is
normalized, hence has the law of the reference field.) -/
theorem prob_cond7Ev_can (A : ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' cond7Ev (c7can A L) z j)ᶜ ≤ ε ∧ 1 - ε ≤ P (h ⁻¹' cond7Ev (c7can A L) z j) := by
  obtain ⟨L₀, hL₀, H⟩ := (canon7_spec A).2.2.2.2.1 ε hε
  refine ⟨L₀, hL₀, fun L hL Ω _ P _ h hh z j => ?_⟩
  have hn := isNormalizedWPGFF_rescaledField hh (epsJ_pos (j - 1)) z
  have h1 : P (h ⁻¹' cond7Ev (c7can A L) z j)ᶜ ≤ ε := by
    have := H L hL P hn
    exact this
  refine ⟨h1, ?_⟩
  have hS : MeasurableSet (h ⁻¹' cond7Ev (c7can A L) z j) :=
    (measurableSet_cond7Ev (measurableSet_c7can A L) z j).preimage hh.measurable
  rw [prob_compl_eq_one_sub hS] at h1
  calc 1 - ε ≤ 1 - (1 - P (h ⁻¹' cond7Ev (c7can A L) z j)) := tsub_le_tsub_left h1 _
    _ = P (h ⁻¹' cond7Ev (c7can A L) z j) := by
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- **(4.17) at unit scale with the canonical condition 7.** -/
theorem comparison_4_17_can [IsProbabilityMeasure P] (A : ℝ) (hh : IsNormalizedWPGFF h P)
    {hhar hz : Ω → DistC} (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) {L : ℝ}
    {G' : Set (DistOn (ballO 0 (1 / 3)))} (hG' : MeasurableSet G') (hsub : G' ⊆ c7can A L) :
    ∃ a' : Ω → DistOn (ballO 0 1),
      Measurable[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] a' ∧
      (fun ω => restrictTo (ballO 0 1) (hhar ω)) =ᵐ[P] a' ∧
      (∀ S : Set Ω, MeasurableSet[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] S →
        P (S ∩ (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' G') =
          ∫⁻ ω in S, shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∂P) ∧
      ∀ᵐ ω ∂P, harmPartMem A hhar ω →
        ENNReal.ofReal L⁻¹ * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' ≤
            shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∧
          shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ≤
            ENNReal.ofReal L * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' :=
  comparison_4_17 (Mv := fun f x => canMv A f (traceIn (1 / 3) x))
    (lo := fun x => canLo A (traceIn (1 / 3) x)) (hi := fun x => canHi A (traceIn (1 / 3) x)) hh H
    ((canon7_spec A).2.2.2.2.2 P hh H.zeroBoundary)
    (fun f _ => (canon7_spec A).2.2.2.1 f _) hG' hsub

/-- **Locality of the canonical condition 7** (the hypothesis `h7` of `lemma_4_3_of_cond7`). -/
theorem aeEventIn_cond7Ev_can (hh : IsWholePlaneGFF h P) (A L : ℝ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond7Ev (c7can A L) z j) :=
  aeEventIn_cond7Ev_trace hh z hj
    (RN.measurableSet_goodSet (measurable_canLo A) (measurable_canHi A) L)

/-- **Lemma 4.3, unconditional**: for the canonical condition 7, `E_{z,j}` (`j ≥ 1`) is a.s. equal to an
event of `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`. -/
theorem lemma_4_3 (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) [IsProbabilityMeasure P]
    (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (L : ℝ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' Ezj p μ (c7can p.A L) z j) :=
  lemma_4_3_of_cond7 p hD hh μ (c7can p.A L) z hj (aeEventIn_cond7Ev_can hh p.A L z hj)

end Trace

end LQGBallBdyDim
