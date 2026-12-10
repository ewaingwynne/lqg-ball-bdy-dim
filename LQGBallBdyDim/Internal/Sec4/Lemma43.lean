import LQGBallBdyDim.Internal.Sec4.Lemma43Metric
import LQGBallBdyDim.Internal.Sec4.Lemma43Harm
import LQGBallBdyDim.Internal.Sec4.Lemma43Trace

/-!
# Lemma 4.3 (assembly) and the scale-0 locality (4.8)

* `lemma_4_3_of_cond7` : the locality of `E_{z,j}` (Lemma 4.3), whose only hypothesis is the locality of the
  condition-7 event `h ⁻¹' cond7Ev c7 z j` (Lemma 4.4; to be supplied by the trace-determined condition 7).
  Conditions 1-6 are proved in `Lemma43Circle`, `Lemma43Metric`, conditions 8, 9 in `Lemma43Harm`, condition 10 (trace form) in `Lemma43Trace`.
* `measurableSet_Ez0_traceSigma` : `E_{z,0} ∈ σ(h|_{∂B_{ε_0}(z)})` (4.8), exactly (no a.s. needed).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open LQGMetric.Blueprint (AEEventIn)
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable (p : EvPar)

theorem preimage_Ezj_eq {Ω : Type} (h : Ω → DistC) (μ : Measure DistC)
    (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) (j : ℕ) :
    h ⁻¹' Ezj p μ c7 z j =
      (h ⁻¹' (cond1 p z j ∩ cond2 p z j ∩ cond5 p z j) ∩ h ⁻¹' cond10 p μ z j ∩
        h ⁻¹' (cond3 p z j ∩ cond4 p z j ∩ cond6 p z j)) ∩
        h ⁻¹' (cond7Ev c7 z j ∩ cond8 p z j ∩ cond9 p z j) := by
  ext ω
  simp only [Ezj, Ezj16, mem_preimage, mem_inter_iff]
  tauto

/-- **Lemma 4.3** for `E_{z,j}` (`j ≥ 1`), modulo the locality `h7` of condition 7 (Lemma 4.4). -/
theorem lemma_4_3_of_cond7 (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P)
    (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) {j : ℕ} (hj : 1 ≤ j)
    (h7 : AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond7Ev c7 z j)) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' Ezj p μ c7 z j) := by
  rw [preimage_Ezj_eq]
  refine aeEventIn_inter (aeEventIn_inter (aeEventIn_inter (aeEventIn_circle_part p hh z hj)
    (aeEventIn_cond10 p hh μ z hj)) (aeEventIn_metric_part p hD hh z hj)) ?_
  rw [preimage_inter, preimage_inter]
  exact aeEventIn_inter (aeEventIn_inter h7 (aeEventIn_cond8 p hh z hj)) (aeEventIn_cond9 p hh z hj)

/-! ### (4.8): `E_{z,0} ∈ σ(h|_{∂B_{ε_0}(z)})` -/

theorem measurable_trace_coords (z : ℂ) (r : ℝ) :
    Measurable[traceSigma z r] fun f : DistC => ((circleAvg f r z, fun k => cmode f z r k),
      fun k => smode f z r k) := comap_measurable _

theorem measurableSet_Ez0_traceSigma (μ : Measure DistC) (z : ℂ) :
    MeasurableSet[traceSigma z (epsJ 0)] (Ez0 p μ z) := by
  have hT := measurable_trace_coords z (epsJ 0)
  have hC : ∀ k, Measurable[traceSigma z (epsJ 0)] fun f : DistC => cmode f z (epsJ 0) k :=
    fun k => (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst) |>.comp hT
  have hS : ∀ k, Measurable[traceSigma z (epsJ 0)] fun f : DistC => smode f z (epsJ 0) k :=
    fun k => (measurable_pi_apply k).comp measurable_snd |>.comp hT
  have hb : ∀ u : ℂ, Measurable[traceSigma z (epsJ 0)] fun f : DistC =>
      harmBall f z (epsJ 0) u := fun u =>
    @measurable_modeSum DistC (traceSigma z (epsJ 0)) _ _ _ _ hC hS
  have ho : ∀ u : ℂ, Measurable[traceSigma z (epsJ 0)] fun f : DistC =>
      harmOut f z (epsJ 0 / 3) (epsJ 0) u := fun u =>
    @measurable_modeSum DistC (traceSigma z (epsJ 0)) _ _ _ _ hC hS
  have e8 : cond8 p z 0 = ⋂ u ∈ ratPts ∩ ball z (epsJ 0 / 2),
      {f | |harmBall f z (epsJ 0) u| ≤ p.A} := by ext f; simp [cond8]
  have e9 : cond9Out p z 0 = ⋂ u ∈ ratPts ∩ (Blueprint.annulus z (epsJ 0 / 3) (epsJ 0 / 2) : Set ℂ),
      {f | |harmOut f z (epsJ 0 / 3) (epsJ 0) u| ≤ p.A} := by ext f; simp [cond9Out]
  have h10 : MeasurableSet[traceSigma z (epsJ 0)] (cond10Zero p μ z) :=
    measurableSet_le measurable_const (stronglyMeasurable_condExp (m := traceSigma z (epsJ 0))).measurable
  unfold Ez0
  have hA : Measurable[traceSigma z (epsJ 0)] fun f : DistC => circleAvg f (epsJ 0) z :=
    (measurable_fst.comp measurable_fst).comp hT
  have h1 : MeasurableSet[traceSigma z (epsJ 0)] (cond1Zero p z) :=
    measurableSet_le (continuous_abs.measurable.comp hA) measurable_const
  refine (@MeasurableSet.inter _ (traceSigma z (epsJ 0)) _ _ (@MeasurableSet.inter _ (traceSigma z (epsJ 0)) _ _ h1 ?_) ?_).inter h10
  · rw [e8]
    exact @MeasurableSet.biInter _ _ (traceSigma z (epsJ 0)) _ _ (countable_ratPts.mono inter_subset_left)
      fun u _ => measurableSet_le (continuous_abs.measurable.comp (hb u)) measurable_const
  · rw [e9]
    exact @MeasurableSet.biInter _ _ (traceSigma z (epsJ 0)) _ _ (countable_ratPts.mono inter_subset_left)
      fun u _ => measurableSet_le (continuous_abs.measurable.comp (ho u)) measurable_const

end LQGBallBdyDim
