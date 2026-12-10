import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Final
import LQGMetricKPZ.Frozen.Defs.ThickPts

/-!
# Theorem 1.2, upper bounds: the five statements

Assembly of the Theorem 1.2 upper bounds (paper.txt:L949-L1010) with the exact hypotheses and conclusions
of the frozen anchors `thm_1_2_empty`, `thm_1_2_euclid_{metric,both}_ae_le`,
`thm_1_2_quantum_{metric,both}_ae_le`:

* `thm12_empty`: a.s. `∂𝓑_s ∩ T̂^α = ∅` for `α` outside the closed interval (for `α ∈ [-2, 2]` from
  `ae_ballBdy_inter_metricThick_empty`, for `|α| > 2` from the Hölder event);
* `thm12_euclid_metric`: the Euclidean upper bound for `α` in the closed interval;
* `thm12_quantum_metric`: Lemma 2.8 (`dimQ_inter_metricThickPts_le`) applied to the Euclidean bound;
* the `both` versions follow by monotonicity of `dim_H` and `dim^γ_H`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem thm12_empty {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∉ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∀ᵐ ω ∂P, ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α = ∅ := by
  have hc : expC γ α < 0 := by
    by_contra hcon
    exact hα ((mem_Icc_iff_expC_nonneg hγ0 hγ2 α).2 (not_lt.1 hcon))
  by_cases h2 : -2 ≤ α ∧ α ≤ 2
  · exact ae_ballBdy_inter_metricThick_empty hγ0 hγ2 hD P hh hs h2.2 h2.1 hc
  · have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, metricThickPts γ (D (h ω)) α ∩ upperAnnV n = ∅ := by
      rw [ae_all_iff]; intro n
      exact ae_metricThickPts_inter_annV_empty hγ0 hγ2 hD P hh h2 n
    filter_upwards [hall] with ω hω
    refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hzB, hzT⟩ => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((ballBdy_eq_iUnion hs (D := D (h ω))) ▸ hzB)
    have : z ∈ metricThickPts γ (D (h ω)) α ∩ upperAnnV n := ⟨hzT, hn.2⟩
    rw [hω n] at this
    exact this

theorem thm12_euclid_metric {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∀ᵐ ω ∂P, dimH (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α) ≤ ENNReal.ofReal (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2) := by
  obtain ⟨h1, h2⟩ := two_mem_of_mem_Icc hγ0 hγ2 hα
  exact ae_dimH_ballBdy_inter_metricThick_le hγ0 hγ2 hD P hh hs h2 h1
    ((mem_Icc_iff_expC_nonneg hγ0 hγ2 α).1 hα)

theorem thm12_euclid_both {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    {H : ℝ → ℂ → Ω → ℝ} (_hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∀ᵐ ω ∂P, dimH (ballBdy (D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α) ≤ ENNReal.ofReal (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2) := by
  filter_upwards [thm12_euclid_metric hγ0 hγ2 hD P hh hs hα] with ω hω
  refine le_trans (dimH_mono ?_) hω
  intro z hz
  exact ⟨hz.1.1, hz.2⟩

theorem thm12_quantum_metric {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α) ≤ ENNReal.ofReal ((2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) := by
  obtain ⟨_, h2⟩ := two_mem_of_mem_Icc hγ0 hγ2 hα
  have hb : 0 < xiGamma γ * (Q γ - α) :=
    mul_pos (Params.xi_pos hγ0) (by linarith [Params.Q_gt_two hγ0 hγ2])
  have hval : ENNReal.ofReal (expC γ α) / ENNReal.ofReal (xiGamma γ * (Q γ - α)) =
      ENNReal.ofReal ((2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) := by
    rw [← ENNReal.ofReal_div_of_pos hb]
    congr 1
    have : expC γ α = (2 - α ^ 2 / 2) - xiGamma γ * (Q γ - α) := by unfold expC; ring
    rw [this, sub_div, div_self hb.ne']
  filter_upwards [thm12_euclid_metric hγ0 hγ2 hD P hh hs hα] with ω hω
  rw [← hval]
  refine (dimQ_inter_metricThickPts_le γ (D (h ω)) α _ hb).trans ?_
  gcongr
  exact hω

theorem thm12_quantum_both {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    {H : ℝ → ℂ → Ω → ℝ} (_hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α) ≤ ENNReal.ofReal ((2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) := by
  filter_upwards [thm12_quantum_metric hγ0 hγ2 hD P hh hs hα] with ω hω
  refine le_trans (dimH_mono (image_mono ?_)) hω
  intro z hz
  exact ⟨hz.1.1, hz.2⟩

end LQGBallBdyDim

end
