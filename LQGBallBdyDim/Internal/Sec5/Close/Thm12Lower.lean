import LQGBallBdyDim.Internal.Sec5.Close.Prop520
import LQGMetricKPZ.Frozen.Anchors.prop_2_5

/-!
# Theorem 1.2, lower bounds (providers of the four `thm_1_2_*_lower` anchors)

Gwynne, arXiv:1909.08588, proof of Theorem 1.2 lower bounds (`source/paper.txt` L3162-L3175).

* Euclidean: `prop_5_20` and monotonicity of `dim_H`.
* Quantum: the pathwise lower bound `prop_2_5` of [GP19b] (sealed KPZ anchor), applied to the *closed* set `X` of
  `prop_5_20` (so no measurability of `∂𝓑_s ∩ 𝒯̂^α` is needed), gives `dim^γ X ≥ dim_H X / (ξ(Q - α))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem thm_1_2_euclid_both_lower_proof {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) {Δ : ℝ} (hΔ : Δ < 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (ballBdy (D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α) := by
  obtain ⟨E, hEm, hEP, hE⟩ := prop_5_20 hγ0 hγ2 hD hα P h hh hs hH (Δ := Δ) (by linarith)
  refine ⟨E, hEm, hEP, fun ω hω => ?_⟩
  obtain ⟨X, -, hX, hXd⟩ := hE ω hω
  exact hXd.trans (dimH_mono hX)

theorem thm_1_2_euclid_metric_lower_proof {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) {Δ : ℝ} (hΔ : Δ < 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α) := by
  obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hh.1
  obtain ⟨E, hEm, hEP, hE⟩ := thm_1_2_euclid_both_lower_proof hγ0 hγ2 hD P hh hs hH hα hΔ
  exact ⟨E, hEm, hEP, fun ω hω => (hE ω hω).trans (dimH_mono fun z hz => ⟨hz.1.1, hz.2⟩)⟩

/-- the quantum lower bound for `∂𝓑_s ∩ 𝒯^α ∩ 𝒯̂^α` -/
theorem thm_1_2_quantum_both_lower_proof {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) {Δ : ℝ} (hΔ : Δ < (2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α) := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hαQ : α < Q γ := lt_Q_of_mem_Icc hγ0 hγ2 (Ioo_subset_Icc_self hα)
  have ha : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (sub_pos.2 hαQ)
  set a : ℝ := xiGamma γ * (Q γ - α) with ha_def
  have hlt : α ^ 2 / 2 + a < 2 := by
    obtain ⟨h1, h2⟩ := hα
    have habs : |α - xiGamma γ| < Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2) :=
      abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have := (Real.lt_sqrt (abs_nonneg _)).1 habs
    rw [sq_abs] at this
    nlinarith
  have hΔ' : max Δ 0 * a < 2 - α ^ 2 / 2 - a := by
    rcases le_total Δ 0 with h0 | h0
    · rw [max_eq_right h0, zero_mul]; linarith
    · rw [max_eq_left h0]
      have : Δ < (2 - α ^ 2 / 2) / a - 1 := hΔ
      have h3 : Δ + 1 < (2 - α ^ 2 / 2) / a := by linarith
      rw [lt_div_iff₀ ha] at h3
      nlinarith
  obtain ⟨E, hEm, hEP, hE⟩ := prop_5_20 hγ0 hγ2 hD hα P h hh hs hH (Δ := max Δ 0 * a) hΔ'
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh.1
  have h25 := LQGMetricKPZ.prop_2_5 hγ0 hγ2 hD P hgp hH (mem_Icc_two_of_mem_Icc hγ0 hγ2 (Ioo_subset_Icc_self hα))
  obtain ⟨E', hE'm, hE'E, hE'P, hE'⟩ := exists_event_inter_ae hEm hEP h25
  refine ⟨E', hE'm, hE'P, fun ω hω => ?_⟩
  obtain ⟨X, hXc, hX, hXd⟩ := hE ω (hE'E hω)
  have hXT : X ⊆ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α := fun z hz => (hX hz).1.2
  have h1 := hE' ω hω X hXc.measurableSet
  rw [inter_eq_left.2 hXT] at h1
  have h2 : ENNReal.ofReal (max Δ 0) ≤ dimH X / ENNReal.ofReal a := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ha).ne') (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (le_max_right _ _)]
    exact hXd
  have h3 : LQGMetricKPZ.dimQ (D (h ω)) X ≤ LQGMetricKPZ.dimQ (D (h ω))
      (ballBdy (D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α) :=
    dimH_mono (image_mono hX)
  exact (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans (h2.trans (h1.trans h3))

theorem thm_1_2_quantum_metric_lower_proof {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) {Δ : ℝ} (hΔ : Δ < (2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α) := by
  obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hh.1
  obtain ⟨E, hEm, hEP, hE⟩ := thm_1_2_quantum_both_lower_proof hγ0 hγ2 hD P hh hs hH hα hΔ
  exact ⟨E, hEm, hEP, fun ω hω => (hE ω hω).trans (dimH_mono (image_mono fun z hz => ⟨hz.1.1, hz.2⟩))⟩

end LQGBallBdyDim
