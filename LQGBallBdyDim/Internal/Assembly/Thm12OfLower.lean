import LQGBallBdyDim.Infrastructure.EssSup
import LQGBallBdyDim.Frozen.Anchors.thm_1_2_euclid_metric_ae_le
import LQGBallBdyDim.Frozen.Anchors.thm_1_2_euclid_both_ae_le
import LQGBallBdyDim.Frozen.Anchors.thm_1_2_quantum_metric_ae_le
import LQGBallBdyDim.Frozen.Anchors.thm_1_2_quantum_both_ae_le

/-!
# Theorem 1.2 (essential supremum) from the sealed `_ae_le` and the `_lower` statement

Conditional helpers (distinct names, ruling R2 packaging).  Each `thm_1_2_X_of_lower` proves the frozen
essential-supremum statement `thm_1_2_X` from

* the sealed almost-sure upper bound `thm_1_2_X_ae_le` (α in the open interval is in the closed one), and
* the frozen `thm_1_2_X_lower` statement, taken as the hypothesis `hlower` (quantified over `Δ` exactly as
  in the anchor, with all other data of the anchor already in scope).

When the `_lower` anchor is sealed, the provider of `thm_1_2_X` is the one-line call
`thm_1_2_X_of_lower hγ0 hγ2 hD P hh hs hα (thm_1_2_X_lower hγ0 hγ2 hD P hh hs hα)`.
The hypothesis is a genuine statement (it is the frozen anchor), not a defined `Prop` package.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- Theorem 1.2, Euclidean, `∂𝓑_s ∩ T̂^α`, from the lower-bound statement. -/
theorem thm_1_2_euclid_metric_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)))
    (hlower : ∀ {Δ : ℝ}, Δ < 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α)) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α)) =
      ENNReal.ofReal (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2) :=
  esssupP_eq_ofReal_of_bounds P _ _
    (thm_1_2_euclid_metric_ae_le hγ0 hγ2 hD P hh hs (Ioo_subset_Icc_self hα))
    (fun _ hΔ => hlower hΔ)

/-- Theorem 1.2, Euclidean, `∂𝓑_s ∩ T^α ∩ T̂^α`, from the lower-bound statement. -/
theorem thm_1_2_euclid_both_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)))
    (hlower : ∀ {Δ : ℝ}, Δ < 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (ballBdy (D (h ω)) s ∩
          LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α)) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩
        metricThickPts γ (D (h ω)) α)) =
      ENNReal.ofReal (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2) :=
  esssupP_eq_ofReal_of_bounds P _ _
    (thm_1_2_euclid_both_ae_le hγ0 hγ2 hD P hh hs hH (Ioo_subset_Icc_self hα))
    (fun _ hΔ => hlower hΔ)

/-- Theorem 1.2, quantum, `∂𝓑_s ∩ T̂^α`, from the lower-bound statement. -/
theorem thm_1_2_quantum_metric_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)))
    (hlower : ∀ {Δ : ℝ}, Δ < (2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤
          LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α)) :
    esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω))
        (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α)) =
      ENNReal.ofReal ((2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) :=
  esssupP_eq_ofReal_of_bounds P _ _
    (thm_1_2_quantum_metric_ae_le hγ0 hγ2 hD P hh hs (Ioo_subset_Icc_self hα))
    (fun _ hΔ => hlower hΔ)

/-- Theorem 1.2, quantum, `∂𝓑_s ∩ T^α ∩ T̂^α`, from the lower-bound statement. -/
theorem thm_1_2_quantum_both_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)))
    (hlower : ∀ {Δ : ℝ}, Δ < (2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤ LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩
          LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α)) :
    esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩
        LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α)) =
      ENNReal.ofReal ((2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) :=
  esssupP_eq_ofReal_of_bounds P _ _
    (thm_1_2_quantum_both_ae_le hγ0 hγ2 hD P hh hs hH (Ioo_subset_Icc_self hα))
    (fun _ hΔ => hlower hΔ)

end LQGBallBdyDim

end
