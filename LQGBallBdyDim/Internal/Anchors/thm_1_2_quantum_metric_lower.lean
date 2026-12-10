/-
The dimension of the boundary of a Liouville quantum gravity metric ball (Gwynne, arXiv:1909.08588):
a Lean formalization.
-/

import LQGMetric.Statement.LQGMetric
import LQGMetric.Blueprint.M2Defs
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import LQGBallBdyDim.Frozen.Defs.BallBdy
import LQGBallBdyDim.Frozen.Defs.MetricThickPts
import LQGBallBdyDim.Internal.Sec5.Close.Thm12Lower

/-!
# Provider for `LQGBallBdyDim.thm_1_2_quantum_metric_lower`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_metric_lower.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

theorem thm_1_2_quantum_metric_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) {Δ : ℝ} (hΔ : Δ < (2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α) :=
  by
  exact LQGBallBdyDim.thm_1_2_quantum_metric_lower_proof hγ0 hγ2 hD P hh hs hα hΔ

end LQGBallBdyDim.Internal

end
