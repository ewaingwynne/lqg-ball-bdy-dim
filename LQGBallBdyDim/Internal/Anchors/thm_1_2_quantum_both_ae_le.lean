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
import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Main

/-!
# Provider for `LQGBallBdyDim.thm_1_2_quantum_both_ae_le`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_both_ae_le.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

/-- Theorem 1.2, quantum, `∂𝓑_s ∩ T^α ∩ T̂^α` (paper.txt:L327-L340; tex:L314-L322): almost sure upper bound for α in the CLOSED interval (companion, ruling R2; at the endpoints the value is 0). -/
theorem thm_1_2_quantum_both_ae_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩ metricThickPts γ (D (h ω)) α) ≤ ENNReal.ofReal ((2 - α ^ 2 / 2) / (xiGamma γ * (Q γ - α)) - 1) :=
  LQGBallBdyDim.thm12_quantum_both hγ0 hγ2 hD P hh hs hH hα

end LQGBallBdyDim.Internal

end
