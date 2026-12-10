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
# Provider for `LQGBallBdyDim.thm_1_2_empty`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_1_2_empty.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

/-- Theorem 1.2, last sentence (paper.txt:L327-L340; tex:L314-L322): for α outside the closed interval, a.s. `∂𝓑_s ∩ T̂^α = ∅`. -/
theorem thm_1_2_empty {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {α : ℝ}
    (hα : α ∉ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∀ᵐ ω ∂P, ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α = ∅ :=
  LQGBallBdyDim.thm12_empty hγ0 hγ2 hD P hh hs hα

end LQGBallBdyDim.Internal

end
