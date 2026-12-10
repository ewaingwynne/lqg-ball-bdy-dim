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
import LQGBallBdyDim.Internal.Sec2.Upper.Final

/-!
# Provider for `LQGBallBdyDim.thm_1_1_quantum_ae_le`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_1_1_quantum_ae_le.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

/-- Theorem 1.1, quantum (paper.txt:L203-L207; tex:L253-L259): almost sure upper bound (companion, ruling R2). -/
theorem thm_1_1_quantum_ae_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s) ≤ ENNReal.ofReal (dGamma γ - 1) :=
  LQGBallBdyDim.upper_quantum hγ0 hγ2 hD P hh hs

end LQGBallBdyDim.Internal

end
