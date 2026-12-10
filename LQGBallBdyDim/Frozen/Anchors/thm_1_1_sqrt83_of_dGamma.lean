/-
The dimension of the boundary of a Liouville quantum gravity metric ball (Gwynne, arXiv:1909.08588):
a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
import LQGMetric.Statement.LQGMetric
import LQGMetric.Blueprint.M2Defs
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import LQGBallBdyDim.Frozen.Defs.BallBdy
import LQGBallBdyDim.Frozen.Defs.EsssupP
import LQGBallBdyDim.Internal.Anchors.thm_1_1_sqrt83_of_dGamma

/-!
# Theorem 1.1 at `γ = √(8/3)`
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- Theorem 1.1 at `γ = √(8/3)` (paper.txt:L282-L283; tex:L266): values `5/4` and `3`, conditional on `d_{√(8/3)} = 4` (the Miller–Sheffield value, not formalized; ruling R3). -/
theorem thm_1_1_sqrt83_of_dGamma (hd : dGamma (Real.sqrt (8 / 3)) = 4) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric (Real.sqrt (8 / 3)) D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s)) = ENNReal.ofReal (5 / 4) ∧
      esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s)) = 3 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGBallBdyDim.Internal.thm_1_1_sqrt83_of_dGamma hd hD P hh hs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGBallBdyDim

end
-- FROZEN_ANCHOR_SUFFIX_END
