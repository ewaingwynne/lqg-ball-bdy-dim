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
import LQGBallBdyDim.Internal.Anchors.thm_1_1_euclid

/-!
# Theorem 1.1, Euclidean dimension
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- **Theorem 1.1**, euclid dimension (paper.txt:L203-L207; tex:L253-L259): the essential supremum (PDF (1.5)) of the euclid Hausdorff dimension of `∂𝓑_s`. -/
theorem thm_1_1_euclid {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s)) =
      ENNReal.ofReal (2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGBallBdyDim.Internal.thm_1_1_euclid hγ0 hγ2 hD P hh hs
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGBallBdyDim

end
-- FROZEN_ANCHOR_SUFFIX_END
