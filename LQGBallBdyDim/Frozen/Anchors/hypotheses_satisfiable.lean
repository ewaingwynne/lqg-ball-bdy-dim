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
import LQGBallBdyDim.Internal.Anchors.hypotheses_satisfiable

/-!
# Non-vacuity of the anchor hypotheses
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- Non-vacuity (not a source result): for every `γ ∈ (0,2)` there are a strong γ-LQG metric, a normalized whole-plane GFF and a continuous circle-average version. -/
theorem hypotheses_satisfiable (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ D : DistC → ContMetric, IsStrongLQGMetric γ D ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → DistC), IsNormalizedWPGFF h P ∧ ∃ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGBallBdyDim.Internal.hypotheses_satisfiable γ hγ0 hγ2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGBallBdyDim

end
-- FROZEN_ANCHOR_SUFFIX_END
