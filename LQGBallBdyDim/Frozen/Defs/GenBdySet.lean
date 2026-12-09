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

/-!
# `𝒴_s` of Theorem 2.9
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- `𝒴_s` of Theorem 2.9 (paper.txt:L1050-L1060; tex:L990-L998): points of ∂𝓑_s such that `F^r(w)` holds for all small rational `r` and all
`w ∈ B_r(z) ∩ ℚ²`. -/
def genBdySet (D : ContMetric) (s : ℝ) (F : ℝ → ℂ → Set DistC) (f : DistC) : Set ℂ :=
  {z | z ∈ ballBdy D s ∧ ∃ ε > 0, ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < ε → ∀ w : ℚ × ℚ,
      ratPt w ∈ Metric.ball z r → f ∈ F r (ratPt w)}

end LQGBallBdyDim

end
