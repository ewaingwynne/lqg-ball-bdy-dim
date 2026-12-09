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

/-!
# `∂𝓑_s = ∂𝓑_s(0; D_h)`
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- `∂𝓑_s = ∂𝓑_s(0; D_h)` (paper.txt:L193-L195; tex:L244-L245): the boundary (Euclidean frontier) of
the open `D`-ball of radius `s` centred at `0`. -/
def ballBdy (D : ContMetric) (s : ℝ) : Set ℂ := frontier {w : ℂ | D.1 (0, w) < s}

end LQGBallBdyDim

end
