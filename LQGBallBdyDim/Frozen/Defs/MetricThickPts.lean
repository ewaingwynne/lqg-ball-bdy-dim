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
import LQGBallBdyDim.Frozen.Defs.SupDistBall

/-!
# Metric α-thick points `T̂^α_h`
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- Metric α-thick points `T̂^α_h` (paper.txt:L314-L318, PDF (1.10); tex:L305-L307), with
`ξ = γ/d_γ = xiGamma γ` and `Q = 2/γ + γ/2 = Q γ` (PDF (1.3)). -/
def metricThickPts (γ : ℝ) (D : ContMetric) (α : ℝ) : Set ℂ :=
  {z | Tendsto (fun ε : ℝ => Real.log (supDistBall D z ε) / Real.log ε) (𝓝[>] 0)
      (𝓝 (xiGamma γ * (Q γ - α)))}

end LQGBallBdyDim

end
