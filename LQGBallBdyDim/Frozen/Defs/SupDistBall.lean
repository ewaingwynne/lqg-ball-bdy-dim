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
# `sup_{u,v ∈ B_ε(z)} D(u,v)`
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- `sup_{u,v ∈ B_ε(z)} D(u,v)` (paper.txt:L314-L318, PDF (1.10); tex:L305-L307; also (2.1)). -/
def supDistBall (D : ContMetric) (z : ℂ) (ε : ℝ) : ℝ :=
  ⨆ (u : Metric.ball z ε) (v : Metric.ball z ε), D.1 ((u : ℂ), (v : ℂ))

end LQGBallBdyDim

end
