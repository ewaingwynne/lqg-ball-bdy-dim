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
# Essential supremum `ess sup X = sup{x : P[X ≥ x] > 0}`
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- Essential supremum `ess sup X = sup{x : P[X ≥ x] > 0}` (paper.txt:L199, PDF (1.5); tex:L248-L250),
with `P` applied as an outer measure and values in `ℝ≥0∞` (ruling R2). -/
def esssupP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | 0 < P {ω | x ≤ X ω}}

end LQGBallBdyDim

end
