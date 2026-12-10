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
import LQGBallBdyDim.Internal.Anchors.thm_1_5

/-!
# Theorem 1.5 (existence and uniqueness of the LQG metric), re-export
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- **Theorem 1.5** (existence and uniqueness of the LQG metric; paper.txt:L423-L426; tex:L397-L400), whole-plane re-export of the base theorem (as KPZ `thm_1_3`, KPZ ruling R6). -/
theorem thm_1_5 (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    (∃ D : DistC → ContMetric, IsStrongLQGMetric γ D) ∧
    ∀ D D' : DistC → ContMetric, IsStrongLQGMetric γ D → IsStrongLQGMetric γ D' →
      ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC), IsGFFPlusCont h P →
          ∀ᵐ ω ∂P, ∀ u v : ℂ, (D (h ω)).1 (u, v) = C * (D' (h ω)).1 (u, v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact LQGBallBdyDim.Internal.thm_1_5 γ hγ0 hγ2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end LQGBallBdyDim

end
-- FROZEN_ANCHOR_SUFFIX_END
