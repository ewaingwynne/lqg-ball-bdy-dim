/-
The dimension of the boundary of a Liouville quantum gravity metric ball (Gwynne, arXiv:1909.08588):
a Lean formalization.
-/

import LQGMetricKPZ.Frozen.Anchors.thm_1_3

/-!
# Provider for `LQGBallBdyDim.thm_1_5`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_1_5.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

theorem thm_1_5 (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    (∃ D : DistC → ContMetric, IsStrongLQGMetric γ D) ∧
    ∀ D D' : DistC → ContMetric, IsStrongLQGMetric γ D → IsStrongLQGMetric γ D' →
      ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC), IsGFFPlusCont h P →
          ∀ᵐ ω ∂P, ∀ u v : ℂ, (D (h ω)).1 (u, v) = C * (D' (h ω)).1 (u, v) :=
  LQGMetricKPZ.thm_1_3 γ hγ0 hγ2

end LQGBallBdyDim.Internal

end
