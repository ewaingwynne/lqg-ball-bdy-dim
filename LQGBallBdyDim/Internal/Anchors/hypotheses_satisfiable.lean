/-
The dimension of the boundary of a Liouville quantum gravity metric ball (Gwynne, arXiv:1909.08588):
a Lean formalization.
-/

import LQGMetricKPZ.Frozen.Anchors.hypotheses_satisfiable
import LQGMetricKPZ.Internal.Reduction.Thick

/-!
# Provider for `LQGBallBdyDim.hypotheses_satisfiable`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/hypotheses_satisfiable.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

theorem hypotheses_satisfiable (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    ∃ D : DistC → ContMetric, IsStrongLQGMetric γ D ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (h : Ω → DistC), IsNormalizedWPGFF h P ∧ ∃ H : ℝ → ℂ → Ω → ℝ, DFGPS.IsCircleAvgVersion h P H := by
  obtain ⟨D, hD, Ω, _, P, _, h, hh, H, hH⟩ := LQGMetricKPZ.hypotheses_satisfiable γ hγ0 hγ2
  obtain ⟨g, Hg, hg, hHg, -, -⟩ := LQGMetricKPZ.Internal.exists_normalized_version hD hh hH
  exact ⟨D, hD, Ω, inferInstance, P, inferInstance, g, hg, Hg, hHg⟩

end LQGBallBdyDim.Internal

end
