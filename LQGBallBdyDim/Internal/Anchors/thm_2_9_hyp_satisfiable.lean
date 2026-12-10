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
import LQGBallBdyDim.Internal.Sec2.Thm29.NonVacuity

/-!
# Provider for `LQGBallBdyDim.thm_2_9_hyp_satisfiable`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_2_9_hyp_satisfiable.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

/-- Non-vacuity of the hypotheses of Theorem 2.9 (not a source result; S1-38; paper.txt:L1027-L1050): `F ≡ univ`, `q ≡ 0`
satisfy both conditions (with the α-uniform rate). -/
theorem thm_2_9_hyp_satisfiable {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) :
    ( ∃ rζ : ℝ → ℝ, Tendsto rζ (𝓝[>] 0) (𝓝 0) ∧ ∀ α ∈ Icc (-2 : ℝ) 2,
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
        ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
          P {ω | h ω ∈ (univ : Set DistC) ∧ supDistBall (D (h ω)) z ε ∈
              Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
            ENNReal.ofReal (ε ^ (α ^ 2 / 2 + 0 + rζ ζ + rε ε))) ∧
    ( ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∃ δ > 0, ∀ u ∈ U, ∀ v ∈ V, δ ≤ dist u v) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V, Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' (univ : Set DistC))) :=
  LQGBallBdyDim.thm29_hyp_satisfiable hγ0 hγ2 hD P hh

end LQGBallBdyDim.Internal

end
