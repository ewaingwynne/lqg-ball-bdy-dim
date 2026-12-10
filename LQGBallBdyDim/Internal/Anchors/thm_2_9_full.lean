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
import LQGBallBdyDim.Frozen.Defs.GenBdySet
import LQGBallBdyDim.Internal.Sec2.Thm29.Full

/-!
# Provider for `LQGBallBdyDim.thm_2_9_full`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_2_9_full.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

/-- **Theorem 2.9**, display (2.44) (paper.txt:L1027-L1070; tex:L980-L1010; ruling R4), with the rate of `o_ζ(1)` uniform in α (S1-34; strengthened hypothesis, author item). -/
theorem thm_2_9_full {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (hq : ∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α)
    (h1 : ∃ rζ : ℝ → ℝ, Tendsto rζ (𝓝[>] 0) (𝓝 0) ∧ ∀ α ∈ Icc (-2 : ℝ) 2,
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
        ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
          P {ω | h ω ∈ F ε z ∧ supDistBall (D (h ω)) z ε ∈
              Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
            ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ ζ + rε ε)))
    (h2 : ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∃ δ > 0, ∀ u ∈ U, ∀ v ∈ V, δ ≤ dist u v) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V, Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P,
      dimH (genBdySet (D (h ω)) s F (h ω)) ≤
        ENNReal.ofReal (max 0 (⨆ α : Icc (-2 : ℝ) 2,
          (2 - xiGamma γ * (Q γ - α) - (α : ℝ) ^ 2 / 2 - q α))) ∧
      LQGMetricKPZ.dimQ (D (h ω)) (genBdySet (D (h ω)) s F (h ω)) ≤
        ENNReal.ofReal (max 0 (⨆ α : Icc (-2 : ℝ) 2,
          ((2 - (α : ℝ) ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) - 1))) :=
  LQGBallBdyDim.thm29_full hγ0 hγ2 hD P hh F hFm q hq h1 h2 hs

end LQGBallBdyDim.Internal

end
