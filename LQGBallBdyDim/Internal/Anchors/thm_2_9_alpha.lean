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
import LQGBallBdyDim.Frozen.Defs.MetricThickPts
import LQGBallBdyDim.Frozen.Defs.GenBdySet
import LQGBallBdyDim.Internal.Sec2.Thm29.Alpha

/-!
# Provider for `LQGBallBdyDim.thm_2_9_alpha`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_2_9_alpha.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

/-- **Theorem 2.9**, display (2.43) (paper.txt:L1027-L1070; tex:L980-L1010; ruling R4): for each α, almost surely. Events `F^ε(z)` are measurable sets of fields; "a.s. determined by `h|_{ℂ∖U}`" is `AEEventIn` for `fieldSigmaClosed h Uᶜ`. -/
theorem thm_2_9_alpha {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (hq : ∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α)
    (h1 : ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rζ : ℝ → ℝ, Tendsto rζ (𝓝[>] 0) (𝓝 0) ∧
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
        ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
          P {ω | h ω ∈ F ε z ∧ supDistBall (D (h ω)) z ε ∈
              Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
            ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ ζ + rε ε)))
    (h2 : ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∃ δ > 0, ∀ u ∈ U, ∀ v ∈ V, δ ≤ dist u v) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V, Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    {s : ℝ} (hs : 0 < s) (α : ℝ) :
    ∀ᵐ ω ∂P,
      dimH (genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α) ≤
        ENNReal.ofReal (max 0 (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α)) ∧
      LQGMetricKPZ.dimQ (D (h ω)) (genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α) ≤
        ENNReal.ofReal (max 0 ((2 - α ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) - 1)) :=
  LQGBallBdyDim.thm29_alpha hγ0 hγ2 hD P hh F hFm q hq h1 h2 hs α

end LQGBallBdyDim.Internal

end
