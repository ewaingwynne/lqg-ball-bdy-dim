/-
The dimension of the boundary of a Liouville quantum gravity metric ball (Gwynne, arXiv:1909.08588):
a Lean formalization.
-/

import LQGMetricKPZ.Internal.Cor.Params

/-!
# Provider for `LQGBallBdyDim.xi_gamma_mem_interval`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/xi_gamma_mem_interval.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

theorem xi_gamma_mem_interval (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    xiGamma γ ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) ∧
    γ ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) := by
  have hd := LQGMetricKPZ.Internal.Cor.two_lt_dGamma hγ0 hγ2
  have hxQ := LQGMetricKPZ.Internal.Cor.xiGamma_mul_Q_lt_two hγ0 hγ2
  have hD : 0 < 4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2 := by
    nlinarith [sq_nonneg (xiGamma γ)]
  have hs := Real.sqrt_pos.2 hD
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hsq := Real.sq_sqrt hD.le
  have key : (γ - xiGamma γ) ^ 2 < 4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2 := by
    have hd0 : 0 < dGamma γ := by linarith
    unfold xiGamma Q
    have e : (4 - 2 * (γ / dGamma γ) * (2 / γ + γ / 2) + (γ / dGamma γ) ^ 2) -
        (γ - γ / dGamma γ) ^ 2 = (4 - γ ^ 2) * (1 - 1 / dGamma γ) := by
      field_simp; ring
    have : 0 < (4 - γ ^ 2) * (1 - 1 / dGamma γ) := by
      apply mul_pos
      · nlinarith
      · rw [sub_pos, div_lt_one hd0]; linarith
    linarith
  have habs : |γ - xiGamma γ| < Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) key
  rcases abs_lt.1 habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

end LQGBallBdyDim.Internal

end
