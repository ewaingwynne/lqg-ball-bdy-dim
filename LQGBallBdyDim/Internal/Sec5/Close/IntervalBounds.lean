import LQGBallBdyDim.Internal.Foundations.Params
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The interval of Theorems 1.2 and Proposition 5.19 lies in `[-2, 2]`

For `γ ∈ (0, 2)`, `ξ = ξ(γ)`, `Q = Q(γ)`: if `α ∈ [ξ - √R, ξ + √R]` with `R = 4 - 2ξQ + ξ²` then
`0 ≤ 2 - ξ(Q - α) - α²/2` (`exponent_nonneg_of_mem_Icc`), hence `-2 ≤ α ≤ 2` (`mem_Icc_two_of_mem_Icc`) and
`α < Q` (`lt_Q_of_mem_Icc`).  (A copy of the facts of `Internal/Sec2/Thm12Upper/Interval.lean`, which cannot be
imported together with the §4 modules: both define `annV`.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set LQGMetric

namespace LQGBallBdyDim

theorem radicand_pos' {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    0 < 4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2 := by
  have := Params.two_sub_xiQ_add_sq_pos hγ0 hγ2
  linarith

theorem exponent_nonneg_of_mem_Icc {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    0 ≤ 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 := by
  have hR := radicand_pos' hγ0 hγ2
  obtain ⟨h1, h2⟩ := hα
  have : |α - xiGamma γ| ≤ Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h3 := (Real.le_sqrt (abs_nonneg _) hR.le).1 this
  rw [sq_abs] at h3
  nlinarith

theorem mem_Icc_two_of_mem_Icc {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) : α ∈ Icc (-2 : ℝ) 2 := by
  have h := exponent_nonneg_of_mem_Icc hγ0 hγ2 hα
  have h1 := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  have h2 := Params.xi_lt_one hγ0 hγ2
  have h0 := Params.xi_pos hγ0
  have h3 := Params.Q_gt_two hγ0 hγ2
  constructor
  · by_contra hc
    have hα' : α < -2 := not_le.1 hc
    nlinarith [mul_pos (show 0 < -2 - α by linarith) (show 0 < xiGamma γ + (2 - α) / 2 by linarith),
      mul_pos h0 (show 0 < Q γ + 2 by linarith)]
  · by_contra hc
    have hα' : 2 < α := not_le.1 hc
    nlinarith [mul_pos (sub_pos.2 hα') (show 0 < (α + 2) / 2 - xiGamma γ by linarith)]

theorem lt_Q_of_mem_Icc {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) : α < Q γ := by
  have := (mem_Icc_two_of_mem_Icc hγ0 hγ2 hα).2
  linarith [Params.Q_gt_two hγ0 hγ2]

end LQGBallBdyDim
