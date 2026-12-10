import LQGMetric.Statement.Field
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Lemma 6.1: the radial bump `φ`

A smooth compactly supported radial test function `φ ∈ 𝓓(ℂ)` with `0 ≤ φ ≤ 1`, `φ = 1` on the closed
annulus `r₁ ≤ |w| ≤ r₂` and `φ = 0` on `|w| ≤ s₁` and on `|w| ≥ s₂` (`0 < s₁ < r₁ ≤ r₂ < s₂`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric Filter Topology
open LQGMetric

namespace LQGBallBdyDim

/-- radial profile -/
def bumpProfile (s₁ r₁ r₂ s₂ : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - s₁) / (r₁ - s₁)) * Real.smoothTransition ((s₂ - x) / (s₂ - r₂))

theorem exists_annulus_bump {s₁ r₁ r₂ s₂ : ℝ} (h0 : 0 < s₁) (h1 : s₁ < r₁) (h12 : r₁ ≤ r₂)
    (h2 : r₂ < s₂) :
    ∃ φ : TestC, (∀ w, 0 ≤ φ w) ∧ (∀ w, φ w ≤ 1) ∧ (∀ w : ℂ, r₁ ≤ ‖w‖ → ‖w‖ ≤ r₂ → φ w = 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ s₁ → φ w = 0) ∧ (∀ w : ℂ, s₂ ≤ ‖w‖ → φ w = 0) := by
  set g : ℝ → ℝ := bumpProfile s₁ r₁ r₂ s₂ with hg
  have hd1 : 0 < r₁ - s₁ := by linarith
  have hd2 : 0 < s₂ - r₂ := by linarith
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    rw [hg]
    unfold bumpProfile
    exact ContDiff.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hg0 : ∀ x, x ≤ s₁ → g x = 0 := by
    intro x hx
    simp only [hg, bumpProfile]
    rw [Real.smoothTransition.zero_of_nonpos (by
      have : x - s₁ ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg this hd1.le), zero_mul]
  have hg2 : ∀ x, s₂ ≤ x → g x = 0 := by
    intro x hx
    simp only [hg, bumpProfile]
    rw [Real.smoothTransition.zero_of_nonpos (x := (s₂ - x) / (s₂ - r₂)) (by
      have : s₂ - x ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg this hd2.le), mul_zero]
  have hg1 : ∀ x, r₁ ≤ x → x ≤ r₂ → g x = 1 := by
    intro x hx hx'
    simp only [hg, bumpProfile]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd1]; linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd2]; linarith), one_mul]
  have hgn : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hgle : ∀ x, g x ≤ 1 := fun x => by
    have a := Real.smoothTransition.le_one ((x - s₁) / (r₁ - s₁))
    have b := Real.smoothTransition.le_one ((s₂ - x) / (s₂ - r₂))
    calc g x ≤ 1 * 1 := mul_le_mul a b (Real.smoothTransition.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  set φ : ℂ → ℝ := fun w => g ‖w‖ with hφ
  have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have : φ =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℝ) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) h0] with x hx
        have : ‖x‖ < s₁ := by simpa using hx
        simp only [hφ]; exact hg0 _ this.le
      exact (contDiffAt_const).congr_of_eventuallyEq this
    · exact (hgs.contDiffAt).comp w (contDiffAt_norm ℝ hw)
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) s₂) fun x hx => ?_
    have : s₂ ≤ ‖x‖ := by
      by_contra hc
      exact hx (by simpa using (not_le.1 hc).le)
    simp only [hφ]; exact hg2 _ this
  exact ⟨⟨φ, hφs, hφc, Set.subset_univ _⟩, fun w => hgn _, fun w => hgle _,
    fun w a b => hg1 _ a b, fun w a => hg0 _ a, fun w a => hg2 _ a⟩

end LQGBallBdyDim
