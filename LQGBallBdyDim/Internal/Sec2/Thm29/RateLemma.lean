import Mathlib

/-!
# From an `η`-form bound to a rate function

If a family of nonnegative numbers `f i ε ≤ 1` satisfies, for every `η > 0`, the bound
`f i ε ≤ ε ^ (c - η)` for all `i` and all sufficiently small `ε`, then there is a single function `r` with
`r ε → 0` as `ε → 0⁺` and `f i ε ≤ ε ^ (c + r ε)` for every `i` and every `ε > 0`.  This converts the
`η`-form probability bounds of Lemma 2.6 into the "`o_ε(1)`" form of hypothesis (1) of Theorem 2.9.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace LQGBallBdyDim

theorem exists_rate_of_eta {ι : Type*} (f : ι → ℝ → ℝ) (c : ℝ) (hf0 : ∀ i ε, 0 ≤ f i ε)
    (hf1 : ∀ i ε, f i ε ≤ 1)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, f i ε ≤ ε ^ (c - η)) :
    ∃ r : ℝ → ℝ, Tendsto r (𝓝[>] 0) (𝓝 0) ∧ ∀ i, ∀ ε : ℝ, 0 < ε → f i ε ≤ ε ^ (c + r ε) := by
  classical
  set p : ℝ → ℝ := fun ε => ⨆ i, f i ε with hp
  have hp1 : ∀ ε, p ε ≤ 1 := fun ε => Real.iSup_le (fun i => hf1 i ε) zero_le_one
  have hp0 : ∀ ε, 0 ≤ p ε := fun ε => Real.iSup_nonneg (fun i => hf0 i ε)
  have hfp : ∀ i ε, f i ε ≤ p ε := fun i ε => le_ciSup (f := fun i => f i ε) ⟨1, by rintro _ ⟨j, rfl⟩; exact hf1 j ε⟩ i
  set r : ℝ → ℝ := fun ε => if ε < 1 then (if p ε = 0 then 0 else min 0 (Real.log (p ε) / Real.log ε - c))
    else -c with hr
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → 0 < p ε → c + r ε ≤ Real.log (p ε) / Real.log ε := by
    intro ε hε hε1 hpp
    have : r ε = min 0 (Real.log (p ε) / Real.log ε - c) := by
      simp only [hr, hε1, ↓reduceIte, hpp.ne', ↓reduceIte]
    rw [this]
    have := min_le_right (0 : ℝ) (Real.log (p ε) / Real.log ε - c)
    linarith
  refine ⟨r, ?_, ?_⟩
  · rw [tendsto_order]
    constructor
    · intro a ha
      have h1 := h (-a / 2) (by linarith)
      filter_upwards [h1, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε hε1
      have hεp : p ε ≤ ε ^ (c - (-a / 2)) := Real.iSup_le hε (Real.rpow_nonneg hε1.1.le _)
      have hrε : r ε = if p ε = 0 then 0 else min 0 (Real.log (p ε) / Real.log ε - c) := by
        simp only [hr, hε1.2, ↓reduceIte]
      rw [hrε]
      split_ifs with h0
      · exact ha
      · have hpp : 0 < p ε := lt_of_le_of_ne (hp0 ε) (Ne.symm h0)
        have hlog : Real.log ε < 0 := Real.log_neg hε1.1 hε1.2
        have h2 : Real.log (p ε) ≤ (c - (-a / 2)) * Real.log ε := by
          have := Real.log_le_log hpp hεp
          rwa [Real.log_rpow hε1.1] at this
        have h3 : c - (-a / 2) ≤ Real.log (p ε) / Real.log ε := by
          rw [le_div_iff_of_neg hlog]; linarith
        exact lt_min ha (by linarith)
    · intro a ha
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε1
      have : r ε ≤ 0 := by
        simp only [hr, hε1.2, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · exact min_le_left _ _
      linarith
  · intro i ε hε
    by_cases hε1 : ε < 1
    · by_cases h0 : p ε = 0
      · have : f i ε ≤ 0 := h0 ▸ hfp i ε
        exact this.trans (Real.rpow_nonneg hε.le _)
      · have hpp : 0 < p ε := lt_of_le_of_ne (hp0 ε) (Ne.symm h0)
        have hlog : Real.log ε ≠ 0 := (Real.log_neg hε hε1).ne
        have e : ε ^ (Real.log (p ε) / Real.log ε) = p ε := by
          rw [Real.rpow_def_of_pos hε]
          have : Real.log ε * (Real.log (p ε) / Real.log ε) = Real.log (p ε) := by field_simp
          rw [this, Real.exp_log hpp]
        calc f i ε ≤ p ε := hfp i ε
          _ = ε ^ (Real.log (p ε) / Real.log ε) := e.symm
          _ ≤ ε ^ (c + r ε) := Real.rpow_le_rpow_of_exponent_ge hε hε1.le (key ε hε hε1 hpp)
    · have : r ε = -c := by simp only [hr, hε1, ↓reduceIte]
      rw [this, add_neg_cancel, Real.rpow_zero]
      exact hf1 i ε
end LQGBallBdyDim

end
