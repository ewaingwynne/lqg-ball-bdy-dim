import LQGBallBdyDim.Internal.Sec2.Lemma26
import LQGBallBdyDim.Internal.Sec2.Upper.CoverLemmas

/-!
# Scales and rates for the Theorem 1.1 upper bounds

* `exists_zeta_rate_lt`: `rateZeta γ ζ < κ` for small `ζ` (the `o_ζ(1)` rate tends to zero);
* `half_pow` facts: the scales `ε_k = 2^{-k}` tend to `0⁺` and `(ε_k)^x → 0` for `x > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem exists_zeta_rate_lt {γ : ℝ} (hξ : 0 < xiGamma γ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ζ : ℝ, 0 < ζ ∧ rateZeta γ ζ < κ := by
  set ξ := xiGamma γ
  set L : ℝ := 1 + 2 / ξ + 1 / (2 * ξ ^ 2) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨min 1 (κ / (2 * L)), lt_min one_pos (by positivity), ?_⟩
  set ζ := min 1 (κ / (2 * L)) with hζ
  have hζ0 : 0 < ζ := lt_min one_pos (by positivity)
  have hζ1 : ζ ≤ 1 := min_le_left _ _
  have hζκ : ζ ≤ κ / (2 * L) := min_le_right _ _
  have h1 : rateZeta γ ζ ≤ ζ * L := by
    unfold rateZeta
    have : ζ ^ 2 / (2 * ξ ^ 2) ≤ ζ * (1 / (2 * ξ ^ 2)) := by
      have hp : 0 ≤ 1 / (2 * ξ ^ 2) := by positivity
      have : ζ ^ 2 / (2 * ξ ^ 2) = (ζ * ζ) * (1 / (2 * ξ ^ 2)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hp
    have e : ζ * L = ζ + 2 * ζ / ξ + ζ * (1 / (2 * ξ ^ 2)) := by rw [hL]; ring
    rw [e]; linarith
  have h2 : ζ * L ≤ κ / 2 := by
    calc ζ * L ≤ κ / (2 * L) * L := by gcongr
      _ = κ / 2 := by field_simp
  linarith


/-- scales `ε_k = 2^{-k}` -/
theorem tendsto_half_pow_nhdsWithin : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall fun k => Set.mem_Ioi.2 (by positivity)⟩

theorem tendsto_rpow_half_pow {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k : ℕ => (((1 : ℝ) / 2) ^ k) ^ x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 : ContinuousAt (fun y : ℝ => y ^ x) 0 := Real.continuousAt_rpow_const _ _ (Or.inr hx.le)
  have := h2.tendsto.comp h1
  rwa [Real.zero_rpow hx.ne'] at this

theorem half_pow_rpow (k : ℕ) (x : ℝ) : (((1 : ℝ) / 2) ^ k) ^ x = (((1 : ℝ) / 2) ^ x) ^ k :=
  (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2) x k).symm

end LQGBallBdyDim

end
