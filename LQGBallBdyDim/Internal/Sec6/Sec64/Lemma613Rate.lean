import LQGBallBdyDim.Internal.Sec4.ScalesAsymp

/-!
# Lemma 6.13: the rate `o_j`

With `G_j = log(ε_{j-1}/ε_j)` and `T_j = G_j - log 18` (the Brownian time from radius `ε_{j-1}/3` to `6ε_j`),
the Gaussian window of Lemma 6.13 has probability `≥ (2πT)^{-1/2} exp(-(|α|T+1)²/(2T))`, and
`exp(-(α²/2 + o_j) G_j)` is below it for
`o_j = (C_α + ½ log T_j) / G_j` with `C_α = |α| + 1/(2 t₀) + ½ log 2π - α² log 18 / 2`,
`t₀ = log 19 - log 18 ≤ T_j` (`l613_numeric`).  Moreover `o_j → 0` (`l613_rate_tendsto`) because
`G_j → ∞` (`l613_logGap_tendsto`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Filter Topology

namespace LQGBallBdyDim

/-- the smallest value of `T = log(ε_{j-1}/ε_j) - log 18` -/
def l613T0 : ℝ := Real.log 19 - Real.log 18

theorem l613T0_pos : 0 < l613T0 := by
  unfold l613T0
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 18) (by norm_num : (18 : ℝ) < 19)
  linarith

/-- the additive constant in the rate -/
def l613C (α : ℝ) : ℝ := |α| + 1 / (2 * l613T0) + Real.log (2 * Real.pi) / 2 - α ^ 2 * Real.log 18 / 2

/-- the rate `o_j` of Lemma 6.13 -/
def l613Rate (α : ℝ) (j : ℕ) : ℝ :=
  (l613C α + Real.log (logGap j - Real.log 18) / 2) / logGap j

theorem l613_numeric (α : ℝ) {T : ℝ} (hT : l613T0 ≤ T) :
    Real.exp (-((α ^ 2 / 2 + (l613C α + Real.log T / 2) / (T + Real.log 18)) * (T + Real.log 18))) ≤
      (√(2 * Real.pi * T))⁻¹ * Real.exp (-(|α * T| + 1) ^ 2 / (2 * T)) := by
  have hT0 : 0 < T := lt_of_lt_of_le l613T0_pos hT
  have hG : 0 < T + Real.log 18 := by
    have : 0 < Real.log 18 := Real.log_pos (by norm_num)
    linarith
  have e1 : (α ^ 2 / 2 + (l613C α + Real.log T / 2) / (T + Real.log 18)) * (T + Real.log 18) =
      α ^ 2 / 2 * (T + Real.log 18) + (l613C α + Real.log T / 2) := by
    field_simp
  have e2 : (√(2 * Real.pi * T))⁻¹ = Real.exp (-(Real.log (2 * Real.pi) / 2 + Real.log T / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), Real.rpow_def_of_pos (by positivity),
      Real.log_mul (by positivity) hT0.ne']
    congr 1; ring
  rw [e1, e2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e3 : -(|α * T| + 1) ^ 2 / (2 * T) = -(α ^ 2 * T / 2 + |α| + 1 / (2 * T)) := by
    have : (|α * T| + 1) ^ 2 = α ^ 2 * T ^ 2 + 2 * |α| * T + 1 := by
      rw [add_sq, abs_mul, abs_of_pos hT0, mul_pow, sq_abs]; ring
    rw [this]
    field_simp
  rw [e3]
  have h4 : 1 / (2 * T) ≤ 1 / (2 * l613T0) := by
    gcongr; have := l613T0_pos; positivity
  unfold l613C
  nlinarith [h4]

theorem l613_logGap_tendsto : Tendsto logGap atTop atTop := by
  have h1 : Tendsto (fun i : ℕ => Real.log ((i : ℝ) + 20)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun i : ℕ => logGap (i + 2)) atTop atTop := by
    simpa [logGap_add_two] using h1
  exact (tendsto_add_atTop_iff_nat 2).1 h2

theorem l613_rate_tendsto (α : ℝ) : Tendsto (l613Rate α) atTop (𝓝 0) := by
  have key : Tendsto (fun g : ℝ => (l613C α + Real.log (g - Real.log 18) / 2) / g) atTop (𝓝 0) := by
    have hlog : (fun g : ℝ => Real.log (g - Real.log 18)) =o[atTop] fun g : ℝ => g := by
      have h1 : (fun g : ℝ => Real.log (g - Real.log 18)) =o[atTop] fun g : ℝ => g - Real.log 18 :=
        Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right _ _ tendsto_id)
      refine h1.trans_isBigO ?_
      exact (Asymptotics.isBigO_refl (fun g : ℝ => g) atTop).sub
        (Asymptotics.isLittleO_const_id_atTop (Real.log 18)).isBigO
    have hhalf : (fun g : ℝ => Real.log (g - Real.log 18) / 2) =o[atTop] fun g : ℝ => g := by
      have := hlog.const_mul_left (2 : ℝ)⁻¹
      simpa only [div_eq_inv_mul] using this
    have hnum : (fun g : ℝ => l613C α + Real.log (g - Real.log 18) / 2) =o[atTop] fun g : ℝ => g :=
      (Asymptotics.isLittleO_const_id_atTop (l613C α)).add hhalf
    exact hnum.tendsto_div_nhds_zero
  exact key.comp l613_logGap_tendsto

end LQGBallBdyDim
