import LQGMetricKPZ.Internal.Cor.Params

/-!
# γ-only parameter facts

For `γ ∈ (0,2)`, with `ξ = xiGamma γ = γ / d_γ`, `Q = Q γ = 2/γ + γ/2` and `d_γ = dGamma γ`:
`0 < ξ`, `ξ < 1`, `2 < Q`, `0 < ξ (Q - 2)`, `ξ Q < 2`, `0 < 2 - ξ Q + ξ² / 2`, `1 < d_γ`, `0 < d_γ - 1`,
and the two identities
`(2 - γ²/2) / (ξ (Q - γ)) - 1 = d_γ - 1` and `2 - ξ (Q - ξ) - ξ²/2 = 2 - ξ Q + ξ²/2`
(Theorem 1.1 from Theorem 1.2 at `α = ξ`, resp. `α = γ`).

All facts reuse the base and KPZ parameter lemmas (`xiGamma_pos`, `two_lt_dGamma`, `xiGamma_lt_one'`,
`xiGamma_mul_Q_lt_two`).
-/

noncomputable section

open LQGMetric

namespace LQGBallBdyDim.Params

variable {γ : ℝ}

theorem xi_pos (hγ0 : 0 < γ) : 0 < xiGamma γ := DG.xiGamma_pos hγ0

theorem two_lt_d (hγ0 : 0 < γ) (hγ2 : γ < 2) : 2 < dGamma γ :=
  LQGMetricKPZ.Internal.Cor.two_lt_dGamma hγ0 hγ2

theorem d_sub_one_pos (hγ0 : 0 < γ) (hγ2 : γ < 2) : 0 < dGamma γ - 1 := by
  linarith [two_lt_d hγ0 hγ2]

theorem xi_lt_one (hγ0 : 0 < γ) (hγ2 : γ < 2) : xiGamma γ < 1 :=
  LQGMetricKPZ.Internal.Cor.xiGamma_lt_one' hγ0 hγ2

theorem Q_sub_two_eq (hγ0 : 0 < γ) : Q γ - 2 = (2 - γ) ^ 2 / (2 * γ) := by
  unfold Q
  field_simp
  ring

theorem Q_gt_two (hγ0 : 0 < γ) (hγ2 : γ < 2) : 2 < Q γ := by
  have : 0 < (2 - γ) ^ 2 / (2 * γ) := by
    apply div_pos
    · have : 0 < 2 - γ := by linarith
      positivity
    · positivity
  linarith [Q_sub_two_eq hγ0]

theorem xi_mul_Q_sub_two_pos (hγ0 : 0 < γ) (hγ2 : γ < 2) : 0 < xiGamma γ * (Q γ - 2) :=
  mul_pos (xi_pos hγ0) (by linarith [Q_gt_two hγ0 hγ2])

theorem xi_mul_Q_lt_two (hγ0 : 0 < γ) (hγ2 : γ < 2) : xiGamma γ * Q γ < 2 :=
  LQGMetricKPZ.Internal.Cor.xiGamma_mul_Q_lt_two hγ0 hγ2

theorem two_sub_xiQ_add_sq_pos (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    0 < 2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2 := by
  have := xi_mul_Q_lt_two hγ0 hγ2
  have : 0 < xiGamma γ ^ 2 := pow_pos (xi_pos hγ0) 2
  linarith

theorem Q_sub_gamma_pos (hγ0 : 0 < γ) (hγ2 : γ < 2) : 0 < Q γ - γ := by
  unfold Q
  have : 0 < 2 / γ - γ / 2 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hγ0]
    nlinarith
  linarith

theorem xi_mul_Q_sub_gamma_pos (hγ0 : 0 < γ) (hγ2 : γ < 2) : 0 < xiGamma γ * (Q γ - γ) :=
  mul_pos (xi_pos hγ0) (Q_sub_gamma_pos hγ0 hγ2)

/-- `(2 - γ²/2) / (ξ (Q - γ)) - 1 = d_γ - 1`. -/
theorem two_sub_sq_div_sub_one (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    (2 - γ ^ 2 / 2) / (xiGamma γ * (Q γ - γ)) - 1 = dGamma γ - 1 := by
  have hd : 0 < dGamma γ := by linarith [two_lt_d hγ0 hγ2]
  have h2 : (2 - γ ^ 2 / 2) = xiGamma γ * (Q γ - γ) * dGamma γ := by
    unfold xiGamma Q
    field_simp
    ring
  rw [h2, mul_div_cancel_left₀ _ (xi_mul_Q_sub_gamma_pos hγ0 hγ2).ne']

/-- `2 - ξ (Q - ξ) - ξ²/2 = 2 - ξ Q + ξ²/2` (Theorem 1.2 at `α = ξ`). -/
theorem two_sub_xi_mul_sub_eq (ξ Q : ℝ) : 2 - ξ * (Q - ξ) - ξ ^ 2 / 2 = 2 - ξ * Q + ξ ^ 2 / 2 := by
  ring

end LQGBallBdyDim.Params

end
