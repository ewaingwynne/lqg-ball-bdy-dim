import LQGBallBdyDim.Internal.Sec4.ScalesAsymp

/-!
# Asymptotics for the two-point estimate (Lemma 4.10)

The real-variable inequality that converts the one-point bounds of Lemma 4.9 and the ratio
bounds of Lemma 4.12 into the decay `ε_m^{-α²/2 - o(1)}` of (4.13): for every `ζ' > 0` there are
`ζ > 0` and `M` with `C ε_{m-1}^{α²/2 - ζ} ε_m^{α²/2 + ζ'} ≤ (ε_{m+4}^{α²/2+ζ})²` for `m ≥ M`.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LQGBallBdyDim

theorem exists_Lscale_succ_le_one_add {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ i ≥ M, Lscale (i + 1) ≤ (1 + δ) * Lscale i := by
  obtain ⟨M, h⟩ := isLittleL_logGap_succ δ hδ
  refine ⟨M, fun i hi => ?_⟩
  have := h i hi
  rw [Lscale_succ, abs_of_pos (logGap_pos _ (by omega))] at *
  linarith

theorem Lscale_add_le {δ : ℝ} {M : ℕ} (hM : ∀ i ≥ M, Lscale (i + 1) ≤ (1 + δ) * Lscale i)
    (hδ : 0 < δ) {i : ℕ} (hi : M ≤ i) (k : ℕ) : Lscale (i + k) ≤ (1 + δ) ^ k * Lscale i := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Lscale (i + (k + 1)) = Lscale ((i + k) + 1) := rfl
      _ ≤ (1 + δ) * Lscale (i + k) := hM _ (by omega)
      _ ≤ (1 + δ) * ((1 + δ) ^ k * Lscale i) := by gcongr
      _ = (1 + δ) ^ (k + 1) * Lscale i := by ring

theorem exists_two_pt_asymp (q : ℝ) (hq : 0 ≤ q) (C : ℝ) (hC : 0 < C) {ζ' : ℝ} (hζ' : 0 < ζ') :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ M : ℕ, ∀ m ≥ M,
      C * epsJ (m - 1) ^ (q / 2 - ζ) * epsJ m ^ (q / 2 + ζ') ≤ (epsJ (m + 4) ^ (q / 2 + ζ)) ^ 2 := by
  set ζ := ζ' / 8 with hζ
  have hζ0 : 0 < ζ := by positivity
  set K := q + 2 * ζ + |q / 2 - ζ| + 1 with hK
  have hK0 : 0 < K := by positivity
  set δ := min 1 (ζ' / (8 * K)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : K * δ ≤ ζ' / 8 := by
    calc K * δ ≤ K * (ζ' / (8 * K)) := by gcongr; exact min_le_right _ _
      _ = ζ' / 8 := by field_simp
  have hδ15 : 0 < δ / 15 := by positivity
  obtain ⟨M1, h1⟩ := exists_Lscale_succ_le_one_add hδ15
  obtain ⟨M3, h3⟩ := isLittleL_const (Real.log C) (ζ' / 8) (by positivity)
  refine ⟨ζ, hζ0, max (M1 + 1) M3, fun m hm => ?_⟩
  have hm1 : M1 + 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm3 : M3 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hj : M1 ≤ j := by omega
  -- the three facts
  have hw : Lscale (j + 1 + 4) ≤ (1 + δ) * Lscale (j + 1) := by
    have e : j + 1 + 4 = (j + 1) + 4 := rfl
    have := Lscale_add_le h1 hδ15 (i := j + 1) (by omega) 4
    refine this.trans ?_
    have hL := Lscale_pos (j + 1)
    refine mul_le_mul_of_nonneg_right ?_ hL.le
    have hd := hδ15.le
    nlinarith [mul_nonneg hd hd, mul_nonneg (mul_nonneg hd hd) hd,
      mul_nonneg (mul_nonneg hd hd) (mul_nonneg hd hd), sub_nonneg.2 hδ1]
  have hv1 : Lscale (j + 1) ≤ (1 + δ / 15) * Lscale j := h1 j hj
  have hv0 : Lscale j ≤ Lscale (j + 1) := by
    have := Lscale_succ_ge j; have := Real.log_pos (by norm_num : (1 : ℝ) < 19); linarith
  have hu0 := Lscale_pos (j + 1)
  have hv00 := Lscale_pos j
  have hd2 : Lscale (j + 1) - Lscale j ≤ δ * Lscale (j + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hv0 hδ15.le]
  have hlogC : Real.log C ≤ ζ' / 8 * Lscale (j + 1) := (le_abs_self _).trans (h3 (j + 1) hm3)
  -- exponent inequality
  have hs' : 0 < q / 2 + ζ := by positivity
  have t1 : 2 * (q / 2 + ζ) * Lscale (j + 1 + 4) ≤ 2 * (q / 2 + ζ) * ((1 + δ) * Lscale (j + 1)) :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have t2 : (q / 2 - ζ) * (Lscale (j + 1) - Lscale j) ≤ |q / 2 - ζ| * (δ * Lscale (j + 1)) :=
    calc (q / 2 - ζ) * (Lscale (j + 1) - Lscale j) ≤ |q / 2 - ζ| * (Lscale (j + 1) - Lscale j) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
  have t3 : (2 * (q / 2 + ζ) + |q / 2 - ζ|) * δ * Lscale (j + 1) ≤ ζ' / 8 * Lscale (j + 1) := by
    have : (2 * (q / 2 + ζ) + |q / 2 - ζ|) * δ ≤ K * δ := by
      refine mul_le_mul_of_nonneg_right ?_ hδ0.le
      rw [hK]; linarith
    nlinarith [mul_le_mul_of_nonneg_right (this.trans hδK) hu0.le]
  have hexp : Real.log C - (q / 2 - ζ) * Lscale j - (q / 2 + ζ') * Lscale (j + 1) ≤
      -(2 * (q / 2 + ζ) * Lscale (j + 1 + 4)) := by
    nlinarith
  -- convert
  rw [epsJ_rpow, epsJ_rpow, epsJ_rpow, ← Real.exp_log hC, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith

end LQGBallBdyDim
