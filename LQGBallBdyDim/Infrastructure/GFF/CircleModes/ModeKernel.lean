import LQGBallBdyDim.Infrastructure.GFF.CircleModes.LogExpansion

/-!
# The Lipschitz mode kernels of a circle

`modeT z r` is the inversion-fold `u ↦ foldN ((u - z)/r)`; it is `1/r`-Lipschitz with values in the closed
unit disc.  The real kernels

* `kerCos k z r u = -(1/(2k)) Re (modeT z r u)^k`, `kerSin k z r u = -(1/(2k)) Im (modeT z r u)^k`

are `1/(2r)`-Lipschitz; by `integral_cos_sin_mul_log_circle` they are the `k`-th cosine/sine Fourier
coefficients of `u ↦ (2π)⁻¹ ∫ log |z + r e^{iθ} - u| dθ` off the circle.  On the circle `∂B_{r'}(z)` they are
`-(1/(2k)) s^k cos kθ`, `-(1/(2k)) s^k sin kθ`, `s = min(r, r')/max(r, r')`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace LQGBallBdyDim

/-- the inversion-fold `v ↦ v / max(1, |v|)²` -/
def foldN (v : ℂ) : ℂ := ((max 1 ‖v‖) ^ 2)⁻¹ • v

theorem foldN_of_le {v : ℂ} (h : ‖v‖ ≤ 1) : foldN v = v := by
  simp [foldN, max_eq_left h]

theorem foldN_of_gt {v : ℂ} (h : 1 < ‖v‖) : foldN v = (‖v‖ ^ 2)⁻¹ • v := by
  simp [foldN, max_eq_right h.le]

theorem norm_sq_eq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_foldN_le (v : ℂ) : ‖foldN v‖ ≤ 1 := by
  by_cases h : ‖v‖ ≤ 1
  · rw [foldN_of_le h]; exact h
  · have h' : 1 < ‖v‖ := not_le.mp h
    rw [foldN_of_gt h', norm_smul, Real.norm_of_nonneg (by positivity)]
    have : 0 < ‖v‖ := by linarith
    field_simp
    nlinarith

theorem norm_foldN_sub_le (v w : ℂ) : ‖foldN v - foldN w‖ ≤ ‖v - w‖ := by
  have key : ∀ x y : ℂ, ‖x‖ ≤ 1 → 1 < ‖y‖ → ‖foldN x - foldN y‖ ≤ ‖x - y‖ := by
    intro x y hx hy
    rw [foldN_of_le hx, foldN_of_gt hy]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq, norm_sq_eq]
    have hx2 : x.re ^ 2 + x.im ^ 2 ≤ 1 := by rw [← norm_sq_eq]; nlinarith [norm_nonneg x]
    have hy2 : 1 < y.re ^ 2 + y.im ^ 2 := by rw [← norm_sq_eq]; nlinarith [norm_nonneg y]
    rw [← norm_sq_eq y]
    set s := ‖y‖ ^ 2 with hs
    have hs1 : 1 < s := by rw [hs]; nlinarith
    have hsy : s = y.re ^ 2 + y.im ^ 2 := by rw [hs, norm_sq_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    -- (x - y/s)² ≤ (x - y)² 
    have h1 : 0 ≤ (1 - s⁻¹) * (s + 1 - 2 * (x.re * y.re + x.im * y.im)) := by
      apply mul_nonneg
      · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hs1.le
      · nlinarith [sq_nonneg (x.re - y.re), sq_nonneg (x.im - y.im)]
    have h2 : s⁻¹ * s = 1 := inv_mul_cancel₀ (by linarith)
    have h3 : s⁻¹ ^ 2 * s = s⁻¹ := by rw [sq, mul_assoc, h2, mul_one]
    have e3 : ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
      rw [norm_sq_eq]; simp
    have key : (x.re - s⁻¹ * y.re) ^ 2 + (x.im - s⁻¹ * y.im) ^ 2 = (x.re ^ 2 + x.im ^ 2) -
        2 * s⁻¹ * (x.re * y.re + x.im * y.im) + s⁻¹ ^ 2 * (y.re ^ 2 + y.im ^ 2) := by ring
    rw [← hsy] at key
    rw [e3, key, h3]
    nlinarith [h1, h2, hsy]
  have both : ∀ x y : ℂ, 1 < ‖x‖ → 1 < ‖y‖ → ‖foldN x - foldN y‖ ≤ ‖x - y‖ := by
    intro x y hx hy
    rw [foldN_of_gt hx, foldN_of_gt hy]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsx : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := norm_sq_eq x
    have hsy : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := norm_sq_eq y
    set a := ‖x‖ ^ 2 with ha
    set b := ‖y‖ ^ 2 with hb
    rw [norm_sq_eq (a⁻¹ • x - b⁻¹ • y), norm_sq_eq (x - y)]
    have ha1 : 1 < a := by rw [ha]; nlinarith
    have hb1 : 1 < b := by rw [hb]; nlinarith
    have e3 : ‖x - y‖ ^ 2 = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
      rw [norm_sq_eq]; simp
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    have key : (a⁻¹ * x.re - b⁻¹ * y.re) ^ 2 + (a⁻¹ * x.im - b⁻¹ * y.im) ^ 2 =
        a⁻¹ ^ 2 * (x.re ^ 2 + x.im ^ 2) + b⁻¹ ^ 2 * (y.re ^ 2 + y.im ^ 2) -
          2 * a⁻¹ * b⁻¹ * (x.re * y.re + x.im * y.im) := by ring
    rw [← hsx, ← hsy] at key
    have h2a : a⁻¹ ^ 2 * a = a⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
    have h2b : b⁻¹ ^ 2 * b = b⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
    rw [key, h2a, h2b]
    have hab : 1 ≤ a * b := by nlinarith
    have hP : (a + b - 2 * (x.re * y.re + x.im * y.im)) = (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
      rw [hsx, hsy]; ring
    have : a⁻¹ + b⁻¹ - 2 * a⁻¹ * b⁻¹ * (x.re * y.re + x.im * y.im) =
        (a⁻¹ * b⁻¹) * ((x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) := by
      rw [← hP]; field_simp; ring
    rw [this]
    have hq : a⁻¹ * b⁻¹ ≤ 1 := by
      rw [← mul_inv]; exact inv_le_one_of_one_le₀ hab
    have hnn : 0 ≤ (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hq hnn]
  by_cases hv : ‖v‖ ≤ 1 <;> by_cases hw : ‖w‖ ≤ 1
  · rw [foldN_of_le hv, foldN_of_le hw]
  · exact key v w hv (not_le.mp hw)
  · calc ‖foldN v - foldN w‖ = ‖foldN w - foldN v‖ := norm_sub_rev _ _
      _ ≤ ‖w - v‖ := key w v hw (not_le.mp hv)
      _ = ‖v - w‖ := norm_sub_rev _ _
  · exact both v w (not_le.mp hv) (not_le.mp hw)

theorem modeT_eq_foldN {z : ℂ} {r : ℝ} (hr : 0 < r) (u : ℂ) : modeT z r u = foldN ((u - z) / r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : ‖(u - z) / (r : ℂ)‖ = ‖u - z‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  by_cases h : ‖u - z‖ ≤ r
  · have h1 : ‖(u - z) / (r : ℂ)‖ ≤ 1 := by rw [hn, div_le_one hr]; exact h
    rw [foldN_of_le h1, modeT, max_eq_left h]
    push_cast; field_simp
  · have h' : r < ‖u - z‖ := not_le.mp h
    have h1 : 1 < ‖(u - z) / (r : ℂ)‖ := by rw [hn, one_lt_div hr]; exact h'
    rw [foldN_of_gt h1, modeT, max_eq_right h'.le, hn, Complex.real_smul]
    have hρ : (‖u - z‖ : ℝ) ≠ 0 := (hr.trans h').ne'
    push_cast
    field_simp

theorem norm_modeT_le {z : ℂ} {r : ℝ} (hr : 0 < r) (u : ℂ) : ‖modeT z r u‖ ≤ 1 := by
  rw [modeT_eq_foldN hr]; exact norm_foldN_le _

theorem norm_modeT_sub_le {z : ℂ} {r : ℝ} (hr : 0 < r) (u v : ℂ) :
    ‖modeT z r u - modeT z r v‖ ≤ ‖u - v‖ / r := by
  rw [modeT_eq_foldN hr, modeT_eq_foldN hr]
  refine (norm_foldN_sub_le _ _).trans (le_of_eq ?_)
  rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖a‖ * ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
      calc ‖a‖ * ‖a ^ n - b ^ n‖ ≤ 1 * ‖a ^ n - b ^ n‖ := by gcongr
        _ ≤ n * ‖a - b‖ := by rw [one_mul]; exact ih
    have h2 : ‖a - b‖ * ‖b‖ ^ n ≤ ‖a - b‖ := by
      calc ‖a - b‖ * ‖b‖ ^ n ≤ ‖a - b‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hb
        _ = ‖a - b‖ := mul_one _
    push_cast
    linarith

/-- the cosine kernel -/
def kerCos (k : ℕ) (z : ℂ) (r : ℝ) (u : ℂ) : ℝ := -(1 / (2 * k)) * (modeT z r u ^ k).re

/-- the sine kernel -/
def kerSin (k : ℕ) (z : ℂ) (r : ℝ) (u : ℂ) : ℝ := -(1 / (2 * k)) * (modeT z r u ^ k).im

theorem abs_kerCos_sub_le {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    |kerCos k z r u - kerCos k z r v| ≤ ‖u - v‖ / (2 * r) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := norm_pow_sub_pow_le (norm_modeT_le hr (z := z) u) (norm_modeT_le hr (z := z) v) k
  have h2 := norm_modeT_sub_le hr (z := z) u v
  have h3 : |(modeT z r u ^ k).re - (modeT z r v ^ k).re| ≤ ‖modeT z r u ^ k - modeT z r v ^ k‖ := by
    simpa using Complex.abs_re_le_norm (modeT z r u ^ k - modeT z r v ^ k)
  unfold kerCos
  rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * k))]
  calc 1 / (2 * (k : ℝ)) * |(modeT z r u ^ k).re - (modeT z r v ^ k).re|
      ≤ 1 / (2 * (k : ℝ)) * (k * (‖u - v‖ / r)) := by
        gcongr
        exact h3.trans (h1.trans (by gcongr))
    _ = ‖u - v‖ / (2 * r) := by field_simp

theorem abs_kerSin_sub_le {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    |kerSin k z r u - kerSin k z r v| ≤ ‖u - v‖ / (2 * r) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := norm_pow_sub_pow_le (norm_modeT_le hr (z := z) u) (norm_modeT_le hr (z := z) v) k
  have h2 := norm_modeT_sub_le hr (z := z) u v
  have h3 : |(modeT z r u ^ k).im - (modeT z r v ^ k).im| ≤ ‖modeT z r u ^ k - modeT z r v ^ k‖ := by
    simpa using Complex.abs_im_le_norm (modeT z r u ^ k - modeT z r v ^ k)
  unfold kerSin
  rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * k))]
  calc 1 / (2 * (k : ℝ)) * |(modeT z r u ^ k).im - (modeT z r v ^ k).im|
      ≤ 1 / (2 * (k : ℝ)) * (k * (‖u - v‖ / r)) := by
        gcongr
        exact h3.trans (h1.trans (by gcongr))
    _ = ‖u - v‖ / (2 * r) := by field_simp

theorem abs_kerCos_le {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) (u : ℂ) :
    |kerCos k z r u| ≤ 1 / (2 * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold kerCos
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * k))]
  calc 1 / (2 * (k : ℝ)) * |(modeT z r u ^ k).re| ≤ 1 / (2 * (k : ℝ)) * 1 := by
        gcongr
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_modeT_le hr u)
    _ = 1 / (2 * k) := mul_one _

theorem abs_kerSin_le {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) (u : ℂ) :
    |kerSin k z r u| ≤ 1 / (2 * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold kerSin
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * k))]
  calc 1 / (2 * (k : ℝ)) * |(modeT z r u ^ k).im| ≤ 1 / (2 * (k : ℝ)) * 1 := by
        gcongr
        refine (Complex.abs_im_le_norm _).trans ?_
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_modeT_le hr u)
    _ = 1 / (2 * k) := mul_one _

theorem continuous_kerCos {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (kerCos k z r) := by
  refine LipschitzWith.continuous (K := Real.toNNReal (1 / (2 * r))) ?_
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ ‖u - v‖ / (2 * r) := abs_kerCos_sub_le hr hk u v
    _ = 1 / (2 * r) * ‖u - v‖ := by ring

theorem continuous_kerSin {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (kerSin k z r) := by
  refine LipschitzWith.continuous (K := Real.toNNReal (1 / (2 * r))) ?_
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ ‖u - v‖ / (2 * r) := abs_kerSin_sub_le hr hk u v
    _ = 1 / (2 * r) * ‖u - v‖ := by ring

/-- on the circle `∂B_{r'}(z)` the map `modeT z r` is `s e^{iθ}` with `s = min/max` -/
theorem modeT_circleMap {z : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (θ : ℝ) :
    modeT z r (circleMap z r' θ) = ((min r r' / max r r' : ℝ) : ℂ) * cexp (θ * I) := by
  have hn : ‖circleMap z r' θ - z‖ = r' := by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr']
  have hc : circleMap z r' θ - z = r' * cexp (θ * I) := by simp [circleMap]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr0' : (r' : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  rw [modeT, hn, hc]
  rcases le_total r' r with h | h
  · rw [max_eq_left h, min_eq_right h]
    push_cast; field_simp
  · rw [max_eq_right h, min_eq_left h]
    push_cast; field_simp

theorem kerCos_circleMap {z : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (k : ℕ) (θ : ℝ) :
    kerCos k z r (circleMap z r' θ) = -(1 / (2 * k)) * ((min r r' / max r r') ^ k * Real.cos (k * θ)) := by
  unfold kerCos
  rw [modeT_circleMap hr hr', mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
  congr 1
  rw [show (k : ℂ) * (θ * I) = ((k * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

theorem kerSin_circleMap {z : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (k : ℕ) (θ : ℝ) :
    kerSin k z r (circleMap z r' θ) = -(1 / (2 * k)) * ((min r r' / max r r') ^ k * Real.sin (k * θ)) := by
  unfold kerSin
  rw [modeT_circleMap hr hr', mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
  congr 1
  rw [show (k : ℂ) * (θ * I) = ((k * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

end LQGBallBdyDim
