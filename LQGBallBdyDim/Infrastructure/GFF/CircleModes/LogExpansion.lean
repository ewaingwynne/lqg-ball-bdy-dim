import Mathlib

/-!
# Fourier modes of the logarithmic potential of a circle (generalised Newton theorem)

For `k ≥ 1`, the `k`-th Fourier coefficient of the logarithmic potential of the circle `∂B_r(z)`:

`(2π)⁻¹ ∫_0^{2π} e^{ikθ} log |z + r e^{iθ} - u| dθ = -(1/(2k)) (modeT z r u)^k`,

for every `u` off the circle, where `modeT z r u = r (u - z) / max(r, |u - z|)²` is `(u - z)/r` inside and
`r / conj(u - z)` outside the circle.  The real (`cos`/`sin`) versions are `integral_cos_mul_log_circle`
and `integral_sin_mul_log_circle`.  This is the expansion
`-log |r e^{iθ} - r' e^{iθ'}| = -log max(r, r') + Σ_k (1/k) (r_</r_>)^k cos k(θ - θ')`, paired with `e^{ikθ}`.
(`Infrastructure/GFF/RadialNewton.lean` is the `k = 0` case.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Complex
open scoped Real

namespace LQGBallBdyDim

/-- `∫_0^{2π} e^{i n θ} dθ` for an integer frequency -/
theorem integral_cexp_int_mul (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), cexp (I * ((n : ℝ) * θ : ℝ)) = if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hn' : (n : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) I_ne_zero
    have := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * π) hn'
    have e : ∀ θ : ℝ, cexp (I * ((n : ℝ) * θ : ℝ)) = cexp (((n : ℂ) * I) * θ) := by
      intro θ; congr 1; push_cast; ring
    simp_rw [e]
    rw [this]
    have : cexp ((n : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show (n : ℂ) * I * ((2 * π : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [this]; simp

theorem hasSum_log_norm_one_sub {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    HasSum (fun m : ℕ => -(1 / 2 : ℂ) * (ζ ^ m / m + (starRingEnd ℂ ζ) ^ m / m))
      ((Real.log ‖1 - ζ‖ : ℝ) : ℂ) := by
  have h1 := hasSum_taylorSeries_neg_log hζ
  have h2 : HasSum (fun m : ℕ => (starRingEnd ℂ ζ) ^ m / m) (starRingEnd ℂ (-log (1 - ζ))) := by
    have := h1.star
    convert this using 2
    simp [star_div₀, star_pow]
    rfl
  have h3 := (h1.add h2).mul_left (-(1 / 2 : ℂ))
  have e : -(1 / 2 : ℂ) * (-log (1 - ζ) + (starRingEnd ℂ) (-log (1 - ζ))) =
      ((Real.log ‖1 - ζ‖ : ℝ) : ℂ) := by
    rw [← Complex.log_re]
    apply Complex.ext
    · simp; ring
    · simp
  rwa [e] at h3

theorem integral_cexp_mul_log_norm {w : ℂ} (hw : ‖w‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..(2 * π), cexp (I * ((k : ℝ) * θ : ℝ)) *
        ((Real.log ‖1 - w * cexp (-(I * θ))‖ : ℝ) : ℂ) = -(π / k : ℂ) * w ^ k := by
  have hζ : ∀ θ : ℝ, ‖w * cexp (-(I * θ))‖ < 1 := by
    intro θ
    have : ‖cexp (-(I * θ))‖ = 1 := by
      rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, this, mul_one]; exact hw
  set F : ℕ → ℝ → ℂ := fun m θ => cexp (I * ((k : ℝ) * θ : ℝ)) *
    (-(1 / 2 : ℂ) * ((w * cexp (-(I * θ))) ^ m / m + (starRingEnd ℂ (w * cexp (-(I * θ)))) ^ m / m))
    with hF
  have hlim : ∀ θ : ℝ, HasSum (fun m => F m θ) (cexp (I * ((k : ℝ) * θ : ℝ)) *
      ((Real.log ‖1 - w * cexp (-(I * θ))‖ : ℝ) : ℂ)) := fun θ =>
    (hasSum_log_norm_one_sub (hζ θ)).mul_left _
  have hcexp : ∀ x : ℝ, ‖cexp (I * (x : ℂ))‖ = 1 := by
    intro x; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  have hint : HasSum (fun m => ∫ θ in (0 : ℝ)..(2 * π), F m θ)
      (∫ θ in (0 : ℝ)..(2 * π), cexp (I * ((k : ℝ) * θ : ℝ)) *
        ((Real.log ‖1 - w * cexp (-(I * θ))‖ : ℝ) : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => ‖w‖ ^ m)
      (fun m => ?_) (fun m => Eventually.of_forall fun θ _ => ?_)
      (Eventually.of_forall fun θ _ => summable_geometric_of_lt_one (norm_nonneg _) hw)
      ?_ (Eventually.of_forall fun θ _ => hlim θ)
    · have : Continuous (F m) := by simp only [hF]; fun_prop
      exact this.aestronglyMeasurable
    · have hn : ‖w * cexp (-(I * θ))‖ = ‖w‖ := by
        have : ‖cexp (-(I * θ))‖ = 1 := by
          rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, this, mul_one]
      have h1 : ‖(w * cexp (-(I * θ))) ^ m / m‖ ≤ ‖w‖ ^ m := by
        rw [norm_div, norm_pow, hn, Complex.norm_natCast]
        rcases m.eq_zero_or_pos with rfl | hm
        · simp
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          exact div_le_self (by positivity) this
      have h2 : ‖(starRingEnd ℂ (w * cexp (-(I * θ)))) ^ m / m‖ ≤ ‖w‖ ^ m := by
        rw [norm_div, norm_pow, Complex.norm_conj, hn, Complex.norm_natCast]
        rcases m.eq_zero_or_pos with rfl | hm
        · simp
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          exact div_le_self (by positivity) this
      simp only [hF]
      rw [norm_mul, hcexp, one_mul, norm_mul]
      have : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
      rw [this]
      calc 1 / 2 * ‖(w * cexp (-(I * θ))) ^ m / m + (starRingEnd ℂ (w * cexp (-(I * θ)))) ^ m / m‖
          ≤ 1 / 2 * (‖w‖ ^ m + ‖w‖ ^ m) := by gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = ‖w‖ ^ m := by ring
    · exact intervalIntegrable_const
  have hF' : ∀ m : ℕ, ∫ θ in (0 : ℝ)..(2 * π), F m θ = if m = k then -(π / k : ℂ) * w ^ k else 0 := by
    intro m
    have e : ∀ θ : ℝ, F m θ = (-(1 / 2 : ℂ) * (w ^ m / m)) * cexp (I * ((((k : ℤ) - m : ℤ) : ℝ) * θ : ℝ)) +
        (-(1 / 2 : ℂ) * ((starRingEnd ℂ w) ^ m / m)) * cexp (I * ((((k : ℤ) + m : ℤ) : ℝ) * θ : ℝ)) := by
      intro θ
      simp only [hF]
      have h1 : (cexp (-(I * θ))) ^ m = cexp (-(I * (m * θ : ℝ))) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : (starRingEnd ℂ (cexp (-(I * θ)))) ^ m = cexp (I * (m * θ : ℝ)) := by
        rw [← Complex.exp_conj, ← Complex.exp_nat_mul]; congr 1
        simp [map_neg, map_mul, Complex.conj_ofReal]
        ring
      have h3 : cexp (I * ((((k : ℤ) - m : ℤ) : ℝ) * θ : ℝ)) =
          cexp (I * ((k : ℝ) * θ : ℝ)) * cexp (-(I * (m * θ : ℝ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h4 : cexp (I * ((((k : ℤ) + m : ℤ) : ℝ) * θ : ℝ)) =
          cexp (I * ((k : ℝ) * θ : ℝ)) * cexp (I * (m * θ : ℝ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h3, h4, mul_pow, map_mul, mul_pow, h1, h2]
      ring
    simp_rw [e]
    have hc1 : Continuous fun θ : ℝ => cexp (I * ((((k : ℤ) - m : ℤ) : ℝ) * θ : ℝ)) := by fun_prop
    have hc2 : Continuous fun θ : ℝ => cexp (I * ((((k : ℤ) + m : ℤ) : ℝ) * θ : ℝ)) := by fun_prop
    have i1 : IntervalIntegrable (fun θ : ℝ => (-(1 / 2 : ℂ) * (w ^ m / m)) *
        cexp (I * ((((k : ℤ) - m : ℤ) : ℝ) * θ : ℝ))) volume 0 (2 * π) :=
      (continuous_const.mul hc1).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => (-(1 / 2 : ℂ) * ((starRingEnd ℂ w) ^ m / m)) *
        cexp (I * ((((k : ℤ) + m : ℤ) : ℝ) * θ : ℝ))) volume 0 (2 * π) :=
      (continuous_const.mul hc2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cexp_int_mul, integral_cexp_int_mul]
    have hk0 : ((k : ℤ) + m : ℤ) ≠ 0 := by omega
    simp only [hk0, ite_false, mul_zero, add_zero]
    by_cases hmk : m = k
    · subst hmk
      simp only [Int.sub_self, ite_true]
      have : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp
    · have : ((k : ℤ) - m : ℤ) ≠ 0 := by omega
      simp [this, hmk]
  have hfin : HasSum (fun m => ∫ θ in (0 : ℝ)..(2 * π), F m θ) (-(π / k : ℂ) * w ^ k) := by
    simp_rw [hF']
    exact hasSum_ite_eq k _
  exact hint.unique hfin

/-- the "inversion-fold" map `u ↦ r (u - z) / max(r, |u - z|)²`: `(u - z)/r` inside the circle,
`r / conj(u - z)` outside -/
def modeT (z : ℂ) (r : ℝ) (u : ℂ) : ℂ := (r : ℂ) * (u - z) / (((max r ‖u - z‖) ^ 2 : ℝ) : ℂ)

theorem norm_cexp_neg_I_mul (θ : ℝ) : ‖cexp (-(I * θ))‖ = 1 := by
  rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_one_sub_mul_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (θ : ℝ) :
    ‖1 - w * cexp (-(I * θ))‖ ≠ 0 := by
  intro h0
  have h1 : (1 : ℂ) = w * cexp (-(I * θ)) := by
    have := norm_eq_zero.mp h0; linear_combination this
  have := congrArg norm h1
  rw [norm_one, norm_mul, norm_cexp_neg_I_mul, mul_one] at this
  linarith

theorem integral_cexp_mul_of_log_decomp {w : ℂ} (hw : ‖w‖ < 1) {k : ℕ} (hk : 1 ≤ k) {F : ℝ → ℝ}
    (c : ℝ) (hF : ∀ θ, F θ = c + Real.log ‖1 - w * cexp (-(I * θ))‖) :
    ∫ θ in (0 : ℝ)..(2 * π), cexp (I * ((k : ℝ) * θ : ℝ)) * (F θ : ℂ) = -(π / k : ℂ) * w ^ k := by
  have hk0 : ((k : ℤ)) ≠ 0 := by omega
  have hJ : ∫ θ in (0 : ℝ)..(2 * π), cexp (I * ((k : ℝ) * θ : ℝ)) = 0 := by
    have := integral_cexp_int_mul (k : ℤ)
    simp only [Int.cast_natCast] at this
    exact this.trans (ite_eq_right_iff.mpr fun h => absurd h hk0)
  have hsplit : ∀ θ : ℝ, cexp (I * ((k : ℝ) * θ : ℝ)) * (F θ : ℂ) =
      (c : ℂ) * cexp (I * ((k : ℝ) * θ : ℝ)) +
        cexp (I * ((k : ℝ) * θ : ℝ)) * ((Real.log ‖1 - w * cexp (-(I * θ))‖ : ℝ) : ℂ) := by
    intro θ; rw [hF θ]; push_cast; ring
  simp_rw [hsplit]
  have c1 : Continuous fun θ : ℝ => cexp (I * ((k : ℝ) * θ : ℝ)) := by fun_prop
  have i1 : IntervalIntegrable (fun θ : ℝ => (c : ℂ) * cexp (I * ((k : ℝ) * θ : ℝ)))
      volume 0 (2 * π) := (continuous_const.mul c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => cexp (I * ((k : ℝ) * θ : ℝ)) *
      ((Real.log ‖1 - w * cexp (-(I * θ))‖ : ℝ) : ℂ)) volume 0 (2 * π) := by
    refine (c1.mul (Complex.continuous_ofReal.comp (Continuous.log ?_
      (norm_one_sub_mul_ne_zero hw)))).intervalIntegrable _ _
    fun_prop
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, hJ, mul_zero,
    zero_add, integral_cexp_mul_log_norm hw hk]

theorem integral_cexp_mul_log_circle {z u : ℂ} {r : ℝ} (hr : 0 < r) (hu : ‖u - z‖ ≠ r) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..(2 * π), cexp (I * ((k : ℝ) * θ : ℝ)) *
        ((Real.log ‖circleMap z r θ - u‖ : ℝ) : ℂ) = -(π / k : ℂ) * modeT z r u ^ k := by
  have hcn : ∀ θ : ℝ, ‖cexp (θ * I)‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have hcm : ∀ θ : ℝ, circleMap z r θ - u = (r : ℂ) * cexp (θ * I) - (u - z) := by
    intro θ; simp [circleMap]; ring
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · -- inside
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (u - z) / r := ⟨_, rfl⟩
    have hwn : ‖w‖ < 1 := by
      rw [hw, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]; exact hlt
    have hmax : max r ‖u - z‖ = r := max_eq_left hlt.le
    have hT : modeT z r u = w := by
      rw [modeT, hmax, hw]; push_cast; field_simp
    rw [hT]
    refine integral_cexp_mul_of_log_decomp hwn hk (Real.log r) fun θ => ?_
    have e : circleMap z r θ - u = (r : ℂ) * cexp (θ * I) * (1 - w * cexp (-(I * θ))) := by
      have hrw : (r : ℂ) * w = u - z := by rw [hw]; field_simp
      have : cexp (θ * I) * cexp (-(I * θ)) = 1 := by
        rw [← Complex.exp_add]; simp [mul_comm]
      rw [hcm]
      linear_combination ((r : ℂ) * w) * this + hrw
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hcn, mul_one,
      Real.log_mul hr.ne' (norm_one_sub_mul_ne_zero hwn θ)]
  · -- outside
    have hρ : 0 < ‖u - z‖ := hr.trans hgt
    have hne : u - z ≠ 0 := norm_pos_iff.mp hρ
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = starRingEnd ℂ ((r : ℂ) / (u - z)) := ⟨_, rfl⟩
    have hwn' : ‖w‖ = r / ‖u - z‖ := by
      rw [hw, Complex.norm_conj, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hwn : ‖w‖ < 1 := by rw [hwn', div_lt_one hρ]; exact hgt
    have hmax : max r ‖u - z‖ = ‖u - z‖ := max_eq_right hgt.le
    have hT : modeT z r u = w := by
      rw [modeT, hmax, hw, map_div₀, Complex.conj_ofReal]
      have h : (u - z) * starRingEnd ℂ (u - z) = ((‖u - z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hc : starRingEnd ℂ (u - z) ≠ 0 := by rw [Ne, map_eq_zero]; exact hne
      have hs : (((‖u - z‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := by rw [← h]; exact mul_ne_zero hne hc
      rw [div_eq_div_iff hs hc, ← h]
      ring
    rw [hT]
    refine integral_cexp_mul_of_log_decomp hwn hk (Real.log ‖u - z‖) fun θ => ?_
    have e : circleMap z r θ - u = -((u - z) * (1 - (r / (u - z) : ℂ) * cexp (θ * I))) := by
      rw [hcm]; field_simp; ring
    have e2 : ‖1 - w * cexp (-(I * θ))‖ = ‖1 - (r / (u - z) : ℂ) * cexp (θ * I)‖ := by
      rw [← Complex.norm_conj (1 - (r / (u - z) : ℂ) * cexp (θ * I)), map_sub, map_one, map_mul,
        hw, ← Complex.exp_conj]
      congr 3
      simp [map_mul, Complex.conj_ofReal, mul_comm]
    have hn1 : ‖1 - (r / (u - z) : ℂ) * cexp (θ * I)‖ ≠ 0 := by rw [← e2]; exact norm_one_sub_mul_ne_zero hwn θ
    rw [e, norm_neg, norm_mul, Real.log_mul hρ.ne' hn1, e2]


theorem continuous_log_norm_circleMap {z u : ℂ} {r : ℝ} (hu : ‖u - z‖ ≠ r) (hr : 0 < r) :
    Continuous fun θ : ℝ => Real.log ‖circleMap z r θ - u‖ := by
  refine Continuous.log (by fun_prop) fun θ h0 => ?_
  have h1 : circleMap z r θ = u := by
    have := norm_eq_zero.mp h0; linear_combination this
  apply hu
  have : ‖circleMap z r θ - z‖ = r := by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
  rw [← h1]; exact this

theorem integral_cos_sin_mul_log_circle {z u : ℂ} {r : ℝ} (hr : 0 < r) (hu : ‖u - z‖ ≠ r)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ θ in (0 : ℝ)..(2 * π), Real.cos (k * θ) * Real.log ‖circleMap z r θ - u‖ =
      -(π / k) * (modeT z r u ^ k).re) ∧
    (∫ θ in (0 : ℝ)..(2 * π), Real.sin (k * θ) * Real.log ‖circleMap z r θ - u‖ =
      -(π / k) * (modeT z r u ^ k).im) := by
  have h := integral_cexp_mul_log_circle hr hu hk
  have hc := continuous_log_norm_circleMap hu hr
  have e : ∀ θ : ℝ, cexp (I * ((k : ℝ) * θ : ℝ)) * ((Real.log ‖circleMap z r θ - u‖ : ℝ) : ℂ) =
      ((Real.cos (k * θ) * Real.log ‖circleMap z r θ - u‖ : ℝ) : ℂ) +
        I * ((Real.sin (k * θ) * Real.log ‖circleMap z r θ - u‖ : ℝ) : ℂ) := by
    intro θ
    rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have c1 : Continuous fun θ : ℝ => Real.cos (k * θ) * Real.log ‖circleMap z r θ - u‖ :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hc
  have c2 : Continuous fun θ : ℝ => Real.sin (k * θ) * Real.log ‖circleMap z r θ - u‖ :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hc
  simp_rw [e] at h
  have i1 : IntervalIntegrable (fun θ : ℝ =>
      ((Real.cos (k * θ) * Real.log ‖circleMap z r θ - u‖ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ =>
      I * ((Real.sin (k * θ) * Real.log ‖circleMap z r θ - u‖ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp c2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩

end LQGBallBdyDim
