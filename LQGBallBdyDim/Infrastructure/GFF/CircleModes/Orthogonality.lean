import Mathlib

/-!
# Orthogonality of the trigonometric modes on `[0, 2π]`

`∫_0^{2π} cos(kθ) cos(k'θ) = ∫_0^{2π} sin(kθ) sin(k'θ) = π [k = k']` and `∫_0^{2π} cos(kθ) sin(k'θ) = 0`
for `k, k' ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Real

namespace LQGBallBdyDim

theorem integral_cos_int_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (m * θ) = if m = 0 then 2 * π else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    simp only [hm, ↓reduceIte]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm']
    simp only [integral_cos, mul_zero, Real.sin_zero, smul_eq_mul]
    rw [show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi]
    simp

theorem integral_sin_int_mul (m : ℤ) : ∫ θ in (0 : ℝ)..2 * π, Real.sin (m * θ) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hm']
    simp only [integral_sin, mul_zero, Real.cos_zero, smul_eq_mul]
    rw [show (m : ℝ) * (2 * π) = (m : ℝ) * (2 * π) from rfl, Real.cos_int_mul_two_pi]
    simp

theorem intervalIntegrable_cos_int (m : ℤ) :
    IntervalIntegrable (fun θ : ℝ => Real.cos (m * θ)) volume 0 (2 * π) :=
  (by fun_prop : Continuous fun θ : ℝ => Real.cos (m * θ)).intervalIntegrable _ _

theorem intervalIntegrable_sin_int (m : ℤ) :
    IntervalIntegrable (fun θ : ℝ => Real.sin (m * θ)) volume 0 (2 * π) :=
  (by fun_prop : Continuous fun θ : ℝ => Real.sin (m * θ)).intervalIntegrable _ _

theorem integral_cos_mul_cos_nat {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) * Real.cos (k' * θ) = if k = k' then π else 0 := by
  have e : ∀ θ : ℝ, Real.cos (k * θ) * Real.cos (k' * θ) =
      (1 / 2) * Real.cos (((k : ℤ) - k' : ℤ) * θ) + (1 / 2) * Real.cos (((k : ℤ) + k' : ℤ) * θ) := by
    intro θ
    have := Real.two_mul_cos_mul_cos (k * θ) (k' * θ)
    push_cast
    rw [sub_mul, add_mul]
    linarith [this]
  simp_rw [e]
  rw [intervalIntegral.integral_add ((intervalIntegrable_cos_int _).const_mul (1 / 2))
    ((intervalIntegrable_cos_int _).const_mul (1 / 2)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul, integral_cos_int_mul]
  have h2 : ((k : ℤ) + k' : ℤ) ≠ 0 := by omega
  by_cases hkk : k = k'
  · subst hkk; simp [h2]
  · have : ((k : ℤ) - k' : ℤ) ≠ 0 := by omega
    simp [this, h2, hkk]

theorem integral_sin_mul_sin_nat {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    ∫ θ in (0 : ℝ)..2 * π, Real.sin (k * θ) * Real.sin (k' * θ) = if k = k' then π else 0 := by
  have e : ∀ θ : ℝ, Real.sin (k * θ) * Real.sin (k' * θ) =
      (1 / 2) * Real.cos (((k : ℤ) - k' : ℤ) * θ) - (1 / 2) * Real.cos (((k : ℤ) + k' : ℤ) * θ) := by
    intro θ
    push_cast
    rw [show ((k : ℝ) - k') * θ = k * θ - k' * θ by ring, show ((k : ℝ) + k') * θ = k * θ + k' * θ by ring,
      Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((intervalIntegrable_cos_int _).const_mul (1 / 2))
    ((intervalIntegrable_cos_int _).const_mul (1 / 2)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul, integral_cos_int_mul]
  have h2 : ((k : ℤ) + k' : ℤ) ≠ 0 := by omega
  by_cases hkk : k = k'
  · subst hkk; simp [h2]
  · have : ((k : ℤ) - k' : ℤ) ≠ 0 := by omega
    simp [this, h2, hkk]

theorem integral_cos_mul_sin_nat (k k' : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.cos (k * θ) * Real.sin (k' * θ) = 0 := by
  have e : ∀ θ : ℝ, Real.cos (k * θ) * Real.sin (k' * θ) =
      (1 / 2) * Real.sin (((k' : ℤ) + k : ℤ) * θ) + (1 / 2) * Real.sin (((k' : ℤ) - k : ℤ) * θ) := by
    intro θ
    push_cast
    rw [show ((k' : ℝ) + k) * θ = k' * θ + k * θ by ring, show ((k' : ℝ) - k) * θ = k' * θ - k * θ by ring,
      Real.sin_add, Real.sin_sub]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((intervalIntegrable_sin_int _).const_mul (1 / 2))
    ((intervalIntegrable_sin_int _).const_mul (1 / 2)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_int_mul, integral_sin_int_mul]
  simp

end LQGBallBdyDim
