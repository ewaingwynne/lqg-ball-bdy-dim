import Mathlib

/-!
# Frostman glue (packet D1): growth of the scales `ε_j = 1/(100 (j+18)!)`

For the scales of ruling AUTO-3 (`ε_{j+1} = 1/(100 (j+19)!)`; `ε₀` is irrelevant here) we prove the facts about
`ε_{n-3} = ε_n^{1+o(1)}` used by the generic Frostman argument:

* `epsScale_pos`, `epsScale_tendsto_zero`;
* `epsScale_shift_le_rpow`: for `0 < θ < 1`, eventually `ε_{n-3} ≤ ε_n^{1-θ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace LQGBallBdyDim

lemma eventually_pow_le_factorial_shift (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n + 18 : ℕ) : ℝ) ^ m ≤ (((n + 15).factorial : ℕ) : ℝ) := by
  have hA : ∀ᶠ n : ℕ in atTop, ((n + 18 : ℕ) : ℝ) ^ m < 2 ^ (n + 18) := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1 : ℝ) < 2))
    have h2 := (tendsto_add_atTop_iff_nat 18).2 this
    filter_upwards [h2.eventually (gt_mem_nhds one_pos)] with n hn
    rw [div_lt_one (by positivity)] at hn
    exact hn
  have hB : ∀ᶠ n : ℕ in atTop, (2 ^ 19) ^ n < n.factorial := by
    have := Nat.eventually_pow_lt_factorial_sub (2 ^ 19) 0
    simpa using this
  filter_upwards [hA, hB, eventually_ge_atTop 1] with n h1 h2 h3
  have h4 : 2 ^ (n + 18) ≤ (2 ^ 19) ^ n := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : n.factorial ≤ (n + 15).factorial := Nat.factorial_le (by omega)
  have h6 : (n + 18) ^ m ≤ (n + 15).factorial := by
    have : (n + 18) ^ m < 2 ^ (n + 18) := by exact_mod_cast h1
    omega
  exact_mod_cast h6

variable {ε : ℕ → ℝ}

lemma epsScale_pos (hεs : ∀ j, ε (j + 1) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ)))
    (hε0 : 0 < ε 0) (n : ℕ) : 0 < ε n := by
  cases n with
  | zero => exact hε0
  | succ j => rw [hεs]; positivity

lemma epsScale_tendsto_zero (hεs : ∀ j, ε (j + 1) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ))) :
    Tendsto ε atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun j : ℕ => (((j + 19).factorial : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    exact tendsto_atTop_mono (fun j => Nat.self_le_factorial (j + 19)) (tendsto_add_atTop_nat 19)
  have h2 := h1.const_mul_atTop (by norm_num : (0 : ℝ) < 100)
  have h3 := tendsto_inv_atTop_zero.comp h2
  refine h3.congr fun j => ?_
  rw [hεs, one_div]; rfl

/-- `ε_{n-3} ≤ ε_n^{1-θ}` eventually, for each `θ ∈ (0,1)`: this is `ε_{n-3} = ε_n^{1+o(1)}` -/
theorem epsScale_shift_le_rpow (hεs : ∀ j, ε (j + 1) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ)))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop, ε (n - 3) ≤ ε n ^ (1 - θ) := by
  obtain ⟨k, hkθ⟩ : ∃ k : ℕ, 1 ≤ (k : ℝ) * θ := by
    refine ⟨⌈1 / θ⌉₊, ?_⟩
    have := Nat.le_ceil (1 / θ)
    rwa [div_le_iff₀ hθ0] at this
  filter_upwards [eventually_pow_le_factorial_shift (3 * k), eventually_ge_atTop 4] with n hn h4
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  have e1 : ε (j + 4 - 3) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ)) := by
    rw [show j + 4 - 3 = j + 1 by omega, hεs]
  have e2 : ε (j + 4) = 1 / (100 * (((j + 22).factorial : ℕ) : ℝ)) := by
    rw [show j + 4 = (j + 3) + 1 by omega, hεs]
  have hn' : (((j + 22 : ℕ) : ℝ)) ^ (3 * k) ≤ (((j + 19).factorial : ℕ) : ℝ) := hn
  rw [e1, e2]
  generalize hA : (((j + 19).factorial : ℕ) : ℝ) = A at hn'
  have hA0 : 0 < A := by rw [← hA]; exact_mod_cast Nat.factorial_pos _
  have hfac : (((j + 22).factorial : ℕ) : ℝ) = A * (((j + 20 : ℕ) : ℝ) * ((j + 21 : ℕ) : ℝ) *
      ((j + 22 : ℕ) : ℝ)) := by
    have f1 : (j + 22).factorial = (j + 22) * (j + 21).factorial := Nat.factorial_succ (j + 21)
    have f2 : (j + 21).factorial = (j + 21) * (j + 20).factorial := Nat.factorial_succ (j + 20)
    have f3 : (j + 20).factorial = (j + 20) * (j + 19).factorial := Nat.factorial_succ (j + 19)
    rw [f1, f2, f3, ← hA]; push_cast; ring
  rw [hfac]
  generalize hq : (((j + 22 : ℕ) : ℝ)) = q at hn' hfac ⊢
  have hq1 : (1 : ℝ) ≤ q := by rw [← hq]; exact_mod_cast (by omega : 1 ≤ j + 22)
  have hp1 : (1 : ℝ) ≤ ((j + 20 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 20)
  have hp2 : (1 : ℝ) ≤ ((j + 21 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 21)
  have hp1' : ((j + 20 : ℕ) : ℝ) ≤ q := by rw [← hq]; exact_mod_cast (by omega : j + 20 ≤ j + 22)
  have hp2' : ((j + 21 : ℕ) : ℝ) ≤ q := by rw [← hq]; exact_mod_cast (by omega : j + 21 ≤ j + 22)
  generalize hr1 : (((j + 20 : ℕ) : ℝ)) = r1 at hp1 hp1' ⊢
  generalize hr2 : (((j + 21 : ℕ) : ℝ)) = r2 at hp2 hp2' ⊢
  set P : ℝ := r1 * r2 * q with hP
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ r1 * r2 := by nlinarith
    nlinarith
  have hPq : P ≤ q ^ 3 := by
    have : r1 * r2 ≤ q * q := by nlinarith
    calc P ≤ q * q * q := by rw [hP]; exact mul_le_mul_of_nonneg_right this (by linarith)
      _ = q ^ 3 := by ring
  set X : ℝ := 100 * A with hX
  have hX0 : 0 < X := by rw [hX]; positivity
  have hq3 : q ^ (3 * k) ≤ X := by rw [hX]; nlinarith
  have hPX : P ≤ X ^ θ := by
    calc P ≤ q ^ 3 := hPq
      _ = q ^ ((3 : ℝ)) := by norm_num
      _ ≤ q ^ ((3 * k : ℝ) * θ) := Real.rpow_le_rpow_of_exponent_le hq1 (by nlinarith)
      _ = (q ^ (3 * k : ℕ)) ^ θ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
      _ ≤ X ^ θ := Real.rpow_le_rpow (by positivity) hq3 hθ0.le
  have hmain : (100 * (A * P)) ^ (1 - θ) ≤ X := by
    have e : 100 * (A * P) = X * P := by rw [hX]; ring
    rw [e, Real.mul_rpow hX0.le (by linarith)]
    have h3 : P ^ (1 - θ) ≤ P := by
      calc P ^ (1 - θ) ≤ P ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
        _ = P := Real.rpow_one P
    calc X ^ (1 - θ) * P ^ (1 - θ) ≤ X ^ (1 - θ) * X ^ θ := by
          gcongr
          exact h3.trans hPX
      _ = X := by rw [← Real.rpow_add hX0]; simp
  have hpos : 0 < (100 * (A * P)) ^ (1 - θ) := by positivity
  rw [one_div, one_div, Real.inv_rpow (by positivity), inv_le_inv₀ (by positivity) hpos]
  exact hmain

end LQGBallBdyDim
