import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# §4.2: two-sided Gaussian tail (Chernoff)

For `Z ~ N(0, v)`: `P[x ≤ |Z|] ≤ 2 exp(-x²/(2v))` for `x ≥ 0` (also for `v = 0`, where the right side is `≥ 1`
by the convention `a / 0 = 0`).  Used for the Brownian motion estimate of Lemma 4.9.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem gauss_ge_tail {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x)
    (hv : v ≠ 0) :
    P {ω | x ≤ Z ω} ≤ ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * v))) := by
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  set t : ℝ := x / v with ht
  have ht0 : 0 ≤ t := div_nonneg hx hv0.le
  have hm := mgf_gaussianReal hZ t
  have hint : Integrable (fun ω => Real.exp (t * Z ω)) P := by
    rw [← mgf_pos_iff, hm]; exact Real.exp_pos _
  have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := Z) x ht0 hint
  rw [hm] at hch
  rw [← Real.exp_add, zero_mul, zero_add] at hch
  rw [show -t * x + ((v : ℝ) * t ^ 2 / 2) = -(x ^ 2) / (2 * v) from by rw [ht]; field_simp; ring] at hch
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hch

theorem gauss_abs_tail {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x ≤ |Z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ 2) / (2 * v))) := by
  by_cases hv : v = 0
  · subst hv
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ 2) / (2 * ((0 : ℝ≥0) : ℝ)))) := by
      rw [show (((0 : ℝ≥0) : ℝ)) = 0 by simp, mul_zero, div_zero, Real.exp_zero]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    exact (prob_le_one).trans this
  · have h1 := gauss_ge_tail hZ hx hv
    have hneg : HasLaw (fun ω => -Z ω) (gaussianReal 0 v) P := by
      have := HasLaw.comp (⟨by fun_prop, by simpa using gaussianReal_map_neg (μ := 0) (v := v)⟩ :
        HasLaw (fun x : ℝ => -x) (gaussianReal 0 v) (gaussianReal 0 v)) hZ
      exact this
    have h2 := gauss_ge_tail hneg hx hv
    calc P {ω | x ≤ |Z ω|} ≤ P ({ω | x ≤ Z ω} ∪ {ω | x ≤ -Z ω}) := by
          refine measure_mono fun ω hω => ?_
          rcases le_abs'.1 (show x ≤ |Z ω| from hω) with h | h
          · exact Or.inr (show x ≤ -Z ω by linarith)
          · exact Or.inl (show x ≤ Z ω from h)
      _ ≤ P {ω | x ≤ Z ω} + P {ω | x ≤ -Z ω} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * v))) + ENNReal.ofReal (Real.exp (-(x ^ 2) / (2 * v))) :=
          add_le_add h1 h2
      _ = ENNReal.ofReal (2 * Real.exp (-(x ^ 2) / (2 * v))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf

end LQGBallBdyDim
