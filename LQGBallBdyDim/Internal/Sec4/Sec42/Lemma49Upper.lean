import LQGBallBdyDim.Internal.Sec4.Sec42.IncrIndep
import LQGBallBdyDim.Internal.Sec4.ScalesAsymp

/-!
# Lemma 4.9, upper bound (unconditional)

For every `ζ > 0` there is `N` (depending only on `α, A, ζ`) such that for all `n ≥ N`, every
probability space, every whole-plane GFF `h`, every `z`, `μ`, `c7`:
`P[h ∈ E^n(z)] ≤ ε_n^{α²/2 - ζ}`.

The proof uses only condition 1 of `E_{z,j}`: the circle-average increments are independent
Gaussians (`IncrIndep`).
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.CircleAvg Set Finset
open scoped ENNReal NNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

/-- closed form of the product of the per-scale bounds -/
theorem prod_scale_bounds (α A : ℝ) (n : ℕ) :
    ∏ k ∈ Finset.range n, (2 * Real.exp (-(α ^ 2 / 2) * logGap (k + 1) +
        |α| * (A * logGap (k + 1) ^ ((3 : ℝ) / 4)))) =
      2 ^ n * Real.exp (-(α ^ 2 / 2) * (Lscale n - Lscale 0) + |α| * A * Ssum n) := by
  induction n with
  | zero => simp [Ssum_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Lscale_succ, Ssum_succ, pow_succ (2 : ℝ) n]
    have : -(α ^ 2 / 2) * (Lscale n + logGap (n + 1) - Lscale 0) +
        |α| * A * (Ssum n + logGap (n + 1) ^ ((3 : ℝ) / 4)) =
        (-(α ^ 2 / 2) * (Lscale n - Lscale 0) + |α| * A * Ssum n) +
        (-(α ^ 2 / 2) * logGap (n + 1) + |α| * (A * logGap (n + 1) ^ ((3 : ℝ) / 4))) := by ring
    rw [this, Real.exp_add (-(α ^ 2 / 2) * (Lscale n - Lscale 0) + |α| * A * Ssum n)]
    ring

/-- asymptotic absorption: for `n` large, `2^n exp(-G (L_n - L_0) + c S_n) ≤ exp(-(G-ζ) L_n)`. -/
theorem exists_absorb (G c ζ : ℝ) (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N,
      2 ^ n * Real.exp (-G * (Lscale n - Lscale 0) + c * Ssum n) ≤ Real.exp (-(G - ζ) * Lscale n) := by
  obtain ⟨N₁, h₁⟩ := exists_mul_le_Lscale (3 * Real.log 2 / ζ)
  obtain ⟨N₂, h₂⟩ := (isLittleL_Ssum.const_mul c) (ζ / 3) (by positivity)
  obtain ⟨N₃, h₃⟩ := (isLittleL_const (G * Lscale 0)) (ζ / 3) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have a1 := h₁ n hn1
  have a2 := h₂ n hn2
  have a3 := h₃ n hn3
  have hL := Lscale_pos n
  have e2 : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [e2, ← Real.exp_add, Real.exp_le_exp]
  have b1 : (n : ℝ) * Real.log 2 ≤ ζ / 3 * Lscale n := by
    have h4 : 3 * Real.log 2 / ζ * n = 3 * Real.log 2 * n / ζ := by ring
    rw [h4, div_le_iff₀ hζ] at a1
    nlinarith
  have b2 := (le_abs_self (c * Ssum n)).trans a2
  have b3 := (le_abs_self (G * Lscale 0)).trans a3
  nlinarith

/-- the final form: after `h ∈ E^n(z)` all the circle-average increments satisfy condition 1. -/
theorem En_subset_cond1_inter {Ω : Type} [MeasurableSpace Ω] (p : EvPar) (μ : Measure DistC)
    (c7 : Set (DistOn (ballO 0 (1 / 3)))) (h : Ω → DistC) (z : ℂ) (n : ℕ) :
    h ⁻¹' En p μ c7 n z ⊆ ⋂ k : Fin n, {ω | |incr h z k ω - p.α * logGap (k + 1)| ≤
        p.A * logGap (k + 1) ^ ((3 : ℝ) / 4)} := by
  intro ω hω
  simp only [mem_iInter, mem_setOf_eq]
  intro k
  have h1 := Ezj_cond1 (mem_Ezj_of_En hω (by omega : 1 ≤ (k : ℕ) + 1) (by omega))
  simpa only [cond1, mem_ofPred_eq, Nat.add_sub_cancel, incr, cInc] using h1

/-- **Lemma 4.9 (upper bound)**. -/
theorem lemma_4_9_upper (p : EvPar) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC) (_hh : IsWholePlaneGFF h P) (μ : Measure DistC)
      (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ),
      P (h ⁻¹' En p μ c7 n z) ≤ ENNReal.ofReal (epsJ n ^ (p.α ^ 2 / 2 - ζ)) := by
  obtain ⟨N, hN⟩ := exists_absorb (p.α ^ 2 / 2) (|p.α| * p.A) ζ hζ
  refine ⟨N, fun n hn Ω _ P _ h hh μ c7 z => ?_⟩
  refine (measure_mono (En_subset_cond1_inter p μ c7 h z n)).trans ?_
  refine (prob_inter_cond1_le hh z n p.α p.A).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity), Fin.prod_univ_eq_prod_range
    (fun k => 2 * Real.exp (-(p.α ^ 2 / 2) * logGap (k + 1) +
        |p.α| * (p.A * logGap (k + 1) ^ ((3 : ℝ) / 4)))) n, prod_scale_bounds, epsJ_rpow]
  exact ENNReal.ofReal_le_ofReal (hN n hn)

end LQGBallBdyDim
