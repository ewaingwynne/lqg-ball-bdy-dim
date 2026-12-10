import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Incl
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma613Rate
import LQGMetric.Papers.DG.XiQBound

/-!
# Proposition 4.8: numerical bookkeeping

Gwynne, arXiv:1909.08588, proof of Proposition 4.8.

* `prop48_hconst`: the constant condition of `prop48_incl_ae` holds once the target `A` and `K` are large
  (constants order `p₀ → A_src → A₀`).
* `exists_const_absorb_o`: absorbing the rate `o_j → 0` of Lemma 6.13 and the finitely many small scales into
  a single constant `b` with the `ζ`-loss of `Prop48Lower`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- the constant condition of `prop48_incl_ae` for the target parameters `p` -/
theorem prop48_hconst (p : EvPar) {γ As α αp κ : ℝ} (hξ : 0 < xiGamma γ) (hpγ : p.γ = γ) (hAs : 0 < As)
    (hκ : xiGamma γ * αp / 2 < κ) (hI : inclA2 As α ≤ p.A)
    (hC : As * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1))) /
      (1 - Real.exp (xiGamma γ * αp / 2 - κ)) ≤ p.A)
    (hM1 : As * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1) +
      inclA2 As α * logGap 1 ^ ((3 : ℝ) / 4))) / (1 - Real.exp (xiGamma γ * αp / 2 - κ)) ≤ p.K)
    {j : ℕ} (hj : 1 ≤ j) :
    As * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1) + inclA2 As α * logGap j ^ ((3 : ℝ) / 4))) /
      (1 - Real.exp (xiGamma γ * αp / 2 - κ)) ≤ c6 p j := by
  unfold c6
  by_cases h1 : j = 1
  · subst h1; simpa using hM1
  · rw [if_neg h1, hpγ]
    have hq : 0 < 1 - Real.exp (xiGamma γ * αp / 2 - κ) := by
      have : Real.exp (xiGamma γ * αp / 2 - κ) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      linarith
    have hT : 0 ≤ logGap j ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (logGap_pos j hj).le _
    have e : As * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1) + inclA2 As α * logGap j ^ ((3 : ℝ) / 4))) /
        (1 - Real.exp (xiGamma γ * αp / 2 - κ)) =
        (As * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1))) /
          (1 - Real.exp (xiGamma γ * αp / 2 - κ))) *
          Real.exp (xiGamma γ * (inclA2 As α * logGap j ^ ((3 : ℝ) / 4))) := by
      rw [mul_add, Real.exp_add]; ring
    rw [e]
    have e2 : Real.exp (xiGamma γ * (inclA2 As α * logGap j ^ ((3 : ℝ) / 4))) ≤
        Real.exp (xiGamma γ * p.A * logGap j ^ ((3 : ℝ) / 4)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hI hT
      nlinarith
    exact mul_le_mul hC e2 (Real.exp_pos _).le (by linarith [hC, show 0 ≤ p.A from le_trans (by positivity) hC])

/-- finite minimum: a positive lower bound for finitely many positive reals -/
theorem exists_pos_le_range (J : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ m : ℝ, 0 < m ∧ ∀ j < J, m ≤ f j := by
  induction J with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ J ih =>
    obtain ⟨m, hm, hmJ⟩ := ih
    refine ⟨min m (f J), lt_min hm (hf J), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact (min_le_left _ _).trans (hmJ j h)
    · subst h; exact min_le_right _ _

/-- **absorption of the rate**: given `o_j → 0`, scales `r_j ∈ (0,1)` and `ζ > 0`, there is `m > 0` such that
`m · r_j^{c+ζ} ≤ r_j^{c+o_j}` for all `j ≥ 1`. -/
theorem exists_const_absorb_o {o r : ℕ → ℝ} (ho : Tendsto o atTop (𝓝 0)) (hr0 : ∀ j, 0 < r j)
    (hr1 : ∀ j, 1 ≤ j → r j < 1) (c ζ : ℝ) (hζ : 0 < ζ) :
    ∃ m : ℝ, 0 < m ∧ ∀ j : ℕ, 1 ≤ j →
      m * r j ^ (c + ζ) ≤ r j ^ (c + o j) := by
  obtain ⟨J, hJ⟩ := (ho.eventually (Iio_mem_nhds hζ)).exists_forall_of_atTop
  obtain ⟨m, hm, hmJ⟩ := exists_pos_le_range J (fun j => r j ^ (o j - ζ)) (fun j => Real.rpow_pos_of_pos (hr0 j) _)
  refine ⟨min 1 m, lt_min one_pos hm, fun j hj1 => ?_⟩
  have e : r j ^ (c + o j) = r j ^ (c + ζ) * r j ^ (o j - ζ) := by
    rw [← Real.rpow_add (hr0 j)]; congr 1; ring
  rw [e, mul_comm (min 1 m)]
  have hpos : 0 < r j ^ (c + ζ) := Real.rpow_pos_of_pos (hr0 j) _
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  by_cases hjJ : j < J
  · exact (min_le_right _ _).trans (hmJ j hjJ)
  · have := hJ j (not_lt.1 hjJ)
    exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hr0 j) (hr1 j hj1).le (by linarith))

end LQGBallBdyDim
