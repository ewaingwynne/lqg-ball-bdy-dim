import LQGBallBdyDim.Internal.Sec4.Sec42.Prop48Def
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma412
import LQGBallBdyDim.Internal.Sec4.ScalesAsymp

/-!
# Lemma 4.9, lower bound, conditional on Proposition 4.8

`lemma_4_9_lower_of_prop48`: for every `ζ > 0` there is `N` such that for `n ≥ N`,
`P[E^n(z)] ≥ ε_n^{α²/2 + ζ}`.  The proof chains (4.25) (`lemma_4_12_lower_of_markov` with `m = n`,
the new scale `n+1`) `n` times, starting from `P[E_{z,0}] ≥ b`, and uses (4.11)
(`Prop48Lower`, for all `j ≥ 1`) at each step.  The product of the scale ratios telescopes to
`ε_n / ε_0 = 3 ε_n`, and the constants `(L⁻¹ b / 4)^n` are absorbed in `ε_n^{ζ/2}` since
`log ε_n⁻¹` grows at least linearly (`exists_mul_le_Lscale`).

Explicit hypotheses: `Meas410` (the measurability statement (4.10)), the Markov step
`HoutHinMarkov` (4.18)-(4.22) for every `m`, and `Prop48Lower` (4.11).
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory LQGMetric
open scoped ENNReal NNReal

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem Enm_self (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (LQGMetric.Blueprint.ballO 0 (1 / 3))))
    (n : ℕ) (z : ℂ) :
    Enm p μ c7 n n z = Ezj p μ c7 z n ∩ Hout p z (n - 1) ∩ Hin p z (n - 1) := by
  ext f
  simp only [Enm, Finset.Icc_self, Finset.mem_singleton, forall_eq, Set.mem_inter_iff]
  exact Iff.rfl

/-- the chain of (4.25) -/
theorem chain_lower [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) {L : ℝ}
    (hL : 0 < L) (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3)
    (hHH : ∀ m, HoutHinMarkov p μ (Trace.c7can p.A L) P h z m (m + 1)) {b s : ℝ} (hb : 0 < b)
    (hb0 : ENNReal.ofReal b ≤ P (h ⁻¹' Ez0 p μ z))
    (hbj : ∀ j : ℕ, 1 ≤ j →
      ENNReal.ofReal (b * (epsJ j / epsJ (j - 1)) ^ s) ≤
        P (h ⁻¹' (Ezj p μ (Trace.c7can p.A L) z j ∩ Hout p z (j - 1) ∩ Hin p z (j - 1)))) (n : ℕ) :
    ENNReal.ofReal (b * (L⁻¹ / 4 * b) ^ n * (epsJ n / epsJ 0) ^ s) ≤
      P (h ⁻¹' En p μ (Trace.c7can p.A L) n z) := by
  induction n with
  | zero =>
    have : (epsJ 0 / epsJ 0) = 1 := div_self (epsJ_pos 0).ne'
    simpa [this, En_zero] using hb0
  | succ n ih =>
    have hstep := lemma_4_12_lower_of_markov p hD hh μ L hM hz (m := n) (n := n + 1) le_rfl (hHH n)
    rw [Enm_self] at hstep
    have h2 := hbj (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h2
    refine le_trans ?_ hstep
    have hpos := epsJ_pos n
    have hpos1 := epsJ_pos (n + 1)
    have hpos0 := epsJ_pos 0
    have key : ENNReal.ofReal (b * (L⁻¹ / 4 * b) ^ (n + 1) * (epsJ (n + 1) / epsJ 0) ^ s) =
        (1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * ENNReal.ofReal (b * (epsJ (n + 1) / epsJ n) ^ s) *
          ENNReal.ofReal (b * (L⁻¹ / 4 * b) ^ n * (epsJ n / epsJ 0) ^ s) := by
      have e4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; simp
      rw [e4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have e5 : epsJ (n + 1) / epsJ 0 = (epsJ (n + 1) / epsJ n) * (epsJ n / epsJ 0) := by
        field_simp
      rw [e5, Real.mul_rpow (by positivity) (by positivity), pow_succ]
      ring
    rw [key]
    exact mul_le_mul' (mul_le_mul' le_rfl h2) ih

/-- the real-variable absorption of the constants -/
theorem exists_const_absorb (b c ζ s : ℝ) (hb : 0 < b) (hc : 0 < c) (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N,
      epsJ n ^ (s + ζ / 2) ≤ b * c ^ n * (epsJ n / epsJ 0) ^ s := by
  set u := Real.log (b * 3 ^ s) with hu
  set v := Real.log c with hv
  obtain ⟨N, hN⟩ := exists_mul_le_Lscale (2 / ζ * (|u| + |v|))
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hL := hN n hnN
  have hpos := epsJ_pos n
  have e0 : epsJ n / epsJ 0 = 3 * epsJ n := by rw [epsJ_zero]; field_simp
  have hb3 : 0 < b * 3 ^ s := by positivity
  have rhs : b * c ^ n * (epsJ n / epsJ 0) ^ s = Real.exp u * Real.exp (n * v) * epsJ n ^ s := by
    rw [e0, Real.mul_rpow (by norm_num) hpos.le, hu, Real.exp_log hb3, Real.exp_nat_mul, hv,
      Real.exp_log hc]
    ring
  have lhs : epsJ n ^ (s + ζ / 2) = epsJ n ^ s * Real.exp (-(ζ / 2) * Lscale n) := by
    rw [Real.rpow_add hpos, epsJ_rpow n (ζ / 2)]
  rw [rhs, lhs, mul_comm (Real.exp u * Real.exp (n * v)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hpos.le _)
  have h1 : ζ / 2 * (2 / ζ * (|u| + |v|)) = |u| + |v| := by field_simp
  have h2 : (|u| + |v|) * n ≤ ζ / 2 * Lscale n := by
    calc (|u| + |v|) * n = ζ / 2 * (2 / ζ * (|u| + |v|) * n) := by field_simp
      _ ≤ ζ / 2 * Lscale n := mul_le_mul_of_nonneg_left hL (by positivity)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h3 := neg_abs_le u
  have h4 := neg_abs_le v
  nlinarith [abs_nonneg u, abs_nonneg v, mul_le_mul_of_nonneg_left hn' (abs_nonneg u)]

/-- **Lemma 4.9 (lower bound), conditional on Proposition 4.8 (`Prop48Lower`)**. -/
theorem lemma_4_9_lower_of_prop48 (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) {L : ℝ} (hL : 0 < L)
    (hP : Prop48Lower p L) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P)
      (_hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h) (z : ℂ) (_hz : ‖z‖ < 1 / 3)
      (_hHH : ∀ m, HoutHinMarkov p (P.map h) (Trace.c7can p.A L) P h z m (m + 1)),
      ENNReal.ofReal (epsJ n ^ (p.α ^ 2 / 2 + ζ)) ≤
        P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) := by
  obtain ⟨b, hb, hbP⟩ := hP (ζ / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_const_absorb b (L⁻¹ / 4 * b) ζ (p.α ^ 2 / 2 + ζ / 2) hb
    (by positivity) hζ
  refine ⟨N, fun n hn Ω _ P _ h hh hM z hz hHH => ?_⟩
  obtain ⟨hb0, hbj⟩ := hbP P h hh z hz
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (chain_lower p hD hh (P.map h) hL hM hz hHH hb hb0 hbj n)
  have := hN n hn
  convert this using 2
  ring

end LQGBallBdyDim
