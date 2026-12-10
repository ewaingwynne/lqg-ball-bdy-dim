import LQGBallBdyDim.Internal.Sec6.Trace.MarkovModes

/-!
# The Markov harmonic part is `h_ρ(0) + harmBall h 0 ρ`

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1272-L1290) and Lemma A.1; GT1's open target 5.
For a normalized whole-plane GFF `h` and a Markov decomposition `h = 𝔥 + h̊` on `B_ρ(0)`
(`IsMarkovDecomp`), almost surely the harmonic function representing `𝔥` on `B_ρ(0)` is

`u ↦ circleAvg h ρ 0 + harmBall h 0 ρ u`

(`ae_harm_eq_harmBall`): the mean value is the circle average at radius `ρ`, and the other Fourier
coefficients are the circle modes `cmode`, `smode` of `h` at radius `ρ` (the series of `HarmPart.harmBall`).
Centre `0` only (the case consumed at unit scale).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

namespace Trace

theorem re_pow_eq (u : ℂ) (n : ℕ) : (u ^ n).re = ‖u‖ ^ n * Real.cos (n * Complex.arg u) := by
  have hu : circleMap 0 ‖u‖ (Complex.arg u) = u := by
    rw [circleMap_zero]; exact Complex.norm_mul_exp_arg_mul_I u
  have := re_mul_circleMap_pow 1 ‖u‖ (Complex.arg u) n
  rw [hu] at this
  simpa using this

theorem im_pow_eq (u : ℂ) (n : ℕ) : (u ^ n).im = ‖u‖ ^ n * Real.sin (n * Complex.arg u) := by
  have hu : circleMap 0 ‖u‖ (Complex.arg u) = u := by
    rw [circleMap_zero]; exact Complex.norm_mul_exp_arg_mul_I u
  have := re_mul_circleMap_pow (-Complex.I) ‖u‖ (Complex.arg u) n
  rw [hu] at this
  simpa using this

/-- the terms of the series of `harmBall` are the terms of the reconstruction series -/
theorem harmBall_term_eq (f : DistC) {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) (k : ℕ) :
    (if k + 1 = 0 then 0 else (‖u - 0‖ / ρ) ^ (k + 1)) *
        (cmode f 0 ρ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * Complex.arg (u - 0)) +
          smode f 0 ρ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * Complex.arg (u - 0))) =
      recTerm ρ (bdyTrace ρ f) u k := by
  have h1 : bdyTrace ρ f (k + 1, true) = circlePair f 0 ρ (modeW true (k + 1)) := by
    simp [bdyTrace, trW]
  have h2 : bdyTrace ρ f (k + 1, false) = circlePair f 0 ρ (modeW false (k + 1)) := by
    simp [bdyTrace, trW]
  have hρk : ρ ^ (k + 1) ≠ 0 := by positivity
  rw [recTerm, h1, h2, circlePair_cos_eq, circlePair_sin_eq, re_pow_eq, im_pow_eq, sub_zero]
  have hk : ¬ (k + 1 = 0) := Nat.succ_ne_zero k
  simp only [hk, ↓reduceIte]
  rw [div_pow]
  field_simp

/-- if the reconstruction series converges, `harmBall` is its sum -/
theorem harmBall_eq_of_hasSum (f : DistC) {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) {s : ℝ}
    (hs : HasSum (recTerm ρ (bdyTrace ρ f) u) s) : harmBall f 0 ρ u = s := by
  unfold harmBall modeSum
  refine Tendsto.limUnder_eq ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hs.tendsto_sum_nat.congr fun N => ?_
  rw [Finset.sum_range_succ', harmBall_term_eq_sum f hρ u N]
  simp
where
  harmBall_term_eq_sum (f : DistC) {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) (N : ℕ) :
      ∑ k ∈ Finset.range N, (if k + 1 = 0 then 0 else (‖u - 0‖ / ρ) ^ (k + 1)) *
        (cmode f 0 ρ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * Complex.arg (u - 0)) +
          smode f 0 ρ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * Complex.arg (u - 0))) =
      ∑ k ∈ Finset.range N, recTerm ρ (bdyTrace ρ f) u k :=
    Finset.sum_congr rfl fun k _ => harmBall_term_eq f hρ u k

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC} {ρ : ℝ}

/-- **Markov identification**: almost surely the harmonic part of `h` on `B_ρ(0)` is the function
`u ↦ h_ρ(0) + harmBall h 0 ρ u`. -/
theorem ae_harm_eq_harmBall [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (hρ : 0 < ρ)
    (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, HarmonicOnNhd g (ball 0 ρ) ∧
      IsFunOn (ballO 0 ρ) (restrictTo (ballO 0 ρ) (hhar ω)) g ∧
      ∀ u ∈ ball (0 : ℂ) ρ, g u = circleAvg (h ω) ρ 0 + harmBall (h ω) 0 ρ u := by
  filter_upwards [ae_harm_data hρ H, ae_traceIn_harm_eq_bdy hh hρ H] with ω hd he
  obtain ⟨g, y, hg, hfun, hy, hsum⟩ := hd
  have hyb : y = bdyTrace ρ (h ω) := by
    rw [← he, (traceConv_of_harmonic hρ hfun hg hy).traceIn_eq]
  refine ⟨g, hg, hfun, fun u hu => ?_⟩
  have hs := hsum u hu
  rw [hyb] at hs
  rw [harmBall_eq_of_hasSum (h ω) hρ u hs]
  have : bdyTrace ρ (h ω) (0, true) = circleAvg (h ω) ρ 0 := circlePair_trW_zero rfl _ _
  rw [this]
  ring

end Trace

end LQGBallBdyDim
