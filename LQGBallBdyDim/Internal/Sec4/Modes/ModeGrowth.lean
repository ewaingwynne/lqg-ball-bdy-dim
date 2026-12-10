import LQGBallBdyDim.Internal.Sec4.Modes.CircleLimit

/-!
# Growth of the circle modes of a whole-plane GFF

Gwynne, arXiv:1909.08588, §4.1 (S2-G1).  For fixed `z`, `r > 0`, the modes `⟨h, cos kθ⟩_{z,r}`,
`⟨h, sin kθ⟩_{z,r}` are centred Gaussian with variance `1/(4k)`, so by Chebyshev and Borel–Cantelli,
almost surely `|⟨h, w_k⟩| < k` for all large `k` (`ae_eventually_abs_circlePair_lt`); equivalently the mode
growth bound `|cmode_k|, |smode_k| ≤ A_ω k` (`ae_mode_growth`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric LQGMetric

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem ae_eventually_abs_circlePair_lt (hh : IsWholePlaneGFF h P) (c : Bool) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, |circlePair (h ω) z r (modeW c k)| < k := by
  have := hh.gaussian.isProbabilityMeasure
  set s : ℕ → Set Ω := fun j => {ω | ((j + 1 : ℕ) : ℝ) ≤ |circlePair (h ω) z r (modeW c (j + 1))|}
    with hs
  have hbound : ∀ j, P (s j) ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have hk : 1 ≤ j + 1 := Nat.le_add_left 1 j
    have hmeas := measurable_circlePair_mode hh c (j + 1) z r
    obtain ⟨hlaw, -, hmem, -, hvar, -⟩ := modes_gaussian_cov hh hmeas hmeas c hk z hr c hk z hr
      (by simpa only [circlePairN_modeW_fun _ c hk] using ae_tendsto_circlePairN hh c hk hr z)
      (by simpa only [circlePairN_modeW_fun _ c hk] using ae_tendsto_circlePairN hh c hk hr z)
    have hmean : ∫ ω, circlePair (h ω) z r (modeW c (j + 1)) ∂P = 0 := by
      have := integral_map (μ := P) hmeas.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id
      rw [hlaw, integral_id_gaussianReal] at this
      exact this.symm
    have hcov := modeCovConst_same c c hk hk z hr hr
    simp only [and_self, ite_true, min_self, max_self, div_self hr.ne', one_pow] at hcov
    have hc : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have := meas_ge_le_variance_div_sq hmem hc
    simp only [hmean, sub_zero] at this
    rw [hvar, hcov] at this
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hj]
  have hsum : (∑' j, P (s j)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    have hsm : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two : 1 < 2))
      simpa using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := hN j (by omega)
  simp only [hs, Set.mem_ofPred_eq, not_le] at this
  exact this

/-- **Mode growth.** Almost surely there is `A` with `|cmode_k|, |smode_k| ≤ A k` for all `k ≥ 1`. -/
theorem ae_mode_growth (hh : IsWholePlaneGFF h P) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, ∀ k : ℕ, 1 ≤ k →
      |cmode (h ω) z r k| ≤ A * k ∧ |smode (h ω) z r k| ≤ A * k := by
  filter_upwards [ae_eventually_abs_circlePair_lt hh true z hr, ae_eventually_abs_circlePair_lt hh false z hr]
    with ω h1 h2
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 h1
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 h2
  set N := max N1 N2
  refine ⟨2 + ∑ k ∈ Finset.range N, (|cmode (h ω) z r k| + |smode (h ω) z r k|), fun k hk => ?_⟩
  have hs : 0 ≤ ∑ k ∈ Finset.range N, (|cmode (h ω) z r k| + |smode (h ω) z r k|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hA : (2 : ℝ) ≤ 2 + ∑ k ∈ Finset.range N, (|cmode (h ω) z r k| + |smode (h ω) z r k|) := by linarith
  have hcm : ∀ k, |cmode (h ω) z r k| = 2 * |circlePair (h ω) z r (modeW true k)| := fun k => by
    rw [circlePair_cos_eq, abs_mul, abs_two]
  have hsm : ∀ k, |smode (h ω) z r k| = 2 * |circlePair (h ω) z r (modeW false k)| := fun k => by
    rw [circlePair_sin_eq, abs_mul, abs_two]
  by_cases hkN : N ≤ k
  · have e1 := hN1 k ((le_max_left _ _).trans hkN)
    have e2 := hN2 k ((le_max_right _ _).trans hkN)
    rw [hcm, hsm]
    constructor <;> nlinarith
  · have hk2 : k ∈ Finset.range N := Finset.mem_range.2 (not_le.1 hkN)
    have := Finset.single_le_sum (f := fun k => |cmode (h ω) z r k| + |smode (h ω) z r k|)
      (fun _ _ => by positivity) hk2
    have a1 := abs_nonneg (cmode (h ω) z r k)
    have a2 := abs_nonneg (smode (h ω) z r k)
    constructor <;> nlinarith

end LQGBallBdyDim
