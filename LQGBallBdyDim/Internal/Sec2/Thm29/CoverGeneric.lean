import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Euclid

/-!
# A generic covering lemma for the Euclidean dimension

Gwynne, arXiv:1909.08588, Theorem 2.9 ("exactly the argument of §2.2"): if a family of events
`EE ε z ⊆ DistC` has `P[h ∈ EE ε z] ≤ C₁ ε^a` uniformly for `z ∈ K`, and a.s. the lattice balls of scale
`ε_k = 2^{-k}` whose centre in `K` has the event active cover the random set `A ω` for all large `k`, then for
every `τ > 0` a.s. `dim_H A ≤ max {0, 2 - a + 2τ}` (`ae_dimH_le_of_active`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem ae_dimH_le_of_active {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : Measurable h) {EE : ℝ → ℂ → Set DistC}
    (hEE : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z)) {K : Set ℂ} {R : ℝ} (hR : 0 ≤ R)
    {a C₁ ε₀ : ℝ} (hC₁ : 0 < C₁) (hε₀ : 0 < ε₀)
    (hP : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K, P (h ⁻¹' EE ε z) ≤ ENNReal.ofReal (C₁ * ε ^ a))
    (A : Ω → Set ℂ)
    (hcover : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, A ω ⊆
      ⋃ x ∈ activeSet (EE (((1 : ℝ) / 2) ^ k)) K R (((1 : ℝ) / 2) ^ k) (h ω),
        Metric.ball (latticePt (((1 : ℝ) / 2) ^ k) x) (((1 : ℝ) / 2) ^ k))
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ ω ∂P, dimH (A ω) ≤ ENNReal.ofReal (max 0 (2 - a + 2 * τ)) := by
  classical
  have hcard := ae_card_active_lt P hh hEE hR hC₁ hε₀ hP hτ
  filter_upwards [hcard, hcover] with ω hω hcv
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set cc : ℝ := 2 - a + τ with hcc
  set ℓ : ℝ := 2 - a + 2 * τ with hℓ
  have hℓcc : ℓ = cc + τ := by rw [hℓ, hcc]; ring
  have hexp : a - 2 - τ = -cc := by rw [hcc]; ring
  rcases le_or_gt ℓ 0 with hℓ0 | hℓ0
  · -- empty case
    have hcc0 : cc < 0 := by linarith
    obtain ⟨k, hk1, hk2, hk3⟩ := (hω.and (hcv.and (hεlim.eventually (gt_mem_nhds one_pos)))).exists
    have hεk : 0 < ε k := hε0 k
    have hlt : (ε k) ^ (a - 2 - τ) < 1 := Real.rpow_lt_one hεk.le hk3 (by rw [hexp]; linarith)
    have h0 : (activeSet (EE (ε k)) K R (ε k) (h ω)).card = 0 := by
      have : (((activeSet (EE (ε k)) K R (ε k) (h ω)).card : ℕ) : ℝ≥0∞) < 1 := by
        refine hk1.trans ?_
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hlt
      exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
    rw [Finset.card_eq_zero] at h0
    have : A ω ⊆ ∅ := by
      have := hk2
      simp only [hεdef] at h0 this
      rw [h0] at this
      simpa using this
    rw [Set.subset_empty_iff.1 this]
    simp
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    refine dimH_le_of_covers_tendsto (ι := ℤ × ℤ) hℓ0
      (fun k x => if x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) then Metric.ball (latticePt (ε k) x) (ε k)
        else ∅) (fun k => 2 * ENNReal.ofReal (ε k))
      (fun k => ENNReal.ofReal (2 ^ ℓ * (ε k) ^ τ)) ?_ ?_ ?_ ?_ ?_
    · have := (ENNReal.tendsto_ofReal hεlim)
      rw [ENNReal.ofReal_zero] at this
      have h2 := ENNReal.Tendsto.const_mul this (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
      rwa [mul_zero] at h2
    · have h1 : Tendsto (fun k : ℕ => 2 ^ ℓ * (ε k) ^ τ) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_half_pow hτ).const_mul ((2 : ℝ) ^ ℓ)
      have := ENNReal.tendsto_ofReal h1
      rwa [ENNReal.ofReal_zero] at this
    · filter_upwards [hcv] with k hk
      refine hk.trans ?_
      intro y hy
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨x, hx, hyx⟩ := hy
      have hx' : x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) := hx
      have hyx' : y ∈ Metric.ball (latticePt (ε k) x) (ε k) := hyx
      refine ⟨x, ?_⟩
      show y ∈ (if x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) then Metric.ball (latticePt (ε k) x) (ε k)
        else ∅)
      simpa only [hx', ite_true] using hyx'
    · refine Eventually.of_forall fun k x => ?_
      split_ifs
      · exact LQGMetricKPZ.ediam_ball_le_two_mul _ _
      · simp
    · filter_upwards [hω] with k hk
      have hεk := hε0 k
      calc ∑' x : ℤ × ℤ, Metric.ediam (if x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) then
              Metric.ball (latticePt (ε k) x) (ε k) else ∅) ^ ℓ
          = ∑ x ∈ activeSet (EE (ε k)) K R (ε k) (h ω),
              Metric.ediam (Metric.ball (latticePt (ε k) x) (ε k)) ^ ℓ := by
            rw [tsum_eq_sum (s := activeSet (EE (ε k)) K R (ε k) (h ω))]
            · refine Finset.sum_congr rfl fun x hx => ?_
              simp [hx]
            · intro x hx
              simp [hx, ENNReal.zero_rpow_of_pos hℓ0]
        _ ≤ ∑ x ∈ activeSet (EE (ε k)) K R (ε k) (h ω), (2 * ENNReal.ofReal (ε k)) ^ ℓ :=
            Finset.sum_le_sum fun x _ =>
              ENNReal.rpow_le_rpow (LQGMetricKPZ.ediam_ball_le_two_mul _ _) hℓ0.le
        _ = ((activeSet (EE (ε k)) K R (ε k) (h ω)).card : ℝ≥0∞) * (2 * ENNReal.ofReal (ε k)) ^ ℓ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal ((ε k) ^ (-cc)) * (2 * ENNReal.ofReal (ε k)) ^ ℓ := by
            rw [← hexp]; gcongr
        _ = ENNReal.ofReal (2 ^ ℓ * (ε k) ^ τ) := by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hℓ0.le, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.mul_rpow (by norm_num) hεk.le, mul_left_comm, ← Real.rpow_add hεk]
            congr 2
            rw [hℓcc]
            ring

end LQGBallBdyDim

end
