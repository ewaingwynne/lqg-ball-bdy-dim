import LQGBallBdyDim.Internal.Sec2.Upper.CoverSum
import LQGBallBdyDim.Internal.Sec2.Upper.Scales
import LQGBallBdyDim.Internal.Foundations.Params
import LQGMetricKPZ.Infrastructure.BallContent

/-!
# Theorem 1.1, Euclidean upper bound, on a fixed region `V`

Gwynne, arXiv:1909.08588, proof of Theorem 1.1 upper bound, "(2.28) for Euclidean dimension"
(paper.txt:L860-L876; graph `thm:1.1#proof-upper-euclid` and steps `-cover-Z`, `-euclid-count`,
`-euclid-markov`, `-subsequence`; S1-29).

`ae_dimH_ballBdy_inter_le_add`: for compact `K ∌ 0`, `V ⊆ closedBall 0 R` with the `δ`-neighbourhood of `V`
inside `K`, and `κ > 0`, a.s. `dim_H(∂𝓑_s ∩ V) ≤ 2 - ξQ + ξ²/2 + κ`.  Route: choose `ζ` with
`r_ζ < κ/4`, `η = κ/8`; `prop_2_7_prob` bounds `E[#active lattice balls at scale ε_k = 2^{-k}]` by
`C ε_k^{-c - r - η}`, Markov and Borel–Cantelli give a.s. `#active < ε_k^{-c-r-2η}` eventually, the Hölder
event holds eventually (`ae_eventually_holderEvent`), the active balls cover (`ballBdy_inter_subset_cover`)
and `dimH_le_of_covers_tendsto` concludes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- Euclidean part of the upper bound, for a fixed tolerance `κ`: a.s. `dim_H(∂𝓑_s ∩ V) ≤ 2 - ξQ + ξ²/2 + κ`
(paper.txt:L860-L876; S1-29 (b)-(e)). -/
theorem ae_dimH_ballBdy_inter_le_add {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (s : ℝ) {V K : Set ℂ}
    {R δ : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hVR : V ⊆ closedBall 0 R) (hδ : 0 < δ)
    (hVK : ∀ y ∈ V, ∀ z : ℂ, dist y z < δ → z ∈ K) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᵐ ω ∂P, dimH (ballBdy (Dm (h ω)) s ∩ V) ≤
      ENNReal.ofReal (2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2 + κ) := by
  classical
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  set c : ℝ := 2 - ξ * Q γ + ξ ^ 2 / 2 with hc
  have hc0 : 0 < c := Params.two_sub_xiQ_add_sq_pos hγ0 hγ2
  set a₀ : ℝ := ξ * Q γ - ξ ^ 2 / 2 with ha₀
  have hca : c = 2 - a₀ := by rw [hc, ha₀]; ring
  obtain ⟨ζ, hζ, hr⟩ := exists_zeta_rate_lt hξ (show 0 < κ / 4 by positivity)
  set r := rateZeta γ ζ with hrdef
  set η : ℝ := κ / 8 with hη
  have hη0 : 0 < η := by positivity
  set e : ℝ := r + 2 * η with he
  have hκe : 0 < κ - e := by rw [he, hη]; linarith
  obtain ⟨ε₀, hε₀, hP⟩ := prop_2_7_prob hγ0 hγ2 hD hK hK0 s hζ hη0
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set C : ℝ := (4 * R + 5) ^ 2 with hC
  set q : ℝ := ((1 : ℝ) / 2) ^ η with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη0
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω => coverSum γ Dm s ζ K R (ε k) (fun _ _ => 1) (h ω) with hF
  set T : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((ε k) ^ (-(c + e))) with hT
  have hT0 : ∀ k, T k ≠ 0 := fun k => (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hε0 k) _)).ne'
  have hTtop : ∀ k, T k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hFm : ∀ k, AEMeasurable (F k) P := fun k =>
    ((measurable_coverSum hD.measurable s ζ K R (hε0 k) (fun z => measurable_const)).comp
      hh.1.measurable).aemeasurable
  have hint : ∀ᶠ k in atTop, ∫⁻ ω, F k ω ∂P ≤ ENNReal.ofReal (C * q ^ k) * T k := by
    filter_upwards [hεlim.eventually (gt_mem_nhds hε₀)] with k hk
    have hB : ∀ x ∈ latticeBox (ε k) R, latticePt (ε k) x ∈ K →
        ∫⁻ ω, (worstEvent γ Dm s ζ (latticePt (ε k) x) (ε k)).indicator (fun _ => (1 : ℝ≥0∞))
            (h ω) ∂P ≤ ENNReal.ofReal ((ε k) ^ (a₀ - r - η)) := by
      intro x _ hxK
      have hW : MeasurableSet (worstEvent γ Dm s ζ (latticePt (ε k) x) (ε k)) :=
        measurableSet_worstEvent hD.measurable s ζ _ (hε0 k)
      have e1 : ∫⁻ ω, (worstEvent γ Dm s ζ (latticePt (ε k) x) (ε k)).indicator (fun _ => (1 : ℝ≥0∞))
          (h ω) ∂P = P (h ⁻¹' worstEvent γ Dm s ζ (latticePt (ε k) x) (ε k)) := by
        rw [← lintegral_indicator_one (hh.1.measurable hW)]
        refine lintegral_congr fun ω => ?_
        by_cases hω : h ω ∈ worstEvent γ Dm s ζ (latticePt (ε k) x) (ε k) <;> simp [hω]
      rw [e1]
      have := hP P h hh (ε k) (hε0 k) hk _ hxK
      refine this.trans (le_of_eq ?_)
      congr 2
    have h1 := lintegral_coverSum_le hD.measurable s ζ K R (hε0 k) (u := fun _ _ => (1 : ℝ≥0∞))
      (fun _ => measurable_const) P hh.1.measurable hB
    have hcard := card_latticeBox_le (hε0 k) (hε1 k) hR
    have h2 : ((latticeBox (ε k) R).card : ℝ≥0∞) ≤ ENNReal.ofReal (C / (ε k) ^ 2) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard
    refine h1.trans ?_
    calc ((latticeBox (ε k) R).card : ℝ≥0∞) * ENNReal.ofReal ((ε k) ^ (a₀ - r - η))
        ≤ ENNReal.ofReal (C / (ε k) ^ 2) * ENNReal.ofReal ((ε k) ^ (a₀ - r - η)) := by gcongr
      _ = ENNReal.ofReal (C * q ^ k) * T k := by
        rw [← ENNReal.ofReal_mul (by positivity), hT, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : q ^ k = (ε k) ^ η := (half_pow_rpow k η).symm
        have e2 : (ε k) ^ (a₀ - r - η) = (ε k) ^ (-(c + e)) * (ε k) ^ η * (ε k) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (hε0 k), ← Real.rpow_add (hε0 k)]
          congr 1
          push_cast
          rw [hca, he]; ring
        have hne : ε k ≠ 0 := (hε0 k).ne'
        rw [e1, e2]
        field_simp
  have hBC := ae_eventually_lt_of_lintegral_le P F hFm T hT0 hTtop (C := C) (q := q) (by positivity)
    hq0 hq1 hint
  have hH := ae_eventually_holderEvent hγ0 hγ2 hD P hh hK.isBounded hζ
  filter_upwards [hBC, hH] with ω hω1 hω2
  have hω2' : ∀ᶠ k in atTop, h ω ∈ holderEvent γ Dm K ζ (ε k) :=
    tendsto_half_pow_nhdsWithin.eventually hω2
  have hsmall : ∀ᶠ k in atTop, ε k < min δ 1 := hεlim.eventually (gt_mem_nhds (lt_min hδ one_pos))
  set ℓ : ℝ := c + κ with hℓ
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hε0' : ∀ k, (0 : ℝ) ≤ ε k := fun k => (hε0 k).le
  refine dimH_le_of_covers_tendsto (ι := ℤ × ℤ) hℓ0
    (fun k x => if x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω) then Metric.ball (latticePt (ε k) x) (ε k)
      else ∅) (fun k => 2 * ENNReal.ofReal (ε k))
    (fun k => ENNReal.ofReal (2 ^ ℓ * (ε k) ^ (κ - e))) ?_ ?_ ?_ ?_ ?_
  · have := (ENNReal.tendsto_ofReal hεlim)
    rw [ENNReal.ofReal_zero] at this
    have h2 := ENNReal.Tendsto.const_mul this (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    rwa [mul_zero] at h2
  · have h1 : Tendsto (fun k : ℕ => 2 ^ ℓ * (ε k) ^ (κ - e)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_half_pow hκe).const_mul ((2 : ℝ) ^ ℓ)
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this
  · filter_upwards [hω2', hsmall] with k hk1 hk2
    have hk3 : ε k < 1 := hk2.trans_le (min_le_right _ _)
    have hk4 : ε k ≤ δ := (hk2.trans_le (min_le_left _ _)).le
    refine (ballBdy_inter_subset_cover hγ0 hVR hVK (hε0 k) hk3 hk4 hζ hk1).trans ?_
    intro y hy
    simp only [Set.mem_iUnion] at hy ⊢
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨x, by simp [hx, hyx]⟩
  · refine Eventually.of_forall fun k x => ?_
    split_ifs
    · exact LQGMetricKPZ.ediam_ball_le_two_mul _ _
    · simp
  · filter_upwards [hω1] with k hk
    have hεk := hε0 k
    have hF' : ((activeIdx γ Dm s ζ K R (ε k) (h ω)).card : ℝ≥0∞) < T k := by
      have := hk
      simp only [hF] at this
      rw [coverSum_eq_sum_active] at this
      simpa using this
    calc ∑' x : ℤ × ℤ, Metric.ediam (if x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω) then
            Metric.ball (latticePt (ε k) x) (ε k) else ∅) ^ ℓ
        = ∑ x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω), Metric.ediam (Metric.ball (latticePt (ε k) x) (ε k)) ^ ℓ := by
          rw [tsum_eq_sum (s := activeIdx γ Dm s ζ K R (ε k) (h ω))]
          · refine Finset.sum_congr rfl fun x hx => ?_
            simp [hx]
          · intro x hx
            simp [hx, ENNReal.zero_rpow_of_pos hℓ0]
      _ ≤ ∑ x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω), (2 * ENNReal.ofReal (ε k)) ^ ℓ :=
          Finset.sum_le_sum fun x _ =>
            ENNReal.rpow_le_rpow (LQGMetricKPZ.ediam_ball_le_two_mul _ _) hℓ0.le
      _ = ((activeIdx γ Dm s ζ K R (ε k) (h ω)).card : ℝ≥0∞) * (2 * ENNReal.ofReal (ε k)) ^ ℓ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T k * (2 * ENNReal.ofReal (ε k)) ^ ℓ := by gcongr
      _ = ENNReal.ofReal (2 ^ ℓ * (ε k) ^ (κ - e)) := by
          rw [hT, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hℓ0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hεk.le, mul_left_comm, ← Real.rpow_add hεk]
          congr 2
          rw [hℓ, hc]
          ring

end LQGBallBdyDim

end
