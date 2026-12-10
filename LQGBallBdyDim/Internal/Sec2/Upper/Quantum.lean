import LQGBallBdyDim.Internal.Sec2.Upper.CoverSum
import LQGBallBdyDim.Internal.Sec2.Upper.Scales
import LQGBallBdyDim.Internal.Foundations.Params

/-!
# Theorem 1.1, quantum upper bound, on a fixed region `V`

Gwynne, arXiv:1909.08588, proof of Theorem 1.1 upper bound, "(2.28) for quantum dimension"
(paper.txt:L877-L906; graph `thm:1.1#proof-upper-quantum` and steps `-quantum-sum`, `-quantum-p-choice`,
`-quantum-markov`, `-subsequence`; S1-28, S1-29).

* `quantum_H_pos`: with `p = d_γ - 1 + t`, `0 < t ≤ (Q - γ)/ξ`, the exponent
  `ξQ(p+1) - (p+1)²ξ²/2 - 2` equals `tξ(Q-γ) - t²ξ²/2 > 0` (uses `ξ d_γ = γ`, `γQ = 2 + γ²/2`);
* `ae_dimQ_ballBdy_inter_le`: for such `p`, a.s. `dim^γ_H(∂𝓑_s ∩ V) ≤ p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem quantum_H_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t * xiGamma γ ≤ Q γ - γ) :
    0 < (dGamma γ - 1 + t + 1) * xiGamma γ * Q γ - (dGamma γ - 1 + t + 1) ^ 2 * xiGamma γ ^ 2 / 2 - 2 := by
  have hd : 0 < dGamma γ := by linarith [Params.two_lt_d hγ0 hγ2]
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  have hd' : xiGamma γ * dGamma γ = γ := by unfold xiGamma; field_simp
  have hQ : γ * Q γ = 2 + γ ^ 2 / 2 := by unfold Q; field_simp
  have key : (dGamma γ - 1 + t + 1) * xiGamma γ * Q γ - (dGamma γ - 1 + t + 1) ^ 2 * xiGamma γ ^ 2 / 2 - 2 =
      t * xiGamma γ * (Q γ - γ) - t ^ 2 * xiGamma γ ^ 2 / 2 := by
    linear_combination (Q γ - (xiGamma γ * dGamma γ + γ) / 2 - t * xiGamma γ) * hd' + hQ
  rw [key]
  have hQg := Params.Q_sub_gamma_pos hγ0 hγ2
  have : t * xiGamma γ * (Q γ - γ) - t ^ 2 * xiGamma γ ^ 2 / 2 = t * xiGamma γ * ((Q γ - γ) - t * xiGamma γ / 2) := by ring
  rw [this]
  have : 0 < (Q γ - γ) - t * xiGamma γ / 2 := by nlinarith [mul_pos ht0 hξ]
  positivity

/-- Quantum part of the upper bound on a fixed region: for `d_γ - 1 < p ≤ d_γ - 1 + (Q-γ)/ξ`,
a.s. `dim^γ_H(∂𝓑_s ∩ V) ≤ p`. -/
theorem ae_dimQ_ballBdy_inter_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (s : ℝ) {V K : Set ℂ}
    {R δ : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hVR : V ⊆ closedBall 0 R)
    (hδ : 0 < δ) (hVK : ∀ y ∈ V, ∀ z : ℂ, dist y z < δ → z ∈ K) {p : ℝ}
    (hp0 : dGamma γ - 1 < p) (hp1 : p ≤ dGamma γ - 1 + (Q γ - γ) / xiGamma γ) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (Dm (h ω)) (ballBdy (Dm (h ω)) s ∩ V) ≤ ENNReal.ofReal p := by
  classical
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  have hd1 : 0 < dGamma γ - 1 := Params.d_sub_one_pos hγ0 hγ2
  have hp : 0 < p := by linarith
  set t : ℝ := p - (dGamma γ - 1) with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht1 : t * ξ ≤ Q γ - γ := by
    have : t ≤ (Q γ - γ) / ξ := by rw [ht]; linarith
    rwa [le_div_iff₀ hξ] at this
  set G : ℝ := (p + 1) * ξ * Q γ - (p + 1) ^ 2 * ξ ^ 2 / 2 with hG
  set Hh : ℝ := G - 2 with hHh
  have hH0 : 0 < Hh := by
    have := quantum_H_pos hγ0 hγ2 ht0 ht1
    rw [hHh, hG]
    have e : dGamma γ - 1 + t = p := by rw [ht]; ring
    rw [e] at this
    linarith
  have hQ2 : 0 < ξ * (Q γ - 2) := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  obtain ⟨ζ, hζ, hr⟩ := exists_zeta_rate_lt (γ := γ) hξ
    (show 0 < min (Hh / (4 * (p + 1))) (ξ * (Q γ - 2) / 2) by positivity)
  set r := rateZeta γ ζ with hrdef
  have hrκ1 : r < Hh / (4 * (p + 1)) := lt_of_lt_of_le hr (min_le_left _ _)
  have hrκ2 : r < ξ * (Q γ - 2) / 2 := lt_of_lt_of_le hr (min_le_right _ _)
  have hζr : ζ ≤ r := by
    rw [hrdef]; unfold rateZeta
    have : 0 ≤ 2 * ζ / ξ := by positivity
    have : 0 ≤ ζ ^ 2 / (2 * ξ ^ 2) := by positivity
    linarith
  set η : ℝ := Hh / 4 with hη
  have hη0 : 0 < η := by positivity
  have hζp : ζ * p ≤ r * p := mul_le_mul_of_nonneg_right hζr hp.le
  have hrp : r * (p + 1) < Hh / 4 := by
    have := mul_lt_mul_of_pos_right hrκ1 (show 0 < p + 1 by linarith)
    calc r * (p + 1) < Hh / (4 * (p + 1)) * (p + 1) := this
      _ = Hh / 4 := by field_simp
  set b : ℝ := Hh - (ζ * p + r + η) with hb
  have hb0 : 0 < b := by rw [hb, hη]; nlinarith
  have hζQ : 0 < ξ * (Q γ - 2) - ζ := by linarith
  obtain ⟨ε₀, hε₀, hP⟩ := prop_2_7_moment hγ0 hγ2 hD hK hK0 s hζ hη0 (p := p) hp.le
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set C : ℝ := (4 * R + 5) ^ 2 with hC
  set q : ℝ := ((1 : ℝ) / 2) ^ (b / 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  set u : ℕ → ℂ → DistC → ℝ≥0∞ := fun k z f => ENNReal.ofReal (supDistBall (Dm f) z (ε k)) ^ p with hu
  have hum : ∀ k z, Measurable (u k z) := fun k z =>
    (ENNReal.measurable_ofReal.comp ((measurable_supDistBall z (hε0 k)).comp hD.measurable)).pow_const p
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω => coverSum γ Dm s ζ K R (ε k) (u k) (h ω) with hF
  set T : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((ε k) ^ (b / 2)) with hT
  have hT0 : ∀ k, T k ≠ 0 := fun k => (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hε0 k) _)).ne'
  have hTtop : ∀ k, T k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hFm : ∀ k, AEMeasurable (F k) P := fun k =>
    ((measurable_coverSum hD.measurable s ζ K R (hε0 k) (hum k)).comp hh.1.measurable).aemeasurable
  have hint : ∀ᶠ k in atTop, ∫⁻ ω, F k ω ∂P ≤ ENNReal.ofReal (C * q ^ k) * T k := by
    filter_upwards [hεlim.eventually (gt_mem_nhds hε₀)] with k hk
    have hB : ∀ x ∈ latticeBox (ε k) R, latticePt (ε k) x ∈ K →
        ∫⁻ ω, (worstEvent γ Dm s ζ (latticePt (ε k) x) (ε k)).indicator (u k (latticePt (ε k) x))
            (h ω) ∂P ≤ ENNReal.ofReal ((ε k) ^ (G - ζ * p - r - η)) := by
      intro x _ hxK
      have := hP P h hh (ε k) (hε0 k) hk _ hxK
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · refine lintegral_congr fun ω => ?_
        by_cases hω : h ω ∈ worstEvent γ Dm s ζ (latticePt (ε k) x) (ε k) <;> simp [hω, hu]
      · congr 2
    have h1 := lintegral_coverSum_le hD.measurable s ζ K R (hε0 k) (hum k) P hh.1.measurable hB
    have hcard := card_latticeBox_le (hε0 k) (hε1 k) hR
    have h2 : ((latticeBox (ε k) R).card : ℝ≥0∞) ≤ ENNReal.ofReal (C / (ε k) ^ 2) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard
    refine h1.trans ?_
    calc ((latticeBox (ε k) R).card : ℝ≥0∞) * ENNReal.ofReal ((ε k) ^ (G - ζ * p - r - η))
        ≤ ENNReal.ofReal (C / (ε k) ^ 2) * ENNReal.ofReal ((ε k) ^ (G - ζ * p - r - η)) := by gcongr
      _ = ENNReal.ofReal (C * q ^ k) * T k := by
        rw [← ENNReal.ofReal_mul (by positivity), hT, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : q ^ k = (ε k) ^ (b / 2) := (half_pow_rpow k (b / 2)).symm
        have e2 : (ε k) ^ (G - ζ * p - r - η) = (ε k) ^ (b / 2) * (ε k) ^ (b / 2) * (ε k) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (hε0 k), ← Real.rpow_add (hε0 k)]
          congr 1
          push_cast
          rw [hb, hHh]; ring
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
  unfold LQGMetricKPZ.dimQ
  refine dimH_le_of_covers_tendsto (ι := ℤ × ℤ) hp
    (fun k x => if x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω) then
      (Dm (h ω)).pt '' Metric.ball (latticePt (ε k) x) (ε k) else ∅)
    (fun k => ENNReal.ofReal ((ε k) ^ (ξ * (Q γ - 2) - ζ))) T ?_ ?_ ?_ ?_ ?_
  · have h1 : Tendsto (fun k : ℕ => (ε k) ^ (ξ * (Q γ - 2) - ζ)) atTop (𝓝 0) :=
      tendsto_rpow_half_pow hζQ
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this
  · have h1 : Tendsto (fun k : ℕ => (ε k) ^ (b / 2)) atTop (𝓝 0) := tendsto_rpow_half_pow (by positivity)
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this
  · filter_upwards [hω2', hsmall] with k hk1 hk2
    have hk3 : ε k < 1 := hk2.trans_le (min_le_right _ _)
    have hk4 : ε k ≤ δ := (hk2.trans_le (min_le_left _ _)).le
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hy
    have := ballBdy_inter_subset_cover hγ0 hVR hVK (hε0 k) hk3 hk4 hζ hk1 hw
    simp only [Set.mem_iUnion] at this ⊢
    obtain ⟨x, hx, hwx⟩ := this
    exact ⟨x, by simp [hx]; exact ⟨w, hwx, rfl⟩⟩
  · filter_upwards [hω2'] with k hk1 x
    split_ifs with hx
    · have hxK : latticePt (ε k) x ∈ K := by
        simp only [activeIdx, Finset.mem_filter] at hx
        exact hx.2.1
      rw [← ofReal_supDistBall_eq_ediam _ _ (hε0 k)]
      exact ENNReal.ofReal_le_ofReal (hk1 _ hxK).2
    · simp
  · filter_upwards [hω1] with k hk
    have hεk := hε0 k
    calc ∑' x : ℤ × ℤ, Metric.ediam (if x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω) then
            (Dm (h ω)).pt '' Metric.ball (latticePt (ε k) x) (ε k) else ∅) ^ p
        = ∑ x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω),
            Metric.ediam ((Dm (h ω)).pt '' Metric.ball (latticePt (ε k) x) (ε k)) ^ p := by
          rw [tsum_eq_sum (s := activeIdx γ Dm s ζ K R (ε k) (h ω))]
          · refine Finset.sum_congr rfl fun x hx => ?_
            simp [hx]
          · intro x hx
            simp [hx, ENNReal.zero_rpow_of_pos hp]
      _ = ∑ x ∈ activeIdx γ Dm s ζ K R (ε k) (h ω), u k (latticePt (ε k) x) (h ω) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← ofReal_supDistBall_eq_ediam _ _ hεk]
      _ = F k ω := (coverSum_eq_sum_active γ Dm s ζ K R (ε k) (u k) (h ω)).symm
      _ ≤ T k := hk.le

end LQGBallBdyDim

end
