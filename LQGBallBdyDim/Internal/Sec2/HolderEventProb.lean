import LQGBallBdyDim.Internal.Sec2.OnePointEvent
import LQGBallBdyDim.Internal.Foundations.Params
import LQGMetricKPZ.Internal.Holder.Pathwise

/-!
# `P[𝓗^ε] → 1` (the repaired Hölder event (2.23), S1-25)

For a bounded set `V`, a strong `γ`-LQG metric and `h` a normalized whole-plane GFF, the probability of
`holderEvent γ Dm V ζ ε` tends to `1` as `ε → 0` (`tendsto_measure_holderEvent`).  The proof follows S1-25:
the a.s. local bi-Hölder bounds (`LQGMetricKPZ.holder_local_ae_ball`, DFGPS Theorem 1.7 / Prop 3.18) give
a.s. a random scale below which `S_ε(z) ≤ (2ε)^χ` and `S_ε(z) ≥ (ε/2)^{χ'}` for all `z ∈ V`
(`holder_det`, deterministic).  `P` is used as an outer measure (the event is not claimed measurable).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- Elementary: `2^x ≤ ε^(-κ)` once `ε ≤ 2^(-(x/κ))`. -/
theorem rpow_two_aux {ε x κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ)
    (h : ε ≤ (2 : ℝ) ^ (-(x / κ))) : (2 : ℝ) ^ x ≤ ε ^ (-κ) := by
  have h1 : ((2 : ℝ) ^ (-(x / κ))) ^ (-κ) ≤ ε ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos hε h (by linarith)
  have h2 : ((2 : ℝ) ^ (-(x / κ))) ^ (-κ) = (2 : ℝ) ^ x := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rwa [h2] at h1

theorem holder_det {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {V : Set ℂ} {R : ℝ}
    (hV : V ⊆ closedBall 0 R) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ χ χ' : ℝ, 0 < χ ∧ χ < xiGamma γ * (Q γ - 2) ∧ xiGamma γ * (Q γ + 2) < χ' ∧
      ∀ ε₁ : ℝ, 0 < ε₁ → ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ D : ContMetric,
      (∀ u ∈ closedBall (0 : ℂ) (R + 1), ∀ v ∈ closedBall (0 : ℂ) (R + 1), ‖u - v‖ ≤ ε₁ →
        ‖u - v‖ ^ χ' ≤ D.1 (u, v) ∧ D.1 (u, v) ≤ ‖u - v‖ ^ χ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₂ → ∀ z ∈ V,
        ε ^ (xiGamma γ * (Q γ + 2) + ζ) ≤ supDistBall D z ε ∧
          supDistBall D z ε ≤ ε ^ (xiGamma γ * (Q γ - 2) - ζ) := by
  set a := xiGamma γ * (Q γ - 2) with ha
  have ha0 : 0 < a := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  set ζ₁ := min ζ a with hζ₁
  have hζ₁0 : 0 < ζ₁ := lt_min hζ ha0
  have hζ₁ζ : ζ₁ ≤ ζ := min_le_left _ _
  have hζ₁a : ζ₁ ≤ a := min_le_right _ _
  set χ := a - ζ₁ / 2 with hχ
  set χ' := xiGamma γ * (Q γ + 2) + ζ / 2 with hχ'
  have hχ0 : 0 < χ := by rw [hχ]; linarith
  have hχa : χ < a := by rw [hχ]; linarith
  have hχ'a : xiGamma γ * (Q γ + 2) < χ' := by rw [hχ']; linarith
  have hχ'0 : 0 < χ' := by
    have : 0 < xiGamma γ * (Q γ + 2) :=
      mul_pos (Params.xi_pos hγ0) (by linarith [Params.Q_gt_two hγ0 hγ2])
    linarith
  refine ⟨χ, χ', hχ0, hχa, hχ'a, fun ε₁ hε₁ => ?_⟩
  set κ := ζ - ζ₁ / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  refine ⟨min (min (1 / 2) (ε₁ / 2)) (min ((2 : ℝ) ^ (-(χ / κ))) ((2 : ℝ) ^ (-(2 * χ' / ζ)))),
    lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro D hbd ε hε hεle z hz
  have hε1 : ε ≤ 1 / 2 := (hεle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₁ / 2 := (hεle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε3 : ε ≤ (2 : ℝ) ^ (-(χ / κ)) := (hεle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε4 : ε ≤ (2 : ℝ) ^ (-(2 * χ' / ζ)) := (hεle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hzR : ‖z‖ ≤ R := by simpa using hV hz
  have hball : ∀ u ∈ Metric.ball z ε, u ∈ closedBall (0 : ℂ) (R + 1) := by
    intro u hu
    rw [mem_closedBall_zero_iff]
    have := mem_ball_iff_norm.1 hu
    have : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa using norm_add_le (u - z) z
    linarith
  have hε1' : ε < 1 := by linarith
  constructor
  · -- lower bound via the two points z, z + ε/2
    have hv : z + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball z ε := by
      rw [mem_ball_iff_norm]
      simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ε / 2)]
      linarith
    have hnorm : ‖z - (z + ((ε / 2 : ℝ) : ℂ))‖ = ε / 2 := by
      rw [sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hb := (hbd z (hball z (mem_ball_self hε)) _ (hball _ hv) (by rw [hnorm]; linarith)).1
    rw [hnorm] at hb
    refine le_trans ?_ (hb.trans (le_supDistBall D (mem_ball_self hε) hv))
    have h2 : (2 : ℝ) ^ (-(2 * χ' / ζ)) ≥ ε := hε4
    -- ε^{ξ(Q+2)+ζ} = ε^{χ'} ε^{ζ/2} ≤ ε^{χ'} 2^{-χ'} = (ε/2)^{χ'}
    have e1 : ε ^ (xiGamma γ * (Q γ + 2) + ζ) = ε ^ χ' * ε ^ (ζ / 2) := by
      rw [← Real.rpow_add hε]; congr 1; rw [hχ']; ring
    have e2 : ε ^ (ζ / 2) ≤ (2 : ℝ)⁻¹ ^ χ' := by
      have : ε ^ (ζ / 2) ≤ (((2 : ℝ) ^ (-(2 * χ' / ζ))) ^ (ζ / 2)) :=
        Real.rpow_le_rpow hε.le h2 (by positivity)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_mul (by norm_num), Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1
      field_simp
    rw [e1, show (ε / 2 : ℝ) = ε * (2 : ℝ)⁻¹ by ring, Real.mul_rpow hε.le (by norm_num)]
    exact mul_le_mul_of_nonneg_left e2 (by positivity)
  · refine supDistBall_le_of_forall D hε fun u hu v hv => ?_
    have hn : ‖u - v‖ < 2 * ε := by
      have h1 := mem_ball_iff_norm.1 hu
      have h2 := mem_ball_iff_norm.1 hv
      have : ‖u - v‖ ≤ ‖u - z‖ + ‖v - z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub u z v
        rwa [norm_sub_rev z v] at this
      linarith
    have hb := (hbd u (hball u hu) v (hball v hv) (by linarith)).2
    refine hb.trans ?_
    have hn0 : 0 ≤ ‖u - v‖ := norm_nonneg _
    have h1 : ‖u - v‖ ^ χ ≤ (2 * ε) ^ χ := Real.rpow_le_rpow hn0 hn.le hχ0.le
    refine h1.trans ?_
    rw [Real.mul_rpow (by norm_num) hε.le]
    have h3 := rpow_two_aux hε hκ0 hε3
    have e1 : ε ^ (a - ζ) = ε ^ χ * ε ^ (-κ) := by
      rw [← Real.rpow_add hε]; congr 1; rw [hχ, hκ]; ring
    rw [e1, mul_comm ((2 : ℝ) ^ χ)] 
    exact mul_le_mul_of_nonneg_left h3 (by positivity)


theorem tendsto_measure_holderEvent {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {V : Set ℂ}
    (hV : Bornology.IsBounded V) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun ε : ℝ => P (h ⁻¹' holderEvent γ Dm V ζ ε)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : ℂ)
  obtain ⟨χ, χ', hχ0, hχ, hχ', hdet⟩ := holder_det hγ0 hγ2 hR hζ
  have hae := LQGMetricKPZ.holder_local_ae_ball hγ0 hγ2 hD P hh hχ0 hχ hχ' (R + 1)
  choose ε₂ hε₂pos hε₂ using fun n : ℕ => hdet (1 / ((n : ℝ) + 1)) (by positivity)
  set B : ℕ → Set Ω := fun n => {ω | ∀ u ∈ closedBall (0 : ℂ) (R + 1), ∀ v ∈ closedBall (0 : ℂ) (R + 1),
    ‖u - v‖ ≤ 1 / ((n : ℝ) + 1) → ‖u - v‖ ^ χ' ≤ (Dm (h ω)).1 (u, v) ∧
      (Dm (h ω)).1 (u, v) ≤ ‖u - v‖ ^ χ} with hB
  have hmono : Monotone B := by
    intro m n hmn ω hω u hu v hv huv
    refine hω u hu v hv (huv.trans ?_)
    gcongr
  have hunion : P (⋃ n, B n) = 1 := by
    have : (⋃ n, B n) ∈ ae P := by
      filter_upwards [hae] with ω ⟨ε, hε, hω⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact mem_iUnion.2 ⟨n, fun u hu v hv huv => hω u hu v hv (huv.trans hn.le)⟩
    rw [mem_ae_iff] at this
    have h0 : P (⋃ n, B n)ᶜ = 0 := this
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ = P ((⋃ n, B n) ∪ (⋃ n, B n)ᶜ) := by rw [union_compl_self]
      _ ≤ P (⋃ n, B n) + P (⋃ n, B n)ᶜ := measure_union_le _ _
      _ = P (⋃ n, B n) := by rw [h0, add_zero]
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at hlim
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    filter_upwards [Ioc_mem_nhdsGT (hε₂pos n)] with ε hε
    refine lt_of_lt_of_le hn (measure_mono fun ω hω => ?_)
    exact fun z hz => hε₂ n (Dm (h ω)) hω ε hε.1 hε.2 z hz
  · exact Eventually.of_forall fun ε => lt_of_le_of_lt prob_le_one ha

end LQGBallBdyDim

end
