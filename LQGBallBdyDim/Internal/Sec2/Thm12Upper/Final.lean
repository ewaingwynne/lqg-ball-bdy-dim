import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Interval

/-!
# Theorem 1.2, upper bound for `∂𝓑_s ∩ T̂^α`, and the emptiness statement

Gwynne, arXiv:1909.08588, "Proof of Theorem 1.2, upper bound" (paper.txt:L949-L1010), Step 1 reductions:
`∂𝓑_s ⊆ ⋃_n V_n` (`upperAnnV`), `T̂^α ⊆ ⋃_p T̂^α_ζ(1/(p+1))` for each `ζ`, countable stability of `dim_H`, and
`ζ_j = η_j = 1/(j+1) → 0`.  For `α ∈ [-2, 2]`:

* `ae_dimH_ballBdy_inter_metricThick_le`: if `0 ≤ c(α)` then a.s. `dim_H(∂𝓑_s ∩ T̂^α) ≤ c(α)`;
* `ae_ballBdy_inter_metricThick_empty`: if `c(α) < 0` then a.s. `∂𝓑_s ∩ T̂^α = ∅`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem rateZeta_pos {γ : ℝ} (hγ0 : 0 < γ) {ζ : ℝ} (hζ : 0 < ζ) : 0 < rateZeta γ ζ := by
  have hξ := Params.xi_pos hγ0
  unfold rateZeta
  positivity

theorem tendsto_rateZeta_seq (γ : ℝ) :
    Tendsto (fun j : ℕ => rateZeta γ (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
  have hc : Continuous (rateZeta γ) := by unfold rateZeta; fun_prop
  have h0 : rateZeta γ 0 = 0 := by simp [rateZeta]
  have := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [h0] at this

theorem subset_iUnion_band {γ : ℝ} {D : ContMetric} {s : ℝ} (hs : 0 < s) {α ζ : ℝ} (hζ : 0 < ζ) :
    ballBdy D s ∩ metricThickPts γ D α ⊆
      ⋃ n : ℕ, ⋃ p : ℕ, (ballBdy D s ∩ thickBand γ D α ζ (1 / ((p : ℝ) + 1)) ∩ upperAnnV n) := by
  rintro z ⟨hzB, hzT⟩
  have h1 := ballBdy_eq_iUnion hs (D := D)
  have h2 := subset_iUnion_thickBand (γ := γ) (D := D) (α := α) hζ hzT
  obtain ⟨n, hn⟩ := mem_iUnion.1 (h1 ▸ hzB)
  obtain ⟨p, hp⟩ := mem_iUnion.1 h2
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨p, ⟨hzB, hp⟩, hn.2⟩⟩

theorem ae_dimH_ballBdy_inter_metricThick_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {Dm : DistC → ContMetric} (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ}
    (hs : 0 < s) {α : ℝ} (hα2 : α ≤ 2) (hα2' : -2 ≤ α) (hc : 0 ≤ expC γ α) :
    ∀ᵐ ω ∂P, dimH (ballBdy (Dm (h ω)) s ∩ metricThickPts γ (Dm (h ω)) α) ≤
      ENNReal.ofReal (expC γ α) := by
  have hall : ∀ᵐ ω ∂P, ∀ n j p : ℕ, dimH (ballBdy (Dm (h ω)) s ∩
      thickBand γ (Dm (h ω)) α (1 / ((j : ℝ) + 1)) (1 / ((p : ℝ) + 1)) ∩ upperAnnV n) ≤
      ENNReal.ofReal (expC γ α + rateZeta γ (1 / ((j : ℝ) + 1)) + 3 * (1 / ((j : ℝ) + 1))) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro p
    have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
    exact ae_dimH_band_le hγ0 hγ2 hD P hh s (V := upperAnnV n) (K := annK n) (R := (n : ℝ) + 1)
      (δV := min (1 / (2 * ((n : ℝ) + 1))) 1) (by positivity) (isCompact_annK n)
      (zero_notMem_annK n) (annV_subset_closedBall n) (lt_min (by positivity) one_pos) (annV_nbhd n)
      hα2 hα2' hj hj (by positivity) (by linarith [rateZeta_pos hγ0 hj])
  filter_upwards [hall] with ω hω
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal
      (expC γ α + rateZeta γ (1 / ((j : ℝ) + 1)) + 3 * (1 / ((j : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal (expC γ α))) := by
    have h1 : Tendsto (fun j : ℕ => expC γ α + rateZeta γ (1 / ((j : ℝ) + 1)) +
        3 * (1 / ((j : ℝ) + 1))) atTop (𝓝 (expC γ α + 0 + 3 * 0)) :=
      (tendsto_const_nhds.add (tendsto_rateZeta_seq γ)).add
        (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    simp only [add_zero, mul_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  refine ge_of_tendsto' hlim fun j => ?_
  have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
  calc dimH (ballBdy (Dm (h ω)) s ∩ metricThickPts γ (Dm (h ω)) α)
      ≤ dimH (⋃ n : ℕ, ⋃ p : ℕ, (ballBdy (Dm (h ω)) s ∩
          thickBand γ (Dm (h ω)) α (1 / ((j : ℝ) + 1)) (1 / ((p : ℝ) + 1)) ∩ upperAnnV n)) :=
        dimH_mono (subset_iUnion_band hs hj)
    _ ≤ _ := by
        rw [dimH_iUnion]
        refine iSup_le fun n => ?_
        rw [dimH_iUnion]
        exact iSup_le fun p => hω n j p

theorem ae_ballBdy_inter_metricThick_empty {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {Dm : DistC → ContMetric} (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ}
    (hs : 0 < s) {α : ℝ} (hα2 : α ≤ 2) (hα2' : -2 ≤ α) (hc : expC γ α < 0) :
    ∀ᵐ ω ∂P, ballBdy (Dm (h ω)) s ∩ metricThickPts γ (Dm (h ω)) α = ∅ := by
  have hlim : Tendsto (fun j : ℕ => rateZeta γ (1 / ((j : ℝ) + 1)) + 2 * (1 / ((j : ℝ) + 1)))
      atTop (𝓝 0) := by
    have := (tendsto_rateZeta_seq γ).add
      (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) : Tendsto
        (fun j : ℕ => (2 : ℝ) * (1 / ((j : ℝ) + 1))) atTop (𝓝 (2 * 0)))
    simpa using this
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < -expC γ α by linarith))).exists
  have hj0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
  have hall : ∀ᵐ ω ∂P, ∀ n p : ℕ, ballBdy (Dm (h ω)) s ∩
      thickBand γ (Dm (h ω)) α (1 / ((j : ℝ) + 1)) (1 / ((p : ℝ) + 1)) ∩ upperAnnV n = ∅ := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro p
    exact ae_band_empty hγ0 hγ2 hD P hh s (V := upperAnnV n) (K := annK n) (R := (n : ℝ) + 1)
      (δV := min (1 / (2 * ((n : ℝ) + 1))) 1) (by positivity) (isCompact_annK n)
      (zero_notMem_annK n) (annV_subset_closedBall n) (lt_min (by positivity) one_pos) (annV_nbhd n)
      hα2 hα2' hj0 hj0 (by positivity) (by linarith)
  filter_upwards [hall] with ω hω
  refine Set.eq_empty_of_subset_empty ((subset_iUnion_band hs hj0).trans ?_)
  intro z hz
  obtain ⟨n, hn⟩ := mem_iUnion.1 hz
  obtain ⟨p, hp⟩ := mem_iUnion.1 hn
  rw [hω n p] at hp
  exact hp

end LQGBallBdyDim

end
