import LQGBallBdyDim.Internal.Sec2.Thm29.GridF
import LQGBallBdyDim.Internal.Sec2.Thm29.CoverGeneric
import LQGBallBdyDim.Internal.Sec2.Upper.CoverSum
import LQGBallBdyDim.Internal.Sec2.Upper.Scales
import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Euclid

/-!
# Theorem 2.9, display (2.44), Euclidean part on one stratum

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1027-L1072) and Proposition 2.7 with `F`: for a stratum
`𝒴_s^{(k)}` (`genLevel`) and a region `Vr`, a.s.
`dim_H(𝒴_s^{(k)} ∩ Vr) ≤ max {0, M - rζ(2ζ) + ζ + 3η}` where `M` bounds
`2 - ξ(Q-α) - α²/2 - q_α` on `[-2, 2]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem grid_prob_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (rζ : ℝ → ℝ)
    {V K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hKV : K ⊆ V) {ζ : ℝ} (hζ : 0 < ζ)
    (h1V : ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + 2 * ζ)) (ε ^ (xiGamma γ * (Q γ - α) - 2 * ζ))} ≤
        ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ (2 * ζ) + rε ε)))
    (h2V : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
      Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    (s : ℝ) {η M : ℝ} (hη : 0 < η)
    (hM : ∀ α ∈ Icc (-2 : ℝ) 2, 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α ≤ M) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ z ∈ K,
      P (h ⁻¹' worstEventF γ Dm s ζ F z ε) ≤
        ENNReal.ofReal (((gridN γ ζ : ℝ) + 1) * ε ^ (2 - M + rζ (2 * ζ) - ζ - η)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  obtain ⟨ε₁, hε₁, H⟩ := grid_prop_210 hγ0 hγ2 hD hh F hFm q rζ hK hK0 hKV hζ h1V h2V s hη
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, fun ε hε hεlt z hz => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hεε : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  calc P (h ⁻¹' worstEventF γ Dm s ζ F z ε)
      ≤ P (⋃ j ∈ Finset.range (gridN γ ζ + 1), h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)) := by
        refine measure_mono ?_
        rw [← Set.preimage_iUnion₂]
        exact Set.preimage_mono (worstEventF_subset_biUnion γ Dm s ζ F z ε)
    _ ≤ ∑ j ∈ Finset.range (gridN γ ζ + 1), P (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (gridN γ ζ + 1), ENNReal.ofReal (ε ^ (2 - M + rζ (2 * ζ) - ζ - η)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine (H ε hε hεε z hz j hj).trans (ENNReal.ofReal_le_ofReal ?_)
        refine Real.rpow_le_rpow_of_exponent_ge hε hε1.le ?_
        have hαj : gridAlpha γ ζ j ∈ Icc (-2 : ℝ) 2 :=
          ⟨neg_two_le_gridAlpha γ ζ hξ hζ j, gridAlpha_le_two γ ζ j⟩
        have := hM _ hαj
        linarith
    _ = ENNReal.ofReal (((gridN γ ζ : ℝ) + 1) * ε ^ (2 - M + rζ (2 * ζ) - ζ - η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
        simp

/-- The deterministic-plus-Hölder cover for the stratum `genLevel ∩ Vr`: a.s. for all large `m`, the Hölder event
holds at scale `2 ε_m` on `K` and the active lattice balls of the events `worstEventF` (at scale `2ε_m`)
cover `genLevel ∩ Vr`. -/
theorem ae_cover_genLevel {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (s : ℝ) {K Vr : Set ℂ} {R δV : ℝ} (hK : IsCompact K)
    (hVR : Vr ⊆ closedBall 0 R) (hδV : 0 < δV) (hVK : ∀ y ∈ Vr, ∀ z : ℂ, dist y z < δV → z ∈ K)
    {ζ : ℝ} (hζ : 0 < ζ) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      h ω ∈ holderEvent γ Dm K ζ (2 * (((1 : ℝ) / 2) ^ m)) ∧
      genLevel (Dm (h ω)) s F (h ω) k ∩ Vr ⊆
        ⋃ x ∈ activeSet (fun z => worstEventF γ Dm s ζ F z (2 * (((1 : ℝ) / 2) ^ m))) K R (((1 : ℝ) / 2) ^ m) (h ω),
          Metric.ball (latticePt (((1 : ℝ) / 2) ^ m) x) (((1 : ℝ) / 2) ^ m) := by
  classical
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim2 : Tendsto (fun m : ℕ => 2 * ε m) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
    · simpa using hεlim.const_mul 2
    · simp only [mem_Ioi, hεdef]; positivity
  have hH := ae_eventually_holderEvent hγ0 hγ2 hD P hh hK.isBounded hζ
  filter_upwards [hH] with ω hω
  have hω' : ∀ᶠ m in atTop, h ω ∈ holderEvent γ Dm K ζ (2 * ε m) := hlim2.eventually hω
  have hlt1 : ∀ᶠ m in atTop, ε m < δV := hεlim.eventually (gt_mem_nhds hδV)
  have hbig : ∀ b : ℝ, 0 < b → ∀ᶠ m in atTop, 2 * ε m < b := fun b hb =>
    hlim2.eventually ((gt_mem_nhds hb).filter_mono nhdsWithin_le_nhds)
  have hlt2 : ∀ᶠ m in atTop, 2 * ε m < 1 / ((k : ℝ) + 1) := hbig _ (by positivity)
  have hlt3 : ∀ᶠ m in atTop, 2 * ε m < 1 := hbig 1 one_pos
  filter_upwards [hω', hlt1, hlt2, hlt3] with m hm1 hm2 hm3 hm4
  refine ⟨hm1, ?_⟩
  have hεm : 0 < ε m := by positivity
  rintro y ⟨hyL, hyV⟩
  have hyR : ‖y‖ ≤ R := by simpa using hVR hyV
  obtain ⟨x, hxbox, hxd⟩ := exists_latticePt hεm hyR
  have hxK : latticePt (ε m) x ∈ K := hVK y hyV _ (hxd.trans hm2)
  have hyball : y ∈ Metric.ball (latticePt (ε m) x) (2 * ε m) := by
    rw [mem_ball]; linarith
  have hev : h ω ∈ worstEvent γ Dm s ζ (latticePt (ε m) x) (2 * ε m) :=
    lemma_2_7_det hγ0 Dm s hζ (by positivity) hm4 (h ω) ⟨y, hyball, hyL.1⟩ (hm1 _ hxK)
  have hF : h ω ∈ F (2 * ε m) (latticePt (ε m) x) :=
    mem_F_of_genLevel hyL m x (by rw [dist_comm]; exact hxd) hm3
  simp only [Set.mem_iUnion]
  refine ⟨x, ?_, mem_ball.2 hxd⟩
  simp only [activeSet, Finset.mem_filter]
  exact ⟨hxbox, hxK, hev, hF⟩

theorem ae_dimH_genLevel_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (rζ : ℝ → ℝ) (s : ℝ)
    {V K Vr : Set ℂ} {R δV : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hKV : K ⊆ V)
    (hVR : Vr ⊆ closedBall 0 R) (hδV : 0 < δV) (hVK : ∀ y ∈ Vr, ∀ z : ℂ, dist y z < δV → z ∈ K)
    {ζ η M : ℝ} (hζ : 0 < ζ) (hη : 0 < η)
    (h1V : ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + 2 * ζ)) (ε ^ (xiGamma γ * (Q γ - α) - 2 * ζ))} ≤
        ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ (2 * ζ) + rε ε)))
    (h2V : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
      Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    (hM : ∀ α ∈ Icc (-2 : ℝ) 2, 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α ≤ M) (k : ℕ) :
    ∀ᵐ ω ∂P, dimH (genLevel (Dm (h ω)) s F (h ω) k ∩ Vr) ≤
      ENNReal.ofReal (max 0 (M - rζ (2 * ζ) + ζ + 3 * η)) := by
  classical
  obtain ⟨ε₁, hε₁, H⟩ := grid_prob_bound hγ0 hγ2 hD hh F hFm q rζ hK hK0 hKV hζ h1V h2V s hη hM
  set a : ℝ := 2 - M + rζ (2 * ζ) - ζ - η with ha
  set EE : ℝ → ℂ → Set DistC := fun ε z => worstEventF γ Dm s ζ F z (2 * ε) with hEE
  have hEEm : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z) := fun ε hε z =>
    measurableSet_worstEventF hD.measurable s ζ hFm z (by positivity)
  have hfin := ae_dimH_le_of_active (A := fun ω => genLevel (Dm (h ω)) s F (h ω) k ∩ Vr) P
    hh.1.measurable hEEm (K := K) hR (a := a) (C₁ := ((gridN γ ζ : ℝ) + 1) * (2 : ℝ) ^ a)
    (ε₀ := ε₁ / 2) (by positivity) (by positivity) ?_ ?_ hη
  · refine hfin.mono fun ω hω => hω.trans (le_of_eq ?_)
    congr 2
    rw [ha]; ring
  · intro ε hε hεlt z hz
    have := H (2 * ε) (by positivity) (by linarith) z hz
    refine this.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) hε.le]
    ring_nf
  · filter_upwards [ae_cover_genLevel hγ0 hγ2 hD hh F s hK hVR hδV hVK hζ k] with ω hω
    exact hω.mono fun m hm => hm.2

end LQGBallBdyDim

end
