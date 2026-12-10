import LQGBallBdyDim.Internal.Sec2.Lemma26
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinRandomShift
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinDistC

/-!
# Proposition 2.2 (one-point estimate for `E^α_ε(z)`)

Gwynne, arXiv:1909.08588, Proposition 2.2 (paper.txt:L510-L520, proof L764-L795), in η-form (S1-14, S1-23,
S1-24): for a compact set `K` with `0 ∉ K`, `α ∈ [-2, 2]`, `ζ, η > 0` there is `ε₀` with
`P[E^α_ε(z)] ≤ ε^{ξ(Q-α) + α²/2 - rateZeta γ ζ - η}` for `ε < ε₀`, `z ∈ K`.

* `exists_bump_phi`: the bump `φ` of `def:bump-phi` (smooth, compactly supported in `B_{2ρ}(0) ⊆ B_{1/2}(0)`,
  `0 ≤ φ ≤ 1`, `φ = 1` on `B̄_ρ(0)`, `φ = 0` on `∂𝔻`);
* `measure_le_rpow_randomShift`: the reverse Hölder transfer `P[h ∈ A] ≲ P⊗U[h + Xφ ∈ A]^{1-1/p}`
  (Lemma A.2, integrating the slice inequality over `X ∈ [0,1]`, Jensen via Hölder);
* `prop_2_2`: the estimate, from the transfer and `lemma_2_6`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem lintegral_rpow_le_rpow_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫⁻ x, f x ^ τ ∂μ ≤ (∫⁻ x, f x ∂μ) ^ τ := by
  rcases eq_or_lt_of_le hτ1 with h | h
  · subst h; simp
  have hr1 : 1 < 1 / τ := by rw [lt_div_iff₀ hτ0]; linarith
  have hr := Real.HolderConjugate.conjExponent hr1
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr (f := fun x => f x ^ τ) (g := fun _ => 1)
    (hf.pow_const τ) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h1
  have e : ∀ x, (f x ^ τ) ^ (1 / τ) = f x := fun x => by
    rw [← ENNReal.rpow_mul]; rw [mul_one_div_cancel hτ0.ne', ENNReal.rpow_one]
  simp_rw [e] at h1
  have e2 : (1 : ℝ≥0∞) ^ (1 / (1 / τ).conjExponent) = 1 := by simp
  simpa [one_div_one_div] using h1


theorem measure_le_rpow_randomShift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    P (h ⁻¹' A) ≤ ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) *
      ((P.prod unitIccMeasure) (randomShift h φ ⁻¹' A)) ^ (1 - 1 / p) := by
  have := isProbabilityMeasure_unitIccMeasure
  have hS : MeasurableSet (randomShift h φ ⁻¹' A) := measurable_randomShift hh.1.measurable φ hA
  rw [Measure.prod_apply_symm hS]
  have hτ0 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  have hτ1 : 1 - 1 / p ≤ 1 := by have : 0 < 1 / p := by positivity
                                 linarith
  have hfm : Measurable fun x : ℝ => P ((fun ω => (ω, x)) ⁻¹' (randomShift h φ ⁻¹' A)) :=
    measurable_measure_prodMk_right hS
  calc P (h ⁻¹' A) = ∫⁻ _x, P (h ⁻¹' A) ∂unitIccMeasure := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) *
          P ((fun ω => (ω, x)) ⁻¹' (randomShift h φ ⁻¹' A)) ^ (1 - 1 / p) ∂unitIccMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have hx' : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
        exact measure_le_rpow_addFun_smul_of_abs_le hh hφ hx' hp hA
    _ = ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) *
          ∫⁻ x, P ((fun ω => (ω, x)) ⁻¹' (randomShift h φ ⁻¹' A)) ^ (1 - 1 / p) ∂unitIccMeasure :=
        lintegral_const_mul _ (hfm.pow_const _)
    _ ≤ _ := by
        gcongr
        exact lintegral_rpow_le_rpow_lintegral _ hfm.aemeasurable hτ0 hτ1

theorem exists_bump_phi {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ φ : TestC, (∀ w, 0 ≤ testCont φ w) ∧ (∀ w, testCont φ w ≤ 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ ρ → testCont φ w = 1) ∧ (∀ w ∈ sphere (0 : ℂ) 1, φ w = 0) := by
  let b : ContDiffBump (0 : ℂ) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩, fun w => b.nonneg, fun w => b.le_one,
    fun w hw => b.one_of_mem_closedBall (by simpa using hw), fun w hw => ?_⟩
  exact b.zero_of_le_dist (by
    have : dist w 0 = 1 := by simpa using hw
    show 2 * ρ ≤ dist w 0
    linarith)


theorem exists_min_norm_pos {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, r ≤ ‖z‖ := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h continuous_norm.continuousOn
  exact ⟨‖x‖, norm_pos_iff.2 (fun h0 => hK0 (h0 ▸ hx)), fun z hz => hmin hz⟩

theorem testCont_smul_eq (x : ℝ) (φ : TestC) : testCont (x • φ) = x • testCont φ := rfl

theorem exp_mul_rpow_le {C ε η : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) (hη : 0 < η)
    (hle : ε ≤ C ^ (-(4 / η))) : C * ε ^ (η / 4) ≤ 1 := by
  have h1 : ε ^ (η / 4) ≤ (C ^ (-(4 / η))) ^ (η / 4) := Real.rpow_le_rpow hε.le hle (by positivity)
  have h2 : (C ^ (-(4 / η))) ^ (η / 4) = C⁻¹ := by
    rw [← Real.rpow_mul (by linarith)]
    have : -(4 / η) * (η / 4) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  rw [h2] at h1
  calc C * ε ^ (η / 4) ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 1 := mul_inv_cancel₀ (by linarith)

/-- **Proposition 2.2** (paper.txt:L510-L520, proof L764-L795), η-form (S1-14, S1-23, S1-24):
for `K` compact with `0 ∉ K`, `α ∈ [-2,2]`, `ζ, η > 0` there is `ε₀` (depending on `γ, K, α, ζ, η`, `Dm`, `s`)
with `P[E^α_ε(z)] ≤ ε^{ξ(Q-α) + α²/2 - r_ζ - η}` for `ε < ε₀`, `z ∈ K`; `r_ζ = rateZeta γ ζ`
depends only on `γ, ζ`.  Route: the reverse Hölder transfer `measure_le_rpow_randomShift` (Lemma A.2) for
`φ`, and Lemma 2.6 for `h + Xφ`. -/
theorem prop_2_2 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (s : ℝ)
    {α : ℝ} (hα2 : α ≤ 2) (hα2' : -2 ≤ α) {ζ : ℝ} (hζ : 0 < ζ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
        P (h ⁻¹' onePointEvent γ Dm s ζ α z ε) ≤
          ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ - η)) := by
  obtain ⟨r₀, hr₀, hr₀K⟩ := exists_min_norm_pos hK hK0
  set ρ : ℝ := min (r₀ / 2) (1 / 4) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hKρ : ∀ z ∈ K, ρ < ‖z‖ := fun z hz =>
    lt_of_le_of_lt (min_le_left _ _) (by linarith [hr₀K z hz])
  obtain ⟨φ', hφ0, hφ1, hφA, hφS⟩ := exists_bump_phi hρ0 hρ4
  have hcirc : Real.circleAverage (testCont φ') 0 1 = 0 := circleAverage_testCont_eq_zero_of_sphere hφS
  set T : ℝ := xiGamma γ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ with hT
  obtain ⟨ε₁, hε₁0, hε₁⟩ := lemma_2_6 hγ0 hγ2 hD hK hρ0 (testCont φ') hφ0 hφ1 hφA hKρ s hα2 hα2' hζ
    (θ := η / 2) (by positivity)
  set B : ℝ := |T| + η + 1 with hB
  have hB0 : 1 ≤ B := by rw [hB]; have := abs_nonneg T; linarith
  set t : ℝ := η / (4 * B) with ht
  have ht0 : 0 < t := div_pos hη (by linarith)
  have htB : t * B = η / 4 := by rw [ht]; field_simp [show B ≠ 0 by linarith]
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by linarith)]
    have := abs_nonneg T
    linarith
  set p : ℝ := 1 / t with hp
  have hp1 : 1 < p := by rw [hp, lt_div_iff₀ ht0]; linarith
  have hpt : 1 - 1 / p = 1 - t := by rw [hp, one_div_one_div]
  set C : ℝ := Real.exp ((p - 1) * gradEnergy φ' / 2) with hC
  have hC1 : 1 ≤ C := by
    rw [hC]; apply Real.one_le_exp
    have := gradEnergy_nonneg φ'
    have : 0 < p - 1 := by linarith
    positivity
  refine ⟨min (min ε₁ (1 / 2)) (C ^ (-(4 / η))), lt_min (lt_min hε₁0 (by norm_num)) (by positivity), ?_⟩
  intro Ω _ P _ h hh ε hε hεlt z hz
  have hεε₁ : ε < ε₁ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hε12 : ε < 1 / 2 := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hεC : ε ≤ C ^ (-(4 / η)) := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
  have hε1 : ε < 1 := by linarith
  have hA : MeasurableSet (onePointEvent γ Dm s ζ α z ε) :=
    measurableSet_onePointEvent hD.measurable s ζ α z hε
  have h1 := measure_le_rpow_randomShift hh hcirc hp1 hA
  have h2 := hε₁ P h hh ε hε hεε₁ z hz
  have h3 : (P.prod unitIccMeasure) (randomShift h φ' ⁻¹' onePointEvent γ Dm s ζ α z ε) ≤
      ENNReal.ofReal (ε ^ (T - η / 2)) := by
    refine le_trans (le_of_eq ?_) h2
    congr 1
  rw [hpt] at h1
  have hτ : 0 ≤ 1 - t := by linarith
  refine h1.trans ?_
  calc ENNReal.ofReal C * ((P.prod unitIccMeasure) (randomShift h φ' ⁻¹' onePointEvent γ Dm s ζ α z ε)) ^ (1 - t)
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (ε ^ (T - η / 2))) ^ (1 - t) := by gcongr
    _ = ENNReal.ofReal (C * ε ^ ((T - η / 2) * (1 - t))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hτ,
          ← Real.rpow_mul hε.le, ENNReal.ofReal_mul (by linarith)]
    _ ≤ ENNReal.ofReal (ε ^ (T - η)) := by
        apply ENNReal.ofReal_le_ofReal
        have hexp : T - 3 * η / 4 ≤ (T - η / 2) * (1 - t) := by
          have : |T - η / 2| ≤ B := by
            rw [hB]; calc |T - η / 2| ≤ |T| + |η / 2| := abs_sub _ _
              _ ≤ _ := by rw [abs_of_pos (half_pos hη)]; linarith
          have h4 : (T - η / 2) * t ≤ B * t := mul_le_mul_of_nonneg_right ((le_abs_self _).trans this) ht0.le
          nlinarith
        have h5 : ε ^ ((T - η / 2) * (1 - t)) ≤ ε ^ (T - 3 * η / 4) :=
          Real.rpow_le_rpow_of_exponent_ge hε hε1.le hexp
        have e : ε ^ (T - 3 * η / 4) = ε ^ (T - η) * ε ^ (η / 4) := by
          rw [← Real.rpow_add hε]; congr 1; ring
        calc C * ε ^ ((T - η / 2) * (1 - t)) ≤ C * (ε ^ (T - η) * ε ^ (η / 4)) := by
              rw [← e]; exact mul_le_mul_of_nonneg_left h5 (by linarith)
          _ = (C * ε ^ (η / 4)) * ε ^ (T - η) := by ring
          _ ≤ 1 * ε ^ (T - η) :=
              mul_le_mul_of_nonneg_right (exp_mul_rpow_le hC1 hε hη hεC) (Real.rpow_nonneg hε.le _)
          _ = _ := one_mul _

end LQGBallBdyDim

end
