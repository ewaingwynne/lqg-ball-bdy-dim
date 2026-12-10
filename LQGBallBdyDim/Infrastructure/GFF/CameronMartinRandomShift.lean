import LQGBallBdyDim.Infrastructure.GFF.CameronMartinMoments

/-!
# Lemma A.2 for a uniformly random multiple of a bump: `h + X φ`, `X ~ Unif[0,1]`

Gwynne, arXiv:1909.08588, Lemma A.2 as used in Lemma 2.4, Proposition 2.2 and §5: `X` is uniform
on `[0, 1]` and independent of the normalized whole-plane GFF `h`, realised on the product space
`Ω × ℝ` with `P ⊗ Leb|_{[0,1]}` (`X` is the second coordinate, as in the base
`LQGMetric.MQ.measure_pair0_eq_zero_of_shift_null`).  For `φ ∈ 𝓓(ℂ)` with `∮_{∂𝔻} φ = 0`
(equivalently here: `φ` vanishes on `∂𝔻`, or has zero mean there):

* `measure_addFun_smul_le_rpow`, `measure_le_rpow_addFun_smul`: the transfer inequalities of
  `CameronMartinMoments` for `x φ`, with constant `exp((p-1) x² (φ,φ)_∇/2)` (uniform for `|x| ≤ 1`
  through `measure_addFun_smul_le_rpow_of_abs_le`);
* `measure_randomShift_le_rpow`: `(P ⊗ Leb)[h + X φ ∈ A] ≤ exp((p-1)(φ,φ)_∇/2) · P[h ∈ A]^{1-1/p}`;
* `map_randomShift_absolutelyContinuous`, `map_absolutelyContinuous_randomShift`: mutual absolute
  continuity of the law of `h + Xφ` and the law of `h`;
* `measure_eq_zero_iff_ae_volume_shift_eq_zero`: the Fubini forms: `P[h ∈ A] = 0` iff for `P`-a.e. `ω`,
  `Leb {x ∈ [0,1] | h ω + x φ ∈ A} = 0`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

open LQGMetric

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem circleAverage_testCont_smul (x : ℝ) (φ : TestC) :
    Real.circleAverage (testCont (x • φ)) 0 1 = x * Real.circleAverage (testCont φ) 0 1 := by
  have : (⇑(testCont (x • φ))) = fun z => x • (testCont φ) z := rfl
  rw [this, Real.circleAverage_fun_smul, smul_eq_mul]

theorem gradEnergy_nonneg (φ : TestC) : 0 ≤ gradEnergy φ :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- The shifted field `(ω, x) ↦ h ω + x φ` on the product space `Ω × ℝ`. -/
def randomShift (h : Ω → DistC) (φ : TestC) : Ω × ℝ → DistC :=
  fun p => addFun (h p.1) (testCont (p.2 • φ))

/-- The uniform probability measure on `[0, 1]`. -/
abbrev unitIccMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

theorem isProbabilityMeasure_unitIccMeasure : IsProbabilityMeasure unitIccMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

theorem randomShift_apply (h : Ω → DistC) (φ : TestC) (ω : Ω) (x : ℝ) (ψ : TestC) :
    randomShift h φ (ω, x) ψ = h ω ψ + x * ∫ z, ψ z * φ z := by
  show h ω ψ + ofCont (testCont (x • φ)) ψ = _
  rw [ofCont_apply, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show ψ z * (x * φ z) = x * (ψ z * φ z)
  ring

theorem measurable_randomShift {h : Ω → DistC} (hh : Measurable h) (φ : TestC) :
    Measurable (randomShift h φ) := by
  refine GFFInv.measurable_distC_iff.2 fun ψ => ?_
  have key : (fun p : Ω × ℝ => randomShift h φ p ψ) =
      fun p => h p.1 ψ + p.2 * ∫ z, ψ z * φ z := funext fun p => randomShift_apply h φ p.1 p.2 ψ
  rw [key]
  exact ((GFFInv.measurable_pair ψ).comp (hh.comp measurable_fst)).add (measurable_snd.mul_const _)

/-- The slice of `randomShift` at `x` is `h + xφ`. -/
theorem randomShift_slice (h : Ω → DistC) (φ : TestC) (x : ℝ) :
    (fun ω => randomShift h φ (ω, x)) = fun ω => addFun (h ω) (testCont (x • φ)) := rfl

/-! ### Transfer inequalities for `x φ` -/

/-- Hölder transfer for `h + xφ`, `x ∈ ℝ`. -/
theorem measure_addFun_smul_le_rpow [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    (x : ℝ) {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp ((p - 1) * (x ^ 2 * gradEnergy φ) / 2)) * P (h ⁻¹' A) ^ (1 - 1 / p) := by
  have := measure_addFun_le_rpow hh (φ := x • φ)
    (by rw [circleAverage_testCont_smul, hφ, mul_zero]) hp hA
  rwa [gradEnergy_smul] at this

/-- The symmetric Hölder transfer for `h + xφ`. -/
theorem measure_le_rpow_addFun_smul [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    (x : ℝ) {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    P (h ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp ((p - 1) * (x ^ 2 * gradEnergy φ) / 2)) *
        P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' A) ^ (1 - 1 / p) := by
  have := measure_le_rpow_addFun hh (φ := x • φ)
    (by rw [circleAverage_testCont_smul, hφ, mul_zero]) hp hA
  rwa [gradEnergy_smul] at this

/-- Uniform constant for `|x| ≤ 1`. -/
theorem measure_addFun_smul_le_rpow_of_abs_le [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {x : ℝ} (hx : |x| ≤ 1) {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) * P (h ⁻¹' A) ^ (1 - 1 / p) := by
  refine (measure_addFun_smul_le_rpow hh hφ x hp hA).trans ?_
  gcongr
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
  have := gradEnergy_nonneg φ
  have : 0 < p - 1 := sub_pos.2 hp
  nlinarith

/-- Symmetric version of `measure_addFun_smul_le_rpow_of_abs_le`. -/
theorem measure_le_rpow_addFun_smul_of_abs_le [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {x : ℝ} (hx : |x| ≤ 1) {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    P (h ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) *
        P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' A) ^ (1 - 1 / p) := by
  refine (measure_le_rpow_addFun_smul hh hφ x hp hA).trans ?_
  gcongr
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
  have := gradEnergy_nonneg φ
  have : 0 < p - 1 := sub_pos.2 hp
  nlinarith

/-! ### The random multiple on the product space -/

/-- **Transfer for the random multiple** `h + Xφ`, `X ~ Unif[0,1]` independent of `h`. -/
theorem measure_randomShift_le_rpow [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    (P.prod unitIccMeasure) (randomShift h φ ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) * P (h ⁻¹' A) ^ (1 - 1 / p) := by
  have := isProbabilityMeasure_unitIccMeasure
  have hS : MeasurableSet (randomShift h φ ⁻¹' A) := measurable_randomShift hh.1.measurable φ hA
  rw [Measure.prod_apply_symm hS]
  calc ∫⁻ x, P ((fun ω => (ω, x)) ⁻¹' (randomShift h φ ⁻¹' A)) ∂unitIccMeasure
      ≤ ∫⁻ _x, ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) * P (h ⁻¹' A) ^ (1 - 1 / p)
          ∂unitIccMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        have hx' : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
        exact measure_addFun_smul_le_rpow_of_abs_le hh hφ hx' hp hA
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- The law of `h + Xφ` is absolutely continuous with respect to the law of `h`. -/
theorem map_randomShift_absolutelyContinuous [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    (P.prod unitIccMeasure).map (randomShift h φ) ≪ P.map h := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply (measurable_randomShift hh.1.measurable φ) hA]
  rw [Measure.map_apply hh.1.measurable hA] at h0
  have := measure_randomShift_le_rpow hh hφ (p := 2) (by norm_num) hA
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at this
  exact le_antisymm this bot_le

/-- The law of `h` is absolutely continuous with respect to the law of `h + Xφ`. -/
theorem map_absolutelyContinuous_randomShift [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    P.map h ≪ (P.prod unitIccMeasure).map (randomShift h φ) := by
  have := isProbabilityMeasure_unitIccMeasure
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  have hS : MeasurableSet (randomShift h φ ⁻¹' A) := measurable_randomShift hh.1.measurable φ hA
  rw [Measure.map_apply (measurable_randomShift hh.1.measurable φ) hA, Measure.prod_apply_symm hS,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)] at h0
  have hne : unitIccMeasure ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]; norm_num
  have : (ae unitIccMeasure).NeBot := ae_neBot.2 hne
  obtain ⟨x, hx⟩ := h0.exists
  have hx' : P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' A) = 0 := hx
  have hac := map_absolutelyContinuous_addFun hh (φ := x • φ)
    (by rw [circleAverage_testCont_smul, hφ, mul_zero])
  have := hac (s := A) (by
    have hmx : Measurable fun ω => addFun (h ω) (testCont (x • φ)) :=
      (measurable_addFun_left _).comp hh.1.measurable
    rw [Measure.map_apply hmx hA]; exact hx')
  rwa [Measure.map_apply hh.1.measurable hA] at this ⊢

/-- **Fubini form.** `P[h ∈ A] = 0` iff for `P`-a.e. `ω` the set of `x ∈ [0,1]` with
`h ω + xφ ∈ A` is Lebesgue-null. -/
theorem measure_eq_zero_iff_ae_volume_shift_eq_zero [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {A : Set DistC} (hA : MeasurableSet A) :
    P (h ⁻¹' A) = 0 ↔
      ∀ᵐ ω ∂P, volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ addFun (h ω) (testCont (x • φ)) ∈ A} = 0 := by
  have hS : MeasurableSet (randomShift h φ ⁻¹' A) := measurable_randomShift hh.1.measurable φ hA
  have hprod : P (h ⁻¹' A) = 0 ↔ (P.prod unitIccMeasure) (randomShift h φ ⁻¹' A) = 0 := by
    have e1 := map_randomShift_absolutelyContinuous hh hφ
    have e2 := map_absolutelyContinuous_randomShift hh hφ
    rw [← Measure.map_apply hh.1.measurable hA]
    constructor
    · intro h0
      have := e1 (s := A) h0
      rwa [Measure.map_apply (measurable_randomShift hh.1.measurable φ) hA] at this
    · intro h0
      have := e2 (s := A) (by
        rw [Measure.map_apply (measurable_randomShift hh.1.measurable φ) hA]; exact h0)
      exact this
  rw [hprod, Measure.prod_apply hS, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω => ?_)
  show unitIccMeasure (Prod.mk ω ⁻¹' (randomShift h φ ⁻¹' A)) = 0 ↔ _
  have hm : MeasurableSet (Prod.mk ω ⁻¹' (randomShift h φ ⁻¹' A)) := measurable_prodMk_left hS
  rw [Measure.restrict_apply hm]
  have : Prod.mk ω ⁻¹' (randomShift h φ ⁻¹' A) ∩ Icc (0 : ℝ) 1 =
      {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ addFun (h ω) (testCont (x • φ)) ∈ A} := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, randomShift]; tauto
  rw [this]

end LQGBallBdyDim
