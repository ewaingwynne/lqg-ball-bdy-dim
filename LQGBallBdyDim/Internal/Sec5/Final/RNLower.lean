import LQGBallBdyDim.Internal.Sec5.Lemma55RN
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinMoments

/-!
# Lemma 5.16 (tool): the Radon-Nikodym lower bound for the random shift `h ↦ h + Xφ`

Gwynne, arXiv:1909.08588, proof of Lemma 5.16 (`source/paper.txt` L2806-L2825: "By a Radon-Nikodym derivative
calculation as in the proof of Lemma 5.11, `P[𝒢^n(z)] ≲ P[𝒢^n(z; h̃)]`"), audit S3-08.

`Lemma55RN.prod_measure_shift_le` is the upper bound `P̃[h̃ ∈ B] ≤ R e^{RK} P[h ∈ B]`.  Here is the converse
(`P[h ∈ B] ≲ P̃[h̃ ∈ B]`), from the same density `exp((g, xφ)_∇ - x²(φ, φ)_∇/2)` of `law(h + xφ)` with respect to `law(h)`
(`map_addFun_eq_withDensity`): on `{|(g, φ)_∇| ≤ K}` it is `≥ exp(-xK - x²(φ,φ)_∇/2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

omit [IsProbabilityMeasure P] in
/-- `P[h + xφ ∈ B] ≥ e^{-xK - x²(φ,φ)_∇/2} P[h ∈ B]` for Borel `B ⊆ {|g(cmTest φ)| ≤ K}`, `x ≥ 0` -/
theorem measure_shift_ge (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) {K : ℝ} {B : Set DistC} (hB : MeasurableSet B)
    (hBK : ∀ g ∈ B, |g (cmTest φ)| ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (-(x * K) - x ^ 2 * gradEnergy φ / 2)) * P (h ⁻¹' B) ≤
      P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' B) := by
  have hψ : Real.circleAverage (testCont (x • φ)) 0 1 = 0 := by
    rw [circleAverage_testCont_smul, hφ, mul_zero]
  have hmeas : Measurable fun ω => addFun (h ω) (testCont (x • φ)) :=
    (measurable_addFun_left _).comp hh.1.measurable
  have hd := map_addFun_eq_withDensity hh hψ
  have h1 : P (h ⁻¹' B) = (P.map h) B := (Measure.map_apply hh.1.measurable hB).symm
  have h2 : P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' B) =
      (P.map fun ω => addFun (h ω) (testCont (x • φ))) B :=
    (Measure.map_apply hmeas hB).symm
  rw [h2, hd, withDensity_apply _ hB, h1]
  calc ENNReal.ofReal (Real.exp (-(x * K) - x ^ 2 * gradEnergy φ / 2)) * (P.map h) B
      = ∫⁻ g in B, ENNReal.ofReal (Real.exp (-(x * K) - x ^ 2 * gradEnergy φ / 2)) ∂(P.map h) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ _ := by
        refine setLIntegral_mono' hB fun g hg => ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h3 : g (cmTest0 (x • φ)).1 = x * g (cmTest φ) := by
          show g (cmTest (x • φ)) = _
          rw [cmTest_smul_testC, map_smul, smul_eq_mul]
        have h4 : -(x * K) ≤ x * g (cmTest φ) := by
          have := mul_le_mul_of_nonneg_left (abs_le.1 (hBK g hg)).1 hx
          linarith
        show _ ≤ g (cmTest0 (x • φ)).1 - gradEnergy ⇑(x • φ) / 2
        rw [h3, gradEnergy_smul]
        linarith

/-- the product-measure form: `X` uniform on `[0, R]` (Lebesgue measure on `[0,R]`), independent of `h` -/
theorem prod_measure_shift_ge (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) {K : ℝ} {B : Set DistC} (hB : MeasurableSet B)
    (hBK : ∀ g ∈ B, |g (cmTest φ)| ≤ K) {R : ℝ} (_hR : 0 ≤ R) (hK : 0 ≤ K) :
    ENNReal.ofReal R * (ENNReal.ofReal (Real.exp (-(R * K) - R ^ 2 * gradEnergy φ / 2)) * P (h ⁻¹' B)) ≤
      (P.prod (volume.restrict (Icc (0 : ℝ) R))) {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∈ B} := by
  have hS : MeasurableSet {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∈ B} :=
    ((measurable_shiftBy φ).comp ((hh.1.measurable.comp measurable_fst).prodMk measurable_snd)) hB
  rw [Measure.prod_apply_symm hS]
  have hpt : ∀ x ∈ Icc (0 : ℝ) R,
      ENNReal.ofReal (Real.exp (-(R * K) - R ^ 2 * gradEnergy φ / 2)) * P (h ⁻¹' B) ≤
      P ((fun ω => (ω, x)) ⁻¹' {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∈ B}) := by
    intro x hx
    refine le_trans (mul_le_mul' ?_ le_rfl) (measure_shift_ge hh hφ hB hBK hx.1)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have e1 : x * K ≤ R * K := mul_le_mul_of_nonneg_right hx.2 hK
    have e2 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
    have e3 := mul_le_mul_of_nonneg_right e2 (gradEnergy_nonneg φ)
    linarith
  calc ENNReal.ofReal R * (ENNReal.ofReal (Real.exp (-(R * K) - R ^ 2 * gradEnergy φ / 2)) * P (h ⁻¹' B))
      = ∫⁻ _x in Icc (0 : ℝ) R, ENNReal.ofReal (Real.exp (-(R * K) - R ^ 2 * gradEnergy φ / 2)) *
          P (h ⁻¹' B) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm]
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc hpt

end LQGBallBdyDim
