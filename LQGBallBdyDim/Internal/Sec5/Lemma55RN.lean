import LQGBallBdyDim.Internal.Sec5.Basic
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinDistC
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinRandomShift
import LQGBallBdyDim.Internal.Sec2.Prop22

/-!
# Lemma 5.5, the Radon-Nikodym step

Gwynne, arXiv:1909.08588, proof of Lemma 5.5 (`source/paper.txt` L2500-L2520), audit S3-06.

Let `h` be a normalized whole-plane GFF, `φ` a test function vanishing on `∂𝔻`, `x ≥ 0` and `B` a Borel set of
fields on which `|(g, φ)_∇| = |g(cmTest φ)| ≤ K`.  The Radon-Nikodym derivative of the law of `h` with respect to the law
of `h̃ = h + xφ` is `M_x = exp(-x(h̃, φ)_∇ + x²(φ, φ)_∇/2) ≥ e^{-xK}` on `B` (only this lower bound is needed in Lemma 5.5),
hence

* `measure_shift_le` : `P[h + xφ ∈ B] ≤ e^{xK} P[h ∈ B]`;
* `prod_measure_shift_le` : for `X` uniform on `[0, R]` (the product measure `P ⊗ Leb|_{[0,R]}`, total mass `R`),
  `(P ⊗ Leb|_{[0,R]})[h + Xφ ∈ B] ≤ R e^{RK} P[h ∈ B]`;
* `ae_prod_shift_mem` : if `G` is Borel with `h ∈ G` a.s., then `h + Xφ ∈ G` for `P ⊗ Leb`-a.e. `(ω, x)`
  (mutual absolute continuity, Lemma A.2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem cmTest_smul_testC (x : ℝ) (φ : TestC) : cmTest (x • φ : TestC) = x • cmTest φ := by
  ext w
  have h1 : (⇑(x • φ : TestC)) = x • (⇑φ) := rfl
  rw [cmTest_apply]
  show _ = x * cmTest φ w
  rw [cmTest_apply, h1]
  have : Laplacian.laplacian (x • (⇑φ)) w = x • Laplacian.laplacian (⇑φ) w :=
    InnerProductSpace.laplacian_smul x ((contDiff_two_testC φ).contDiffAt)
  rw [this, smul_eq_mul]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

/-- `P[h + xφ ∈ B] ≤ e^{xK} P[h ∈ B]` for Borel `B ⊆ {|g(cmTest φ)| ≤ K}` (the lower bound `M_x ≥ e^{-xK}`) -/
theorem measure_shift_le (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) {K : ℝ} {B : Set DistC} (hB : MeasurableSet B)
    (hBK : ∀ g ∈ B, |g (cmTest φ)| ≤ K) {x : ℝ} (hx : 0 ≤ x) :
    P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' B) ≤
      ENNReal.ofReal (Real.exp (x * K)) * P (h ⁻¹' B) := by
  have hψ : Real.circleAverage (testCont (x • φ)) 0 1 = 0 := by
    rw [circleAverage_testCont_smul, hφ, mul_zero]
  have hmeas : Measurable fun ω => addFun (h ω) (testCont (x • φ)) :=
    (measurable_addFun_left _).comp hh.1.measurable
  have hinv := map_eq_withDensity_inv hh hψ
  set ν : Measure DistC := P.map fun ω => addFun (h ω) (testCont (x • φ)) with hν
  have h1 : P (h ⁻¹' B) = (P.map h) B := (Measure.map_apply hh.1.measurable hB).symm
  have h2 : P ((fun ω => addFun (h ω) (testCont (x • φ))) ⁻¹' B) = ν B :=
    (Measure.map_apply hmeas hB).symm
  have hlow : ENNReal.ofReal (Real.exp (-(x * K))) * ν B ≤ P (h ⁻¹' B) := by
    rw [h1, hinv, withDensity_apply _ hB]
    calc ENNReal.ofReal (Real.exp (-(x * K))) * ν B
        = ∫⁻ g in B, ENNReal.ofReal (Real.exp (-(x * K))) ∂ν := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ g in B, ENNReal.ofReal (cmDensityInvC (x • φ) g) ∂ν := by
          refine setLIntegral_mono' hB fun g hg => ?_
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h3 : g (cmTest0 (x • φ)).1 = x * g (cmTest φ) := by
            show g (cmTest (x • φ)) = _
            rw [cmTest_smul_testC, map_smul, smul_eq_mul]
          have h4 : x * g (cmTest φ) ≤ x * K :=
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hBK g hg)) hx
          have h5 : 0 ≤ gradEnergy (x • φ : TestC) / 2 := by
            have := gradEnergy_nonneg (x • φ : TestC); positivity
          rw [h3]; linarith
  rw [h2]
  have e : ENNReal.ofReal (Real.exp (x * K)) * ENNReal.ofReal (Real.exp (-(x * K))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc ν B = ENNReal.ofReal (Real.exp (x * K)) * (ENNReal.ofReal (Real.exp (-(x * K))) * ν B) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hlow

/-- the product-measure form: `X` uniform on `[0,R]`, independent of `h` -/
theorem prod_measure_shift_le (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) {K : ℝ} {B : Set DistC} (hB : MeasurableSet B)
    (hBK : ∀ g ∈ B, |g (cmTest φ)| ≤ K) {R : ℝ} (hK : 0 ≤ K) :
    (P.prod (volume.restrict (Icc (0 : ℝ) R))) {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∈ B} ≤
      ENNReal.ofReal R * ENNReal.ofReal (Real.exp (R * K)) * P (h ⁻¹' B) := by
  have hS : MeasurableSet {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∈ B} :=
    ((measurable_shiftBy φ).comp ((hh.1.measurable.comp measurable_fst).prodMk measurable_snd)) hB
  rw [Measure.prod_apply_symm hS]
  have hpt : ∀ x ∈ Icc (0 : ℝ) R,
      P ((fun ω => (ω, x)) ⁻¹' {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∈ B}) ≤
        ENNReal.ofReal (Real.exp (R * K)) * P (h ⁻¹' B) := by
    intro x hx
    have := measure_shift_le hh hφ hB hBK hx.1
    refine this.trans (mul_le_mul' ?_ le_rfl)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx.2 hK))
  calc ∫⁻ x, P ((fun ω => (ω, x)) ⁻¹' {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∈ B}) ∂(volume.restrict (Icc (0 : ℝ) R))
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (R * K)) * P (h ⁻¹' B) ∂(volume.restrict (Icc (0 : ℝ) R)) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal R * (ENNReal.ofReal (Real.exp (R * K)) * P (h ⁻¹' B)) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
        ring
    _ = _ := by ring

/-- mutual absolute continuity: a.s. fields stay in a Borel set of fields after the random shift -/
theorem ae_prod_shift_mem (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) {G : Set DistC} (hG : MeasurableSet G)
    (hhG : ∀ᵐ ω ∂P, h ω ∈ G) (R : ℝ) :
    ∀ᵐ q ∂(P.prod (volume.restrict (Icc (0 : ℝ) R))), shiftBy (h q.1) φ q.2 ∈ G := by
  have hS : MeasurableSet {q : Ω × ℝ | shiftBy (h q.1) φ q.2 ∉ G} :=
    (((measurable_shiftBy φ).comp ((hh.1.measurable.comp measurable_fst).prodMk measurable_snd)) hG).compl
  rw [ae_iff]
  show (P.prod (volume.restrict (Icc (0 : ℝ) R))) {q : Ω × ℝ | ¬ shiftBy (h q.1) φ q.2 ∈ G} = 0
  rw [Measure.prod_apply_symm hS]
  have h0 : ∀ x : ℝ, P {ω | ¬ shiftBy (h ω) φ x ∈ G} = 0 := by
    intro x
    have hψ : Real.circleAverage (testCont (x • φ)) 0 1 = 0 := by
      rw [circleAverage_testCont_smul, hφ, mul_zero]
    have hmeas : Measurable fun ω => addFun (h ω) (testCont (x • φ)) :=
      (measurable_addFun_left _).comp hh.1.measurable
    have hac := map_addFun_absolutelyContinuous hh hψ
    have hμ : (P.map h) Gᶜ = 0 := by
      rw [Measure.map_apply hh.1.measurable hG.compl]
      exact (ae_iff.1 hhG)
    have hν : (P.map fun ω => addFun (h ω) (testCont (x • φ))) Gᶜ = 0 := hac hμ
    rw [Measure.map_apply hmeas hG.compl] at hν
    exact hν
  have h1 : ∀ x : ℝ, P ((fun ω => (ω, x)) ⁻¹' {q : Ω × ℝ | ¬ shiftBy (h q.1) φ q.2 ∈ G}) = 0 := h0
  simp only [h1, lintegral_zero]

end LQGBallBdyDim
