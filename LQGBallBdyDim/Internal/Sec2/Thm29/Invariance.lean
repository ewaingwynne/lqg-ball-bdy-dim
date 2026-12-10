import LQGBallBdyDim.Internal.Sec2.Prop22

/-!
# `F`-invariance under the random shift `h + Xφ`

Gwynne, arXiv:1909.08588, proof of Proposition 2.10 (paper.txt:L1073-L1099), S1-31 (ii), S1-32, S1-35.

If an event `{h ∈ A}` is almost surely determined by `h|_{ℂ∖U}` (`AEEventIn … (fieldSigmaClosed h Uᶜ)`) and the
test function `φ` vanishes outside a disc `B_{r/2}(0)` with `B_r(0) ⊆ U`, then `h + xφ ∈ A ↔ h ∈ A` for
`P ⊗ Leb|_{[0,1]}`-almost every `(ω, x)` (`shift_inv_ae`).  The proof writes the event as a preimage of a
measurable set under `restrictTo W` (`W` a thin neighbourhood of `ℂ∖U`), notes that `restrictTo W` does not see
`xφ` (`restrictTo_addFun_of_zero`), and uses Lemma A.2 (`map_randomShift_absolutelyContinuous`).

* `exists_bump_phi_supp`: the bump `φ` of `exists_bump_phi`, now with support control.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem exists_bump_phi_supp {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ φ : TestC, (∀ w, 0 ≤ testCont φ w) ∧ (∀ w, testCont φ w ≤ 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ ρ → testCont φ w = 1) ∧ (∀ w : ℂ, 2 * ρ ≤ ‖w‖ → testCont φ w = 0) := by
  let b : ContDiffBump (0 : ℂ) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  refine ⟨⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩, fun w => b.nonneg, fun w => b.le_one,
    fun w hw => b.one_of_mem_closedBall (by simpa using hw), fun w hw => ?_⟩
  exact b.zero_of_le_dist (by simpa [dist_zero_right] using hw)

theorem restrictTo_addFun_of_zero (W : TopologicalSpace.Opens ℂ) (g : DistC) (f : C(ℂ, ℝ))
    (hf : ∀ w ∈ (W : Set ℂ), f w = 0) : restrictTo W (addFun g f) = restrictTo W g := by
  ext ψ
  have h1 : ofCont f (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := ⊤) ψ) = 0 := by
    rw [ofCont_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [TestFunction.monoCLM_apply, Pi.zero_apply]
    by_cases hx : x ∈ (W : Set ℂ)
    · simp [hf x hx]
    · have : ψ x = 0 := ψ.zero_on_compl hx
      simp [this]
  show (g + ofCont f) (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := ⊤) ψ) =
    g (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := ⊤) ψ)
  rw [add_apply, h1, add_zero]

theorem shift_inv_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {U : Set ℂ} {r : ℝ} (hr : 0 < r) (hrU : Metric.ball (0 : ℂ) r ⊆ U)
    {φ : TestC} (hφ0 : ∀ w : ℂ, r / 2 ≤ ‖w‖ → testCont φ w = 0)
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {A : Set DistC} (hA : MeasurableSet A)
    (hAE : Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' A)) :
    ∀ᵐ p ∂(P.prod unitIccMeasure), (randomShift h φ p ∈ A ↔ h p.1 ∈ A) := by
  obtain ⟨G, hG, hAG⟩ := hAE
  set W : TopologicalSpace.Opens ℂ := Blueprint.nbhdO (r / 4) Uᶜ with hW
  have hG1 : MeasurableSet[Blueprint.fieldSigma h W] G := by
    unfold Blueprint.fieldSigmaClosed at hG
    rw [MeasurableSpace.measurableSet_iInf] at hG
    have := hG (r / 4)
    rw [MeasurableSpace.measurableSet_iInf] at this
    exact this (by linarith)
  obtain ⟨B, hB, hBG⟩ := MeasurableSpace.measurableSet_comap.1 hG1
  set B' : Set DistC := restrictTo W ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := measurable_restrictTo W hB
  have hGB' : G = h ⁻¹' B' := by rw [← hBG]; rfl
  set A' : Set DistC := symmDiff A B' with hA'
  have hA'm : MeasurableSet A' := hA.symmDiff hB'm
  have h0 : P (h ⁻¹' A') = 0 := by
    have : h ⁻¹' A' = symmDiff (h ⁻¹' A) G := by
      rw [hGB', hA']; exact Set.preimage_symmDiff A B'
    rw [this]
    exact measure_symmDiff_eq_zero_iff.2 hAG
  have hmeas : Measurable (randomShift h φ) := measurable_randomShift hh.1.measurable φ
  have h1 : (P.prod unitIccMeasure) (randomShift h φ ⁻¹' A') = 0 := by
    have := isProbabilityMeasure_unitIccMeasure
    have hac := map_randomShift_absolutelyContinuous hh hφ
    have := hac (s := A') (by rw [Measure.map_apply hh.1.measurable hA'm]; exact h0)
    rwa [Measure.map_apply hmeas hA'm] at this
  have h2 : (P.prod unitIccMeasure) ((fun p : Ω × ℝ => h p.1) ⁻¹' A') = 0 := by
    have := isProbabilityMeasure_unitIccMeasure
    have e : (fun p : Ω × ℝ => h p.1) ⁻¹' A' = (h ⁻¹' A') ×ˢ (univ : Set ℝ) := by
      ext p; simp
    rw [e, Measure.prod_prod, h0, zero_mul]
  have hrest : ∀ p : Ω × ℝ, restrictTo W (randomShift h φ p) = restrictTo W (h p.1) := by
    intro p
    unfold randomShift
    refine restrictTo_addFun_of_zero W _ _ fun w hw => ?_
    obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.1 hw
    have hu' : r ≤ ‖u‖ := by
      by_contra hlt
      exact hu (hrU (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    have hdist : ‖w - u‖ < r / 4 := by rw [← dist_eq_norm]; exact hwu
    have : r / 2 ≤ ‖w‖ := by
      have := norm_sub_norm_le u w
      rw [norm_sub_rev] at this
      linarith
    have e : testCont (p.2 • φ) w = p.2 * testCont φ w := rfl
    rw [e, hφ0 w this, mul_zero]
  have hnot1 : ∀ᵐ p ∂(P.prod unitIccMeasure), p ∉ randomShift h φ ⁻¹' A' := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h1
  have hnot2 : ∀ᵐ p ∂(P.prod unitIccMeasure), p ∉ (fun p : Ω × ℝ => h p.1) ⁻¹' A' := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using h2
  filter_upwards [hnot1, hnot2] with p hp1 hp2
  have e1 : randomShift h φ p ∈ A ↔ randomShift h φ p ∈ B' := by
    simp only [mem_preimage, hA', mem_symmDiff] at hp1; tauto
  have e2 : h p.1 ∈ A ↔ h p.1 ∈ B' := by
    simp only [mem_preimage, hA', mem_symmDiff] at hp2; tauto
  have e3 : randomShift h φ p ∈ B' ↔ h p.1 ∈ B' := by
    simp only [hB', mem_preimage, hrest p]
  rw [e1, e2, e3]
end LQGBallBdyDim

end
