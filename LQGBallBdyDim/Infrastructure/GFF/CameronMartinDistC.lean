import LQGMetric.Papers.GM.S1.FieldAux

/-!
# Whole-plane Cameron–Martin on `𝒟'(ℂ)` for the normalized GFF (Lemma A.2, normalized form)

Gwynne, arXiv:1909.08588, Lemma A.2 (after [MS17, Prop. 2.9]), restricted to the shifts used in
the paper: `f = φ` a smooth compactly supported test function (`TestC`) whose classical circle
average over `∂𝔻` vanishes (this holds in particular when `φ` vanishes on `∂𝔻`, see
`circleAverage_testCont_eq_zero_of_sphere`).

For a normalized whole-plane GFF `h` (`IsNormalizedWPGFF`, i.e. `h_1(0) = 0`) the laws on `𝒟'(ℂ)`
(cylinder σ-algebra) of `h` and `h + φ` satisfy

* `map_addFun_eq_withDensity`: `law(h + φ) = exp((h, φ)_∇ - (φ, φ)_∇ / 2) · law(h)`, with
  `(h, φ)_∇ = ⟨h, -Δφ/(2π)⟩` (`cmDensityC`);
* `map_eq_withDensity_inv`: `law(h) = exp(-⟨g, ρ_φ⟩ + (φ, φ)_∇ / 2) · law(h + φ)` (`cmDensityInvC`;
  in the notation of the paper `-(h + φ, φ)_∇ + (φ, φ)_∇ / 2`);
* mutual absolute continuity and the Radon–Nikodym derivatives.

Route: the base `lawPair0_addFun_eq_withDensity` on mean-zero pairings, transferred to the
normalized fields through a `sigma0`-measurable reconstruction map (as in the base
`GM.measure_addFun_preimage_eq_zero`, which is the null-set form of this statement).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

open LQGMetric

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A test function vanishing on `∂𝔻` has zero circle average over `∂𝔻`. -/
theorem circleAverage_testCont_eq_zero_of_sphere {φ : TestC}
    (hφ : ∀ x ∈ Metric.sphere (0 : ℂ) 1, φ x = 0) :
    Real.circleAverage (testCont φ) 0 1 = 0 := by
  rw [Real.circleAverage_congr_sphere (f₂ := fun _ => (0 : ℝ)) fun x hx => by
    show φ x = 0
    exact hφ x (by simpa [abs_one] using hx)]
  simp [Real.circleAverage]

/-- The Cameron–Martin density as a function of the field:
`g ↦ exp(⟨g, -Δφ/(2π)⟩ - (φ, φ)_∇ / 2)`. -/
def cmDensityC (φ : TestC) (g : DistC) : ℝ :=
  Real.exp (g (cmTest0 φ).1 - gradEnergy φ / 2)

/-- The reverse density `g ↦ exp(-⟨g, -Δφ/(2π)⟩ + (φ, φ)_∇ / 2)`. -/
def cmDensityInvC (φ : TestC) (g : DistC) : ℝ :=
  Real.exp (-(g (cmTest0 φ).1) + gradEnergy φ / 2)

theorem cmDensityC_eq (φ : TestC) (g : DistC) :
    cmDensityC φ g = cmDensity φ (pair0 g) := rfl

theorem cmDensityC_pos (φ : TestC) (g : DistC) : 0 < cmDensityC φ g := Real.exp_pos _

theorem cmDensityInvC_pos (φ : TestC) (g : DistC) : 0 < cmDensityInvC φ g := Real.exp_pos _

theorem cmDensityC_mul_cmDensityInvC (φ : TestC) (g : DistC) :
    cmDensityC φ g * cmDensityInvC φ g = 1 := by
  rw [cmDensityC, cmDensityInvC, ← Real.exp_add]
  simp

theorem measurable_cmDensityC (φ : TestC) : Measurable (cmDensityC φ) :=
  Real.measurable_exp.comp ((measurable_evalDist _).sub_const _)

theorem measurable_cmDensityInvC (φ : TestC) : Measurable (cmDensityInvC φ) :=
  Real.measurable_exp.comp ((measurable_evalDist _).neg.add_const _)

/-- **Lemma A.2 (normalized form), first display.** -/
theorem map_addFun_eq_withDensity {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    P.map (fun ω => addFun (h ω) (testCont φ)) =
      (P.map h).withDensity fun g => ENNReal.ofReal (cmDensityC φ g) := by
  obtain ⟨F, hF, hfix⟩ := GM.exists_sigma0_fix (measurable_circleAvg_left 1 0)
  have hfh : ∀ᵐ ω ∂P, F (h ω) = h ω := by
    filter_upwards [CircleAvg.ae_circleAvg_addConst_one_zero hh.1, hh.2] with ω h1 h2
    exact hfix _ h1 h2
  have hfh' : ∀ᵐ ω ∂P, F (addFun (h ω) (testCont φ)) = addFun (h ω) (testCont φ) := by
    filter_upwards [GM.ae_circleAvg_addFun hh.1 (testCont φ), hh.2] with ω h1 h2
    have h0' := h1 0
    rw [GM.addConst_zero_eq, h2, hφ] at h0'
    refine hfix _ (fun c => ?_) (by rw [h0']; ring)
    rw [h1 c, h2, hφ, h0']; ring
  have hX : Measurable fun ω => pair0 (h ω) := measurable_pair0_comp hh.1
  have hY := measurable_pair0_addFun hh.1 φ
  have hYm : Measurable fun ω => addFun (h ω) (testCont φ) :=
    (measurable_addFun_left _).comp hh.1.measurable
  have hD : Measurable fun g => ENNReal.ofReal (cmDensityC φ g) :=
    ENNReal.measurable_ofReal.comp (measurable_cmDensityC φ)
  ext S hS
  obtain ⟨T, hT, hTS⟩ := hF hS
  have e : ∀ Z : Ω → DistC, (fun ω => F (Z ω)) ⁻¹' S = (fun ω => pair0 (Z ω)) ⁻¹' T := by
    intro Z
    ext ω
    have := congrArg (fun S : Set DistC => Z ω ∈ S) hTS
    simp only [mem_preimage] at this ⊢
    exact (Iff.of_eq this).symm
  have step1 : P ((fun ω => addFun (h ω) (testCont φ)) ⁻¹' S) =
      lawPair0 (fun ω => addFun (h ω) (testCont φ)) P T := by
    rw [lawPair0, Measure.map_apply hY hT, ← e]
    exact (measure_congr (hfh'.mono fun ω hω => by simp only [mem_preimage, hω])).symm
  have hset : (fun ω => pair0 (h ω)) ⁻¹' T =ᵐ[P] h ⁻¹' S := by
    rw [← e]
    exact Filter.eventuallyEqSet_iff.2 (hfh.mono fun ω hω => by simp only [mem_preimage, hω])
  rw [Measure.map_apply hYm hS, step1, lawPair0_addFun_eq_withDensity hh.1,
    withDensity_apply _ hT, withDensity_apply _ hS, lawPair0,
    setLIntegral_map hT (f := fun ξ => ENNReal.ofReal (cmDensity φ ξ))
      (ENNReal.measurable_ofReal.comp (measurable_cmDensity φ)) hX,
    setLIntegral_map hS hD hh.1.measurable]
  exact setLIntegral_congr hset

/-- **Lemma A.2 (normalized form), second display.** The law of `h` has density
`exp(-⟨g, ρ_φ⟩ + (φ, φ)_∇ / 2)` with respect to the law of `h + φ` (here `g` is the sample of
`h + φ`). -/
theorem map_eq_withDensity_inv {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    P.map h = (P.map fun ω => addFun (h ω) (testCont φ)).withDensity
      fun g => ENNReal.ofReal (cmDensityInvC φ g) := by
  rw [map_addFun_eq_withDensity hh hφ, ← withDensity_mul _
    (f := fun g => ENNReal.ofReal (cmDensityC φ g))
    (g := fun g => ENNReal.ofReal (cmDensityInvC φ g))
    (ENNReal.measurable_ofReal.comp (measurable_cmDensityC φ))
    (ENNReal.measurable_ofReal.comp (measurable_cmDensityInvC φ))]
  have : ((fun g => ENNReal.ofReal (cmDensityC φ g)) * fun g => ENNReal.ofReal (cmDensityInvC φ g)) =
      fun _ => 1 := by
    funext g
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (cmDensityC_pos φ g).le, cmDensityC_mul_cmDensityInvC,
      ENNReal.ofReal_one]
  rw [this]
  exact (withDensity_one (μ := P.map h)).symm

theorem map_addFun_absolutelyContinuous {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    P.map (fun ω => addFun (h ω) (testCont φ)) ≪ P.map h := by
  rw [map_addFun_eq_withDensity hh hφ]
  exact withDensity_absolutelyContinuous _ _

theorem map_absolutelyContinuous_addFun {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    P.map h ≪ P.map fun ω => addFun (h ω) (testCont φ) := by
  conv_lhs => rw [map_eq_withDensity_inv hh hφ]
  exact withDensity_absolutelyContinuous _ _

/-- Radon–Nikodym derivative of the law of `h + φ` with respect to the law of `h`. -/
theorem rnDeriv_map_addFun [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    (P.map fun ω => addFun (h ω) (testCont φ)).rnDeriv (P.map h) =ᵐ[P.map h]
      fun g => ENNReal.ofReal (cmDensityC φ g) := by
  have : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.1.measurable.aemeasurable).2 ‹_›
  conv_lhs => rw [map_addFun_eq_withDensity hh hφ]
  exact Measure.rnDeriv_withDensity _ (ENNReal.measurable_ofReal.comp (measurable_cmDensityC φ))

/-- Radon–Nikodym derivative of the law of `h` with respect to the law of `h + φ`. -/
theorem rnDeriv_map_addFun_inv [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0) :
    (P.map h).rnDeriv (P.map fun ω => addFun (h ω) (testCont φ)) =ᵐ[
        P.map fun ω => addFun (h ω) (testCont φ)]
      fun g => ENNReal.ofReal (cmDensityInvC φ g) := by
  have : IsProbabilityMeasure (P.map fun ω => addFun (h ω) (testCont φ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (((measurable_addFun_left _).comp hh.1.measurable).aemeasurable)).2 ‹_›
  conv_lhs => rw [map_eq_withDensity_inv hh hφ]
  exact Measure.rnDeriv_withDensity _ (ENNReal.measurable_ofReal.comp (measurable_cmDensityInvC φ))

end LQGBallBdyDim
