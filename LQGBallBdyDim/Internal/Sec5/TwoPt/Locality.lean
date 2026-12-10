import LQGBallBdyDim.Internal.Sec5.ShiftModes
import LQGBallBdyDim.Internal.Sec5.Lemma55RN
import LQGBallBdyDim.Internal.Sec4.Sec42.Locality
import LQGBallBdyDim.Internal.Sec2.Thm29.Invariance

/-!
# §5.2: a.e. invariance of annulus events under a Cameron-Martin shift supported away from the annulus

Gwynne, arXiv:1909.08588, proof of Lemma 5.13 ("the event ... is a.s. determined by `h|_{A}`", `source/paper.txt`
L2672-L2700), audit S3-09, S3-10, S3-12.

Deterministic locality of the events `E^n_m(z)` is not available (they are only a.s. events of
`σ(centerAt (h)|_V)`).  We use instead the Cameron-Martin absolute continuity of the law of `h + ψ_x` with respect to
that of `h`: if `ψ_x` vanishes on the annulus `V` and on the centering circle, then a.s. in `(ω, x)` the event
`E` holds for `h ω + ψ_x` iff it holds for `h ω` (`ae_prod_shift_iff`).  The family `ψ_x` is arbitrary
(measurable family of test functions), so the same lemma serves the two-parameter shift `x₁φ_{z,1} + x₂φ_{w,m+2}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]

/-- a.s. in `(ω, x)`, `h ω + ψ_x` stays in a Borel set which `h` a.s. lies in -/
theorem ae_prod_addFun_mem (hh : IsNormalizedWPGFF h P) (ψ : X → TestC)
    (hψm : Measurable fun x => testCont (ψ x)) (hψ0 : ∀ x, Real.circleAverage (testCont (ψ x)) 0 1 = 0)
    {G : Set DistC} (hG : MeasurableSet G) (hhG : ∀ᵐ ω ∂P, h ω ∈ G) :
    ∀ᵐ q ∂(P.prod ν), addFun (h q.1) (testCont (ψ q.2)) ∈ G := by
  have hmeas : Measurable fun q : Ω × X => addFun (h q.1) (testCont (ψ q.2)) :=
    measurable_addFun.comp ((hh.1.measurable.comp measurable_fst).prodMk (hψm.comp measurable_snd))
  have hS : MeasurableSet {q : Ω × X | addFun (h q.1) (testCont (ψ q.2)) ∉ G} := (hmeas hG).compl
  rw [ae_iff]
  show (P.prod ν) {q : Ω × X | ¬ addFun (h q.1) (testCont (ψ q.2)) ∈ G} = 0
  rw [Measure.prod_apply_symm hS]
  have h0 : ∀ x : X, P {ω | ¬ addFun (h ω) (testCont (ψ x)) ∈ G} = 0 := by
    intro x
    have hm1 : Measurable fun ω => addFun (h ω) (testCont (ψ x)) :=
      (measurable_addFun_left _).comp hh.1.measurable
    have hac := map_addFun_absolutelyContinuous hh (hψ0 x)
    have hμ : (P.map h) Gᶜ = 0 := by
      rw [Measure.map_apply hh.1.measurable hG.compl]
      exact (ae_iff.1 hhG)
    have hν' : (P.map fun ω => addFun (h ω) (testCont (ψ x))) Gᶜ = 0 := hac hμ
    rw [Measure.map_apply hm1 hG.compl] at hν'
    exact hν'
  have h1 : ∀ x : X, P ((fun ω => (ω, x)) ⁻¹' {q : Ω × X | ¬ addFun (h q.1) (testCont (ψ q.2)) ∈ G}) = 0 :=
    h0
  simp only [h1, lintegral_zero]

/-- the centred restriction to `V` of `f + g` agrees with that of `f` when `g` vanishes on `V` and on the
centring circle and the circle average of `f` is regular -/
theorem restrict_centerAt_addFun {f : DistC} {z : ℂ} {r : ℝ} (hr : 0 < r) (hf : CircReg f z r)
    (V : TopologicalSpace.Opens ℂ) {g : C(ℂ, ℝ)} (hgV : ∀ u ∈ (V : Set ℂ), g u = 0)
    (hgC : ∀ u ∈ sphere z r, g u = 0) :
    restrictTo V (centerAt r z (addFun f g)) = restrictTo V (centerAt r z f) := by
  have hav : circleAvg (addFun f g) r z = circleAvg f r z := by
    rw [circleAvg_addFun hf, circleAverage_eq_zero_of_vanish g hr.le hgC, add_zero]
  have e : centerAt r z (addFun f g) = addFun (addFun f (ContinuousMap.const ℂ (-circleAvg f r z))) g := by
    unfold centerAt addConst
    rw [hav]
    show f + ofCont g + ofCont (ContinuousMap.const ℂ (-circleAvg f r z)) =
      f + ofCont (ContinuousMap.const ℂ (-circleAvg f r z)) + ofCont g
    abel
  rw [e]
  exact restrictTo_addFun_of_zero V _ g hgV

/-- **a.e. invariance of a local event under the shift**: if `E` is a.s. an event of `σ(centerAt_r(h)|_V)`
(and Borel on a full-measure Borel set `G`), and every `ψ_x` vanishes on `V` and on `∂B_r(z)`, then a.s. in
`(ω, x)`, `E` holds for `h ω + ψ_x` iff it holds for `h ω`. -/
theorem ae_prod_shift_iff (hh : IsNormalizedWPGFF h P) (ψ : X → TestC)
    (hψm : Measurable fun x => testCont (ψ x)) (hψ0 : ∀ x, Real.circleAverage (testCont (ψ x)) 0 1 = 0)
    {E G B : Set DistC} (hG : MeasurableSet G) (hGa : ∀ᵐ ω ∂P, h ω ∈ G) (hB : MeasurableSet B)
    (hEB : ∀ g ∈ G, g ∈ E ↔ g ∈ B) {z : ℂ} {r : ℝ} (hr : 0 < r) (V : TopologicalSpace.Opens ℂ)
    (hloc : AEEventIn P (fieldSigma (fun ω => centerAt r z (h ω)) V) (h ⁻¹' E))
    (hV : ∀ x, ∀ u ∈ (V : Set ℂ), testCont (ψ x) u = 0) (hC : ∀ x, ∀ u ∈ sphere z r, testCont (ψ x) u = 0) :
    ∀ᵐ q ∂(P.prod ν), (addFun (h q.1) (testCont (ψ q.2)) ∈ E ↔ h q.1 ∈ E) := by
  obtain ⟨F, hF, hEF⟩ := hloc
  obtain ⟨S, hS, hSF⟩ := MeasurableSpace.measurableSet_comap.1 hF
  set T : DistC → DistOn V := fun g => restrictTo V (centerAt r z g) with hTdef
  have hT : Measurable T := (measurable_restrictTo V).comp (measurable_centerAt r z)
  set N : Set DistC := symmDiff B (T ⁻¹' S) with hN
  have hNm : MeasurableSet N := hB.symmDiff (hT hS)
  have hnull : ∀ᵐ ω ∂P, h ω ∈ Nᶜ := by
    filter_upwards [hEF, hGa] with ω h1 h2
    have h3 : (h ω ∈ E) = (ω ∈ F) := h1
    have h4 : ω ∈ F ↔ T (h ω) ∈ S := by rw [← hSF]; rfl
    have h5 : h ω ∈ B ↔ ω ∈ F := ((hEB _ h2).symm).trans (iff_of_eq h3)
    intro hmem
    simp only [hN, mem_symmDiff] at hmem
    tauto
  have hGN : MeasurableSet (G ∩ Nᶜ) := hG.inter hNm.compl
  have hae1 : ∀ᵐ ω ∂P, h ω ∈ G ∩ Nᶜ := by
    filter_upwards [hGa, hnull] with ω h1 h2 using ⟨h1, h2⟩
  have hae2 := ae_prod_addFun_mem (ν := ν) hh ψ hψm hψ0 hGN hae1
  have hae3 : ∀ᵐ q ∂(P.prod ν), h q.1 ∈ G ∩ Nᶜ := Measure.quasiMeasurePreserving_fst.ae hae1
  have hreg : ∀ᵐ q ∂(P.prod ν), CircReg (h q.1) z r :=
    Measure.quasiMeasurePreserving_fst.ae (ae_circReg hh.1 z hr)
  filter_upwards [hae2, hae3, hreg] with q h2 h3 h4
  have hT' : T (addFun (h q.1) (testCont (ψ q.2))) = T (h q.1) :=
    restrict_centerAt_addFun hr h4 V (hV q.2) (hC q.2)
  have e1 : addFun (h q.1) (testCont (ψ q.2)) ∈ E ↔ addFun (h q.1) (testCont (ψ q.2)) ∈ B :=
    hEB _ h2.1
  have e2 : h q.1 ∈ E ↔ h q.1 ∈ B := hEB _ h3.1
  have n2 := h2.2
  have n3 := h3.2
  simp only [hN, mem_compl_iff, mem_symmDiff, mem_preimage, not_or, not_and, not_not] at n2 n3
  rw [hT'] at n2
  rw [e1, e2]
  have a1 : addFun (h q.1) (testCont (ψ q.2)) ∈ B ↔ T (h q.1) ∈ S := ⟨n2.1, n2.2⟩
  have a2 : h q.1 ∈ B ↔ T (h q.1) ∈ S := ⟨n3.1, n3.2⟩
  rw [a1, a2]

end LQGBallBdyDim
