import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48InMetric
import LQGBallBdyDim.Internal.Sec4.Sec42.AeSigma

/-!
# Proposition 4.8: item d of `E^{in}` is local on `A_{ε_j,6ε_j}(z)`

Gwynne, arXiv:1909.08588, proof of Proposition 4.8.  `σ((h - h_{ε_j}(z))|_{A_{ε_j,6ε_j}})` is contained in the
a.s. completion of `inSig = σ((h - h_{6ε_j}(z))|_{A_{ε_j,6ε_j}})` (the circle average at the boundary radius
`ε_j` is a.s. a function of the field in the open annulus, `exists_measurable_circleAvg_closed`), so the
conditional expectation in `EinD` is an a.s. function of `inSig`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- change of centring with the circle `∂B_a(z)` allowed on the boundary of the annulus `A_{s,t}(z)` -/
theorem fieldSigma_centre_le_cl {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ) {a b s t : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hst : s < t) (hsa : s ≤ a) (hat : a ≤ t)
    (V₁ V₂ : TopologicalSpace.Opens ℂ) (h12 : V₁ ≤ V₂) (hann : annulus z s t ≤ V₂) :
    fieldSigma (fun ω => centerAt a z (h ω)) V₁ ≤
      aeSigma P (fieldSigma (fun ω => centerAt b z (h ω)) V₂) := by
  have hg2 : IsWholePlaneGFF (fun ω => centerAt b z (h ω)) P := isWholePlaneGFF_centerAt hh z b
  obtain ⟨Fc, hFc, eFc⟩ := exists_measurable_circleAvg_closed hg2 z hs hst
    (r := a) ⟨hsa, hat⟩
  have hann' : fieldSigma (fun ω => centerAt b z (h ω)) (annulus z s t) ≤
      fieldSigma (fun ω => centerAt b z (h ω)) V₂ := GM.fieldSigma_mono _ hann
  have hFc' : Measurable[fieldSigma (fun ω => centerAt b z (h ω)) V₂] Fc := hFc.mono hann' le_rfl
  suffices hm : Measurable[aeSigma P (fieldSigma (fun ω => centerAt b z (h ω)) V₂)]
      fun ω => restrictTo V₁ (centerAt a z (h ω)) from hm.comap_le
  refine (@measurable_distOn_iff V₁ Ω (aeSigma P (fieldSigma (fun ω => centerAt b z (h ω)) V₂)) _).2
    fun φ => ?_
  set φt : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V₁) (Ω₂ := ⊤) φ with hφt
  have hc : Measurable[aeSigma P (fieldSigma (fun ω => centerAt b z (h ω)) V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt b z (h ω)))) φ :=
    (measurable_aeSigma (g := fun ω => (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt b z (h ω)))) φ)
      ((measurable_distOn_apply φ).comp ((GM.measurable_distRes V₁ V₂).comp
        (comap_measurable (fun ω => restrictTo V₂ (centerAt b z (h ω)))))) Filter.EventuallyEq.rfl)
  have hF : Measurable[aeSigma P (fieldSigma (fun ω => centerAt b z (h ω)) V₂)] Fc :=
    measurable_aeSigma hFc' Filter.EventuallyEq.rfl
  have hfin : Measurable[aeSigma P (fieldSigma (fun ω => centerAt b z (h ω)) V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt b z (h ω)))) φ + (-Fc ω) * ∫ x, φt x :=
    hc.add (hF.neg.mul_const _)
  refine measurable_aeSigma_of_ae_eq hfin ?_
  have h1 := ae_circleAvg_centerAt hh z b ha
  filter_upwards [eFc, h1] with ω h2 h3
  have e1 : restrictTo V₁ (centerAt a z (h ω)) φ = centerAt a z (h ω) φt := rfl
  have e2 : (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt b z (h ω)))) φ = centerAt b z (h ω) φt := by
    rw [GM.distRes_restrictTo h12]; rfl
  rw [e1, e2, centerAt_apply, centerAt_apply, ← h2, h3]
  ring


omit [MeasurableSpace Ω] in
theorem comap_innerAnnSigma_eq (h : Ω → DistC) (z : ℂ) (j : ℕ) :
    MeasurableSpace.comap h (innerAnnSigma z j) =
      fieldSigma (fun ω => centerAt (epsJ j) z (h ω)) (annulus z (epsJ j) (6 * epsJ j)) := by
  unfold innerAnnSigma fieldSigma
  rw [MeasurableSpace.comap_comp]; rfl

variable (p : EvPar)

theorem aeEventIn_EinD_in {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (z : ℂ)
    (j : ℕ) : AEEventIn P (inSig h z j) (h ⁻¹' EinD p μ z j) := by
  have hle : MeasurableSpace.comap h (innerAnnSigma z j) ≤ aeSigma P (inSig h z j) := by
    rw [comap_innerAnnSigma_eq]
    exact fieldSigma_centre_le_cl hh z (epsJ_pos j) (epsJ_pos j) (epsJ_lt_six j) le_rfl
      (epsJ_lt_six j).le (inV z j) (inV z j) le_rfl le_rfl
  have hS : MeasurableSet[innerAnnSigma z j] {f : DistC | (7 / 8 : ℝ) ≤
      (μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | innerAnnSigma z j]) f} :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  have hm : MeasurableSet[MeasurableSpace.comap h (innerAnnSigma z j)] (h ⁻¹' EinD p μ z j) :=
    ⟨_, hS, rfl⟩
  exact aeEventIn_of_le_aeSigma hle ⟨h ⁻¹' EinD p μ z j, hm, Filter.EventuallyEq.rfl⟩

end LQGBallBdyDim
