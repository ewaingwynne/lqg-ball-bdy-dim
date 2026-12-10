import LQGBallBdyDim.Internal.Sec4.Lemma43Ball
import LQGBallBdyDim.Internal.Sec4.Lemma43Circle

/-!
# §4.2: almost-sure σ-algebras and the change of centring

Gwynne, arXiv:1909.08588, §4.1.3 (4.10) and the proof of Lemma 4.11.

* `aeSigma P 𝒢` is the σ-algebra of sets a.s. equal to a set of `𝒢` (`AEEventIn P 𝒢`).  A map a.s. equal to
  a `𝒢`-measurable map is `aeSigma P 𝒢`-measurable (`measurable_aeSigma`).
* `fieldSigma_centre_le` : the σ-algebra `σ((h - h_a(z))|_{V₁})` is contained in the a.s. completion of
  `σ((h - h_b(z))|_{V₂})` as soon as `V₁ ⊆ V₂` and the circle `∂B_a(z)` lies in the open annulus `A_{s,t}(z) ⊆ V₂`
  (the circle average of `h - h_b(z)` at radius `a` is a.s. determined by the field on the annulus).
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn fieldSigma annulus)

namespace LQGBallBdyDim

variable {Ω : Type} {𝒢 m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {P : Measure Ω}

/-- the σ-algebra of events a.s. equal to an event of `𝒢` -/
def aeSigma (P : Measure Ω) (𝒢 : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' S := @AEEventIn Ω m0 P 𝒢 S
  measurableSet_empty := ⟨∅, @MeasurableSet.empty _ 𝒢, Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro S ⟨F, hF, e⟩
    exact ⟨Fᶜ, @MeasurableSet.compl _ _ 𝒢 hF, e.compl⟩
  measurableSet_iUnion := by
    intro S hS
    have hS' : ∀ i, @AEEventIn Ω m0 P 𝒢 (S i) := hS
    choose F hF e using hS'
    exact ⟨⋃ i, F i, @MeasurableSet.iUnion _ _ 𝒢 _ _ hF, Filter.EventuallyEqSet.countable_iUnion e⟩

theorem measurableSet_aeSigma_iff {S : Set Ω} :
    MeasurableSet[aeSigma P 𝒢] S ↔ AEEventIn P 𝒢 S := Iff.rfl

theorem measurable_aeSigma {β : Type*} [MeasurableSpace β] {f g : Ω → β}
    (hg : Measurable[𝒢] g) (e : f =ᵐ[P] g) : Measurable[aeSigma P 𝒢] f := by
  intro S hS
  refine ⟨g ⁻¹' S, hg hS, ?_⟩
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [e] with ω hω
  simp [hω]

theorem measurable_aeSigma_of_ae_eq {β : Type*} [MeasurableSpace β] {f g : Ω → β}
    (hg : Measurable[aeSigma P 𝒢] g) (e : f =ᵐ[P] g) : Measurable[aeSigma P 𝒢] f := by
  intro S hS
  obtain ⟨F, hF, e'⟩ := hg hS
  refine ⟨F, hF, ?_⟩
  refine Filter.EventuallyEq.trans ?_ e'
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [e] with ω hω
  simp [hω]

theorem le_aeSigma : 𝒢 ≤ aeSigma P 𝒢 := fun S hS =>
  ⟨S, hS, Filter.EventuallyEq.rfl⟩

theorem aeEventIn_of_le_aeSigma (hle : m ≤ aeSigma P 𝒢) {E : Set Ω}
    (hE : AEEventIn P m E) : AEEventIn P 𝒢 E := by
  obtain ⟨F, hF, e⟩ := hE
  obtain ⟨F', hF', e'⟩ := hle _ hF
  exact ⟨F', hF', e.trans e'⟩

theorem aeEventIn_mono (hle : m ≤ 𝒢) {E : Set Ω}
    (hE : AEEventIn P m E) : AEEventIn P 𝒢 E := by
  obtain ⟨F, hF, e⟩ := hE
  exact ⟨F, hle _ hF, e⟩

theorem aeEventIn_inter' {E F : Set Ω} (hE : AEEventIn P m E)
    (hF : AEEventIn P m F) : AEEventIn P m (E ∩ F) := by
  obtain ⟨E', hE', e⟩ := hE
  obtain ⟨F', hF', f⟩ := hF
  exact ⟨E' ∩ F', @MeasurableSet.inter _ m _ _ hE' hF', e.inter f⟩

theorem aeEventIn_univ : AEEventIn P m univ :=
  ⟨univ, @MeasurableSet.univ _ m, Filter.EventuallyEq.rfl⟩

theorem aeEventIn_iInter {ι : Type*} [Countable ι] {E : ι → Set Ω}
    (hE : ∀ i, AEEventIn P m (E i)) : AEEventIn P m (⋂ i, E i) := by
  choose F hF e using hE
  exact ⟨⋂ i, F i, @MeasurableSet.iInter _ _ m _ _ hF, Filter.EventuallyEqSet.countable_iInter e⟩

/-- `MeasurableSet[aeSigma]` of the preimage of a measurable set under a map measurable for `aeSigma` -/
theorem aeEventIn_preimage {β : Type*} [MeasurableSpace β] {f : Ω → β}
    (hf : Measurable[aeSigma P 𝒢] f) {S : Set β} (hS : MeasurableSet S) : AEEventIn P 𝒢 (f ⁻¹' S) :=
  hf hS

/-- **change of centring**: see the module docstring -/
theorem fieldSigma_centre_le {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ) {a b s t : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hsa : s < a) (hat : a < t)
    (V₁ V₂ : TopologicalSpace.Opens ℂ) (h12 : V₁ ≤ V₂) (hann : annulus z s t ≤ V₂) :
    fieldSigma (fun ω => centerAt a z (h ω)) V₁ ≤
      aeSigma P (fieldSigma (fun ω => centerAt b z (h ω)) V₂) := by
  have hg2 : IsWholePlaneGFF (fun ω => centerAt b z (h ω)) P := isWholePlaneGFF_centerAt hh z b
  obtain ⟨Fc, hFc, eFc⟩ := exists_measurable_circleAvg_closed hg2 z hs (hsa.trans hat)
    (r := a) ⟨hsa.le, hat.le⟩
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

/-- **change of centring, raw field**: `σ((h - h_a(z))|_{V₁}) ⊆ σ(h|_{V₂})` (a.s. completed) -/
theorem fieldSigma_centre_le_raw {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ) {a s t : ℝ}
    (hs : 0 < s) (hsa : s < a) (hat : a < t)
    (V₁ V₂ : TopologicalSpace.Opens ℂ) (h12 : V₁ ≤ V₂) (hann : annulus z s t ≤ V₂) :
    fieldSigma (fun ω => centerAt a z (h ω)) V₁ ≤ aeSigma P (fieldSigma h V₂) := by
  obtain ⟨Fc, hFc, eFc⟩ := exists_measurable_circleAvg_closed hh z hs (hsa.trans hat)
    (r := a) ⟨hsa.le, hat.le⟩
  have hann' : fieldSigma h (annulus z s t) ≤ fieldSigma h V₂ := GM.fieldSigma_mono _ hann
  have hFc' : Measurable[fieldSigma h V₂] Fc := hFc.mono hann' le_rfl
  suffices hm : Measurable[aeSigma P (fieldSigma h V₂)]
      fun ω => restrictTo V₁ (centerAt a z (h ω)) from hm.comap_le
  refine (@measurable_distOn_iff V₁ Ω (aeSigma P (fieldSigma h V₂)) _).2 fun φ => ?_
  set φt : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V₁) (Ω₂ := ⊤) φ with hφt
  have hc : Measurable[aeSigma P (fieldSigma h V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (h ω))) φ :=
    (measurable_aeSigma (g := fun ω => (GM.distRes V₁ V₂ (restrictTo V₂ (h ω))) φ)
      ((measurable_distOn_apply φ).comp ((GM.measurable_distRes V₁ V₂).comp
        (comap_measurable (fun ω => restrictTo V₂ (h ω))))) Filter.EventuallyEq.rfl)
  have hF : Measurable[aeSigma P (fieldSigma h V₂)] Fc :=
    measurable_aeSigma hFc' Filter.EventuallyEq.rfl
  have hfin : Measurable[aeSigma P (fieldSigma h V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (h ω))) φ + (-Fc ω) * ∫ x, φt x :=
    hc.add (hF.neg.mul_const _)
  refine measurable_aeSigma_of_ae_eq hfin ?_
  filter_upwards [eFc] with ω h2
  have e1 : restrictTo V₁ (centerAt a z (h ω)) φ = centerAt a z (h ω) φt := rfl
  have e2 : (GM.distRes V₁ V₂ (restrictTo V₂ (h ω))) φ = h ω φt := by
    rw [GM.distRes_restrictTo h12]; rfl
  rw [e1, e2, centerAt_apply, ← h2]

end LQGBallBdyDim
