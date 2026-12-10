import LQGBallBdyDim.Internal.Sec4.AeExtBound
import LQGBallBdyDim.Internal.Sec4.EventsMeas
import LQGBallBdyDim.Internal.Sec4.Lemma43Harm
import LQGBallBdyDim.Internal.Sec6.Lemma61

/-!
# A.s. regularity of the events: `goodSet`, null-measurability

Gwynne, arXiv:1909.08588, §4.1.  For a whole-plane GFF `h` and a strong LQG metric `D`:

* `mem_lenSet_of_weyl` : a Weyl-scaled copy `D'` (`e^{ξ f} D = D'`) of a boundedly compact length metric by a
  continuous function bounded below is a boundedly compact length metric;
* `ae_mem_goodSet` : almost surely `h ω ∈ goodSet p z` (so `D (fieldOut z j (h ω))`, `D (fieldIn z j (h ω))` are
  length metrics for all `j`);
* `nullMeasurableSet_preimage_of_borelOnGood` and the null-measurability of the events
  `Hout`, `Hin`, `Ezj`, `Enm`, `En` (preimages under `h`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal Topology
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

theorem mem_lenSet_of_weyl {ξ : ℝ} (hξ : 0 ≤ ξ) {D D' : ContMetric} (hD : D ∈ LocalEvent.lenSet)
    {f : C(ℂ, ℝ)} {B : ℝ} (hB : ∀ x, -B ≤ f x)
    (hW : ∀ z w : ℂ, weylScale ξ f D z w = ENNReal.ofReal (D'.1 (z, w))) :
    D' ∈ LocalEvent.lenSet := by
  have hL : D.IsLength := LocalEvent.isLength_of_mem_lenSet hD
  have hL' : D'.IsLength := isLength_of_eq_weylScale D' (fun z w => (hW z w).symm)
  refine LocalEvent.mem_lenSet hL' fun A hA ⟨M, hM⟩ => ?_
  refine LocalEvent.bcpt_of_mem_lenSet hD A hA ⟨Real.exp (ξ * B) * max M 0, fun u hu v hv => ?_⟩
  have h1 : weylScale ξ (ContinuousMap.const ℂ (-B)) D u v ≤ weylScale ξ f D u v :=
    weylScale_mono_of_le hξ fun x => by simpa using hB x
  rw [weylScale_of_eq_const (a := ξ * -B) (fun x => by simp), hW,
    ContMetric.internal_univ_of_isLength hL] at h1
  have h2 : D'.1 (u, v) ≤ max M 0 := (hM u hu v hv).trans (le_max_left _ _)
  have h3 : ENNReal.ofReal (Real.exp (ξ * -B)) * ENNReal.ofReal (D.1 (u, v)) ≤
      ENNReal.ofReal (max M 0) :=
    h1.trans (ENNReal.ofReal_le_ofReal h2)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 h3
  have h5 : Real.exp (ξ * -B) * D.1 (u, v) ≤ max M 0 := h4
  have h6 : 0 < Real.exp (ξ * B) := Real.exp_pos _
  have h7 : Real.exp (ξ * B) * Real.exp (ξ * -B) = 1 := by
    rw [← Real.exp_add]; simp
  calc D.1 (u, v) = Real.exp (ξ * B) * (Real.exp (ξ * -B) * D.1 (u, v)) := by
        rw [← mul_assoc, h7, one_mul]
    _ ≤ Real.exp (ξ * B) * max M 0 := mul_le_mul_of_nonneg_left h5 h6.le

section AeGood

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

theorem ae_mem_lenSet_centerAt {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) (hh : IsWholePlaneGFF h P) (z : ℂ) (r : ℝ) :
    ∀ᵐ ω ∂P, D (centerAt r z (h ω)) ∈ LocalEvent.lenSet := by
  have h38 := CONFW.dfgpsLem3_8_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21
  exact GM.ae_mem_lenSet h38 hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) P _ (isWholePlaneGFF_centerAt hh z r)

theorem ae_weyl_centerAt {γ : ℝ} {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D)
    (hh : IsWholePlaneGFF h P) (z : ℂ) (r : ℝ) :
    ∀ᵐ ω ∂P, ∀ f : C(ℂ, ℝ), ∀ x y : ℂ, weylScale (xiGamma γ) f (D (centerAt r z (h ω))) x y =
      ENNReal.ofReal ((D (addFun (centerAt r z (h ω)) f)).1 (x, y)) :=
  hD.weyl P _ (GM.Tight.isGFFPlusCont_of_wp (isWholePlaneGFF_centerAt hh z r))

/-- **A.s. `h ∈ goodSet`**: for a whole-plane GFF `h` and a strong LQG metric `D`, almost surely `D h`,
`D h^{out}_{z,j}`, `D h^{in}_{z,j}` are boundedly compact length metrics for all `j`. -/
theorem ae_mem_goodSet (p : EvPar) (hγ0 : 0 < p.γ) (hγ2 : p.γ < 2) (hD : IsStrongLQGMetric p.γ p.D)
    (hh : IsWholePlaneGFF h P) (z : ℂ) : ∀ᵐ ω ∂P, h ω ∈ goodSet p z := by
  have h38 := CONFW.dfgpsLem3_8_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21
  have h0 := GM.ae_mem_lenSet h38 hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) P h hh
  have h1 : ∀ᵐ ω ∂P, ∀ j, p.D (centerAt (epsJ j) z (h ω)) ∈ LocalEvent.lenSet :=
    ae_all_iff.2 fun j => ae_mem_lenSet_centerAt hγ0 hγ2 hD hh z _
  have h2 : ∀ᵐ ω ∂P, ∀ j, ∀ f : C(ℂ, ℝ), ∀ x y : ℂ, weylScale (xiGamma p.γ) f
      (p.D (centerAt (epsJ j) z (h ω))) x y =
      ENNReal.ofReal ((p.D (addFun (centerAt (epsJ j) z (h ω)) f)).1 (x, y)) :=
    ae_all_iff.2 fun j => ae_weyl_centerAt hD hh z _
  have h3 : ∀ᵐ ω ∂P, ∀ j, (∃ A, ModeGrowth (h ω) z (epsJ j) A) ∧
      ∃ A, ModeGrowth (h ω) z (epsJ j / 3) A :=
    ae_all_iff.2 fun j => by
      filter_upwards [ae_mode_growth hh z (epsJ_pos j), ae_mode_growth hh z (r := epsJ j / 3)
        (by have := epsJ_pos j; positivity)] with ω ⟨A, hA⟩ ⟨A', hA'⟩
      exact ⟨⟨A, fun k hk => hA k hk⟩, ⟨A', fun k hk => hA' k hk⟩⟩
  filter_upwards [h0, h1, h2, h3] with ω a0 a1 a2 a3
  refine ⟨a0, fun j => ?_⟩
  have hξ : 0 ≤ xiGamma p.γ := (Params.xi_pos hγ0).le
  have hε := epsJ_pos j
  obtain ⟨⟨A, hA⟩, ⟨A', hA'⟩⟩ := a3 j
  constructor
  · obtain ⟨B, hB⟩ := exists_abs_harmOutExt_le (f := h ω) (z := z) (a := epsJ j / 3) (b := epsJ j)
      (m := epsJ j / 2) (by positivity) (by linarith) (by linarith) hA
    exact mem_lenSet_of_weyl hξ (a1 j) (f := -(harmOutExt (h ω) z (epsJ j / 3) (epsJ j) (epsJ j / 2)))
      (B := B) (fun x => by have := (abs_le.1 (hB x)).2; simp only [ContinuousMap.neg_apply]; linarith)
      (fun x y => a2 j _ x y)
  · obtain ⟨B, hB⟩ := exists_abs_harmInExt_le (f := h ω) (z := z) (a := epsJ j / 3) (b := epsJ j)
      (m := epsJ j / 2) (by positivity) (by linarith) (by linarith) hA'
    exact mem_lenSet_of_weyl hξ (a1 j) (f := -(harmInExt (h ω) z (epsJ j / 3) (epsJ j) (epsJ j / 2)))
      (B := B) (fun x => by have := (abs_le.1 (hB x)).2; simp only [ContinuousMap.neg_apply]; linarith)
      (fun x y => a2 j _ x y)


omit [IsProbabilityMeasure P] in
/-- the preimage under `h` of an event that is Borel on a set `G` of fields carrying `h` a.s. is null-measurable -/
theorem nullMeasurableSet_preimage_of_borelOnGood {G E : Set DistC} (hE : BorelOnGood G E)
    (hm : Measurable h) (hG : ∀ᵐ ω ∂P, h ω ∈ G) : NullMeasurableSet (h ⁻¹' E) P := by
  obtain ⟨B, hB, e⟩ := hE
  refine (hB.preimage hm).nullMeasurableSet.congr ?_
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hG] with ω hω
  exact (e _ hω).symm

variable (p : EvPar) (hγ0 : 0 < p.γ) (hγ2 : p.γ < 2) (hD : IsStrongLQGMetric p.γ p.D)
  (hh : IsWholePlaneGFF h P) (z : ℂ)
include hγ0 hγ2 hD hh

theorem nullMeasurableSet_Hout (j : ℕ) : NullMeasurableSet (h ⁻¹' Hout p z j) P :=
  nullMeasurableSet_preimage_of_borelOnGood (borelOnGood_Hout p hD.measurable z j) hh.measurable
    (ae_mem_goodSet p hγ0 hγ2 hD hh z)

theorem nullMeasurableSet_Hin (j : ℕ) : NullMeasurableSet (h ⁻¹' Hin p z j) P :=
  nullMeasurableSet_preimage_of_borelOnGood (borelOnGood_Hin p hD.measurable z j) hh.measurable
    (ae_mem_goodSet p hγ0 hγ2 hD hh z)

theorem nullMeasurableSet_Ezj (μ : Measure DistC) {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc : MeasurableSet c7) (j : ℕ) : NullMeasurableSet (h ⁻¹' Ezj p μ c7 z j) P :=
  nullMeasurableSet_preimage_of_borelOnGood (borelOnGood_Ezj p hD.measurable μ hc z j) hh.measurable
    (ae_mem_goodSet p hγ0 hγ2 hD hh z)

theorem nullMeasurableSet_Enm (μ : Measure DistC) {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc : MeasurableSet c7) (n m : ℕ) : NullMeasurableSet (h ⁻¹' Enm p μ c7 n m z) P :=
  nullMeasurableSet_preimage_of_borelOnGood (borelOnGood_Enm p hD.measurable μ hc n m z) hh.measurable
    (ae_mem_goodSet p hγ0 hγ2 hD hh z)

theorem nullMeasurableSet_En (μ : Measure DistC) {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc : MeasurableSet c7) (n : ℕ) : NullMeasurableSet (h ⁻¹' En p μ c7 n z) P :=
  nullMeasurableSet_preimage_of_borelOnGood (borelOnGood_En p hD.measurable μ hc n z) hh.measurable
    (ae_mem_goodSet p hγ0 hγ2 hD hh z)

end AeGood

end LQGBallBdyDim
