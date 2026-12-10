import LQGBallBdyDim.Internal.Sec6.Sec64.DagLat
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Main
import LQGBallBdyDim.Internal.Sec4.Lemma43Metric

/-!
# §6.4: `E^†_{z,j}` is an a.s. event of the lateral σ-algebra (`(6.29)`)

Gwynne, arXiv:1909.08588, (6.29) (`source/paper.txt` L3640-L3680): the event `E^†_{z,j}` of the mean-zero part
`h - h_{|·-z|}(z)` is a.s. an event of `σ(h(ε_{j-1}·+z) - h_{ε_{j-1}}(z))`-lateral part, i.e. of `latSigma`.

Proof.  The continuous function `latF` (built from a continuous version `H` of the circle averages) is a.s.
equal to a measurable `C(ℂ,ℝ)`-valued map `f'` (continuous paths, a.e.-measurable marginals).  Hence
`h + f'` is a whole-plane GFF plus a measurable continuous function and the locality axiom applies to it:
on each cover annulus `U_k`, `D_{h+f'}(·,·;U_k)` is a.s. a measurable function of `(h + f')|_{U_k}`, and the
internal diameter is a countable supremum (`internalDiam_eq_iSup`).  The restriction `(h + f')|_{U_k}` is
measurable for the a.s. completion of `latSigma` (`measurable_restrict_aeSigma`), by the radial pairing identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric LQGMetric Filter
open scoped ENNReal
open LQGMetric.Blueprint (annulus AEEventIn)
open LQGMetric.DFGPS.L32M (exists_denseSeq internalDiam_eq_iSup)

namespace LQGBallBdyDim

theorem aeEventIn_congr {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {E E' : Set Ω} (hE : AEEventIn P m E) (e : E' =ᵐ[P] E) : AEEventIn P m E' := by
  obtain ⟨F, hF, e'⟩ := hE
  exact ⟨F, hF, e.trans e'⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- a continuous process with a.e.-measurable marginals is a.e. equal to a measurable `C(ℂ,ℝ)`-valued map -/
theorem exists_measurable_contMap_ae {F : Ω → C(ℂ, ℝ)} (hm : ∀ w : ℂ, AEMeasurable (fun ω => F ω w) P) :
    ∃ f' : Ω → C(ℂ, ℝ), Measurable f' ∧ f' =ᵐ[P] F := by
  have key : @Measurable (NullMeasurableSpace Ω P) C(ℂ, ℝ) _ _ F := by
    refine (ContinuousMap.measurable_iff_eval (Z := NullMeasurableSpace Ω P)).2 fun w => ?_
    have h1 : NullMeasurable (fun ω => F ω w) P := (hm w).nullMeasurable
    exact fun s hs => h1 hs
  have h2 : NullMeasurable F P := fun s hs => key hs
  exact ⟨h2.aemeasurable.mk F, h2.aemeasurable.measurable_mk, h2.aemeasurable.ae_eq_mk.symm⟩

/-- `latF` is a.s. equal to a measurable map -/
theorem exists_measurable_latF [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) (j : ℕ) :
    ∃ f' : Ω → C(ℂ, ℝ), Measurable f' ∧ f' =ᵐ[P] latF hH z j := by
  refine exists_measurable_contMap_ae fun w => ?_
  have hr : 0 < clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖ :=
    lt_of_lt_of_le (epsJ_pos j) (le_max_left _ _)
  have h1 := hH.ae_eq _ hr z
  have h2 : AEMeasurable (fun ω => -circleAvg (h ω) (clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖) z) P :=
    (((measurable_circleAvg_left _ z).comp hh.measurable).neg).aemeasurable
  refine h2.congr ?_
  filter_upwards [h1] with ω hω
  show _ = -H (clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖) z ω
  rw [hω]

/-- `h + f'` is a whole-plane GFF plus a measurable continuous function -/
theorem isGFFPlusCont_addFun (hh : IsWholePlaneGFF h P) {f' : Ω → C(ℂ, ℝ)} (hf' : Measurable f') :
    IsGFFPlusCont (fun ω => addFun (h ω) (f' ω)) P := by
  refine ⟨measurable_addFun.comp (hh.measurable.prodMk hf'), f', hf', ?_⟩
  have : (fun ω => addFun (h ω) (f' ω) - ofCont (f' ω)) = h :=
    funext fun ω => add_sub_cancel_right (h ω) (ofCont (f' ω))
  rw [this]; exact hh

/-- **metric locality on one annulus**: the internal diameter bound on `V` is a.s. an event of `latSigma`. -/
theorem aeEventIn_internalDiam_le [IsProbabilityMeasure P] {γ : ℝ} {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (z : ℂ) {j : ℕ} {f' : Ω → C(ℂ, ℝ)} (hf'm : Measurable f') (hf' : f' =ᵐ[P] latF hH z j)
    (V : TopologicalSpace.Opens ℂ) (hVne : (V : Set ℂ).Nonempty) {a b : ℝ}
    (hV : ∀ x ∈ (V : Set ℂ), a < ‖x - z‖ ∧ ‖x - z‖ < b) (ha : epsJ j ≤ a)
    (hb : b ≤ epsJ (j - 1) / 3) (c : ℝ≥0∞) :
    AEEventIn P (latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)))
      {ω | Blueprint.internalDiam (D (addFun (h ω) (f' ω))) (V : Set ℂ) (V : Set ℂ) ≤ c} := by
  set ht : Ω → DistC := fun ω => addFun (h ω) (f' ω) with hht
  have hgp : IsGFFPlusCont ht P := isGFFPlusCont_addFun hh hf'm
  obtain ⟨Φ, hΦ, hΦae⟩ := hD.locality P ht hgp V
  obtain ⟨v, hvV, hvD⟩ := exists_denseSeq hVne
  have hmeas := measurable_restrict_aeSigma hh hH z hf' V hV ha hb
  set G : DistOn V → ℝ≥0∞ := fun x => ⨆ q : ℕ × ℕ, Φ x (v q.1) (v q.2) with hG
  have hGm : Measurable G :=
    Measurable.iSup fun q => (measurable_pi_apply (v q.2)).comp
      ((measurable_pi_apply (v q.1)).comp hΦ)
  have hset : MeasurableSet[aeSigma P (latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)))]
      ((fun ω => G (restrictTo V (ht ω))) ⁻¹' Iic c) :=
    (hGm.comp hmeas) measurableSet_Iic
  refine aeEventIn_congr (measurableSet_aeSigma_iff.1 hset) ?_
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hΦae, hD.length P ht hgp] with ω h1 hl
  have hdiam := internalDiam_eq_iSup (D (ht ω)) hl V.isOpen subset_rfl hvV hvD
  have hRe : ∀ q : ℕ × ℕ, Φ (restrictTo V (ht ω)) (v q.1) (v q.2) =
      (D (ht ω)).internal V (v q.1) (v q.2) := fun q => (h1 _ (hvV _) _ (hvV _)).symm
  have : G (restrictTo V (ht ω)) = Blueprint.internalDiam (D (ht ω)) (V : Set ℂ) (V : Set ℂ) := by
    rw [hdiam]; simp only [hG, hRe]
  show Blueprint.internalDiam (D (ht ω)) (V : Set ℂ) (V : Set ℂ) ≤ c ↔ G (restrictTo V (ht ω)) ≤ c
  rw [this]

theorem annulus_cover_nonempty (z : ℂ) (j k : ℕ) :
    ((annulus z (Real.exp (-1) * dagB j k) (dagB j k) : TopologicalSpace.Opens ℂ) : Set ℂ).Nonempty := by
  have hB := dagB_pos j k
  have he : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at this
  have hlt : Real.exp (-1) * dagB j k < dagB j k := by nlinarith [Real.exp_pos (-1)]
  refine ⟨z + (((Real.exp (-1) * dagB j k + dagB j k) / 2 : ℝ) : ℂ), ?_⟩
  show Real.exp (-1) * dagB j k < ‖z + (((Real.exp (-1) * dagB j k + dagB j k) / 2 : ℝ) : ℂ) - z‖ ∧
    ‖z + (((Real.exp (-1) * dagB j k + dagB j k) / 2 : ℝ) : ℂ) - z‖ < dagB j k
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [Real.exp_pos (-1)])]
  constructor <;> linarith

/-- **`(6.29)`: `E^†_{z,j}` is a.s. an event of the lateral σ-algebra** `latSigma (h(ε_{j-1}·+z) - h_{ε_{j-1}}(z))`. -/
theorem prop48DagLoc {γ : ℝ} {Dm : DistC → ContMetric} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (hD : IsStrongLQGMetric γ Dm) : Prop48DagLoc γ Dm := by
  have _ := hγ0
  have _ := hγ2
  intro ps hpsγ hpsD κ Ω _ P _ h hh H hH z j hj
  subst hpsD
  obtain ⟨f', hf'm, hf'⟩ := exists_measurable_latF hh hH z j
  have hEq : EdagΩ ps κ hH z j = ⋂ k : ↥(Finset.range (dagM j)),
      {ω | Blueprint.internalDiam (ps.D (addFun (h ω) (latF hH z j ω)))
        (annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)
        (annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ) ≤
        ENNReal.ofReal (ps.A * Real.exp (-(κ * (k : ℕ))) * epsJ (j - 1) ^ (xiGamma ps.γ * Q ps.γ))} := by
    ext ω
    simp only [EdagΩ, mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [hEq]
  refine aeEventIn_iInter fun k => ?_
  have hk := (aeEventIn_internalDiam_le (D := ps.D) hD hh hH z hf'm hf'
    (annulus z (Real.exp (-1) * dagB j k) (dagB j k)) (annulus_cover_nonempty z j k)
    (a := Real.exp (-1) * dagB j k) (b := dagB j k) (fun x hx => hx)
    (by rw [← dagA_eq]; exact epsJ_le_dagA j k) (dagB_le hj k)
    (ENNReal.ofReal (ps.A * Real.exp (-(κ * (k : ℕ))) * epsJ (j - 1) ^ (xiGamma ps.γ * Q ps.γ))))
  refine aeEventIn_congr hk ?_
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hf'] with ω hω
  show _ ↔ _
  rw [← hω]

end LQGBallBdyDim
