import LQGBallBdyDim.Internal.Sec4.Sec42.Locality
import LQGBallBdyDim.Internal.Sec6.Sec64.HHLocFinal

/-!
# `Meas410` is proved ((4.10))

Gwynne, arXiv:1909.08588, §4.1.3 (4.10), `source/paper.txt` L1612-L1620.  For a normalized whole-plane GFF `h`:

* `E^n_m(z) = ⋂_{j=m}^n E_{z,j} ∩ H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}` is a.s. an event of
  `σ((h - h_{ε_{m-1}}(z))|_{A_{ε_n,ε_{m-1}}(z)})`: `E_{z,j}` by Lemma 4.3 (`Trace.lemma_4_3`), `H^{out}_{z,j-1} ∩
  H^{in}_{z,j-1}` by Lemma 4.6 (`prop48_hhloc`), both followed by the change of centring from `ε_{j-1}` to
  `ε_{m-1}` (`fieldSigma_centre_le`; `j = m` needs no change);
* `E^n(z) = E_{z,0} ∩ E^n_1(z)` is a.s. an event of `σ(h|_{A_{ε_n,ε_0}(z)})`: the trace of `h` on `∂B_{ε_0}(z)`
  is a.s. a function of it (collar locality, the circle `∂B_{ε_0}(z)` is on the closed annulus).
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn fieldSigma annulus ballO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- change of centring from `ε_{j-1}` to `ε_{m-1}` on subregions of `A_{ε_n,ε_{m-1}}(z)`, `1 ≤ m ≤ j ≤ n` -/
theorem fieldSigma_centre_le_ann (hh : IsWholePlaneGFF h P) (z : ℂ) {n m j : ℕ} (hm : 1 ≤ m) (hmj : m ≤ j) (hjn : j ≤ n)
    {V₁ : TopologicalSpace.Opens ℂ} (hV : V₁ ≤ annulus z (epsJ n) (epsJ (m - 1))) :
    fieldSigma (fun ω => centerAt (epsJ (j - 1)) z (h ω)) V₁ ≤
      aeSigma P (fieldSigma (fun ω => centerAt (epsJ (m - 1)) z (h ω)) (annulus z (epsJ n) (epsJ (m - 1)))) := by
  rcases eq_or_lt_of_le hmj with rfl | hlt
  · exact (GM.fieldSigma_mono _ hV).trans le_aeSigma
  · refine fieldSigma_centre_le hh z (a := epsJ (j - 1)) (b := epsJ (m - 1)) (s := epsJ n)
      (t := epsJ (m - 1)) (epsJ_pos _) (epsJ_pos _) ?_ ?_ V₁ _ hV le_rfl
    · exact epsJ_strictAnti (by omega)
    · exact epsJ_strictAnti (by omega)

/-- the closed-collar version of `fieldSigma_centre_le_raw`: `a ∈ [s, t]` -/
theorem fieldSigma_centre_le_raw_closed (hh : IsWholePlaneGFF h P) (z : ℂ) {a s t : ℝ}
    (hs : 0 < s) (hst : s < t) (hsa : s ≤ a) (hat : a ≤ t)
    (V₁ V₂ : TopologicalSpace.Opens ℂ) (h12 : V₁ ≤ V₂) (hann : annulus z s t ≤ V₂) :
    fieldSigma (fun ω => centerAt a z (h ω)) V₁ ≤ aeSigma P (fieldSigma h V₂) := by
  obtain ⟨Fc, hFc, eFc⟩ := exists_measurable_circleAvg_closed hh z hs hst (r := a) ⟨hsa, hat⟩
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

/-- the trace of the raw field on `∂B_r(z)`, `r` on the closed annulus, is a.s. a function of the field there -/
theorem exists_measurable_circTrace_raw (hh : IsWholePlaneGFF h P) (z : ℂ) {a b r : ℝ} (ha : 0 < a)
    (hab : a < b) (hr : r ∈ Icc a b) :
    ∃ F : Ω → (ℝ × (ℕ → ℝ)) × (ℕ → ℝ), Measurable[fieldSigma h (annulus z a b)] F ∧
      (fun ω => circTrace z r (h ω)) =ᵐ[P] F := by
  obtain ⟨F0, hF0, e0⟩ := exists_measurable_circleAvg_closed hh z ha hab hr
  have hC : ∀ k, ∃ F : Ω → ℝ, Measurable[fieldSigma h (annulus z a b)] F ∧
      (fun ω => cmode (h ω) z r k) =ᵐ[P] F := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := exists_measurable_circlePair_closed hh z ha hab hr true hk
      refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
      filter_upwards [e] with ω hω
      rw [circlePair_cos_eq]; simp only [hω]
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨fun ω => 2 * F0 ω, hF0.const_mul 2, ?_⟩
      filter_upwards [e0] with ω h1
      unfold cmode
      have : (fun θ : ℝ => Real.cos (((0 : ℕ) : ℝ) * θ)) = fun _ => 1 := by
        funext θ; simp
      rw [this, circlePair_one, h1]
  have hS : ∀ k, ∃ F : Ω → ℝ, Measurable[fieldSigma h (annulus z a b)] F ∧
      (fun ω => smode (h ω) z r k) =ᵐ[P] F := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := exists_measurable_circlePair_closed hh z ha hab hr false hk
      refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
      filter_upwards [e] with ω hω
      rw [circlePair_sin_eq]; simp only [hω]
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨fun _ => 0, @measurable_const ℝ Ω _ (fieldSigma h (annulus z a b)) 0, ?_⟩
      refine Filter.Eventually.of_forall fun ω => ?_
      unfold smode circlePair
      have : (fun θ : ℝ => Real.sin (((0 : ℕ) : ℝ) * θ)) = fun _ => 0 := by
        funext θ; simp
      rw [this]
      have h0 : circlePairN (h ω) z r (fun _ => 0) = fun _ => 0 := by
        funext n; simp [circlePairN]
      show 2 * Filter.atTop.limUnder (circlePairN (h ω) z r fun _ => 0) = 0
      rw [h0, (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq]
      simp
  choose FC hFC eC using hC
  choose FS hFS eS using hS
  refine ⟨fun ω => ((F0 ω, fun k => FC k ω), fun k => FS k ω), ?_, ?_⟩
  · exact @measurable_trace_mk Ω (fieldSigma h (annulus z a b)) F0 FC FS hF0 hFC hFS
  · have h1 : ∀ᵐ ω ∂P, ∀ k, cmode (h ω) z r k = FC k ω := ae_all_iff.2 eC
    have h2 : ∀ᵐ ω ∂P, ∀ k, smode (h ω) z r k = FS k ω := ae_all_iff.2 eS
    filter_upwards [h1, h2, e0] with ω a1 a2 a3
    unfold circTrace
    rw [a3]
    simp only [Prod.mk.injEq, true_and]
    exact ⟨funext a1, funext a2⟩

/-- `E^n_m(z)` is a.s. an event of the centred field on `A_{ε_n,ε_{m-1}}(z)` -/
theorem aeEventIn_Enm_ann [IsProbabilityMeasure P] {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D)
    (hn : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ) (z : ℂ) (n m : ℕ) (hm : 1 ≤ m) :
    AEEventIn P (fieldSigma (fun ω => centerAt (epsJ (m - 1)) z (h ω)) (annulus z (epsJ n) (epsJ (m - 1))))
      (h ⁻¹' Enm p μ (Trace.c7can p.A L) n m z) := by
  have hh := hn.1
  have e : h ⁻¹' Enm p μ (Trace.c7can p.A L) n m z =
      ⋂ j : (Finset.Icc m n : Set ℕ), h ⁻¹' (Ezj p μ (Trace.c7can p.A L) z j ∩
        (Hout p z (j - 1) ∩ Hin p z (j - 1))) := by
    ext ω
    simp only [Enm, mem_preimage, mem_ofPred_eq, mem_iInter, mem_inter_iff, Subtype.forall,
      Finset.mem_coe]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    tauto
  rw [e]
  refine aeEventIn_iInter fun ⟨j, hj⟩ => ?_
  have hj' := Finset.mem_Icc.1 hj
  have hj1 : 1 ≤ j := hm.trans hj'.1
  rw [preimage_inter]
  refine aeEventIn_inter_gen' (fieldSigma (fun ω => centerAt (epsJ (m - 1)) z (h ω))
    (annulus z (epsJ n) (epsJ (m - 1)))) ?_ ?_
  · -- `E_{z,j}`
    have h1 := Trace.lemma_4_3 p hD hh μ L z hj1
    rw [comap_annSigma_eq] at h1
    refine aeEventIn_of_le_aeSigma (fieldSigma_centre_le_ann hh z hm hj'.1 hj'.2 ?_) h1
    intro w hw
    have h2 := epsJ_le_div_three hj1
    have h3 : epsJ n ≤ epsJ j := epsJ_strictAnti.antitone hj'.2
    have h4 : epsJ (j - 1) ≤ epsJ (m - 1) := epsJ_strictAnti.antitone (by omega)
    have h5 := epsJ_pos (j - 1)
    exact ⟨lt_of_le_of_lt h3 hw.1, by have := hw.2; linarith⟩
  · -- `H^{out} ∩ H^{in}`
    have h1 := prop48_hhloc hD p rfl rfl P hn z j hj1
    refine aeEventIn_of_le_aeSigma (fieldSigma_centre_le_ann hh z hm hj'.1 hj'.2 ?_) h1
    intro w hw
    have h2 := epsJ_le_div_three hj1
    have h3 : epsJ n ≤ epsJ j := epsJ_strictAnti.antitone hj'.2
    have h4 : epsJ (j - 1) ≤ epsJ (m - 1) := epsJ_strictAnti.antitone (by omega)
    exact ⟨by have := hw.1; linarith, by have := hw.2; linarith⟩

/-- **(4.10)**, for the canonical condition 7: `Meas410` holds for every normalized whole-plane GFF -/
theorem meas410 [IsProbabilityMeasure P] {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D)
    (hn : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ) :
    Meas410 p μ (Trace.c7can p.A L) P h := by
  have hh := hn.1
  refine ⟨fun z n m hm => aeEventIn_Enm_ann hD hn μ L z n m hm, fun z n hn1 => ?_⟩
  have hpos := epsJ_pos n
  have hlt : epsJ n < epsJ 0 := epsJ_strictAnti (by omega)
  have hlt' : epsJ n < epsJ (1 - 1) := hlt
  rw [En, preimage_inter]
  refine aeEventIn_inter_gen' _ ?_ ?_
  · obtain ⟨T, hT, eT⟩ := measurableSet_Ez0_traceSigma p μ z
    obtain ⟨F, hF, e⟩ := exists_measurable_circTrace_raw hh z hpos hlt (r := epsJ 0) ⟨hlt.le, le_rfl⟩
    refine ⟨F ⁻¹' T, hF hT, ?_⟩
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [e] with ω hω
    have h1 : (h ω ∈ Ez0 p μ z) ↔ (circTrace z (epsJ 0) (h ω) ∈ T) := by
      have := congrArg (fun S : Set DistC => h ω ∈ S) eT
      simpa [circTrace] using this.symm
    simp only [mem_preimage, h1, hω]
  · have h1 := aeEventIn_Enm_ann hD hn μ L z n 1 le_rfl
    refine aeEventIn_of_le_aeSigma ?_ h1
    refine fieldSigma_centre_le_raw_closed hh z (a := epsJ (1 - 1)) hpos hlt' hlt'.le le_rfl _ _ le_rfl le_rfl

end LQGBallBdyDim
