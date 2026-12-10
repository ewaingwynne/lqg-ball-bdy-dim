import LQGBallBdyDim.Internal.Sec4.Sec42.Locality

/-!
# §4.2: Lemma 4.11, comparison on `E_{z,m}` (S2-T4)

Gwynne, arXiv:1909.08588, Lemma 4.11 (`source/paper.txt` L1705-L1750) with the repair S2-T4
(`review/source-audit/S2.md`): conditioning on `h|_{ℂ∖B_{ε_m}(z)}` and on the event `E_{z,m}`.

Form of the statements.  The conditional-expectation inequalities (4.14), (4.15) hold a.e. on `E_{z,m}` for the
conditional probabilities given the σ-algebra `𝒪 = σ(h|_{ℂ∖B_{ε_m}(z)})` (`Trace.outSig h z ε_m`).  Since
`E_{z,m} ∈ 𝒪` a.s. (`aeEventIn_Ezm_out`), they are equivalent to the integrated (a.s.-free) forms below, in which
`G` ranges over `𝒪` and the conditional probability is recovered by `P[Y | 𝒪] 1_{E_{z,m}} ≍ c 1_{E_{z,m}}` iff
`P[G ∩ E_{z,m} ∩ Y] ≍ c P[G ∩ E_{z,m}]` for all `G ∈ 𝒪`.  The integrated form is the one consumed by the
tower arguments of Lemmas 4.12 and 4.13 (take `G` = an event of `𝒪`), and it avoids positivity of the
conditioning events (S2-G8 (i)).

`compare_X` : with `X = E^n_{m+2}(z) ∩ E_{z,m+1}` (the event of (4.17)),
`L⁻¹ P[X] P[G ∩ E_{z,m}] ≤ P[G ∩ E_{z,m} ∩ X] ≤ L P[X] P[G ∩ E_{z,m}]`.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn fieldSigma fieldSigmaClosed annulus ballO nbhdO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem Ezm_subset_cond8 (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    (m : ℕ) : Ezm p μ c7 z m ⊆ Trace.cond8At p.A z (epsJ m) := by
  cases m with
  | zero => exact fun f hf => hf.1.1.2
  | succ j => exact fun f hf => hf.1.1.2

theorem Enm_succ_subset (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {m n : ℕ} (hmn : m + 1 ≤ n) :
    Enm p μ c7 n (m + 1) z ⊆ Enm p μ c7 n (m + 2) z ∩ Ezj p μ c7 z (m + 1) := by
  intro f hf
  refine ⟨fun j hj => hf j ?_, (hf (m + 1) (Finset.mem_Icc.2 ⟨le_rfl, hmn⟩)).1.1⟩
  have := Finset.mem_Icc.1 hj
  exact Finset.mem_Icc.2 ⟨by omega, this.2⟩

theorem Enm_succ_eq (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {m n : ℕ} (hmn : m + 1 ≤ n) :
    Enm p μ c7 n (m + 1) z =
      (Enm p μ c7 n (m + 2) z ∩ Ezj p μ c7 z (m + 1)) ∩ (Hout p z m ∩ Hin p z m) := by
  ext f
  constructor
  · intro hf
    refine ⟨Enm_succ_subset p μ c7 z hmn hf, ?_⟩
    have := hf (m + 1) (Finset.mem_Icc.2 ⟨le_rfl, hmn⟩)
    exact ⟨this.1.2, this.2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ j hj
    have hj' := Finset.mem_Icc.1 hj
    by_cases hjm : j = m + 1
    · subst hjm
      exact ⟨⟨h2, h3⟩, h4⟩
    · exact h1 j (Finset.mem_Icc.2 ⟨by omega, hj'.2⟩)

theorem En_eq_inter (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {m n : ℕ} (hmn : m ≤ n) :
    En p μ c7 n z = En p μ c7 m z ∩ Enm p μ c7 n (m + 1) z := by
  ext f
  constructor
  · rintro ⟨h0, hf⟩
    refine ⟨⟨h0, fun j hj => hf j ?_⟩, fun j hj => hf j ?_⟩
    · exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, by have := (Finset.mem_Icc.1 hj).2; omega⟩
    · exact Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hj).1; omega, (Finset.mem_Icc.1 hj).2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, fun j hj => ?_⟩
    have hj' := Finset.mem_Icc.1 hj
    by_cases hjm : j ≤ m
    · exact h1 j (Finset.mem_Icc.2 ⟨hj'.1, hjm⟩)
    · exact h2 j (Finset.mem_Icc.2 ⟨by omega, hj'.2⟩)

theorem En_subset_Ezm (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    (m : ℕ) : En p μ c7 m z ⊆ Ezm p μ c7 z m := by
  cases m with
  | zero => rw [En_zero]; exact fun f hf => hf
  | succ j => exact fun f hf => (hf.2 (j + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)).1.1

/-- **comparison of `P[G ∩ E_{z,m} ∩ X]` with `P[X] P[G ∩ E_{z,m}]`** (the integrated form of (4.17)) -/
theorem compare_X [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3) (m n : ℕ)
    {G : Set Ω} (hG : MeasurableSet[Trace.outSig h z (epsJ m)] G) :
    ENNReal.ofReal L⁻¹ * P (h ⁻¹' (Enm p μ (Trace.c7can p.A L) n (m + 2) z ∩
        Ezj p μ (Trace.c7can p.A L) z (m + 1))) * P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) ≤
      P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m ∩ h ⁻¹' (Enm p μ (Trace.c7can p.A L) n (m + 2) z ∩
        Ezj p μ (Trace.c7can p.A L) z (m + 1))) ∧
    P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m ∩ h ⁻¹' (Enm p μ (Trace.c7can p.A L) n (m + 2) z ∩
        Ezj p μ (Trace.c7can p.A L) z (m + 1))) ≤
      ENNReal.ofReal L * P (h ⁻¹' (Enm p μ (Trace.c7can p.A L) n (m + 2) z ∩
        Ezj p μ (Trace.c7can p.A L) z (m + 1))) * P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) := by
  set c7 := Trace.c7can p.A L with hc7
  set X : Set DistC := Enm p μ c7 n (m + 2) z ∩ Ezj p μ c7 z (m + 1) with hX
  have hε := epsJ_pos m
  -- locality of `X` in rescaled coordinates
  obtain ⟨F, hF, eF⟩ := aeEventIn_X_ball p hD hh.1 μ L hM z m n
  have hF2 : MeasurableSet[MeasurableSpace.comap h (ballSigma z (m + 1))] F := hF
  have hle := MeasurableSpace.comap_mono (g := h) (ballSigma_le_resc z (m + 1))
  rw [MeasurableSpace.comap_comp] at hle
  simp only [Nat.add_sub_cancel] at hle
  obtain ⟨G2, hG2, eG2⟩ := MeasurableSpace.measurableSet_comap.1 (hle F hF2)
  set G' : Set (DistOn (ballO 0 (1 / 3))) := G2 ∩ c7 with hG'
  have hG'm : MeasurableSet G' := hG2.inter (Trace.measurableSet_c7can p.A L)
  have hsub : G' ⊆ Trace.c7can p.A L := inter_subset_right
  -- `h⁻¹ X = rescPre G'` a.e.
  have hXe : h ⁻¹' X =ᵐ[P] Trace.rescPre h (epsJ m) z G' := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [Filter.eventuallyEqSet_iff.1 eF] with ω hω
    have hω' : ω ∈ h ⁻¹' X ↔ ω ∈ F := hω
    have hF'' : ω ∈ F ↔ restrictTo (ballO 0 (1 / 3)) (rescaledField (epsJ m) z (h ω)) ∈ G2 := by
      rw [← eG2]; rfl
    show ω ∈ h ⁻¹' X ↔ restrictTo (ballO 0 (1 / 3)) (rescaledField (epsJ m) z (h ω)) ∈ G2 ∩ c7
    constructor
    · intro h1
      exact ⟨hF''.1 (hω'.1 h1), h1.2.1.1.1.2⟩
    · exact fun h1 => hω'.2 (hF''.2 h1.1)
  -- the outside event `S' = G ∩ E_{z,m}` (a.s.)
  obtain ⟨FE, hFE, eFE⟩ := aeEventIn_Ezm_out p hD hh.1 μ L z m
  have hS' : MeasurableSet[Trace.outSig h z (epsJ m)] (G ∩ FE) := hG.inter hFE
  have hS8 : ∀ᵐ ω ∂P, ω ∈ G ∩ FE → h ω ∈ Trace.cond8At p.A z (epsJ m) := by
    filter_upwards [Filter.eventuallyEqSet_iff.1 eFE] with ω hω hωS
    exact Ezm_subset_cond8 p μ c7 z m (hω.2 hωS.2)
  have hV : Disjoint ((ballO z (epsJ m) : TopologicalSpace.Opens ℂ) : Set ℂ) (sphere (0 : ℂ) 1) := by
    rw [Set.disjoint_left]
    intro w hw hs
    have h1 : ‖w - z‖ < epsJ m := by
      have := mem_ball_iff_norm.1 hw; exact this
    have h2 : ‖w‖ = 1 := by simpa using hs
    have h3 := epsJ_le_third m
    have : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      have := norm_le_norm_add_norm_sub' w z
      linarith [norm_sub_le w z, norm_add_le (w - z) z, show w - z + z = w by ring]
    linarith
  obtain ⟨hlo, hup⟩ := Trace.ball_comparison p.A L hh z hε hV hG'm hsub hS' hS8
  have eS : (G ∩ h ⁻¹' Ezm p μ c7 z m) =ᵐ[P] (G ∩ FE) :=
    Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) eFE
  have e1 : (G ∩ h ⁻¹' Ezm p μ c7 z m ∩ h ⁻¹' X) =ᵐ[P] (G ∩ FE) ∩ Trace.rescPre h (epsJ m) z G' :=
    Filter.EventuallyEqSet.inter eS hXe
  rw [measure_congr e1, measure_congr eS, measure_congr hXe]
  exact ⟨hlo, hup⟩

end LQGBallBdyDim
