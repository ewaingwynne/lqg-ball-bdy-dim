import LQGBallBdyDim.Internal.Sec6.Sec64.HHMarkovBound
import LQGBallBdyDim.Internal.Sec6.Sec64.HHMarkovSigma
import LQGBallBdyDim.Internal.Sec6.Sec64.Meas410Proof
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48C10Proof
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma410

/-!
# The Markov step (4.18)-(4.22) of Lemma 4.11: `HoutHinMarkovAll`

Gwynne, arXiv:1909.08588, proof of Lemma 4.11 (`source/paper.txt` L1750-L1815).

Let `X = h - h_{ε_m}(z)` and `W = G ∩ E_{z,m} ∩ E^n_{m+2}(z) ∩ E_{z,m+1}`.  Then `W` is a.s. an event of the
outside of `A_{ε_m/3,ε_m}(z)` (for the centre `ε_m` as well as `ε_{m-1}`), by `aeEventIn_J_of_out`,
`aeEventIn_J_of_ball`, `aeEventIn_X_ball`, `aeEventIn_Ezm_out`.  By `hout_bound`, `hin_bound`, `hin0_bound`,
`P[W ∩ H^{out}_{z,m}] ≥ (3/4) P[W]` and `P[W ∩ H^{in}_{z,m}] ≥ (3/4) P[W]`, hence
`P[W ∩ H^{out} ∩ H^{in}] ≥ (1/2) P[W]`, and `E^n_{m+1}(z) = E^n_{m+2}(z) ∩ E_{z,m+1} ∩ H^{out}_{z,m} ∩ H^{in}_{z,m}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (fieldSigma fieldSigmaClosed nbhdO annulus AEEventIn ballO)

namespace LQGBallBdyDim

theorem quarter_of_inclusion_exclusion (a x y u i : ℝ≥0∞) (ha : a ≠ ⊤) (hx : ENNReal.ofReal (3 / 4) * a ≤ x)
    (hy : ENNReal.ofReal (3 / 4) * a ≤ y) (hxf : x ≠ ⊤) (hyf : y ≠ ⊤) (hu : u ≤ a)
    (hui : u + i = x + y) : (1 / 4 : ℝ≥0∞) * a ≤ i := by
  have huf : u ≠ ⊤ := ne_top_of_le_ne_top ha hu
  have hif : i ≠ ⊤ := by
    intro h
    rw [h, add_top] at hui
    exact (ENNReal.add_ne_top.2 ⟨hxf, hyf⟩) hui.symm
  have h1 : ENNReal.ofReal (3 / 4) * a ≠ ⊤ := ne_top_of_le_ne_top hxf hx
  have h2 : ENNReal.ofReal (3 / 4) * a ≠ ⊤ := h1
  have ex := ENNReal.toReal_mono hxf hx
  have ey := ENNReal.toReal_mono hyf hy
  have eu := ENNReal.toReal_mono ha hu
  have eui := congrArg ENNReal.toReal hui
  rw [ENNReal.toReal_add huf hif, ENNReal.toReal_add hxf hyf] at eui
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at ex ey
  have hgoal : ((1 / 4 : ℝ≥0∞) * a).toReal ≤ i.toReal := by
    rw [ENNReal.toReal_mul]
    have : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by
      rw [ENNReal.toReal_div]; simp
    rw [this]
    have := ENNReal.toReal_nonneg (a := a)
    linarith
  exact (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (by norm_num) ha) hif).1 hgoal

theorem nullMeasurable_of_aeEventIn {Ω : Type} {𝒢 : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} (h𝒢 : 𝒢 ≤ m0) {E : Set Ω} (hE : AEEventIn μ 𝒢 E) : NullMeasurableSet E μ := by
  obtain ⟨F, hF, e⟩ := hE
  exact (h𝒢 _ hF).nullMeasurableSet.congr e.symm

/-- the Markov step on the identity field of `DistC` -/
theorem markov_mu {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (L : ℝ) {z : ℂ} (hz : ‖z‖ < 1 / 3) {m n : ℕ} (hmn : m + 1 ≤ n)
    {G0 : Set DistC} (hG0 : AEEventIn μ (Trace.outSig id z (epsJ m)) G0) :
    NullMeasurableSet (G0 ∩ Ezm p μ (Trace.c7can p.A L) z m ∩
        (Enm p μ (Trace.c7can p.A L) n (m + 2) z ∩ Ezj p μ (Trace.c7can p.A L) z (m + 1))) μ ∧
    NullMeasurableSet (G0 ∩ Ezm p μ (Trace.c7can p.A L) z m ∩ Enm p μ (Trace.c7can p.A L) n (m + 1) z) μ ∧
    (1 / 4 : ℝ≥0∞) * μ (G0 ∩ Ezm p μ (Trace.c7can p.A L) z m ∩
        (Enm p μ (Trace.c7can p.A L) n (m + 2) z ∩ Ezj p μ (Trace.c7can p.A L) z (m + 1))) ≤
      μ (G0 ∩ Ezm p μ (Trace.c7can p.A L) z m ∩ Enm p μ (Trace.c7can p.A L) n (m + 1) z) := by
  set c7 := Trace.c7can p.A L with hc7
  set X' : Set DistC := Enm p μ c7 n (m + 2) z ∩ Ezj p μ c7 z (m + 1) with hX'
  set W0 : Set DistC := G0 ∩ Ezm p μ c7 z m ∩ X' with hW0
  have he := epsJ_pos m
  have h3 := epsJ_le_third m
  have hM : Meas410 p μ c7 μ id := meas410 hD hμ μ L
  have hEz : AEEventIn μ (Trace.outSig id z (epsJ m)) (Ezm p μ c7 z m) :=
    aeEventIn_Ezm_out p hD hμ.1 μ L z m
  have hGE := aeEventIn_inter' hG0 hEz
  have hXb : AEEventIn μ (fieldSigma (fun ω : DistC => centerAt (epsJ m) z (id ω)) (ballO z (epsJ m / 3))) X' := by
    have := aeEventIn_X_ball p hD hμ.1 μ L hM z m n
    rw [comap_ballSigma_eq] at this
    exact this
  have hJ : ∀ e' : ℝ, AEEventIn μ (fieldSigmaClosed (fun f : DistC => centerAt e' z f)
      ((annulus z (epsJ m / 3) (epsJ m) : Opens ℂ) : Set ℂ)ᶜ) W0 := fun e' =>
    aeEventIn_inter' (aeEventIn_J_of_out hμ hz h3 e' hGE)
      (aeEventIn_J_of_ball hμ.1 z (c := epsJ m / 3) (e₀ := epsJ m) le_rfl he (Or.inr le_rfl) e' hXb)
  have hle : ∀ e' : ℝ, fieldSigmaClosed (fun f : DistC => centerAt e' z f)
      ((annulus z (epsJ m / 3) (epsJ m) : Opens ℂ) : Set ℂ)ᶜ ≤ (inferInstance : MeasurableSpace DistC) :=
    fun e' => GM.fieldSigmaClosed_le_gm (measurable_centerAt e' z) _
  have hW0N : NullMeasurableSet W0 μ := nullMeasurable_of_aeEventIn (hle (epsJ m)) (hJ (epsJ m))
  -- the out bound
  have hout : ENNReal.ofReal (3 / 4) * μ W0 ≤ μ (W0 ∩ Hout p z m) :=
    Trace.hout_bound hD hμ z m (hJ (epsJ m)) (Eventually.of_forall fun f hf => hf.2.2.2)
  have hNout : NullMeasurableSet (Hout p z m) μ := (Trace.hMout_of p hD hμ z (j := m + 1) (by omega)).1
  -- the in bound
  obtain ⟨hNin, hin⟩ : NullMeasurableSet (Hin p z m) μ ∧
      ENNReal.ofReal (3 / 4) * μ W0 ≤ μ (W0 ∩ Hin p z m) := by
    cases m with
    | zero =>
      exact Trace.hin0_bound hD hμ hz (hJ (epsJ 0)) (Eventually.of_forall fun f hf => hf.1.2.2)
    | succ k =>
      exact ⟨(Trace.hMin_of p hD hμ z (j := k + 1) (by omega)).1,
        Trace.hin_bound hD hμ z (j := k + 1) (by omega) (hJ (epsJ (k + 1 - 1)))
          (Eventually.of_forall fun f hf => hf.1.2.2)⟩
  have hS1 : NullMeasurableSet (W0 ∩ Hout p z m) μ := hW0N.inter hNout
  have hS2 : NullMeasurableSet (W0 ∩ Hin p z m) μ := hW0N.inter hNin
  have hfin : μ W0 ≠ ⊤ := measure_ne_top μ _
  have hui := measure_union_add_inter₀ (W0 ∩ Hout p z m) hS2
  have hsub : (W0 ∩ Hout p z m) ∪ (W0 ∩ Hin p z m) ⊆ W0 :=
    union_subset inter_subset_left inter_subset_left
  have hint : (W0 ∩ Hout p z m) ∩ (W0 ∩ Hin p z m) = W0 ∩ (Hout p z m ∩ Hin p z m) := by
    ext f; simp only [mem_inter_iff]; tauto
  rw [hint] at hui
  have hRHS : G0 ∩ Ezm p μ c7 z m ∩ Enm p μ c7 n (m + 1) z = W0 ∩ (Hout p z m ∩ Hin p z m) := by
    rw [Enm_succ_eq p μ c7 z hmn, hW0, ← inter_assoc]
  refine ⟨hW0N, ?_, ?_⟩
  · rw [hRHS]; exact hW0N.inter (hNout.inter hNin)
  · rw [hRHS]
    exact quarter_of_inclusion_exclusion (μ W0) _ _ _ _ hfin hout hin (measure_ne_top μ _) (measure_ne_top μ _)
      (measure_mono hsub) hui

/-- **The Markov step (4.18)-(4.22) of Lemma 4.11.** -/
theorem houtHinMarkovAll {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    [IsProbabilityMeasure P] {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) (hn : IsNormalizedWPGFF h P)
    (L : ℝ) : HoutHinMarkovAll p (P.map h) (Trace.c7can p.A L) P h := by
  intro z hz m n hmn G hG
  have hh : Measurable h := hn.1.measurable
  haveI : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 ‹_›
  have hμ : IsNormalizedWPGFF id (P.map h) := isNormalizedWPGFF_id_map hn
  set V : ℝ → Opens ℂ := fun ε => nbhdO ε ((ballO z (epsJ m) : Opens ℂ) : Set ℂ)ᶜ with hV
  have hGε : ∀ ε : ℝ, 0 < ε → ∃ s : Set (DistOn (V ε)), MeasurableSet s ∧
      (fun ω => restrictTo (V ε) (h ω)) ⁻¹' s = G := by
    intro ε hε
    have : MeasurableSet[fieldSigma h (V ε)] G := by
      unfold Trace.outSig fieldSigmaClosed at hG
      rw [MeasurableSpace.measurableSet_iInf] at hG
      have h1 := hG ε
      rw [MeasurableSpace.measurableSet_iInf] at h1
      exact h1 hε
    obtain ⟨s, hs, e⟩ := this
    exact ⟨s, hs, e⟩
  obtain ⟨s1, hs1, e1⟩ := hGε 1 one_pos
  set G0 : Set DistC := (restrictTo (V 1)) ⁻¹' s1 with hG0
  have hG0m : MeasurableSet G0 := (measurable_restrictTo (V 1)) hs1
  have hG0eq : h ⁻¹' G0 = G := by rw [← e1]; rfl
  have hG0ae : AEEventIn (P.map h) (Trace.outSig id z (epsJ m)) G0 := by
    unfold Trace.outSig fieldSigmaClosed
    refine aeEventIn_iInf (𝒢 := fun ε => fieldSigma id (V ε))
      (fun ε ε' hεε' => GM.fieldSigma_mono _ (fun w hw => Metric.thickening_mono hεε' _ hw)) ?_
    intro ε hε
    obtain ⟨s, hs, e⟩ := hGε ε hε
    refine ⟨(restrictTo (V ε)) ⁻¹' s, ⟨s, hs, rfl⟩, ?_⟩
    have hmeas : MeasurableSet ((restrictTo (V ε)) ⁻¹' s) := (measurable_restrictTo (V ε)) hs
    have hset : {x : DistC | x ∈ G0 ↔ x ∈ (restrictTo (V ε)) ⁻¹' s} =
        (G0 ∩ (restrictTo (V ε)) ⁻¹' s) ∪ (G0ᶜ ∩ ((restrictTo (V ε)) ⁻¹' s)ᶜ) := by
      ext x; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]; tauto
    have hsm : MeasurableSet {x : DistC | x ∈ G0 ↔ x ∈ (restrictTo (V ε)) ⁻¹' s} := by
      rw [hset]; exact (hG0m.inter hmeas).union (hG0m.compl.inter hmeas.compl)
    refine Filter.eventuallyEqSet_iff.2 ((ae_map_iff hh.aemeasurable hsm).2 (Eventually.of_forall fun ω => ?_))
    have i1 : h ω ∈ G0 ↔ ω ∈ G := by rw [← hG0eq]; rfl
    have i2 : h ω ∈ (restrictTo (V ε)) ⁻¹' s ↔ ω ∈ G := by rw [← e]; rfl
    exact i1.trans i2.symm
  obtain ⟨hN1, hN2, hineq⟩ := markov_mu hD hμ L hz hmn hG0ae
  have eL : G ∩ h ⁻¹' Ezm p (P.map h) (Trace.c7can p.A L) z m ∩
      h ⁻¹' (Enm p (P.map h) (Trace.c7can p.A L) n (m + 2) z ∩ Ezj p (P.map h) (Trace.c7can p.A L) z (m + 1)) =
      h ⁻¹' (G0 ∩ Ezm p (P.map h) (Trace.c7can p.A L) z m ∩
        (Enm p (P.map h) (Trace.c7can p.A L) n (m + 2) z ∩ Ezj p (P.map h) (Trace.c7can p.A L) z (m + 1))) := by
    rw [← hG0eq]; rfl
  have eR : G ∩ h ⁻¹' Ezm p (P.map h) (Trace.c7can p.A L) z m ∩
      h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 1) z =
      h ⁻¹' (G0 ∩ Ezm p (P.map h) (Trace.c7can p.A L) z m ∩ Enm p (P.map h) (Trace.c7can p.A L) n (m + 1) z) := by
    rw [← hG0eq]; rfl
  rw [eL, eR, ← Measure.map_apply₀ hh.aemeasurable hN1, ← Measure.map_apply₀ hh.aemeasurable hN2]
  exact hineq

end LQGBallBdyDim
