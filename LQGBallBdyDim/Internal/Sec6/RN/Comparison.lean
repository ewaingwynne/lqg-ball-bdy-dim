import LQGBallBdyDim.Internal.Sec6.RN.Lemma64

/-!
# Condition 7 of `E_{z,j}` and the comparison (4.17) of Lemma 4.11 (unit scale)

Gwynne, arXiv:1909.08588, condition 7 (`source/paper.txt` L1365-L1372, purpose L1426-L1430) and
Lemma 4.11 (L1705-).  `cond7 lo hi L` is the measurable good set of Lemma 6.4's simultaneous versions
(a measurable sub-event of the paper's condition 7, see `review/plans/G3-cond7-design.md`).

* `freezing_core`: Fubini over an independent σ-algebra.
* `freezing`: for `h|_𝔻 = 𝔥 + h̊` (Markov decomposition) and `𝒢 = σ(h|_{ℂ∖𝔻})`,
  `P(S ∩ {h|_{B_{1/3}} ∈ G'}) = ∫_S shiftKernel(G', 𝔥) dP` for `S ∈ 𝒢`.
* `comparison_4_17`: on `{𝔥 ∈ F_A}` and for `G' ⊆ cond7`, the kernel is within `[L⁻¹, L]` times
  `P[h|_{B_{1/3}} ∈ G']`; only measurability of `f ↦ law((h̊+f)|_B)(G')` is used, not joint
  measurability of the versions.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.Blueprint

namespace LQGBallBdyDim

/-- **Freezing (Fubini over an independent σ-algebra)**: if `a'` is `m𝒢`-measurable and `g` is
independent of `m𝒢` then `P(S ∩ {R(g + a') ∈ G'}) = ∫_S law(g){y | R(y + a'(ω)) ∈ G'} dP` for
`S ∈ m𝒢`. -/
theorem freezing_core {Ω : Type*} {m𝒢 mΩ : MeasurableSpace Ω} (hle : m𝒢 ≤ mΩ) {P : @Measure Ω mΩ}
    [IsProbabilityMeasure P] {E W : Type*} [MeasurableSpace E] [Add E]
    [MeasurableSpace W] (hadd : Measurable fun p : E × E => p.1 + p.2) {a' g : Ω → E} (hma' : Measurable[m𝒢] a') (hg : Measurable g)
    (hind : Indep m𝒢 (MeasurableSpace.comap g inferInstance) P) {R : E → W} (hR : Measurable R)
    {G' : Set W} (hG' : MeasurableSet G') {S : Set Ω} (hS : MeasurableSet[m𝒢] S) :
    P (S ∩ {ω | R (g ω + a' ω) ∈ G'}) =
      ∫⁻ ω in S, (P.map g) ((fun y => R (y + a' ω)) ⁻¹' G') ∂P := by
  have hSm : MeasurableSet S := hle S hS
  set I : Ω → ℝ≥0∞ := S.indicator 1 with hI
  have hmI : Measurable[m𝒢] I := measurable_const.indicator hS
  set U : Ω → ℝ≥0∞ × E := fun ω => (I ω, a' ω) with hU
  have hmU : Measurable[m𝒢] U := hmI.prodMk hma'
  have hind' : IndepFun U g P :=
    indep_of_indep_of_le_left hind hmU.comap_le
  have hmU' : Measurable U := Measurable.mono hmU hle le_rfl
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hmU'.aemeasurable hg.aemeasurable).1 hind'
  set Fn : (ℝ≥0∞ × E) × E → ℝ≥0∞ := fun p => p.1.1 * G'.indicator 1 (R (p.2 + p.1.2)) with hFn
  have hmFn : Measurable Fn := by
    refine (measurable_fst.fst).mul ?_
    exact (measurable_one.indicator hG' |>.comp (hR.comp (hadd.comp (measurable_snd.prodMk measurable_fst.snd))))
  have hT : MeasurableSet {ω | R (g ω + a' ω) ∈ G'} := by
    have : Measurable fun ω => R (g ω + a' ω) :=
      hR.comp (hadd.comp (hg.prodMk (Measurable.mono hma' hle le_rfl)))
    exact this hG'
  have e1 : P (S ∩ {ω | R (g ω + a' ω) ∈ G'}) = ∫⁻ ω, Fn ((U ω, g ω)) ∂P := by
    rw [← lintegral_indicator_one (hSm.inter hT)]
    refine lintegral_congr fun ω => ?_
    by_cases h1 : ω ∈ S <;> by_cases h2 : R (g ω + a' ω) ∈ G' <;>
      simp [hFn, hU, hI, h1, h2, Set.indicator]
  set Φ : E → ℝ≥0∞ := fun t => (P.map g) ((fun y => R (y + t)) ⁻¹' G') with hΦ
  have hmΦ : Measurable Φ := by
    have hset : MeasurableSet {p : E × E | R (p.2 + p.1) ∈ G'} :=
      (hR.comp (hadd.comp (measurable_snd.prodMk measurable_fst))) hG'
    exact measurable_measure_prodMk_left hset
  have e2 : ∫⁻ ω, Fn ((U ω, g ω)) ∂P = ∫⁻ ω, I ω * Φ (a' ω) ∂P := by
    rw [← lintegral_map hmFn (hmU'.prodMk hg), hprod,
      lintegral_prod _ hmFn.aemeasurable]
    have hin : ∀ q : ℝ≥0∞ × E, ∫⁻ y, Fn (q, y) ∂(P.map g) = q.1 * Φ q.2 := by
      intro q
      simp only [hFn]
      have hset : MeasurableSet ((fun y => R (y + q.2)) ⁻¹' G') :=
        (hR.comp (hadd.comp (measurable_id.prodMk measurable_const))) hG'
      rw [lintegral_const_mul (f := fun y => G'.indicator (1 : W → ℝ≥0∞) (R (y + q.2))) _
        (measurable_one.indicator hG' |>.comp (hR.comp (hadd.comp (measurable_id.prodMk measurable_const))))]
      congr 1
      show _ = (P.map g) ((fun y => R (y + q.2)) ⁻¹' G')
      rw [← lintegral_indicator_one hset]
      refine lintegral_congr fun y => ?_
      simp [Set.indicator]
      rfl
    simp_rw [hin]
    exact lintegral_map (f := fun x : ℝ≥0∞ × E => x.1 * Φ x.2)
      (measurable_fst.mul (hmΦ.comp measurable_snd)) hmU'
  rw [e1, e2, ← lintegral_indicator hSm]
  refine lintegral_congr fun ω => ?_
  by_cases h1 : ω ∈ S <;> simp [hI, h1, Set.indicator] <;> rfl


/-- The explicit conditional kernel: the law of `(h̊ + t)|_{B_{1/3}}` evaluated on `G'`, where `h̊ = g`
is the zero-boundary part. -/
def shiftKernel {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → DistOn (ballO 0 1))
    (G' : Set (DistOn (ballO 0 (1 / 3)))) (t : DistOn (ballO 0 1)) : ℝ≥0∞ :=
  (P.map g) ((fun y => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + t)) ⁻¹' G')

/-- **Freezing for the Markov decomposition**: given the outside σ-algebra `𝒢 = σ(h|_{ℂ∖𝔻})`, the
conditional probability of `{h|_{B_{1/3}} ∈ G'}` is the kernel `shiftKernel` evaluated at the
(`𝒢`-measurable version of the) harmonic part. -/
theorem freezing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {hhar hz : Ω → DistC} (H : IsMarkovDecomp P h (ballO 0 1) hhar hz)
    {G' : Set (DistOn (ballO 0 (1 / 3)))} (hG' : MeasurableSet G') :
    ∃ a' : Ω → DistOn (ballO 0 1),
      Measurable[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] a' ∧
      (fun ω => restrictTo (ballO 0 1) (hhar ω)) =ᵐ[P] a' ∧
      ∀ S : Set Ω, MeasurableSet[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] S →
        P (S ∩ (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' G') =
          ∫⁻ ω in S, shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∂P := by
  have hBD : ballO 0 (1 / 3) ≤ ballO 0 1 := fun x hx => ball_subset_ball (by norm_num) hx
  have hg : IsZeroBoundaryGFF (ballO 0 1) (fun ω => restrictTo (ballO 0 1) (hz ω)) P :=
    H.zeroBoundary
  have h𝒢le : fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ ≤ ‹MeasurableSpace Ω› :=
    GM.fieldSigmaClosed_le_gm hh.1.measurable _
  have hadd : Measurable fun p : DistOn (ballO 0 1) × DistOn (ballO 0 1) => p.1 + p.2 :=
    measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_fst).add
      ((measurable_distOn_apply φ).comp measurable_snd)
  obtain ⟨Gv, hGv, hGae⟩ := H.determined
  refine ⟨fun ω => restrictTo (ballO 0 1) (Gv ω), (measurable_restrictTo _).comp hGv, ?_, ?_⟩
  · filter_upwards [hGae] with ω hω
    show restrictTo (ballO 0 1) (hhar ω) = restrictTo (ballO 0 1) (Gv ω)
    rw [hω]
  · intro S hS
    have hind : Indep (fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ)
        (MeasurableSpace.comap (fun ω => restrictTo (ballO 0 1) (hz ω)) inferInstance) P := by
      refine indep_of_indep_of_le_right H.indep_outside.symm ?_
      rw [show (fun ω => restrictTo (ballO 0 1) (hz ω)) = restrictTo (ballO 0 1) ∘ hz from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_restrictTo _).comap_le
    have := freezing_core h𝒢le hadd (a' := fun ω => restrictTo (ballO 0 1) (Gv ω)) (P := P)
      (g := fun ω => restrictTo (ballO 0 1) (hz ω)) ((measurable_restrictTo _).comp hGv) hg.measurable
      hind (GM.measurable_distRes (ballO 0 (1 / 3)) (ballO 0 1)) hG' hS
    have hT : (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' G' =ᵐ[P]
        {ω | GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (restrictTo (ballO 0 1) (hz ω) +
          restrictTo (ballO 0 1) (Gv ω)) ∈ G'} := by
      refine Filter.eventuallyEq_set.2 ?_
      filter_upwards [hGae] with ω hω
      have e1 : restrictTo (ballO 0 (1 / 3)) (h ω) =
          GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (restrictTo (ballO 0 1) (hz ω) +
            restrictTo (ballO 0 1) (Gv ω)) := by
        rw [← GM.distRes_restrictTo hBD, H.1 ω, GM.restrictTo_add_gm, hω, add_comm]
      show restrictTo (ballO 0 (1 / 3)) (h ω) ∈ G' ↔ _
      rw [e1]
    rw [measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ S) hT)]
    exact this


/-- **Condition 7 of `E_{z,j}` at unit scale** (`B_{1/3}`, `F = harmClass A`): the measurable good set of
fields `x` on `B_{1/3}` for which the simultaneous versions `lo`, `hi` of Lemma 6.4 lie in `[L⁻¹, L]`.
For `x` in it, every `f ∈ F` has a version `M f` of `d law((h̊ + f)|_{B_{1/3}}) / d law(h|_{B_{1/3}})` with
`L⁻¹ ≤ M f x ≤ L`. -/
abbrev cond7 (lo hi : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞) (L : ℝ) : Set (DistOn (ballO 0 (1 / 3))) :=
  RN.goodSet lo hi L

/-- the event `{𝔥 ∈ F_A}`: the harmonic part restricted to `𝔻` is (the distribution of) some
`f ∈ harmClass A` -/
def harmPartMem (A : ℝ) {Ω : Type} (hhar : Ω → DistC) (ω : Ω) : Prop :=
  ∃ f ∈ harmClass A, ∀ φ : TestOn (ballO 0 1), restrictTo (ballO 0 1) (hhar ω) φ = ∫ x, f x * φ x

/-- **Comparison (4.17) of Lemma 4.11**.  Let `lo, hi, Mv` be the output of Lemma 6.4
(`lemma_6_4_of_majorant`) and `G' ⊆ cond7 lo hi L` measurable.  Then, with `𝒢 = σ(h|_{ℂ∖𝔻})`:
the conditional probability of `{h|_{B_{1/3}} ∈ G'}` given `𝒢` is the explicit kernel `shiftKernel`
evaluated at the `𝒢`-measurable harmonic part `a'`, and on `{𝔥 ∈ F_A}` it lies in
`[L⁻¹, L] · P[h|_{B_{1/3}} ∈ G']`, a.s. -/
theorem comparison_4_17 {A : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {hhar hz : Ω → DistC} (H : IsMarkovDecomp P h (ballO 0 1) hhar hz)
    {lo hi : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞}
    {Mv : harmClass A → DistOn (ballO 0 (1 / 3)) → ℝ≥0∞}
    (hMv : ∀ f : harmClass A,
        (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity (Mv f) =
          P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (restrictTo (ballO 0 1) (hz ω) + shiftDist f.1 f.2.1))
    (hbd : ∀ f w, lo w ≤ Mv f w ∧ Mv f w ≤ hi w) {L : ℝ} {G' : Set (DistOn (ballO 0 (1 / 3)))}
    (hG' : MeasurableSet G') (hsub : G' ⊆ cond7 lo hi L) :
    ∃ a' : Ω → DistOn (ballO 0 1),
      Measurable[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] a' ∧
      (fun ω => restrictTo (ballO 0 1) (hhar ω)) =ᵐ[P] a' ∧
      (∀ S : Set Ω, MeasurableSet[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] S →
        P (S ∩ (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' G') =
          ∫⁻ ω in S, shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∂P) ∧
      ∀ᵐ ω ∂P, harmPartMem A hhar ω →
        ENNReal.ofReal L⁻¹ * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' ≤
            shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∧
          shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ≤
            ENNReal.ofReal L * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' := by
  obtain ⟨a', ha1, ha2, ha3⟩ := freezing hh H hG'
  refine ⟨a', ha1, ha2, ha3, ?_⟩
  have hBD : ballO 0 (1 / 3) ≤ ballO 0 1 := fun x hx => ball_subset_ball (by norm_num) hx
  filter_upwards [ha2] with ω hω ⟨f, hf, hrep⟩
  have hker : shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) =
      (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity (Mv ⟨f, hf⟩) G' := by
    have hgm : Measurable fun ω => restrictTo (ballO 0 1) (hz ω) :=
      H.zeroBoundary.measurable
    have hfun : (fun y : DistOn (ballO 0 1) => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + a' ω)) =
        fun y => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + shiftDist f hf.1) := by
      funext y
      ext φ
      have h1 : a' ω (GM.testIncl _ _ φ) = ∫ x, f x * φ x := by
        rw [← hω]
        have := hrep (GM.testIncl _ _ φ)
        rw [this]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [GM.coe_testIncl hBD]
      have h2 := shiftDist_restrict f hf.1 φ
      show y (GM.testIncl _ _ φ) + a' ω (GM.testIncl _ _ φ) =
        y (GM.testIncl _ _ φ) + shiftDist f hf.1 (GM.testIncl _ _ φ)
      rw [h1]
      exact congrArg _ h2.symm
    have hmap : Measurable fun y : DistOn (ballO 0 1) =>
        GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + shiftDist f hf.1) :=
      (GM.measurable_distRes _ _).comp (measurable_distOn_iff.2 fun φ =>
        (measurable_distOn_apply φ).add_const _)
    unfold shiftKernel
    rw [hfun, hMv ⟨f, hf⟩, ← Measure.map_apply hmap hG',
      Measure.map_map hmap hgm]
    rfl
  rw [hker, withDensity_apply _ hG']
  constructor
  · calc ENNReal.ofReal L⁻¹ * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G'
        = ∫⁻ _ in G', ENNReal.ofReal L⁻¹ ∂(P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' hG' fun w hw =>
          (hsub hw).1.trans (hbd ⟨f, hf⟩ w).1
  · calc _ ≤ ∫⁻ _ in G', ENNReal.ofReal L ∂(P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) :=
          setLIntegral_mono' hG' fun w hw => (hbd ⟨f, hf⟩ w).2.trans (hsub hw).2
      _ = _ := by rw [setLIntegral_const]

end LQGBallBdyDim
