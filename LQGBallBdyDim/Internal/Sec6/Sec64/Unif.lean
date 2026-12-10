import LQGBallBdyDim.Internal.Sec6.Sec64.Defs
import LQGBallBdyDim.Internal.Sec6.Trace.Canon7

/-!
# §6.4: uniformity in `(z, j)` -- law of the rescaled field, thresholds, radial circle averages

Gwynne, arXiv:1909.08588, proofs of Lemmas 6.9-6.11 (`source/paper.txt` L3470-L3600): "by the translation and
scale invariance of the law of `h` modulo additive constant the probabilities do not depend on `z` or `j`".

* `map_rescaled_eq`, `prob_rescaled_eq`: for whole-plane GFFs `h, h'`, `r, r' > 0`, centres `z, z'`, the fields
  `h(r·+z) - h_r(z)` and `h'(r'·+z') - h'_{r'}(z')` have the same law (`GFFLaw.map_eq_of_normalized_ae`).
* `exists_measure_tail_le`: an a.e. finite a.e.-measurable `X` has `μ{X > t} ≤ δ` for large `t`.
* `psiRad`: `sup_{q ∈ ℚ ∩ (1/3, 6)} |g_q(0)|`.  `ae_abs_circleAvg_sub_le_psiRad`: a.s., for every countable family of
  radii `r ∈ [ε/3, 6ε]`, `|h_r(z) - h_ε(z)| ≤ psiRad (h(ε·+z) - h_ε(z))` (through a jointly continuous version of the
  circle-average process; no termwise transport of the mollifiers is needed).
* `exists_psi_tail`: a threshold `t(δ)` with `P[psiRad (h(ε·+z) - h_ε(z)) > t] ≤ δ`, uniformly in `Ω, P, h, z, ε`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter
open scoped ENNReal Topology

namespace LQGBallBdyDim

theorem exists_measure_tail_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {X : α → ℝ≥0∞} (hX : AEMeasurable X μ) (hfin : ∀ᵐ a ∂μ, X a < ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ t : ℝ, μ {a | ENNReal.ofReal t < X a} ≤ δ := by
  set s : ℕ → Set α := fun n => {a | ENNReal.ofReal (n : ℝ) < X a} with hs
  have hms : ∀ n, NullMeasurableSet (s n) μ := fun n => hX.nullMeasurable measurableSet_Ioi
  have hanti : Antitone s := fun m n hmn a ha =>
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by exact_mod_cast hmn)) ha
  have hlim := tendsto_measure_iInter_atTop hms hanti ⟨0, measure_ne_top _ _⟩
  have h0 : μ (⋂ n, s n) = 0 := by
    refine measure_mono_null (fun a ha => ?_) (ae_iff.1 hfin)
    simp only [mem_iInter, hs, mem_ofPred_eq] at ha
    simp only [mem_ofPred_eq, not_lt]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    exact absurd (ha n) (by simpa using hn.le)
  rw [h0] at hlim
  have := (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hδ))).and (eventually_ge_atTop 0)
  obtain ⟨n, hn, -⟩ := this.exists
  exact ⟨n, hn.le⟩

/-! ### Law of the rescaled field -/

section Law

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {h : Ω → DistC} {h' : Ω' → DistC}

theorem map_rescaled_eq (hh : IsWholePlaneGFF h P) (hh' : IsWholePlaneGFF h' P') {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (z z' : ℂ) :
    P.map (fun ω => rescaledField r z (h ω)) = P'.map (fun ω => rescaledField r' z' (h' ω)) :=
  Trace.map_eq_of_isNormalized (isNormalizedWPGFF_rescaledField hh hr z)
    (isNormalizedWPGFF_rescaledField hh' hr' z')

theorem prob_rescaled_eq (hh : IsWholePlaneGFF h P) (hh' : IsWholePlaneGFF h' P') {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (z z' : ℂ) {S : Set DistC} (hS : MeasurableSet S) :
    P ((fun ω => rescaledField r z (h ω)) ⁻¹' S) = P' ((fun ω => rescaledField r' z' (h' ω)) ⁻¹' S) := by
  have hm : Measurable fun ω => rescaledField r z (h ω) := (measurable_rescaledField r z).comp hh.measurable
  have hm' : Measurable fun ω => rescaledField r' z' (h' ω) :=
    (measurable_rescaledField r' z').comp hh'.measurable
  rw [← Measure.map_apply hm hS, ← Measure.map_apply hm' hS, map_rescaled_eq hh hh' hr hr' z z']

/-- **Uniform thresholds from a.s. finiteness.**  If `X : DistC → ℝ≥0∞` is measurable and `X (h ω) < ∞` a.s. for every
whole-plane GFF, then `P[X(h(ε·+z) - h_ε(z)) > t] ≤ δ` for one `t` serving all `(Ω, P, h, z, ε)`. -/
theorem exists_rescaled_tail_le {X : DistC → ℝ≥0∞} (hX : Measurable X)
    (hfin : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC},
      IsWholePlaneGFF h P → ∀ᵐ ω ∂P, X (h ω) < ∞)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ t : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC},
      IsWholePlaneGFF h P → ∀ (z : ℂ) {ε : ℝ}, 0 < ε →
      P {ω | ENNReal.ofReal t < X (rescaledField ε z (h ω))} ≤ δ := by
  obtain ⟨Ω₀, m₀, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  have hg₀ := isWholePlaneGFF_rescaledField hh₀ one_pos (0 : ℂ)
  obtain ⟨t, ht⟩ := exists_measure_tail_le P₀
    (X := fun ω => X (rescaledField 1 0 (h₀ ω)))
    (hX.comp ((measurable_rescaledField 1 0).comp hh₀.measurable)).aemeasurable (hfin P₀ hg₀) hδ
  refine ⟨t, fun {Ω} _ P _ {h} hh z ε hε => ?_⟩
  have hS : MeasurableSet {g : DistC | ENNReal.ofReal t < X g} := measurableSet_lt measurable_const hX
  have := prob_rescaled_eq hh hh₀ hε one_pos z 0 hS
  exact this ▸ ht

end Law

/-! ### Radial sup of circle averages -/

/-- `sup_{q ∈ ℚ ∩ (1/3, 6)} |g_q(0)|` -/
def psiRad (g : DistC) : ℝ≥0∞ :=
  ⨆ q : ℚ, ⨆ _ : ((1 : ℝ) / 3 < q ∧ (q : ℝ) < 6), ENNReal.ofReal |circleAvg g (q : ℝ) 0|

theorem measurable_psiRad : Measurable psiRad :=
  Measurable.iSup fun _ => Measurable.iSup_Prop _
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_circleAvg_left _ 0)))

theorem Icc_subset_closure_rat {a b : ℝ} (hab : a < b) :
    Icc a b ⊆ closure (Ioo a b ∩ range (Rat.cast : ℚ → ℝ)) := by
  have h1 : Ioo a b ⊆ closure (Ioo a b ∩ range (Rat.cast : ℚ → ℝ)) :=
    Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_Ioo
  rw [← closure_Ioo hab.ne]
  exact closure_minimal h1 isClosed_closure

theorem ae_psiRad_lt_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → DistC} (hg : IsWholePlaneGFF g P) : ∀ᵐ ω ∂P, psiRad (g ω) < ∞ := by
  obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hg
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, (1 : ℝ) / 3 < q → circleAvg (g ω) (q : ℝ) 0 = H (q : ℝ) 0 ω := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (1 : ℝ) / 3 < q
    · filter_upwards [hH.ae_eq (q : ℝ) (by linarith) 0] with ω hω _ using hω.symm
    · exact Filter.Eventually.of_forall fun ω h => absurd h hq
  filter_upwards [hq] with ω hω
  have hc : ContinuousOn (fun s : ℝ => H s 0 ω) (Icc (1 / 3) 6) := by
    have := hH.cont ω
    have hmap : ContinuousOn (fun s : ℝ => (s, (0 : ℂ))) (Icc (1 / 3) 6) := by fun_prop
    refine this.comp hmap fun s hs => ⟨?_, mem_univ _⟩
    exact lt_of_lt_of_le (by norm_num) hs.1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 3 : ℝ)) (b := 6)).exists_bound_of_continuousOn hc
  refine lt_of_le_of_lt (iSup_le fun q => iSup_le fun hq => ?_) (ENNReal.ofReal_lt_top (r := C))
  rw [hω q hq.1]
  exact ENNReal.ofReal_le_ofReal (by simpa using hC (q : ℝ) ⟨hq.1.le, hq.2.le⟩)

/-- a.s., for every countable family of radii `r ∈ [ε/3, 6ε]`: `|h_r(z) - h_ε(z)| ≤ psiRad(h(ε·+z) - h_ε(z))` -/
theorem ae_abs_circleAvg_sub_le_psiRad {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ) {ε : ℝ} (hε : 0 < ε) {R : Set ℝ} (hR : R.Countable) :
    ∀ᵐ ω ∂P, ∀ r ∈ R, ε / 3 ≤ r → r ≤ 6 * ε →
      ENNReal.ofReal |circleAvg (h ω) r z - circleAvg (h ω) ε z| ≤ psiRad (rescaledField ε z (h ω)) := by
  obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hh
  have hH' := isCircleAvgVersion_rescaled hh hH hε z
  have h1 : ∀ᵐ ω ∂P, ∀ q : ℚ, (1 : ℝ) / 3 < q →
      circleAvg (rescaledField ε z (h ω)) (q : ℝ) 0 = H (ε * q) ((ε : ℂ) * 0 + z) ω - H ε z ω := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (1 : ℝ) / 3 < q
    · filter_upwards [hH'.ae_eq (q : ℝ) (by linarith) 0] with ω hω _ using hω.symm
    · exact Filter.Eventually.of_forall fun ω h => absurd h hq
  have h2 : ∀ᵐ ω ∂P, ∀ r ∈ R, 0 < r → circleAvg (h ω) r z = H r z ω := by
    rw [ae_ball_iff hR]
    intro r hr
    by_cases hr0 : 0 < r
    · filter_upwards [hH.ae_eq r hr0 z] with ω hω _ using hω.symm
    · exact Filter.Eventually.of_forall fun ω h => absurd h hr0
  filter_upwards [h1, h2, hH.ae_eq ε hε z] with ω hω1 hω2 hω3 r hrR hr1 hr2
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
  rw [hω2 r hrR hr0, ← hω3]
  set F : ℝ → ℝ := fun s => H (ε * s) ((ε : ℂ) * 0 + z) ω - H ε z ω with hF
  have hFc : ContinuousOn F (Icc (1 / 3) 6) := by
    have := hH.cont ω
    have hmap : ContinuousOn (fun s : ℝ => (ε * s, (ε : ℂ) * 0 + z)) (Icc (1 / 3) 6) := by fun_prop
    refine ((this.comp hmap fun s hs => ⟨?_, mem_univ _⟩).sub continuousOn_const)
    exact mul_pos hε (lt_of_lt_of_le (by norm_num) hs.1)
  set T : Set ℝ := Icc (1 / 3) 6 ∩ (fun s => ENNReal.ofReal |F s|) ⁻¹' Iic (psiRad (rescaledField ε z (h ω))) with hT
  have hcont : ContinuousOn (fun s => ENNReal.ofReal |F s|) (Icc (1 / 3) 6) :=
    ENNReal.continuous_ofReal.comp_continuousOn (continuous_abs.comp_continuousOn hFc)
  have hTc : IsClosed T := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ioo (1 / 3 : ℝ) 6 ∩ range (Rat.cast : ℚ → ℝ) ⊆ T := by
    rintro s ⟨hs, q, rfl⟩
    refine ⟨⟨hs.1.le, hs.2.le⟩, ?_⟩
    show ENNReal.ofReal |F q| ≤ _
    have e : F q = circleAvg (rescaledField ε z (h ω)) (q : ℝ) 0 := (hω1 q hs.1).symm
    rw [e]
    exact le_iSup₂_of_le q ⟨hs.1, hs.2⟩ le_rfl
  have hIcc : Icc (1 / 3 : ℝ) 6 ⊆ T :=
    (Icc_subset_closure_rat (by norm_num : (1 / 3 : ℝ) < 6)).trans (closure_minimal hsub hTc)
  have hs0 : r / ε ∈ Icc (1 / 3 : ℝ) 6 := by
    constructor
    · rw [le_div_iff₀ hε]; linarith
    · rw [div_le_iff₀ hε]; linarith
  have := (hIcc hs0).2
  have e2 : F (r / ε) = H r z ω - H ε z ω := by
    simp only [hF]
    rw [mul_div_cancel₀ _ hε.ne']
    simp
  simpa [e2] using this

/-- **Uniform tail of the radial sup.**  `P[psiRad (h(ε·+z) - h_ε(z)) > t] ≤ δ` for `t = t(δ)`, uniformly. -/
theorem exists_psi_tail {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ t : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC},
      IsWholePlaneGFF h P → ∀ (z : ℂ) {ε : ℝ}, 0 < ε →
      P {ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ≤ δ :=
  exists_rescaled_tail_le measurable_psiRad (fun {_} _ _ _ {_} hh => ae_psiRad_lt_top hh) hδ

end LQGBallBdyDim
