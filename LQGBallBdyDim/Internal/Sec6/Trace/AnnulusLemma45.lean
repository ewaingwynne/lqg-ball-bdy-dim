import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusSigma
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusCircle
import LQGBallBdyDim.Internal.Sec4.HarmConds
import LQGBallBdyDim.Infrastructure.GFF.WholePlaneMarkov

/-!
# Lemma 4.5: the Markov property of the annulus field for `H^{in}`, `H^{out}`

Gwynne, arXiv:1909.08588, Lemma 4.5 (`source/paper.txt` L1480-L1600).  Let `μ` be the law of a normalized
whole-plane GFF `h` (the identity field on `DistC`).

* (`lemma45_in`) for `j ≥ 1` there is a measurable `hz` (the zero-boundary part of the Markov decomposition of
  `h - h_{ε_{j-1}}(z)` on `A_{ε_j/3,ε_j}(z)`) such that for every measurable event `G` of the form
  `{restrictTo U (h^{in}_{z,j}) ∈ S, (hz, modes of h on ∂B_{ε_j}(z)) ∈ R}` (`U = A_{ε_j/2,ε_j}(z)`),
  `μ[1_G | σ] = ψ(modes)` a.s. for both `σ = innerAnnSigma z j` and `σ = annTraceSigma z j`.
* (`lemma45_out`) the same for `h^{out}_{z,j-1}`, with `σ = outCircSigma z j` and `annTraceSigma z j`.

The circle averages of `hz` are identified a.s. (`circleAvg_hz_in`, `circleAvg_hz_out`), which is what the
circle conjuncts of `H^{in}`, `H^{out}` need.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (fieldSigma fieldSigmaClosed nbhdO annulus)

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω]

theorem indep_comap_congr {P : Measure Ω} {𝒦 : MeasurableSpace Ω} {β : Type*} [mβ : MeasurableSpace β]
    {f f' : Ω → β} (h : Indep (MeasurableSpace.comap f mβ) 𝒦 P) (hae : f =ᵐ[P] f') :
    Indep (MeasurableSpace.comap f' mβ) 𝒦 P := by
  rw [Indep_iff] at h ⊢
  intro t1 t2 ht1 ht2
  obtain ⟨s, hs, rfl⟩ := ht1
  have e : f' ⁻¹' s =ᵐ[P] f ⁻¹' s := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae] with ω hω
    simp [hω]
  have := h (f ⁻¹' s) t2 ⟨s, hs, rfl⟩ ht2
  rw [measure_congr (e.inter (Filter.EventuallyEq.refl _ t2)), measure_congr e]
  exact this

theorem exists_measurable_sub_version {P : Measure DistC} {X hhar hz : DistC → DistC} {V : Opens ℂ}
    (hX : Measurable X) (H : IsMarkovDecomp P X V hhar hz) :
    ∃ hz' : DistC → DistC, Measurable hz' ∧ hz' =ᵐ[P] hz := by
  obtain ⟨G, hG, hae⟩ := H.determined
  have hG' : Measurable G := hG.mono (GM.fieldSigmaClosed_le_gm hX _) le_rfl
  refine ⟨fun f => X f - G f, ?_, ?_⟩
  · refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun f => X f φ - G f φ
    exact ((measurable_distOn_apply φ).comp hX).sub ((measurable_distOn_apply φ).comp hG')
  · filter_upwards [hae] with f hf
    have h1 : X f = hhar f + hz f := H.1 f
    show X f - G f = hz f
    rw [← hf, h1]; abel


/-- the Markov decomposition of the centred field `h - h_{e'}(z)` on `A_{a,b}(z)`, `b ≤ e'`, with a
measurable zero-boundary part -/
theorem exists_markov_centered {μ : Measure DistC} [IsProbabilityMeasure μ] (hμ : IsNormalizedWPGFF id μ)
    (z : ℂ) {a b e' : ℝ} (hb : b ≤ e') (he' : 0 < e') :
    ∃ hhar hz hz' : DistC → DistC,
      IsMarkovDecomp μ (fun f => centerAt e' z f) (annulus z a b) hhar hz ∧ Measurable hz' ∧ hz' =ᵐ[μ] hz := by
  have hX : IsWholePlaneGFF (fun f : DistC => centerAt e' z (id f)) μ := isWholePlaneGFF_centerAt hμ.1 z e'
  have hn : ∀ᵐ f ∂μ, circleAvg (centerAt e' z f) e' z = 0 := ae_circleAvg_centerAt_self hμ.1 z he'
  have hV : Disjoint ((annulus z a b : Opens ℂ) : Set ℂ) (sphere z e') := by
    refine Set.disjoint_left.2 fun u hu hs => ?_
    obtain ⟨h1, h2⟩ : a < ‖u - z‖ ∧ ‖u - z‖ < b := hu
    rw [mem_sphere_iff_norm] at hs
    linarith
  obtain ⟨hhar, hz, H⟩ := exists_markovDecomp_circle μ hX he' z hn (annulus z a b) hV
  obtain ⟨hz', hm, hae⟩ := exists_measurable_sub_version (measurable_centerAt e' z) H
  exact ⟨hhar, hz, hz', H, hm, hae⟩


/-- **Lemma 4.5 for `H^{in}`** (see the module docstring). -/
theorem lemma45_in {μ : Measure DistC} [IsProbabilityMeasure μ] (hμ : IsNormalizedWPGFF id μ) (z : ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ hz : DistC → DistC, Measurable hz ∧
      (∀ᵐ f ∂μ, ∀ r ∈ ratRadii (epsJ j / 2) (epsJ j), r < epsJ j →
        circleAvg f r z - circleAvg f (epsJ j) z -
          (circleAvg f (epsJ j / 3) z - circleAvg f (epsJ j) z) * (Real.log (epsJ j / r) / Real.log 3) =
            circleAvg (hz f) r z) ∧
      ∀ {S : Set (DistOn (annulus z (epsJ j / 2) (epsJ j)))} {R : Set (DistC × ((ℕ → ℝ) × (ℕ → ℝ)))},
        MeasurableSet S → MeasurableSet R → ∃ ψ : ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ, Measurable ψ ∧
          (μ[{f | restrictTo (annulus z (epsJ j / 2) (epsJ j)) (fieldIn z j f) ∈ S ∧
              (hz f, nzModes z (epsJ j) f) ∈ R}.indicator (fun _ => (1 : ℝ)) | innerAnnSigma z j]
            =ᵐ[μ] fun f => ψ (nzModes z (epsJ j) f)) ∧
          (μ[{f | restrictTo (annulus z (epsJ j / 2) (epsJ j)) (fieldIn z j f) ∈ S ∧
              (hz f, nzModes z (epsJ j) f) ∈ R}.indicator (fun _ => (1 : ℝ)) | annTraceSigma z j]
            =ᵐ[μ] fun f => ψ (nzModes z (epsJ j) f)) := by
  have he := epsJ_pos j
  have he' := epsJ_pos (j - 1)
  have hlt := epsJ_lt_third hj
  have ha : 0 < epsJ j / 3 := by linarith
  have ham : epsJ j / 3 < epsJ j / 2 := by linarith
  have hmb : epsJ j / 2 < epsJ j := by linarith
  have hab : epsJ j / 3 < epsJ j := by linarith
  have hbe : epsJ j ≤ epsJ (j - 1) := by linarith
  obtain ⟨hhar, hz, hz', H, hm, hae⟩ := exists_markov_centered hμ z (a := epsJ j / 3) hbe he'
  have hX : IsWholePlaneGFF (fun f : DistC => centerAt (epsJ (j - 1)) z (id f)) μ :=
    isWholePlaneGFF_centerAt hμ.1 z _
  have hM := modeVar_centerAt hμ z he'
  refine ⟨hz', hm, ?_, ?_⟩
  · -- circle averages
    rw [ae_ball_iff (countable_ratRadii _ _)]
    intro r hr
    have hr1 : epsJ j / 2 ≤ r := hr.1
    have hr0 : 0 < r := by linarith
    by_cases hrb : r < epsJ j
    · filter_upwards [ae_circleAvg_decomp hX hM ha hab (by linarith : epsJ j / 3 < r) hrb H,
        ae_circleAvg_centerAt hμ.1 z (epsJ (j - 1)) hr0, ae_circleAvg_centerAt hμ.1 z (epsJ (j - 1)) he,
        ae_circleAvg_centerAt hμ.1 z (epsJ (j - 1)) ha, hae] with f h1 hcr hcb hca hz'z
      intro _
      have hl : Real.log (epsJ j / (epsJ j / 3)) = Real.log 3 := by
        congr 1; field_simp
      simp only [id] at h1 hcr hcb hca
      rw [hl] at h1
      rw [hcr, hcb, hca] at h1
      rw [hz'z]
      linear_combination h1
    · exact Eventually.of_forall fun f h => absurd h hrb
  · intro S R hS hR
    have hY := ae_identity_in (P := μ) (h := id) hμ z ha ham hmb he' H
    have hY' : ∀ᵐ f ∂μ, ∀ ψ : TestC, tsupport (ψ : ℂ → ℝ) ⊆ ((annulus z (epsJ j / 2) (epsJ j) : Opens ℂ) : Set ℂ) →
        fieldIn z j f ψ = hz' f ψ + ∫ u, FmOut (epsJ j / 3) (epsJ j) z (nzModes z (epsJ j) f) u * ψ u := by
      filter_upwards [hY, hae] with f hf hzf ψ hψ
      rw [hzf]
      exact hf ψ hψ
    obtain ⟨ψ, hψm, hψ⟩ := exists_condExp_eq_comp (P := μ) (hz := hz') (Y := fieldIn z j) hm
      (annulus z (epsJ j / 2) (epsJ j)) (FmOut (epsJ j / 3) (epsJ j) z)
      (measurable_FmOut (epsJ j / 3) (epsJ j) z) (τ := fun f => nzModes z (epsJ j) f) hY' hS hR
    refine ⟨ψ, hψm, ?_, ?_⟩
    · -- the inner annulus σ-algebra
      have hΨ' : Measurable[fieldSigmaClosed (fun f : DistC => centerAt (epsJ (j - 1)) z f)
          ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ]
          fun f => restrictTo (annulus z (epsJ j) (6 * epsJ j)) (centerAt (epsJ j) z (centerAt (epsJ (j - 1)) z f)) :=
        measurable_centerAt_restrict_closed (fun f : DistC => centerAt (epsJ (j - 1)) z f) _
          (annulus_subset_compl_annulus le_rfl) z he (sphere_subset_compl_annulus' z (Or.inr le_rfl))
      have haeΨ : (fun f => restrictTo (annulus z (epsJ j) (6 * epsJ j)) (centerAt (epsJ j) z f)) =ᵐ[μ]
          fun f => restrictTo (annulus z (epsJ j) (6 * epsJ j)) (centerAt (epsJ j) z (centerAt (epsJ (j - 1)) z f)) := by
        filter_upwards [ae_circleAvg_centerAt hμ.1 z (epsJ (j - 1)) he] with f hf
        refine DFunLike.ext _ _ fun φ => ?_
        show centerAt (epsJ j) z f (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := annulus z (epsJ j) (6 * epsJ j))
            (Ω₂ := ⊤) φ) = centerAt (epsJ j) z (centerAt (epsJ (j - 1)) z f) (TestFunction.monoCLM ℝ (n₁ := ⊤)
            (n₂ := ⊤) (Ω₁ := annulus z (epsJ j) (6 * epsJ j)) (Ω₂ := ⊤) φ)
        simp only [id] at hf
        rw [centerAt_apply, centerAt_apply, centerAt_apply, hf]
        ring
      have hind := indep_comap_congr (indep_comap_of_ae H hΨ' haeΨ) hae.symm
      obtain ⟨τ', hτ'm, hτ'⟩ := exists_ae_measurable_nzModes (isWholePlaneGFF_centerAt hμ.1 z (epsJ j)) z he
        (by linarith : epsJ j < 6 * epsJ j) (r := epsJ j) ⟨le_rfl, by linarith⟩
      refine hψ (innerAnnSigma z j) (innerAnnSigma_le z j) hind τ' hτ'm ?_
      filter_upwards [hτ'] with f hf
      rw [← hf]
      exact (nzModes_centerAt (epsJ j) z f z (epsJ j)).symm
    · -- the two-circle trace σ-algebra
      have hΨ' : Measurable[fieldSigmaClosed (fun f : DistC => centerAt (epsJ (j - 1)) z f)
          ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ] (annTrace z j) :=
        (measurable_circTrace_closed (fun f : DistC => centerAt (epsJ (j - 1)) z f) z he
          (sphere_subset_compl_annulus' z (Or.inr le_rfl))).prodMk
          (measurable_circTrace_closed (fun f : DistC => centerAt (epsJ (j - 1)) z f) z (by linarith)
            (sphere_subset_compl_annulus' z (Or.inr (by linarith))))
      have hind := indep_comap_congr (indep_comap_of_ae H hΨ' (Filter.EventuallyEq.refl _ _)) hae.symm
      have hmeas : Measurable[annTraceSigma z j] fun f => nzModes z (epsJ j) f := by
        have hΘ : Measurable fun x : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) =>
            ((fun k : ℕ => if k = 0 then (0 : ℝ) else x.1.1.2 k), (fun k : ℕ => if k = 0 then (0 : ℝ) else x.1.2 k)) := by
          refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) (measurable_pi_iff.2 fun k => ?_)
          · by_cases hk : k = 0
            · simp only [hk, ite_true]; exact measurable_const
            · simp only [hk, ite_false]
              exact (measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
          · by_cases hk : k = 0
            · simp only [hk, ite_true]; exact measurable_const
            · simp only [hk, ite_false]
              exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
        have h2 : Measurable[annTraceSigma z j] (annTrace z j) := comap_measurable _
        have h3 := hΘ.comp h2
        convert h3 using 1
        funext f
        rw [← nzModes_centerAt (epsJ (j - 1)) z f z (epsJ j)]
        rfl
      refine hψ (annTraceSigma z j) (annTraceSigma_le z j) hind _ hmeas Filter.EventuallyEq.rfl



/-- **Lemma 4.5 for `H^{out}_{z,j-1}`** (see the module docstring). -/
theorem lemma45_out {μ : Measure DistC} [IsProbabilityMeasure μ] (hμ : IsNormalizedWPGFF id μ) (z : ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ hz : DistC → DistC, Measurable hz ∧
      (∀ᵐ f ∂μ, ∀ r ∈ ratRadii (epsJ (j - 1) / 3) (epsJ (j - 1) / 2),
        circleAvg f r z - circleAvg f (epsJ (j - 1)) z =
          if r = epsJ (j - 1) / 3 then (circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f)).1.1
          else (circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f)).1.1 *
            (Real.log (epsJ (j - 1) / r) / Real.log (epsJ (j - 1) / (epsJ (j - 1) / 3))) +
            circleAvg (hz f) r z) ∧
      ∀ {S : Set (DistOn (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2)))}
        {R : Set (DistC × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)))},
        MeasurableSet S → MeasurableSet R → ∃ ψ : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) → ℝ, Measurable ψ ∧
          (μ[{f | restrictTo (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2)) (fieldOut z (j - 1) f) ∈ S ∧
              (hz f, circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f)) ∈ R}.indicator
                (fun _ => (1 : ℝ)) | outCircSigma z j]
            =ᵐ[μ] fun f => ψ (circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f))) ∧
          (μ[{f | restrictTo (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2)) (fieldOut z (j - 1) f) ∈ S ∧
              (hz f, circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f)) ∈ R}.indicator
                (fun _ => (1 : ℝ)) | annTraceSigma z j]
            =ᵐ[μ] fun f => ψ (circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f))) := by
  have he := epsJ_pos (j - 1)
  have hej := epsJ_pos j
  have hlt := epsJ_lt_third hj
  have ha : 0 < epsJ (j - 1) / 3 := by linarith
  have ham : epsJ (j - 1) / 3 < epsJ (j - 1) / 2 := by linarith
  have hmb : epsJ (j - 1) / 2 < epsJ (j - 1) := by linarith
  have hab : epsJ (j - 1) / 3 < epsJ (j - 1) := by linarith
  obtain ⟨hhar, hz, hz', H, hm, hae⟩ := exists_markov_centered hμ z (a := epsJ (j - 1) / 3) (le_refl (epsJ (j - 1))) he
  have hX : IsWholePlaneGFF (fun f : DistC => centerAt (epsJ (j - 1)) z (id f)) μ :=
    isWholePlaneGFF_centerAt hμ.1 z _
  have hM := modeVar_centerAt hμ z he
  refine ⟨hz', hm, ?_, ?_⟩
  · rw [ae_ball_iff (countable_ratRadii _ _)]
    intro r hr
    have hr1 : epsJ (j - 1) / 3 ≤ r := hr.1
    have hr2 : r ≤ epsJ (j - 1) / 2 := hr.2.1
    have hr0 : 0 < r := by linarith
    by_cases hra : r = epsJ (j - 1) / 3
    · filter_upwards [ae_circleAvg_centerAt hμ.1 z (epsJ (j - 1)) ha] with f hf
      simp only [id] at hf
      simp only [hra, ite_true]
      show _ = circleAvg (centerAt (epsJ (j - 1)) z f) (epsJ (j - 1) / 3) z
      rw [hf, ← hra]
    · filter_upwards [ae_circleAvg_decomp hX hM ha hab (lt_of_le_of_ne hr1 (Ne.symm hra))
        (by linarith : r < epsJ (j - 1)) H,
        ae_circleAvg_centerAt hμ.1 z (epsJ (j - 1)) hr0,
        ae_circleAvg_centerAt_self hμ.1 z he, hae] with f h1 hcr hcb hz'z
      simp only [id] at h1 hcr hcb
      simp only [hra, ite_false]
      show _ = circleAvg (centerAt (epsJ (j - 1)) z f) (epsJ (j - 1) / 3) z * _ + _
      rw [hcb] at h1
      rw [hz'z]
      linear_combination h1 - hcr
  · intro S R hS hR
    have hY := ae_identity_out (P := μ) (h := id) hμ z ha ham hmb H
    have hY' : ∀ᵐ f ∂μ, ∀ ψ : TestC, tsupport (ψ : ℂ → ℝ) ⊆
        ((annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2) : Opens ℂ) : Set ℂ) →
        fieldOut z (j - 1) f ψ = hz' f ψ + ∫ u, FmIn (epsJ (j - 1) / 3) (epsJ (j - 1)) z
          (circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f)) u * ψ u := by
      filter_upwards [hY, hae] with f hf hzf ψ hψ
      rw [hzf]
      exact hf ψ hψ
    obtain ⟨ψ, hψm, hψ⟩ := exists_condExp_eq_comp (P := μ) (hz := hz') (Y := fieldOut z (j - 1)) hm
      (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2)) (FmIn (epsJ (j - 1) / 3) (epsJ (j - 1)) z)
      (measurable_FmIn (epsJ (j - 1) / 3) (epsJ (j - 1)) z)
      (τ := fun f => circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f)) hY' hS hR
    have hτ𝒢 : Measurable[fieldSigmaClosed (fun f : DistC => centerAt (epsJ (j - 1)) z f)
        ((annulus z (epsJ (j - 1) / 3) (epsJ (j - 1)) : Opens ℂ) : Set ℂ)ᶜ]
        fun f => circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f) :=
      measurable_circTrace_closed (fun f : DistC => centerAt (epsJ (j - 1)) z f) z ha
        (sphere_subset_compl_annulus' z (Or.inl le_rfl))
    refine ⟨ψ, hψm, ?_, ?_⟩
    · have hind := indep_comap_congr (indep_comap_of_ae H hτ𝒢 (Filter.EventuallyEq.refl _ _)) hae.symm
      exact hψ (outCircSigma z j) (outCircSigma_le z j) hind _ (comap_measurable _) Filter.EventuallyEq.rfl
    · have hΨ' : Measurable[fieldSigmaClosed (fun f : DistC => centerAt (epsJ (j - 1)) z f)
          ((annulus z (epsJ (j - 1) / 3) (epsJ (j - 1)) : Opens ℂ) : Set ℂ)ᶜ] (annTrace z j) :=
        (measurable_circTrace_closed (fun f : DistC => centerAt (epsJ (j - 1)) z f) z hej
          (sphere_subset_compl_annulus' z (Or.inl hlt.le))).prodMk hτ𝒢
      have hind := indep_comap_congr (indep_comap_of_ae H hΨ' (Filter.EventuallyEq.refl _ _)) hae.symm
      have hmeas : Measurable[annTraceSigma z j]
          fun f => circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f) :=
        measurable_snd.comp (comap_measurable (annTrace z j))
      exact hψ (annTraceSigma z j) (annTraceSigma_le z j) hind _ hmeas Filter.EventuallyEq.rfl

end Trace

end LQGBallBdyDim
