import LQGBallBdyDim.Internal.Sec6.Trace.MarkovModes
import LQGBallBdyDim.Internal.Sec6.Trace.Sufficiency
import LQGBallBdyDim.Internal.Sec6.RN.Final
import LQGMetric.Papers.LM.C1_8Lim

/-!
# Lemma 4.4: the Radon–Nikodym derivative is a function of the trace

Gwynne, arXiv:1909.08588, Lemma 4.4 (`source/paper.txt` L1458-L1470), for `U = B_{1/3}(0)` (the case
used by Lemma 4.3 and (6.25); audit S2-F3: `Ū ⊂ 𝔻`).

Let `h` be a normalized whole-plane GFF with Markov decomposition `h = 𝔥 + h̊` on `𝔻`, so that `h̊|_𝔻` is a
zero-boundary GFF on `𝔻`, and let `f` be harmonic on `𝔻`.  Then

* `lemma_4_4_trace` : if `m` is a density of the law of the inner trace of `(h̊ + f)|_U` with respect to the
  law of the inner trace of `h|_U`, then `m ∘ traceIn` is a density of the law of `(h̊ + f)|_U` with respect
  to the law of `h|_U`;
* `lemma_4_4` : such a measurable `m` exists.  The Radon–Nikodym derivative is thus a measurable function
  of the trace `traceIn (1/3) (h|_U)`, which is a.s. the family of circle modes of `h` on `∂U`
  (`ae_traceConv_field`).

Here `(h̊ + f)|_U` is written `distRes U 𝔻 (h̊ + shiftDist f)` as in `Lemma64.lean`
(`shiftDist_restrict`: on `U` the shift is `f`).

Proof: Markov property on `U` (`h = 𝔥_U + h̊_U`), so `h|_U = α + ζ` and `(h̊ + f)|_U = α' + ζ` with
`α = 𝔥_U|_U`, `α' = (𝔥_U - 𝔥 + f)|_U` harmonic and measurable w.r.t. the field outside `U`, `ζ = h̊_U|_U`
independent of it; then `Sufficiency.lean` with the statistic `traceIn` and reconstruction `traceHarm`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
open InnerProductSpace
open LQGMetric LQGMetric.Blueprint LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace LQGBallBdyDim

namespace Trace

/-- a function harmonic on the disc times a test function of the disc is integrable -/
theorem integrable_harm_mul_test {ρ : ℝ} {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ball 0 ρ))
    (φ : TestOn (ballO 0 ρ)) : Integrable fun u => g u * φ u := by
  have hc : Continuous fun u => g u * φ u := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ ball (0 : ℂ) ρ
    · exact (hg u hu).1.continuousAt.mul φ.continuous.continuousAt
    · have hns : u ∉ tsupport (φ : ℂ → ℝ) := fun h => hu (φ.tsupport_subset h)
      have hz : (fun u => g u * φ u) =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hns] with y hy
        have : φ y = 0 := by
          by_contra h
          exact hy (subset_tsupport _ h)
        simp [this]
      exact continuousAt_const.congr hz.symm
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

/-- the trace of the distribution of a harmonic function exists and determines it -/
theorem harm_trace_facts {ρ : ℝ} (hρ : 0 < ρ) {x : DistOn (ballO 0 ρ)} {g : ℂ → ℝ}
    (hx : IsFunOn (ballO 0 ρ) x g) (hg : HarmonicOnNhd g (ball 0 ρ)) :
    TraceConv ρ x (traceIn ρ x) ∧ traceHarm ρ (traceIn ρ x) = x := by
  obtain ⟨y, hy, hsum⟩ := exists_harm_coeffs hρ hg
  have hc := traceConv_of_harmonic hρ hx hg hy
  rw [hc.traceIn_eq]
  exact ⟨hc, traceHarm_of_harmonic hρ hx hg hy hsum⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h hhar hz : Ω → DistC}

/-- **Lemma 4.4** (`U = B_{1/3}(0)`), density form. -/
theorem lemma_4_4_trace (hh : IsNormalizedWPGFF h P) (H : IsMarkovDecomp P h (ballO 0 1) hhar hz)
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball 0 1)) {m : (ℕ × Bool → ℝ) → ℝ≥0∞} (hm : Measurable m)
    (hden : (P.map fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω))).withDensity m =
      P.map fun ω => traceIn (1 / 3) (GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
        (restrictTo (ballO 0 1) (hz ω) + shiftDist f hf))) :
    (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity
        (fun x => m (traceIn (1 / 3) x)) =
      P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
        (restrictTo (ballO 0 1) (hz ω) + shiftDist f hf) := by
  have hρ : (0 : ℝ) < 1 / 3 := by norm_num
  have hBD : ballO 0 (1 / 3) ≤ ballO 0 1 := fun x hx => ball_subset_ball (by norm_num) hx
  have hsubb : ball (0 : ℂ) (1 / 3) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hd : Disjoint ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ) (sphere (0 : ℂ) 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : dist x 0 < 1 / 3 := hx
    have h2 : dist x 0 = 1 := hx'
    linarith
  obtain ⟨hhar3, hz3, H3⟩ := exists_markovDecomp P hh (ballO 0 (1 / 3)) hd
  obtain ⟨Gv3, hGv3, hG3⟩ := H3.determined
  obtain ⟨Gv1, hGv1, hG1⟩ := H.determined
  have h13 : fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ ≤
      fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ :=
    LM.c18_fieldSigmaClosed_mono h (compl_subset_compl.2 hsubb)
  have h3le : fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ ≤ ‹MeasurableSpace Ω› :=
    GM.fieldSigmaClosed_le_gm hh.1.measurable _
  set fD : DistOn (ballO 0 (1 / 3)) := GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (shiftDist f hf)
    with hfD
  set α : Ω → DistOn (ballO 0 (1 / 3)) := fun ω => restrictTo (ballO 0 (1 / 3)) (Gv3 ω) with hα
  set ζ : Ω → DistOn (ballO 0 (1 / 3)) := fun ω => restrictTo (ballO 0 (1 / 3)) (hz3 ω) with hζ
  set α' : Ω → DistOn (ballO 0 (1 / 3)) := fun ω =>
    restrictTo (ballO 0 (1 / 3)) (Gv3 ω) - restrictTo (ballO 0 (1 / 3)) (Gv1 ω) + fD with hα'
  have hαG : Measurable[fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ] α :=
    (measurable_restrictTo _).comp hGv3
  have hα'G : Measurable[fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ] α' := by
    refine (@measurable_distOn_iff _ Ω (fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ) _).2
      fun φ => ?_
    have m1 : Measurable[fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ]
        fun ω => restrictTo (ballO 0 (1 / 3)) (Gv3 ω) φ :=
      (measurable_distOn_apply φ).comp hαG
    have m2 : Measurable[fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ]
        fun ω => restrictTo (ballO 0 (1 / 3)) (Gv1 ω) φ :=
      (measurable_distOn_apply φ).comp ((measurable_restrictTo _).comp (hGv1.mono h13 le_rfl))
    exact (m1.sub m2).add_const (fD φ)
  have hαm : Measurable α := hαG.mono h3le le_rfl
  have hα'm : Measurable α' := hα'G.mono h3le le_rfl
  have hζm : Measurable ζ := H3.zeroBoundary.measurable
  have hind : Indep (fieldSigmaClosed h ((ballO 0 (1 / 3) : Opens ℂ) : Set ℂ)ᶜ)
      (MeasurableSpace.comap ζ inferInstance) P := by
    refine indep_of_indep_of_le_right H3.indep_outside.symm ?_
    rw [show ζ = restrictTo (ballO 0 (1 / 3)) ∘ hz3 from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_restrictTo _).comap_le
  have hi : IndepFun α ζ P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind hαG.comap_le)
  have hi' : IndepFun α' ζ P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind hα'G.comap_le)
  have hadd : Measurable fun p : DistOn (ballO 0 (1 / 3)) × DistOn (ballO 0 (1 / 3)) => p.1 + p.2 :=
    measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_fst).add
      ((measurable_distOn_apply φ).comp measurable_snd)
  -- almost sure structure
  have d3 := ae_harm_data hρ H3
  have z3 := ae_traceConv_zero hh hρ H3
  have F1 : ∀ᵐ ω ∂P, TraceConv (1 / 3) (α ω) (traceIn (1 / 3) (α ω)) ∧
      traceHarm (1 / 3) (traceIn (1 / 3) (α ω)) = α ω := by
    filter_upwards [d3, hG3] with ω hd hG
    obtain ⟨g, y, hg, hfun, -, -⟩ := hd
    simp only [hα, ← hG]
    exact harm_trace_facts hρ hfun hg
  have F2 : ∀ᵐ ω ∂P, TraceConv (1 / 3) (α' ω) (traceIn (1 / 3) (α' ω)) ∧
      traceHarm (1 / 3) (traceIn (1 / 3) (α' ω)) = α' ω := by
    filter_upwards [d3, H.2.1, hG3, hG1] with ω hd hd1 hG hG'
    obtain ⟨g3, y, hg3, hfun3, -, -⟩ := hd
    obtain ⟨g1, hg1, hfun1⟩ := hd1
    have hg1' : HarmonicOnNhd g1 (ball 0 (1 / 3)) := hg1.mono hsubb
    have hf' : HarmonicOnNhd f (ball 0 (1 / 3)) := hf.mono hsubb
    have hharm : HarmonicOnNhd (g3 - g1 + f) (ball 0 (1 / 3)) := (hg3.sub hg1').add hf'
    refine harm_trace_facts hρ (g := g3 - g1 + f) (fun φ => ?_) hharm
    have e1 : restrictTo (ballO 0 (1 / 3)) (Gv1 ω) φ = ∫ u, g1 u * φ u := by
      rw [← hG', ← GM.distRes_restrictTo hBD]
      show restrictTo (ballO 0 1) (hhar ω) (GM.testIncl _ _ φ) = _
      rw [hfun1]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      simp only [GM.coe_testIncl hBD]
    have e3 : restrictTo (ballO 0 (1 / 3)) (Gv3 ω) φ = ∫ u, g3 u * φ u := by
      rw [← hG]; exact hfun3 φ
    have e2 : fD φ = ∫ u, f u * φ u := shiftDist_restrict f hf φ
    have i1 := integrable_harm_mul_test hg1' φ
    have i3 := integrable_harm_mul_test hg3 φ
    have i2 := integrable_harm_mul_test hf' φ
    show restrictTo (ballO 0 (1 / 3)) (Gv3 ω) φ - restrictTo (ballO 0 (1 / 3)) (Gv1 ω) φ + fD φ = _
    have I : ∫ u, (g3 - g1 + f) u * φ u =
        (∫ u, g3 u * φ u) - (∫ u, g1 u * φ u) + ∫ u, f u * φ u := by
      have : (fun u => (g3 - g1 + f) u * φ u) =
          fun u => (g3 u * φ u - g1 u * φ u) + f u * φ u := by
        funext u
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      have i4 : Integrable fun u => g3 u * φ u - g1 u * φ u := i3.sub i1
      rw [this, integral_add i4 i2, integral_sub i3 i1]
    rw [e1, e2, e3, I]
  have h2 : ∀ᵐ ω ∂P, traceIn (1 / 3) (α ω + ζ ω) = traceIn (1 / 3) (α ω) := by
    filter_upwards [F1, z3] with ω h1 hz0
    have := (h1.1.add hz0).traceIn_eq
    rwa [add_zero] at this
  have h2' : ∀ᵐ ω ∂P, traceIn (1 / 3) (α' ω + ζ ω) = traceIn (1 / 3) (α' ω) := by
    filter_upwards [F2, z3] with ω h1 hz0
    have := (h1.1.add hz0).traceIn_eq
    rwa [add_zero] at this
  have eX : (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) =ᵐ[P] fun ω => α ω + ζ ω := by
    filter_upwards [hG3] with ω hG
    simp only [hα, hζ, ← hG]
    rw [H3.1 ω, GM.restrictTo_add_gm]
  have eXf : (fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
      (restrictTo (ballO 0 1) (hz ω) + shiftDist f hf)) =ᵐ[P] fun ω => α' ω + ζ ω := by
    filter_upwards [hG3, hG1] with ω hG hG'
    have e1 : GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
        (restrictTo (ballO 0 1) (hz ω) + shiftDist f hf) =
        restrictTo (ballO 0 (1 / 3)) (hz ω) + fD := by
      rw [← GM.distRes_restrictTo hBD (hz ω)]
      ext φ; rfl
    have e2 : restrictTo (ballO 0 (1 / 3)) (h ω) =
        restrictTo (ballO 0 (1 / 3)) (hhar ω) + restrictTo (ballO 0 (1 / 3)) (hz ω) := by
      rw [H.1 ω, GM.restrictTo_add_gm]
    have e3 : restrictTo (ballO 0 (1 / 3)) (h ω) =
        restrictTo (ballO 0 (1 / 3)) (hhar3 ω) + restrictTo (ballO 0 (1 / 3)) (hz3 ω) := by
      rw [H3.1 ω, GM.restrictTo_add_gm]
    have e4 : restrictTo (ballO 0 (1 / 3)) (hz ω) = restrictTo (ballO 0 (1 / 3)) (hhar3 ω) +
        restrictTo (ballO 0 (1 / 3)) (hz3 ω) - restrictTo (ballO 0 (1 / 3)) (hhar ω) := by
      rw [← e3, e2]; abel
    rw [e1, e4]
    simp only [hα', hζ, ← hG, ← hG']
    abel
  have hτ := measurable_traceIn (1 / 3)
  have hden' : (P.map fun ω => traceIn (1 / 3) (α ω)).withDensity m =
      P.map fun ω => traceIn (1 / 3) (α' ω) := by
    have c1 : (fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω))) =ᵐ[P]
        fun ω => traceIn (1 / 3) (α ω) := by
      filter_upwards [eX, h2] with ω a b
      rw [a, b]
    have c2 : (fun ω => traceIn (1 / 3) (GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
        (restrictTo (ballO 0 1) (hz ω) + shiftDist f hf))) =ᵐ[P]
        fun ω => traceIn (1 / 3) (α' ω) := by
      filter_upwards [eXf, h2'] with ω a b
      rw [a, b]
    rw [← Measure.map_congr c1, ← Measure.map_congr c2]
    exact hden
  have key := withDensity_comp_stat_eq hadd hαm hα'm hζm hi hi' hτ (measurable_traceHarm hρ)
    (F1.mono fun ω hω => hω.2) (F2.mono fun ω hω => hω.2) h2 hm hden'
  rw [Measure.map_congr eX, Measure.map_congr eXf]
  exact key

end Trace

end LQGBallBdyDim
