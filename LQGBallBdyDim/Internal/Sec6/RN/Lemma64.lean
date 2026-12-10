import LQGBallBdyDim.Internal.Sec6.RN.Lemma65

/-!
# Lemma 6.4 (unit scale, `s = s₀ = 1/3`, `r = 1/2`): comparison with the whole-plane field

Gwynne, arXiv:1909.08588, Lemma 6.4 (`source/paper.txt` L3246-L3262) and its proof (L3369-L3377).
For a normalized whole-plane GFF `h` with Markov decomposition `h|_𝔻 = 𝔥 + h̊` (`V = 𝔻`, disjoint from
`∂𝔻`), the sandwich of `Lemma65` is taken against the law of `h|_{B_{1/3}}` itself (it is mutually
absolutely continuous with that of `h̊|_{B_{1/3}}` by `plane_mutually_ac`), so no chain rule is needed.
`lemma_6_4_of_majorant` (conditional on a `GaussMajorant`, distinct name) gives simultaneous versions
`M f` of `d law((h̊ + f)|_{B_{1/3}}) / d law(h|_{B_{1/3}})` with pointwise bounds `lo ≤ M f ≤ hi` and a
constant `L` with `L⁻¹ ≤ lo`, `hi ≤ L` with probability `≥ 1 - ε` (inequality (6.10) uniform in `f ∈ F`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.Blueprint

namespace LQGBallBdyDim

/-- **Lemma 6.4** (conditional on a `GaussMajorant`; unit scale, `s = s₀ = 1/3`, `r = 1/2`). -/
theorem lemma_6_4_of_majorant {A : ℝ} (M : GaussMajorant A) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {hhar hz : Ω → DistC} (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) :
    ∃ (lo hi : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞)
      (Mv : harmClass A → DistOn (ballO 0 (1 / 3)) → ℝ≥0∞),
      Measurable lo ∧ Measurable hi ∧ (∀ f, Measurable (Mv f)) ∧
      (∀ f : harmClass A,
        (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity (Mv f) =
          P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (restrictTo (ballO 0 1) (hz ω) + shiftDist f.1 f.2.1)) ∧
      (∀ f w, lo w ≤ Mv f w ∧ Mv f w ≤ hi w) ∧
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
        P ((fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' (RN.goodSet lo hi L)ᶜ) ≤ ε := by
  have hadm : ZBAdmissible (ballO 0 1) := zbAdmissible_of_isBounded isBounded_ball
  have hne : ((ballO 0 1 : Opens ℂ) : Set ℂ).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hg : IsZeroBoundaryGFF (ballO 0 1) (fun ω => restrictTo (ballO 0 1) (hz ω)) P :=
    H.zeroBoundary
  have hBD : ballO 0 (1 / 3) ≤ ballO 0 1 := fun x hx => ball_subset_ball (by norm_num) hx
  obtain ⟨hac1, hac2⟩ := plane_mutually_ac hh H (s := 1 / 3) (by norm_num) (by norm_num)
  have hint : ∫⁻ x, M.Uf x ∂(P.map fun ω => restrictTo (ballO 0 1) (hz ω)) < ∞ := by
    rw [lintegral_map M.measurable_Uf hg.measurable]
    exact M.integrable P _ hg
  have hX : (fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (restrictTo (ballO 0 1) (h ω))) =
      fun ω => restrictTo (ballO 0 (1 / 3)) (h ω) := funext fun ω => GM.distRes_restrictTo hBD _
  rw [hX] at hac1 hac2
  haveI : IsFiniteMeasure (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) :=
    inferInstance
  obtain ⟨h1, h2, h3, h4, h5⟩ := RN.lemma_6_5_abstract (W := DistOn (ballO 0 (1 / 3))) hadm hne hg
    (GM.measurable_distRes (ballO 0 (1 / 3)) (ballO 0 1))
    (fun f : harmClass A => shiftSub f.1 f.2.1) (fun f => shiftDist f.1 f.2.1)
    (fun f φ => shiftDist_apply f.1 f.2.1 φ) M.measurable_Vf M.measurable_Uf M.Vf_pos hint
    M.Vf_le_Uf (fun f x => M.Vf_le f.1 f.2 x) (fun f x => M.le_Uf f.1 f.2 x)
    (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) hac1 hac2
  refine ⟨_, _, fun f => RN.sandVersion _ _ _ _, h3, h4, fun f => RN.measurable_sandVersion _ _ _ _,
    h1, h2, fun ε hε => ?_⟩
  obtain ⟨L, hL, hLε⟩ := h5 ε hε
  refine ⟨L, hL, ?_⟩
  have hmeas : Measurable fun ω => restrictTo (ballO 0 (1 / 3)) (h ω) :=
    (measurable_restrictTo _).comp hh.1.measurable
  rw [← Measure.map_apply hmeas (RN.measurableSet_goodSet h3 h4 L).compl]
  exact hLε

end LQGBallBdyDim
