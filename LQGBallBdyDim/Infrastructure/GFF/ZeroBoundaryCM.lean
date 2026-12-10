import LQGMetric.Papers.MQ.ZBCM

/-!
# Zero-boundary analogue of Lemma A.2 (law on `𝒟'(U)`) and its restriction to a sub-domain

Gwynne, arXiv:1909.08588, proofs of Lemmas 6.4 and 6.5 ("zero-boundary analogue of Lemma A.2";
not in the pinned sources, standard: [BP, Prop. `lem:CMGFF`]).  For a zero-boundary GFF `g` on a
bounded nonempty open set `U` and a smooth compactly supported `F ∈ C_c^∞(U)` (`zsSub U`), with `G`
the distribution `φ ↦ ∫ F φ`:

* `map_add_eq_withDensity_zb`: `law(g + F) = exp((g, F)_∇ - (F, F)_∇/2) · law(g)` on `𝒟'(U)`
  (cylinder σ-algebra), `(g, F)_∇ = ⟨g, -ΔF/(2π)⟩`;
* `map_add_absolutelyContinuous_zb`, `map_absolutelyContinuous_add_zb`: mutual absolute continuity;
* `map_restrict_add_absolutelyContinuous_zb`, `map_restrict_absolutelyContinuous_add_zb`: the same for
  the restrictions to any `V ≤ U`, `law((g + F)|_V) ~ law(g|_V)`.  This is the interface used by
  Lemmas 6.4 and 6.5 (plane step: `h|_D = h̃' + 𝔥` with `𝔥` smooth harmonic independent of `h̃'`, each
  shift `ψ 𝔥 ∈ C_c^∞(D)`).

For shifts by a bounded harmonic function on a ball with uniform moment bounds the base theorem
`LQGMetric.MQ.mqLem4_1Gen` (reused, not reproved; unconditional) is the required statement.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace LQGBallBdyDim

open LQGMetric LQGMetric.MQ QuantumZipper QuantumZipper.CameronMartin MarkovZB MarkovHarm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Cameron–Martin density of the zero-boundary GFF as a function of the field. -/
def cmDensityZB {U : Opens ℂ} (f : zsSub U) (T : DistOn U) : ℝ :=
  Real.exp (T (cmTestOn f) - dirichletEnergyOn U f.1 / 2)

theorem measurable_cmDensityZB {U : Opens ℂ} (f : zsSub U) : Measurable (cmDensityZB f) :=
  Real.measurable_exp.comp ((measurable_distOn_apply _).sub_const _)

theorem cmDensityZB_pos {U : Opens ℂ} (f : zsSub U) (T : DistOn U) : 0 < cmDensityZB f T :=
  Real.exp_pos _

/-- Two measures on `𝒟'(V)` (cylinder σ-algebra) agree if their laws of pairings agree. -/
theorem eq_of_map_pairings_eq {V : Opens ℂ} {μ ν : Measure (DistOn V)}
    (h : μ.map (fun T (φ : TestOn V) => T φ) = ν.map (fun T (φ : TestOn V) => T φ)) : μ = ν := by
  have hev : Measurable (fun (T : DistOn V) (φ : TestOn V) => T φ) :=
    measurable_iff_comap_le.2 le_rfl
  ext s hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  rw [← Measure.map_apply hev ht, ← Measure.map_apply hev ht, h]

/-- **Zero-boundary Cameron–Martin on `𝒟'(U)`.** -/
theorem map_add_eq_withDensity_zb {U : Opens ℂ} (hadm : ZBAdmissible U)
    (hne : (U : Set ℂ).Nonempty) {g : Ω → DistOn U} (hg : IsZeroBoundaryGFF U g P)
    (f : zsSub U) (G : DistOn U) (hG : ∀ φ : TestOn U, G φ = ∫ x, f.1 x * φ x) :
    P.map (fun ω => g ω + G) =
      (P.map g).withDensity fun T => ENNReal.ofReal (cmDensityZB f T) := by
  have hX := hg.process
  have hev : Measurable (fun (T : DistOn U) (φ : TestOn U) => T φ) :=
    measurable_iff_comap_le.2 le_rfl
  have hpath : Measurable fun ω (j : TestOn U) => g ω j := hev.comp hg.measurable
  have hshift : Measurable fun ω => g ω + G :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hg.measurable).add_const _
  have hD : Measurable fun T => ENNReal.ofReal (cmDensityZB f T) :=
    ENNReal.measurable_ofReal.comp (measurable_cmDensityZB f)
  apply eq_of_map_pairings_eq
  have e1 : ((fun (T : DistOn U) (φ : TestOn U) => T φ) ∘ fun ω => g ω + G) =
      fun ω j => (fun φ ω => g ω φ) j ω + ∫ x, f.1 x * j x := by
    funext ω j
    show g ω j + G j = _
    rw [hG]
  rw [Measure.map_map hev hshift, e1, ← map_tiltMeasure_cmSigma hadm hne hX f]
  ext T hT
  rw [Measure.map_apply hpath hT, tiltMeasure, withDensity_apply _ (hpath hT),
    Measure.map_apply hev hT, withDensity_apply _ (hev hT),
    setLIntegral_map (hev hT) hD hg.measurable]
  refine setLIntegral_congr_fun (hpath hT) fun ω _ => ?_
  have hc : covNorm (fun φ ω => g ω φ) P (cmSigma f) = dirichletEnergyOn U f.1 :=
    covNorm_cmSigma hadm hX f
  show ((tiltDensity (fun φ ω => g ω φ) P (cmSigma f) ω).toNNReal : ℝ≥0∞) = _
  rw [tiltDensity, hc]
  simp only [comb, cmSigma, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
    Finsupp.single_eq_same, one_mul, cmDensityZB]
  rfl

theorem map_add_absolutelyContinuous_zb {U : Opens ℂ} (hadm : ZBAdmissible U)
    (hne : (U : Set ℂ).Nonempty) {g : Ω → DistOn U} (hg : IsZeroBoundaryGFF U g P)
    (f : zsSub U) (G : DistOn U) (hG : ∀ φ : TestOn U, G φ = ∫ x, f.1 x * φ x) :
    P.map (fun ω => g ω + G) ≪ P.map g := by
  rw [map_add_eq_withDensity_zb hadm hne hg f G hG]
  exact withDensity_absolutelyContinuous _ _

theorem map_absolutelyContinuous_add_zb {U : Opens ℂ} (hadm : ZBAdmissible U)
    (hne : (U : Set ℂ).Nonempty) {g : Ω → DistOn U} (hg : IsZeroBoundaryGFF U g P)
    (f : zsSub U) (G : DistOn U) (hG : ∀ φ : TestOn U, G φ = ∫ x, f.1 x * φ x) :
    P.map g ≪ P.map (fun ω => g ω + G) := by
  rw [map_add_eq_withDensity_zb hadm hne hg f G hG]
  exact withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp (measurable_cmDensityZB f)).aemeasurable
    (ae_of_all _ fun T => (ENNReal.ofReal_pos.mpr (cmDensityZB_pos f T)).ne')

/-- Restriction to `V ≤ U`: `law((g + F)|_V) ≪ law(g|_V)`. -/
theorem map_restrict_add_absolutelyContinuous_zb {U : Opens ℂ} (hadm : ZBAdmissible U)
    (hne : (U : Set ℂ).Nonempty) {g : Ω → DistOn U} (hg : IsZeroBoundaryGFF U g P)
    (f : zsSub U) (G : DistOn U) (hG : ∀ φ : TestOn U, G φ = ∫ x, f.1 x * φ x)
    {W : Type*} [MeasurableSpace W] {R : DistOn U → W} (hR : Measurable R) :
    P.map (fun ω => R (g ω + G)) ≪ P.map (fun ω => R (g ω)) := by
  have hshift : Measurable fun ω => g ω + G :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hg.measurable).add_const _
  have := (map_add_absolutelyContinuous_zb hadm hne hg f G hG).map hR
  rwa [Measure.map_map hR hshift, Measure.map_map hR hg.measurable] at this

/-- Restriction to `V ≤ U`: `law(g|_V) ≪ law((g + F)|_V)`. -/
theorem map_restrict_absolutelyContinuous_add_zb {U : Opens ℂ} (hadm : ZBAdmissible U)
    (hne : (U : Set ℂ).Nonempty) {g : Ω → DistOn U} (hg : IsZeroBoundaryGFF U g P)
    (f : zsSub U) (G : DistOn U) (hG : ∀ φ : TestOn U, G φ = ∫ x, f.1 x * φ x)
    {W : Type*} [MeasurableSpace W] {R : DistOn U → W} (hR : Measurable R) :
    P.map (fun ω => R (g ω)) ≪ P.map (fun ω => R (g ω + G)) := by
  have hshift : Measurable fun ω => g ω + G :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hg.measurable).add_const _
  have := (map_absolutelyContinuous_add_zb hadm hne hg f G hG).map hR
  rwa [Measure.map_map hR hshift, Measure.map_map hR hg.measurable] at this

end LQGBallBdyDim
