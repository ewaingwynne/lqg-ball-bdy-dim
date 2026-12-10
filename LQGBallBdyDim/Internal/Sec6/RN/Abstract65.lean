import LQGBallBdyDim.Internal.Sec6.RN.Sandwich
import LQGBallBdyDim.Infrastructure.GFF.ZeroBoundaryCM

/-!
# Lemma 6.5, abstract form: simultaneous versions for Cameron–Martin shifts of a zero-boundary GFF

Gwynne, arXiv:1909.08588, proof of Lemma 6.5 (`source/paper.txt` L3299-L3377); audit S4-05, S4-G7.

Let `g` be a zero-boundary GFF on a bounded nonempty open `U`, `R : 𝒟'(U) → W` measurable (the
restriction to a sub-ball), `f_i ∈ C_c^∞(U)` shifts with Cameron–Martin densities
`Z_i = ofReal (cmDensityZB (f i))`, and `Vf ≤ Z_i ≤ Uf` fixed measurable majorants
(`Vf > 0`, `∫ Uf d law(g) < ∞`).  With `ρ = law R(g)`, `ρ_i = law R(g + G_i)` the measures
`ρlo = R_*(Vf · law g)` and `ρhi = R_*(Uf · law g)` form a sandwich, so `Sandwich.lean` gives simultaneous
versions `M_i` of `dρ_i/dρ` with pointwise bounds and the high-probability uniform bound.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace LQGBallBdyDim

open LQGMetric LQGMetric.MQ QuantumZipper QuantumZipper.CameronMartin MarkovZB MarkovHarm

namespace RN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Opens ℂ}
  {W : Type*} [MeasurableSpace W]

/-- **Abstract Lemma 6.5.** -/
theorem lemma_6_5_abstract [IsProbabilityMeasure P] (hadm : ZBAdmissible U)
    (hne : (U : Set ℂ).Nonempty) {g : Ω → DistOn U} (hg : IsZeroBoundaryGFF U g P)
    {R : DistOn U → W} (hR : Measurable R) {ι : Type*} (f : ι → zsSub (U : Set ℂ))
    (G : ι → DistOn U) (hG : ∀ i, ∀ φ : TestOn U, G i φ = ∫ x, (f i).1 x * φ x)
    {Vf Uf : DistOn U → ℝ≥0∞} (hV : Measurable Vf) (hUm : Measurable Uf)
    (hVpos : ∀ x, 0 < Vf x) (hUfin : ∫⁻ x, Uf x ∂(P.map g) < ∞) (hVU : ∀ x, Vf x ≤ Uf x)
    (hlo : ∀ i x, Vf x ≤ ENNReal.ofReal (cmDensityZB (f i) x))
    (hhi : ∀ i x, ENNReal.ofReal (cmDensityZB (f i) x) ≤ Uf x)
    (base : Measure W) [IsFiniteMeasure base] (hb1 : base ≪ P.map (fun ω => R (g ω)))
    (hb2 : P.map (fun ω => R (g ω)) ≪ base) :
    let ρ : Measure W := base
    let ρlo : Measure W := ((P.map g).withDensity Vf).map R
    let ρhi : Measure W := ((P.map g).withDensity Uf).map R
    (∀ i, ρ.withDensity (sandVersion ρ ρlo ρhi (P.map fun ω => R (g ω + G i))) =
        P.map fun ω => R (g ω + G i)) ∧
    (∀ i w, sandLo ρ ρlo ρhi w ≤ sandVersion ρ ρlo ρhi (P.map fun ω => R (g ω + G i)) w ∧
        sandVersion ρ ρlo ρhi (P.map fun ω => R (g ω + G i)) w ≤ sandHi ρ ρhi w) ∧
    Measurable (sandLo ρ ρlo ρhi) ∧ Measurable (sandHi ρ ρhi) ∧
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
      ρ (goodSet (sandLo ρ ρlo ρhi) (sandHi ρ ρhi) L)ᶜ ≤ ε := by
  intro ρ ρlo ρhi
  set μ := P.map g with hμ
  set ρ0 : Measure W := P.map (fun ω => R (g ω)) with hρ0def
  have hgm := hg.measurable
  have hρ : ρ0 = μ.map R := by
    simp only [ρ0, hμ]; rw [Measure.map_map hR hgm]; rfl
  have hshift : ∀ i, Measurable fun ω => g ω + G i := fun i =>
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hgm).add_const _
  have hρf : ∀ i, (P.map fun ω => R (g ω + G i)) =
      (μ.withDensity fun T => ENNReal.ofReal (cmDensityZB (f i) T)).map R := by
    intro i
    rw [← map_add_eq_withDensity_zb hadm hne hg (f i) (G i) (hG i),
      Measure.map_map hR (hshift i)]
    rfl
  have hUfin' : ∫⁻ x, Uf x ∂μ ≠ ∞ := hUfin.ne
  have : IsFiniteMeasure (μ.withDensity Uf) := isFiniteMeasure_withDensity hUfin'
  have hVle : μ.withDensity Vf ≤ μ.withDensity Uf :=
    withDensity_mono (ae_of_all _ hVU)
  have : IsFiniteMeasure (μ.withDensity Vf) := isFiniteMeasure_of_le _ hVle
  have mapmono : ∀ {a b : Measure (DistOn U)}, a ≤ b → a.map R ≤ b.map R := by
    intro a b hab
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply hR hs, Measure.map_apply hR hs]
    exact hab _
  have hlo_le : ∀ i, ρlo ≤ P.map fun ω => R (g ω + G i) := fun i => by
    rw [hρf i]
    exact mapmono (withDensity_mono (ae_of_all _ (hlo i)))
  have hhi_le : ∀ i, (P.map fun ω => R (g ω + G i)) ≤ ρhi := fun i => by
    rw [hρf i]
    exact mapmono (withDensity_mono (ae_of_all _ (hhi i)))
  have hlo_ac : ρlo ≪ ρ := by
    have : ρlo ≪ ρ0 := by rw [hρ]; exact (withDensity_absolutelyContinuous _ _).map hR
    exact this.trans hb2
  have hhi_ac : ρhi ≪ ρ := by
    have : ρhi ≪ ρ0 := by rw [hρ]; exact (withDensity_absolutelyContinuous _ _).map hR
    exact this.trans hb2
  have hρlo_ac : ρ ≪ ρlo := by
    have : ρ0 ≪ ρlo := by
      rw [hρ]
      exact (withDensity_absolutelyContinuous' hV.aemeasurable
        (ae_of_all _ fun x => (hVpos x).ne')).map hR
    exact hb1.trans this
  have hρhi_ac : ρ ≪ ρhi := hρlo_ac.trans (Measure.absolutelyContinuous_of_le (mapmono hVle))
  have hf_ac : ∀ i, (P.map fun ω => R (g ω + G i)) ≪ ρ := fun i =>
    (map_restrict_add_absolutelyContinuous_zb hadm hne hg (f i) (G i) (hG i) hR).trans hb2
  have hlo0 : ∀ᵐ w ∂ρ, 0 < sandLo ρ ρlo ρhi w := by
    filter_upwards [Measure.rnDeriv_pos' hρlo_ac, Measure.rnDeriv_pos' hρhi_ac] with w a b
    exact lt_min a b
  have hhi0 : ∀ᵐ w ∂ρ, sandHi ρ ρhi w < ∞ := Measure.rnDeriv_lt_top ρhi ρ
  refine ⟨fun i => withDensity_sandVersion hlo_ac hhi_ac (hf_ac i) (hlo_le i) (hhi_le i),
    fun i w => ⟨sandLo_le_sandVersion _ _ _ _ w, sandVersion_le_sandHi _ _ _ _ w⟩,
    measurable_sandLo _ _ _, measurable_sandHi _ _, fun ε hε => ?_⟩
  exact exists_L_measure_compl_le (measurable_sandLo _ _ _) (measurable_sandHi _ _) hlo0 hhi0 hε

end RN

end LQGBallBdyDim
