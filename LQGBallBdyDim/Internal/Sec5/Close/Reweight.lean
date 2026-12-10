import LQGBallBdyDim.Infrastructure.GFF.CameronMartinDistC
import LQGMetric.Papers.DFGPS.T12P0

/-!
# Reweighting a normalized whole-plane GFF to make a shifted field a normalized GFF (Lemma A.2)

Gwynne, arXiv:1909.08588, proof of Proposition 5.20 (`source/paper.txt` L3140-L3160) and Lemma A.2, audit S3-25.

For `h` a normalized whole-plane GFF under `P` and `ψ` a test function with zero circle average over `∂𝔻`, the field
`h + ψ` is *not* a normalized GFF under `P`, but it is one under the equivalent probability measure
`Q = P.withDensity (cmDensityInvC ψ ∘ (h + ψ))` (`exists_reweight`).  Hence an event of positive `Q`-probability
produced for `(Ω, Q, h + ψ)` has positive `P`-probability (`Q ≪ P`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Cameron–Martin reweighting.**  If `h` is a normalized whole-plane GFF under `P` and `ψ` has zero circle
average over `∂𝔻`, then there is a probability measure `Q ≪ P` (indeed `P ≪ Q` too, but only `Q ≪ P` is
needed) under which `h + ψ` is a normalized whole-plane GFF. -/
theorem exists_reweight [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {ψ : TestC}
    (hψ : Real.circleAverage (testCont ψ) 0 1 = 0) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧
      IsNormalizedWPGFF (fun ω => addFun (h ω) (testCont ψ)) Q := by
  set f : Ω → DistC := fun ω => addFun (h ω) (testCont ψ) with hf
  have hfm : Measurable f := (measurable_addFun_left _).comp hh.1.measurable
  set g : DistC → ℝ≥0∞ := fun x => ENNReal.ofReal (cmDensityInvC ψ x) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (measurable_cmDensityInvC ψ)
  set Q : Measure Ω := P.withDensity (g ∘ f) with hQ
  have hmap : Q.map f = P.map h := by
    ext S hS
    rw [Measure.map_apply hfm hS, hQ, withDensity_apply _ (hfm hS)]
    conv_rhs => rw [map_eq_withDensity_inv hh hψ, withDensity_apply _ hS]
    rw [setLIntegral_map hS hgm hfm]
    rfl
  have hQuniv : Q Set.univ = 1 := by
    have h1 : (Q.map f) Set.univ = Q Set.univ := by
      rw [Measure.map_apply hfm MeasurableSet.univ, preimage_univ]
    have h2 : (P.map h) Set.univ = 1 := by
      rw [Measure.map_apply hh.1.measurable MeasurableSet.univ, preimage_univ, measure_univ]
    rw [← h1, hmap, h2]
  refine ⟨Q, ⟨hQuniv⟩, withDensity_absolutelyContinuous _ _, ?_⟩
  exact LQGMetric.DFGPS.T12.isNormalizedWPGFF_of_map_eq hfm hh hmap

end LQGBallBdyDim
