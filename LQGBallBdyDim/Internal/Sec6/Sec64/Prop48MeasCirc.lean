import LQGBallBdyDim.Internal.Sec6.Lemma67
import LQGBallBdyDim.Internal.Sec6.Lemma63Version
import LQGBallBdyDim.Internal.Sec6.Sec64.Defs
import LQGBallBdyDim.Internal.Sec4.Sec42.AeSigma

/-!
# Proposition 4.8: `E^∘` is an a.s. event of the middle-increment σ-algebra

Gwynne, arXiv:1909.08588, proof of Proposition 4.8.  With `g = h(R·+z) - h_R(z)`, `R = ε_{j-1}`, the circle
increments `h_r(z) - h_{R/3}(z)` equal `g_{r/R}(0) - g_{1/3}(0)` almost surely, so the event `E^∘_{z,j}`
(a countable intersection over rational radii) is a.s. an event of `midSigma g (6ε_j/R) (1/3)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- a.s. identity between middle increments of the rescaled field and circle increments of `h` -/
theorem ae_cInc_rescaled {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {R : ℝ} (hR : 0 < R) (z : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, cInc (fun ω => rescaledField R z (h ω)) ρ 0 (1 / 3) 0 ω =
      circleAvg (h ω) (R * ρ) z - circleAvg (h ω) (R * (1 / 3)) z := by
  have hg := hh.affineComp hR z
  filter_upwards [CircleAvg.ae_circleAvg_addConst hg 0 hρ,
    CircleAvg.ae_circleAvg_addConst hg 0 (by norm_num : (0 : ℝ) < 1 / 3),
    ae_circleAvg_affineComp_zero hh hR z hρ,
    ae_circleAvg_affineComp_zero hh hR z (by norm_num : (0 : ℝ) < 1 / 3)] with ω h1 h2 h3 h4
  show circleAvg (addConst (affineComp R z (h ω)) (-circleAvg (h ω) R z)) ρ 0 -
    circleAvg (addConst (affineComp R z (h ω)) (-circleAvg (h ω) R z)) (1 / 3) 0 = _
  rw [h1, h2, h3, h4]; ring

theorem aeEventIn_Ecirc_mid {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (p : EvPar) (z : ℂ) (j : ℕ) :
    AEEventIn P (midSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω))
      (6 * epsJ j / epsJ (j - 1)) (1 / 3)) (h ⁻¹' Ecirc p z j) := by
  set R := epsJ (j - 1) with hRdef
  have hR : 0 < R := epsJ_pos _
  set g : Ω → DistC := fun ω => rescaledField R z (h ω) with hg
  set a := 6 * epsJ j / R
  have hmem : ∀ r ∈ ratRadii (6 * epsJ j) (R / 3), r / R ∈ Icc a (1 / 3) := by
    intro r hr
    refine ⟨div_le_div_of_nonneg_right hr.1 hR.le, ?_⟩
    rw [div_le_iff₀ hR]; linarith [hr.2.1]
  have hrpos : ∀ r ∈ ratRadii (6 * epsJ j) (R / 3), 0 < r := fun r hr =>
    lt_of_lt_of_le (by have := epsJ_pos j; positivity) hr.1
  let F : Set Ω := ⋂ r ∈ ratRadii (6 * epsJ j) (R / 3),
    {ω | |cInc g (r / R) 0 (1 / 3) 0 ω - p.α * Real.log (R / r)| ≤ p.A * logGap j ^ ((3 : ℝ) / 4)}
  refine ⟨F, ?_, ?_⟩
  · refine MeasurableSet.biInter (countable_ratRadii _ _) fun r hr => ?_
    have hle : MeasurableSpace.comap (cInc g (r / R) 0 (1 / 3) 0) inferInstance ≤ midSigma g a (1 / 3) :=
      le_iSup (fun r' : Icc a (1 / 3) => MeasurableSpace.comap (cInc g r' 0 (1 / 3) 0) inferInstance)
        ⟨r / R, hmem r hr⟩
    have hm : Measurable[midSigma g a (1 / 3)] (cInc g (r / R) 0 (1 / 3) 0) :=
      Measurable.mono (comap_measurable _) hle le_rfl
    have hT : MeasurableSet {x : ℝ | |x - p.α * Real.log (R / r)| ≤ p.A * logGap j ^ ((3 : ℝ) / 4)} :=
      (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    exact hm hT
  · have hall : ∀ᵐ ω ∂P, ∀ r ∈ ratRadii (6 * epsJ j) (R / 3),
        cInc g (r / R) 0 (1 / 3) 0 ω =
          circleAvg (h ω) (R * (r / R)) z - circleAvg (h ω) (R * (1 / 3)) z := by
      rw [ae_ball_iff (countable_ratRadii _ _)]
      intro r hr
      exact ae_cInc_rescaled hh hR z (div_pos (hrpos r hr) hR)
    filter_upwards [hall] with ω hω
    apply propext
    simp only [F, mem_iInter, mem_ofPred_eq, mem_preimage, Ecirc]
    refine forall₂_congr fun r hr => ?_
    rw [hω r hr, mul_div_cancel₀ _ hR.ne', show R * (1 / 3) = R / 3 by ring]

end LQGBallBdyDim
