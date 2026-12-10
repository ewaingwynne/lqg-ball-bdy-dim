import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Transport
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Indep

/-!
# Proposition 4.8: the inner events are a.s. events of the inner field of the rescaled field

Gwynne, arXiv:1909.08588, proof of Proposition 4.8: `E^3 ∩ E^{in}_{z,j}` is a.s. an event of
`σ((h̃ - h̃_{6ε_j/ε_{j-1}}(0))|_{B_{6ε_j/ε_{j-1}}(0)})`, `h̃ = h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric
open LQGMetric.Blueprint (AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem aeEventIn_inSig_inner (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {R : ℝ} (hR : 0 < R) {E : Set Ω}
    (hE : AEEventIn P (inSig h z j) E) :
    AEEventIn P (innerFieldSigma (fun ω => rescaledField R z (h ω)) (6 * epsJ j / R)) E :=
  aeEventIn_of_le_aeSigma (inSig_le_aeSigma_inner hh z j hR) hE

/-- **inner events**: `E^3 ∩ E^{in}_{z,j}` is a.s. an event of the inner field of the rescaled field -/
theorem aeEventIn_inner_events (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) [IsProbabilityMeasure P]
    (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (z : ℂ) {j : ℕ} (_hj : 1 ≤ j) :
    AEEventIn P (innerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω))
      (6 * epsJ j / epsJ (j - 1))) (h ⁻¹' (cond3 p z j ∩ Ein p μ z j)) := by
  have hR : 0 < epsJ (j - 1) := epsJ_pos _
  have key : ∀ {E : Set DistC}, AEEventIn P (inSig h z j) (h ⁻¹' E) →
      AEEventIn P (innerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω))
        (6 * epsJ j / epsJ (j - 1))) (h ⁻¹' E) := fun hE => aeEventIn_inSig_inner hh z j hR hE
  have c3 := key (aeEventIn_cond3_in p hD hh z j)
  have c4 := key (aeEventIn_cond4_in p hD hh z j)
  have c5 := key (aeEventIn_cond5_in p.withK z j)
  have c8 := key (aeEventIn_cond8_in p hh z j)
  have cB := key (aeEventIn_EinB_in p hh z j)
  have c9 := key (aeEventIn_cond9Out_in p hh z j)
  have cD := key (aeEventIn_EinD_in p hh μ z j)
  simp only [Ein, preimage_inter]
  exact aeEventIn_inter_gen c3 (aeEventIn_inter_gen (aeEventIn_inter_gen (aeEventIn_inter_gen
    (aeEventIn_inter_gen (aeEventIn_inter_gen c4 c5) c8) cB) c9) cD)

end LQGBallBdyDim
