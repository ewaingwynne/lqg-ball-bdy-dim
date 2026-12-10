import LQGBallBdyDim.Internal.Sec6.Sec64.InclusionCond10
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusLemma46

/-!
# §6.4: condition 10 on `E^{in} ∩ E^{out}`, with the Markov hypotheses discharged

`cond10_ae_of_markov` (`InclusionCond10.lean`) takes the Markov property (`hMout`, `hMin`) and the
null-measurability of `H^{out}_{z,j-1}`, `H^{in}_{z,j}` as hypotheses.  They are Lemma 4.5/4.6 of Gwynne,
arXiv:1909.08588, proved in `Trace/AnnulusLemma45.lean`, `Trace/AnnulusLemma46.lean` (`hMout_of`, `hMin_of`)
for the law `μ` of a normalized whole-plane GFF.  This file states `cond10_ae`, the conclusion of
`cond10_ae_of_markov` with these hypotheses removed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory LQGMetric

namespace LQGBallBdyDim

/-- **Condition 10** (a.s. `E^{in}` item d and `E^{out}` item d imply condition 10), for the law `μ` of a
normalized whole-plane GFF. -/
theorem cond10_ae (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) (μ : Measure DistC) [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ f ∂μ, f ∈ EinD p μ z j → f ∈ EoutD p μ z j → f ∈ cond10 p μ z j := by
  obtain ⟨hA, hMout⟩ := Trace.hMout_of p hD hμ z hj
  obtain ⟨hB, hMin⟩ := Trace.hMin_of p hD hμ z hj
  exact cond10_ae_of_markov p μ z j hA hB hMout hMin

end LQGBallBdyDim
