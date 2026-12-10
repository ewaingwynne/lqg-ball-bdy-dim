import LQGBallBdyDim.Internal.Sec6.Sec64.Inclusion
import LQGBallBdyDim.Internal.Sec6.Sec64.CondProb

/-!
# §6.4: condition 10 on `E^{in} ∩ E^{out}`

Items d of `E^{in}` and `E^{out}` give `μ[1_{H^{in}_{z,j}} | σ_in] ≥ 7/8` and `μ[1_{H^{out}_{z,j-1}} | σ_out] ≥ 7/8`.
Condition 10 of `E_{z,j}` asks `μ[1_{H^{out}_{z,j-1} ∩ H^{in}_{z,j}} | annTraceSigma z j] ≥ 3/4`.  The union bound
(`condExp_inter_ge`) gives this *almost surely*, provided the conditional probabilities given the smaller
σ-algebras `σ_in = innerAnnSigma z j`, `σ_out = outCircSigma z j` agree with those given `annTraceSigma z j`
(the Markov property of the field, Lemma 4.5 / S2-G12, AUTO-13: `annTraceSigma` is the two-circle trace σ-algebra; `H^{in}_{z,j}` and `H^{out}_{z,j-1}` depend on the
annulus field only through the trace on the circle).  That identification is **not proved here**: it is an
explicit hypothesis (`hMout`, `hMin`) of the conditional helper `cond10_ae_of_markov`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

variable (p : EvPar)

/-- Conditional helper (hypotheses `hMout`, `hMin` = Markov property, to be discharged by Lemma 4.5):
a.s. `EinD ∩ EoutD ⊆ cond10`. -/
theorem cond10_ae_of_markov (μ : Measure DistC) [IsProbabilityMeasure μ] (z : ℂ) (j : ℕ)
    (hA : NullMeasurableSet (Hout p z (j - 1)) μ) (hB : NullMeasurableSet (Hin p z j) μ)
    (hMout : μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | outCircSigma z j] =ᵐ[μ]
      μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | annTraceSigma z j])
    (hMin : μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | innerAnnSigma z j] =ᵐ[μ]
      μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | annTraceSigma z j]) :
    ∀ᵐ f ∂μ, f ∈ EinD p μ z j → f ∈ EoutD p μ z j → f ∈ cond10 p μ z j := by
  filter_upwards [condExp_inter_ge (annTraceSigma_le z j) hA hB, hMout, hMin] with f h1 h2 h3 hin hout
  have hin' : (7 / 8 : ℝ) ≤ μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | innerAnnSigma z j] f := hin
  have hout' : (7 / 8 : ℝ) ≤ μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | outCircSigma z j] f := hout
  show (3 / 4 : ℝ) ≤ μ[(Hout p z (j - 1) ∩ Hin p z j).indicator (fun _ => (1 : ℝ)) | annTraceSigma z j] f
  rw [h2] at hout'
  rw [h3] at hin'
  linarith

end LQGBallBdyDim
