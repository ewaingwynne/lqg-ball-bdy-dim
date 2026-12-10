import LQGMetricKPZ.Internal.Thick.Nu
import LQGBallBdyDim.Internal.Sec5.Frostman.Lattice

/-!
# Frostman glue (packet D1): the first moment of `1_F ν_n`

`lintegral_indicator_nuMeasure_univ`:
`E[1_F ν(ℂ)] = Σ_z P(G z ∩ F)/P(G z) · μ(S z)` (the identity (5.56) of the paper);
`lintegral_indicator_nuMeasure_univ_ge`: it is at least `c · Σ_z μ(S z)` when `P(G z ∩ F) ≥ c P(G z)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace LQGBallBdyDim

open LQGMetricKPZ

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_indicator_nuMeasure_univ {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℂ → Set Ω} {S : ℂ → Set ℂ} {D : Finset ℂ} {μ : Measure ℂ} {F : Set Ω}
    (hFm : MeasurableSet F) (hE : ∀ z ∈ D, MeasurableSet (E z)) (hS : ∀ z ∈ D, MeasurableSet (S z)) :
    ∫⁻ ω, F.indicator (fun ω => nuMeasure P E S D μ ω univ) ω ∂P =
      ∑ z ∈ D, (P (E z))⁻¹ * P (E z ∩ F) * μ (S z) := by
  simp_rw [nuMeasure_apply _ MeasurableSet.univ hS, univ_inter]
  rw [lintegral_indicator hFm]
  rw [lintegral_finsetSum _ fun z hz => (measurable_nuCoeff hE hz).mul_const _]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [lintegral_mul_const _ (measurable_nuCoeff hE hz)]
  congr 1
  unfold nuCoeff
  rw [lintegral_indicator_const (hE z hz), Measure.restrict_apply (hE z hz)]

theorem le_lintegral_indicator_nuMeasure_univ {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℂ → Set Ω} {S : ℂ → Set ℂ} {D : Finset ℂ} {μ : Measure ℂ} {F : Set Ω}
    (hFm : MeasurableSet F) (hE : ∀ z ∈ D, MeasurableSet (E z)) (hS : ∀ z ∈ D, MeasurableSet (S z))
    (hP : ∀ z ∈ D, P (E z) ≠ 0) {c : ℝ} (hc : ∀ z ∈ D, ENNReal.ofReal c * P (E z) ≤ P (E z ∩ F)) :
    ENNReal.ofReal c * ∑ z ∈ D, μ (S z) ≤
      ∫⁻ ω, F.indicator (fun ω => nuMeasure P E S D μ ω univ) ω ∂P := by
  rw [lintegral_indicator_nuMeasure_univ hFm hE hS, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  refine mul_le_mul' ?_ le_rfl
  calc ENNReal.ofReal c = (P (E z))⁻¹ * (ENNReal.ofReal c * P (E z)) := by
        rw [← mul_assoc, mul_comm _ (ENNReal.ofReal c), mul_assoc,
          ENNReal.inv_mul_cancel (hP z hz) (measure_ne_top _ _), mul_one]
    _ ≤ (P (E z))⁻¹ * P (E z ∩ F) := by gcongr; exact hc z hz

end LQGBallBdyDim
