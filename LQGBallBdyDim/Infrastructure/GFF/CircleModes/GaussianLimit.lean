import LQGMetric.Field.CircleAvgProc

/-!
# Gaussian limits of pairings of a whole-plane GFF

`cov_of_ae_tendsto`: if the pairings `h(a_n)`, `h(b_n)` of a whole-plane GFF with sequences of mean-zero
test functions converge almost surely to `A`, `B`, and the `logCov`'s converge, then `A`, `B` are centred
Gaussians with the limiting variances and covariance (the argument of the base `covariance_cInc`, for
general sequences of test functions).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- **Gaussian limits and covariances.** If `h(a_n) → A` and `h(b_n) → B` almost surely, for sequences of
mean-zero test functions whose `logCov`'s converge, then `A`, `B` are centred Gaussians with the limiting
variances and covariance. -/
theorem cov_of_ae_tendsto (hh : IsWholePlaneGFF h P) {a b : ℕ → TestC0} {A B : Ω → ℝ}
    (hAm : Measurable A) (hBm : Measurable B)
    (hA : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (a n).1) atTop (𝓝 (A ω)))
    (hB : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (b n).1) atTop (𝓝 (B ω)))
    {α β γ : ℝ}
    (haa : Tendsto (fun n => logCov (a n).1 (a n).1) atTop (𝓝 α))
    (hbb : Tendsto (fun n => logCov (b n).1 (b n).1) atTop (𝓝 β))
    (hab : Tendsto (fun n => logCov (a n).1 (b n).1) atTop (𝓝 γ)) :
    P.map A = gaussianReal 0 α.toNNReal ∧ P.map B = gaussianReal 0 β.toNNReal ∧
      MemLp A 2 P ∧ MemLp B 2 P ∧ Var[A; P] = α ∧ Var[B; P] = β ∧ cov[A, B; P] = γ := by
  have hP := hh.gaussian.isProbabilityMeasure
  have hGA : ∀ n, HasGaussianLaw (fun ω => h ω (a n).1) P := fun n => hh.gaussian.hasGaussianLaw_eval (a n)
  have hGB : ∀ n, HasGaussianLaw (fun ω => h ω (b n).1) P := fun n => hh.gaussian.hasGaussianLaw_eval (b n)
  have hGY : ∀ n, HasGaussianLaw (fun ω => h ω (a n).1 + h ω (b n).1) P := fun n =>
    hh.gaussian.hasGaussianLaw_fun_add (s := a n) (t := b n)
  have hvarA : ∀ n, Var[fun ω => h ω (a n).1; P] = logCov (a n).1 (a n).1 := by
    intro n
    rw [← covariance_self (hGA n).aemeasurable, hh.covariance_eq]
  have hvarB : ∀ n, Var[fun ω => h ω (b n).1; P] = logCov (b n).1 (b n).1 := by
    intro n
    rw [← covariance_self (hGB n).aemeasurable, hh.covariance_eq]
  have hcovAB : ∀ n, cov[fun ω => h ω (a n).1, fun ω => h ω (b n).1; P] = logCov (a n).1 (b n).1 :=
    fun n => hh.covariance_eq _ _
  have hmapA : ∀ n, P.map (fun ω => h ω (a n).1) = gaussianReal 0 (logCov (a n).1 (a n).1).toNNReal := by
    intro n
    rw [(hGA n).map_eq_gaussianReal, hh.centered, ← covariance_self (hGA n).aemeasurable,
      hh.covariance_eq]
  have hmapB : ∀ n, P.map (fun ω => h ω (b n).1) = gaussianReal 0 (logCov (b n).1 (b n).1).toNNReal := by
    intro n
    rw [(hGB n).map_eq_gaussianReal, hh.centered, ← covariance_self (hGB n).aemeasurable,
      hh.covariance_eq]
  have hvarY : ∀ n, Var[fun ω => h ω (a n).1 + h ω (b n).1; P] =
      logCov (a n).1 (a n).1 + 2 * logCov (a n).1 (b n).1 + logCov (b n).1 (b n).1 := by
    intro n
    have := variance_add (hGA n).memLp_two (hGB n).memLp_two
    rw [show (fun ω => h ω (a n).1 + h ω (b n).1) = (fun ω => h ω (a n).1) + fun ω => h ω (b n).1
      from rfl, this, hvarA, hvarB, hcovAB]
  have hmeanY : ∀ n, P[fun ω => h ω (a n).1 + h ω (b n).1] = 0 := by
    intro n
    rw [integral_add (hGA n).integrable (hGB n).integrable, hh.centered, hh.centered, add_zero]
  have hmapY : ∀ n, P.map (fun ω => h ω (a n).1 + h ω (b n).1) =
      gaussianReal 0 (Var[fun ω => h ω (a n).1 + h ω (b n).1; P]).toNNReal := by
    intro n
    rw [(hGY n).map_eq_gaussianReal, hmeanY]
  -- limits
  have hnn : ∀ n, 0 ≤ logCov (a n).1 (a n).1 := fun n => by
    rw [← hvarA n]; exact variance_nonneg _ _
  have hnnb : ∀ n, 0 ≤ logCov (b n).1 (b n).1 := fun n => by
    rw [← hvarB n]; exact variance_nonneg _ _
  have hα : 0 ≤ α := ge_of_tendsto' haa hnn
  have hβ : 0 ≤ β := ge_of_tendsto' hbb hnnb
  have hlimAm : AEMeasurable A P := hAm.aemeasurable
  obtain ⟨V1, hV1, hmapA'⟩ := exists_gaussianReal_of_ae_tendsto (fun n => (hGA n).aemeasurable)
    hAm.aemeasurable hmapA hA
  obtain ⟨V2, hV2, hmapB'⟩ := exists_gaussianReal_of_ae_tendsto (fun n => (hGB n).aemeasurable)
    hBm.aemeasurable hmapB hB
  have hT1 : Tendsto (fun n => (((logCov (a n).1 (a n).1).toNNReal : NNReal) : ℝ)) atTop
      (𝓝 ((α.toNNReal : NNReal) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp ((continuous_real_toNNReal.tendsto _).comp haa)
  have hT2 : Tendsto (fun n => (((logCov (b n).1 (b n).1).toNNReal : NNReal) : ℝ)) atTop
      (𝓝 ((β.toNNReal : NNReal) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp ((continuous_real_toNNReal.tendsto _).comp hbb)
  have hV1e : V1 = α.toNNReal := NNReal.coe_injective (tendsto_nhds_unique hV1 hT1 |>.trans rfl)
  have hV2e : V2 = β.toNNReal := NNReal.coe_injective (tendsto_nhds_unique hV2 hT2 |>.trans rfl)
  have hlimY : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (a n).1 + h ω (b n).1) atTop (𝓝 (A ω + B ω)) := by
    filter_upwards [hA, hB] with ω h1 h2 using h1.add h2
  obtain ⟨V3, hV3, hmapY'⟩ := exists_gaussianReal_of_ae_tendsto (fun n => (hGY n).aemeasurable)
    (hAm.add hBm).aemeasurable hmapY hlimY
  have hT3 : Tendsto (fun n => (((Var[fun ω => h ω (a n).1 + h ω (b n).1; P]).toNNReal : NNReal) : ℝ))
      atTop (𝓝 (α + 2 * γ + β)) := by
    refine ((haa.add (hab.const_mul 2)).add hbb).congr fun n => ?_
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), hvarY]
  have hV3e : (V3 : ℝ) = α + 2 * γ + β := tendsto_nhds_unique hV3 hT3
  have hV1' : (V1 : ℝ) = α := by rw [hV1e, Real.coe_toNNReal _ hα]
  have hV2' : (V2 : ℝ) = β := by rw [hV2e, Real.coe_toNNReal _ hβ]
  rw [hV1e] at hmapA'
  rw [hV2e] at hmapB'
  obtain ⟨hvA, hmA⟩ := gaussianReal_facts hAm.aemeasurable hmapA'
  obtain ⟨hvB, hmB⟩ := gaussianReal_facts hBm.aemeasurable hmapB'
  obtain ⟨hvY, -⟩ := gaussianReal_facts (hAm.add hBm).aemeasurable hmapY'
  have hsum := variance_add hmA hmB
  have hA' : Var[A; P] = α := by rw [hvA, Real.coe_toNNReal _ hα]
  have hB' : Var[B; P] = β := by rw [hvB, Real.coe_toNNReal _ hβ]
  rw [hvY, hV3e, hA', hB'] at hsum
  refine ⟨hmapA', hmapB', hmA, hmB, hA', hB', ?_⟩
  linarith

end LQGBallBdyDim
