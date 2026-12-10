import LQGBallBdyDim.Internal.Sec5.Lemma55RN
import LQGBallBdyDim.Internal.Sec4.Scales
import LQGBallBdyDim.Internal.Sec6.Sec64.Cond45Prob

/-!
# §5.2: Dirichlet energy of the two bumps and the Radon-Nikodym step for `x₁ φ_{z,1} + x₂ φ_{w,m+2}`

Gwynne, arXiv:1909.08588, proof of Lemma 5.11 (`source/paper.txt` L2748-L2790), audit S3-15 (iii).

* `gradEnergy_phiZJ`: the Dirichlet energy of `φ_{z,j}` is the universal constant of `φ` (conformal invariance);
* `gradEnergy_add_le`: `(a + b, a + b)_∇ ≤ 2 (a,a)_∇ + 2 (b,b)_∇` (parallelogram bound, no support condition);
* `cmTest_add`: `cmTest` is additive;
* `measure_le_shift`: the upper Radon-Nikodym bound `P[h ∈ B] ≤ e^{K + (ψ,ψ)_∇/2} P[h + ψ ∈ B]`
  for Borel `B ⊆ {|g(cmTest ψ)| ≤ K}` (the general-`ψ` companion of `measure_shift_le`, which has the lower
  bound).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- the Dirichlet energy of a pulled-back test function is the same (dimension 2) -/
theorem gradEnergy_testAffinePull {a : ℝ} (ha : 0 < a) (z : ℂ) (φ : TestC) :
    gradEnergy (testAffinePull a z φ) = gradEnergy φ := by
  rw [testAffinePull_eq_trans ha.ne' z φ, GM.gradEnergy_transTest]
  exact GM.gradEnergy_dilT ha φ

/-- `(φ_{z,j}, φ_{z,j})_∇` is the universal constant `(φ, φ)_∇` -/
theorem gradEnergy_phiZJ (z : ℂ) (j : ℕ) : gradEnergy (phiZJ z j) = gradEnergy bumpPhi42 :=
  gradEnergy_testAffinePull (epsJ_pos j) z bumpPhi42

theorem cmTest_add (φ ψ : TestC) : cmTest (φ + ψ) = cmTest φ + cmTest ψ := by
  ext z
  have hφ : ContDiffAt ℝ 2 (φ : ℂ → ℝ) z := (contDiff_two_testC φ).contDiffAt
  have hψ : ContDiffAt ℝ 2 (ψ : ℂ → ℝ) z := (contDiff_two_testC ψ).contDiffAt
  rw [cmTest_apply]
  show _ = (cmTest φ z) + (cmTest ψ z)
  rw [cmTest_apply, cmTest_apply]
  have : Laplacian.laplacian (⇑(φ + ψ)) z =
      Laplacian.laplacian (⇑φ) z + Laplacian.laplacian (⇑ψ) z := by
    have e : (⇑(φ + ψ) : ℂ → ℝ) = (φ : ℂ → ℝ) + (ψ : ℂ → ℝ) := rfl
    rw [e]
    exact hφ.laplacian_add hψ
  rw [this]; ring

theorem fderiv_testC_hasCompactSupport (φ : TestC) : HasCompactSupport (fderiv ℝ (⇑φ)) :=
  φ.hasCompactSupport.fderiv ℝ

theorem continuous_fderiv_testC (φ : TestC) : Continuous (fderiv ℝ (⇑φ)) :=
  (contDiff_two_testC φ).continuous_fderiv (by norm_num)

theorem integrable_fderiv_sq (φ : TestC) : Integrable fun u => ‖fderiv ℝ (⇑φ) u‖ ^ 2 := by
  have hc : HasCompactSupport fun u => ‖fderiv ℝ (⇑φ) u‖ := (fderiv_testC_hasCompactSupport φ).norm
  have hc2 : HasCompactSupport fun u => ‖fderiv ℝ (⇑φ) u‖ ^ 2 := by
    have : (fun u => ‖fderiv ℝ (⇑φ) u‖ ^ 2) = fun u => ‖fderiv ℝ (⇑φ) u‖ * ‖fderiv ℝ (⇑φ) u‖ := by
      funext u; ring
    rw [this]; exact hc.mul_left
  exact ((continuous_fderiv_testC φ).norm.pow 2).integrable_of_hasCompactSupport hc2

/-- parallelogram bound for the Dirichlet energy -/
theorem gradEnergy_add_le (φ ψ : TestC) :
    gradEnergy (φ + ψ) ≤ 2 * gradEnergy φ + 2 * gradEnergy ψ := by
  have hd : ∀ θ : TestC, Differentiable ℝ (⇑θ) := fun θ =>
    (contDiff_two_testC θ).differentiable (by norm_num)
  have e : (⇑(φ + ψ) : ℂ → ℝ) = (φ : ℂ → ℝ) + (ψ : ℂ → ℝ) := rfl
  have hpt : ∀ u, ‖fderiv ℝ (⇑(φ + ψ)) u‖ ^ 2 ≤
      2 * ‖fderiv ℝ (⇑φ) u‖ ^ 2 + 2 * ‖fderiv ℝ (⇑ψ) u‖ ^ 2 := fun u => by
    rw [e, fderiv_add (hd φ u) (hd ψ u)]
    have := norm_add_le (fderiv ℝ (⇑φ) u) (fderiv ℝ (⇑ψ) u)
    nlinarith [norm_nonneg (fderiv ℝ (⇑φ) u), norm_nonneg (fderiv ℝ (⇑ψ) u),
      sq_nonneg (‖fderiv ℝ (⇑φ) u‖ - ‖fderiv ℝ (⇑ψ) u‖), norm_nonneg (fderiv ℝ (⇑φ) u + fderiv ℝ (⇑ψ) u),
      sq_nonneg (‖fderiv ℝ (⇑φ) u + fderiv ℝ (⇑ψ) u‖)]
  have hint : ∫ u, ‖fderiv ℝ (⇑(φ + ψ)) u‖ ^ 2 ≤
      ∫ u, (2 * ‖fderiv ℝ (⇑φ) u‖ ^ 2 + 2 * ‖fderiv ℝ (⇑ψ) u‖ ^ 2) :=
    integral_mono (integrable_fderiv_sq (φ + ψ))
      (((integrable_fderiv_sq φ).const_mul 2).add ((integrable_fderiv_sq ψ).const_mul 2)) hpt
  rw [integral_add ((integrable_fderiv_sq φ).const_mul 2) ((integrable_fderiv_sq ψ).const_mul 2),
    integral_const_mul, integral_const_mul] at hint
  have hpi : 0 < (2 * Real.pi)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hint hpi.le
  have e1 : gradEnergy ⇑(φ + ψ) = (2 * Real.pi)⁻¹ * ∫ u, ‖fderiv ℝ (⇑(φ + ψ)) u‖ ^ 2 := rfl
  have e2 : gradEnergy ⇑φ = (2 * Real.pi)⁻¹ * ∫ u, ‖fderiv ℝ (⇑φ) u‖ ^ 2 := rfl
  have e3 : gradEnergy ⇑ψ = (2 * Real.pi)⁻¹ * ∫ u, ‖fderiv ℝ (⇑ψ) u‖ ^ 2 := rfl
  show gradEnergy ⇑(φ + ψ) ≤ _
  rw [e1, e2, e3]
  nlinarith

/-- the energy of the combination `x₁ φ + x₂ ψ`, `x_i ∈ [0, 1]`, is at most `4 max(E_φ, E_ψ)` -/
theorem gradEnergy_comb_le (φ ψ : TestC) {x₁ x₂ : ℝ} (h1 : x₁ ∈ Icc (0 : ℝ) 1) (h2 : x₂ ∈ Icc (0 : ℝ) 1) :
    gradEnergy (x₁ • φ + x₂ • ψ) ≤ 2 * gradEnergy φ + 2 * gradEnergy ψ := by
  refine (gradEnergy_add_le (x₁ • φ) (x₂ • ψ)).trans ?_
  rw [gradEnergy_smul x₁ φ, gradEnergy_smul x₂ ψ]
  have e1 : x₁ ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
  have e2 : x₂ ^ 2 ≤ 1 := by nlinarith [h2.1, h2.2]
  have g1 := gradEnergy_nonneg φ
  have g2 := gradEnergy_nonneg ψ
  nlinarith [mul_le_mul_of_nonneg_right e1 g1, mul_le_mul_of_nonneg_right e2 g2]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- **Upper Radon-Nikodym bound**: for Borel `B ⊆ {|g(cmTest ψ)| ≤ K}` and `ψ` with zero circle average on `∂𝔻`,
`P[h ∈ B] ≤ e^{K + (ψ,ψ)_∇/2} P[h + ψ ∈ B]`. -/
theorem measure_le_shift (hh : IsNormalizedWPGFF h P) {ψ : TestC}
    (hψ : Real.circleAverage (testCont ψ) 0 1 = 0) {K : ℝ} {B : Set DistC} (hB : MeasurableSet B)
    (hBK : ∀ g ∈ B, |g (cmTest ψ)| ≤ K) :
    P (h ⁻¹' B) ≤ ENNReal.ofReal (Real.exp (K + gradEnergy ψ / 2)) *
      P ((fun ω => addFun (h ω) (testCont ψ)) ⁻¹' B) := by
  have hmeas : Measurable fun ω => addFun (h ω) (testCont ψ) :=
    (measurable_addFun_left _).comp hh.1.measurable
  have hinv := map_eq_withDensity_inv hh hψ
  set ν : Measure DistC := P.map fun ω => addFun (h ω) (testCont ψ) with hν
  have h1 : P (h ⁻¹' B) = (P.map h) B := (Measure.map_apply hh.1.measurable hB).symm
  have h2 : P ((fun ω => addFun (h ω) (testCont ψ)) ⁻¹' B) = ν B :=
    (Measure.map_apply hmeas hB).symm
  rw [h1, h2, hinv, withDensity_apply _ hB]
  calc ∫⁻ g in B, ENNReal.ofReal (cmDensityInvC ψ g) ∂ν
      ≤ ∫⁻ g in B, ENNReal.ofReal (Real.exp (K + gradEnergy ψ / 2)) ∂ν := by
        refine setLIntegral_mono' hB fun g hg => ?_
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h3 : g (cmTest0 ψ).1 = g (cmTest ψ) := rfl
        have := hBK g hg
        rw [h3]
        linarith [(abs_le.1 this).1]
    _ = _ := by rw [setLIntegral_const]

end LQGBallBdyDim
