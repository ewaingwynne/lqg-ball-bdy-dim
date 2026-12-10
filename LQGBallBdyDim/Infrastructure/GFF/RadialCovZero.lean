import LQGBallBdyDim.Infrastructure.GFF.RadialLateralGaussian

/-!
# Vanishing covariances for Lemma 6.7

Using the Newton formula `cov_pairNorm_cInc`, the normalized pairing `pairNorm h φ ρ` is uncorrelated
with the circle-average increment `h_r(0) - h_s(0)` in the three situations of Lemma 6.7:

* `cov_pairNorm_cInc_of_lateral`: `φ` has mean zero on every circle about `0` (lateral part);
* `cov_pairNorm_cInc_of_inner`: `φ` vanishes on `{|x| ≥ ρ}` and `ρ ≤ min r s` (inner field);
* `cov_pairNorm_cInc_of_outer`: `φ` vanishes on `{|x| ≤ max r s}` and `max r s ≤ ρ` (outer field).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric

namespace LQGBallBdyDim

open LQGMetric LQGMetric.CircleAvg LQGMetric.CircleAvgIndep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- the radial function `|x| ↦ log max(r,|x|) - log max(s,|x|)` -/
lemma circLogDiff_apply {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : ℂ) :
    circLogDiff hr.ne' hs.ne' 0 0 x = Real.log (max r ‖x‖) - Real.log (max s ‖x‖) := by
  show circLog 0 r x - circLog 0 s x = _
  rw [circLog_eq_log_max hr, circLog_eq_log_max hs, zero_sub, norm_neg]

lemma continuous_radialDiff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Continuous fun t : ℝ => Real.log (max r t) - Real.log (max s t) := by
  refine Continuous.sub ?_ ?_
  · exact (continuous_const.max continuous_id).log fun t => (lt_max_of_lt_left hr).ne'
  · exact (continuous_const.max continuous_id).log fun t => (lt_max_of_lt_left hs).ne'

/-- a test function with zero circle means about `0` has zero mean -/
lemma integral_eq_zero_of_circleAverage {ψ : TestC}
    (hψ : ∀ ρ : ℝ, 0 < ρ → Real.circleAverage ψ 0 ρ = 0) : ∫ x, ψ x = 0 := by
  have := integral_mul_radial_eq_zero ψ.continuous ψ.hasCompactSupport
    (g := fun _ => (1 : ℝ)) continuous_const hψ
  simpa using this

variable (hh : IsWholePlaneGFF h P)
include hh

/-- lateral part: uncorrelated with every circle-average increment -/
theorem cov_pairNorm_cInc_of_lateral {ψ : TestC}
    (hψ : ∀ ρ : ℝ, 0 < ρ → Real.circleAverage ψ 0 ρ = 0) {ρ r s : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hs : 0 < s) : cov[pairNorm h ψ ρ, cInc h r 0 s 0; P] = 0 := by
  rw [cov_pairNorm_cInc hh ψ hρ hr hs, integral_eq_zero_of_circleAverage hψ, zero_mul, add_zero,
    neg_eq_zero]
  have := integral_mul_radial_eq_zero ψ.continuous ψ.hasCompactSupport
    (g := fun t => Real.log (max r t) - Real.log (max s t)) (continuous_radialDiff hr hs) hψ
  simpa [circLogDiff_apply hr hs] using this

/-- inner field: `φ` vanishes on `{ρ ≤ |x|}` and `ρ ≤ r, s` -/
theorem cov_pairNorm_cInc_of_inner {φ : TestC} {ρ r s : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hs : 0 < s)
    (hρr : ρ ≤ r) (hρs : ρ ≤ s) (hφ : ∀ x : ℂ, ρ ≤ ‖x‖ → φ x = 0) :
    cov[pairNorm h φ ρ, cInc h r 0 s 0; P] = 0 := by
  rw [cov_pairNorm_cInc hh φ hρ hr hs]
  set κ := Real.log r - Real.log s
  have hf : ∀ x : ℂ, ‖x‖ ≤ ρ → circLogDiff hr.ne' hs.ne' 0 0 x = κ := by
    intro x hx
    rw [circLogDiff_apply hr hs, max_eq_left (hx.trans hρr), max_eq_left (hx.trans hρs)]
  have h1 : ∫ x, φ x * circLogDiff hr.ne' hs.ne' 0 0 x = (∫ x, φ x) * κ := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : ρ ≤ ‖x‖
    · simp [hφ x hx]
    · simp only
      rw [hf x (not_le.1 hx).le]
  have h2 : Real.circleAverage (circLogDiff hr.ne' hs.ne' 0 0) 0 ρ = κ := by
    refine Real.circleAverage_const_on_circle fun x hx => hf x ?_
    rw [mem_sphere_iff_norm, sub_zero, abs_of_pos hρ] at hx
    exact hx.le
  rw [h1, h2]; ring

/-- outer field: `φ` vanishes on `{|x| ≤ max r s}` and `max r s ≤ ρ` -/
theorem cov_pairNorm_cInc_of_outer {φ : TestC} {ρ r s : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hs : 0 < s)
    (hρ' : max r s ≤ ρ) (hφ : ∀ x : ℂ, ‖x‖ ≤ max r s → φ x = 0) :
    cov[pairNorm h φ ρ, cInc h r 0 s 0; P] = 0 := by
  rw [cov_pairNorm_cInc hh φ hρ hr hs]
  have hf : ∀ x : ℂ, max r s ≤ ‖x‖ → circLogDiff hr.ne' hs.ne' 0 0 x = 0 := by
    intro x hx
    rw [circLogDiff_apply hr hs, max_eq_right ((le_max_left _ _).trans hx),
      max_eq_right ((le_max_right _ _).trans hx), sub_self]
  have h1 : ∫ x, φ x * circLogDiff hr.ne' hs.ne' 0 0 x = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : max r s ≤ ‖x‖
    · simp [hf x hx]
    · simp [hφ x (not_le.1 hx).le]
  have h2 : Real.circleAverage (circLogDiff hr.ne' hs.ne' 0 0) 0 ρ = 0 := by
    refine Real.circleAverage_const_on_circle fun x hx => hf x ?_
    rw [mem_sphere_iff_norm, sub_zero, abs_of_pos hρ] at hx
    exact hx ▸ hρ'
  rw [h1, h2]; ring

end LQGBallBdyDim
