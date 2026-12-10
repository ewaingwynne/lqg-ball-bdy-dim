import LQGBallBdyDim.Infrastructure.GFF.CircleModes.ModeEstimates
import LQGBallBdyDim.Infrastructure.GFF.CircleModes.GaussianLimit
import LQGBallBdyDim.Infrastructure.GFF.CircleModes.Orthogonality

/-!
# Limits of the mollified circle modes of a whole-plane GFF

For `k ≥ 1`, `r > 0`: the mollified pairings `h(circWm b k n z r)` converge almost surely
(`ae_exists_tendsto_circWm`), the `logCov`'s of two such sequences converge to `modeCovConst`
(`tendsto_logCov_circWm`), hence any a.s. limits `A`, `B` are centred Gaussian with covariance
`modeCovConst` (`modes_gaussian_cov`).  For a common centre the constant is explicit
(`modeCovConst_same`): `s^k / (4k)` if the modes agree and `0` otherwise, `s = min r r' / max r r'`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- the increments of the mollified modes, as mean-zero test functions -/
def circWmDiff (b : Bool) (k n : ℕ) (z : ℂ) (r : ℝ) : TestC0 :=
  ⟨(circWm0 b k (n + 1) z r).1 - (circWm0 b k n z r).1, by
    have h1 := (circWm0 b k (n + 1) z r).2
    have h0 := (circWm0 b k n z r).2
    have i1 := integrable_testC (circWm0 b k (n + 1) z r).1
    have i0 := integrable_testC (circWm0 b k n z r).1
    show ∫ x, ((circWm0 b k (n + 1) z r).1 x - (circWm0 b k n z r).1 x) = 0
    rw [integral_sub i1 i0, h1, h0, sub_zero]⟩

theorem ae_exists_tendsto_circWm (hh : IsWholePlaneGFF h P) (b : Bool) {k : ℕ} (hk : 1 ≤ k) {r : ℝ}
    (hr : 0 < r) (z : ℂ) :
    ∀ᵐ ω ∂P, ∃ a, Tendsto (fun n => h ω (circWm b k n z r)) atTop (𝓝 a) := by
  have hP := hh.gaussian.isProbabilityMeasure
  have key : ∀ n ω, h ω (circWm b k (n + 1) z r) - h ω (circWm b k n z r) = h ω (circWmDiff b k n z r).1 := by
    intro n ω
    rw [← map_sub]; rfl
  refine ae_tendsto_of_sq_incr_le (C := 3 / (2 * r)) (q := 2⁻¹)
    (X := fun n ω => h ω (circWm b k n z r)) (fun n => ?_) (by norm_num) (by norm_num) fun n => ?_
  · simp_rw [key]; exact (integral_sq_pair hh _).1
  · simp_rw [key]
    refine ((integral_sq_pair hh _).2).trans_le ?_
    have := logCov_incr_le b hk n z hr
    rw [← circWm_of_le b hk, ← circWm_of_le b hk] at this
    exact this

theorem tendsto_logCov_circWm (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) {r : ℝ} (b' : Bool) {k' : ℕ}
    (hk' : 1 ≤ k') (z' : ℂ) {r' : ℝ} (hr' : 0 < r') :
    Tendsto (fun n => logCov (circWm b k n z r).1 (circWm b' k' n z' r').1) atTop
      (𝓝 (modeCovConst b k z r b' k' z' r')) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => 1 / (2 * r') * ((2 : ℝ)⁻¹ ^ n + (2 : ℝ)⁻¹ ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    simpa using (this.add this).const_mul (1 / (2 * r'))
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
  rw [Real.dist_eq]
  have := abs_logCov_circW_mode_sub_le b k n z (r := r) b' hk' n z' hr'
  rwa [← circWm_of_le b hk, ← circWm_of_le b' hk'] at this

/-- the Gaussian limit law and covariance of two a.s. limits of mollified circle modes -/
theorem modes_gaussian_cov (hh : IsWholePlaneGFF h P) {A B : Ω → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) {r : ℝ} (hr : 0 < r) (b' : Bool) {k' : ℕ} (hk' : 1 ≤ k')
    (z' : ℂ) {r' : ℝ} (hr' : 0 < r')
    (hA : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (circWm b k n z r)) atTop (𝓝 (A ω)))
    (hB : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (circWm b' k' n z' r')) atTop (𝓝 (B ω))) :
    P.map A = gaussianReal 0 (modeCovConst b k z r b k z r).toNNReal ∧
      P.map B = gaussianReal 0 (modeCovConst b' k' z' r' b' k' z' r').toNNReal ∧
      MemLp A 2 P ∧ MemLp B 2 P ∧ Var[A; P] = modeCovConst b k z r b k z r ∧
      Var[B; P] = modeCovConst b' k' z' r' b' k' z' r' ∧
      cov[A, B; P] = modeCovConst b k z r b' k' z' r' :=
  cov_of_ae_tendsto hh (a := fun n => circWm0 b k n z r) (b := fun n => circWm0 b' k' n z' r') hAm hBm hA hB
    (tendsto_logCov_circWm b hk z b hk z hr) (tendsto_logCov_circWm b' hk' z' b' hk' z' hr')
    (tendsto_logCov_circWm b hk z b' hk' z' hr')

theorem integral_modeW_mul_modeW (b b' : Bool) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    ∫ θ in (0 : ℝ)..2 * Real.pi, modeW b k θ * modeW b' k' θ =
      if b = b' ∧ k = k' then Real.pi else 0 := by
  cases b <;> cases b'
  · simp only [modeW_false, integral_sin_mul_sin_nat hk hk', true_and]
  · simp only [modeW_false, modeW_true, mul_comm (Real.sin _), integral_cos_mul_sin_nat]; simp
  · simp only [modeW_false, modeW_true, integral_cos_mul_sin_nat]; simp
  · simp only [modeW_true, integral_cos_mul_cos_nat hk hk', true_and]

/-- the covariance constant for a common centre, `s = min r r' / max r r'` -/
theorem modeCovConst_same (b b' : Bool) {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') (z : ℂ) {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') :
    modeCovConst b k z r b' k' z r' =
      if b = b' ∧ k = k' then (min r r' / max r r') ^ k / (4 * k) else 0 := by
  have hk0 : (k' : ℝ) ≠ 0 := by positivity
  set s : ℝ := (min r' r / max r' r) ^ k' with hs
  have ker : ∀ θ, modeKer b' k' z r' (circleMap z r θ) = -(1 / (2 * k')) * (s * modeW b' k' θ) := by
    intro θ
    cases b'
    · simpa [modeKer, modeW, hs] using kerSin_circleMap (z := z) hr' hr k' θ
    · simpa [modeKer, modeW, hs] using kerCos_circleMap (z := z) hr' hr k' θ
  have hI : ∫ θ in (0 : ℝ)..2 * Real.pi, modeW b k θ * modeKer b' k' z r' (circleMap z r θ) =
      -(1 / (2 * k')) * s * ∫ θ in (0 : ℝ)..2 * Real.pi, modeW b k θ * modeW b' k' θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [ker]; ring
  unfold modeCovConst
  rw [hI]
  have e : s = (min r r' / max r r') ^ k' := by rw [hs, min_comm r' r, max_comm r' r]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [integral_modeW_mul_modeW b b' hk hk']
  by_cases hbk : b = b' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := hbk
    simp only [and_self, ite_true]
    rw [e]; field_simp; norm_num
  · simp [hbk]

end LQGBallBdyDim
