import LQGBallBdyDim.Infrastructure.GFF.CircleModes.WeightedBump
import LQGBallBdyDim.Infrastructure.GFF.CircleModes.ModeKernel
import LQGMetric.Field.CircleAvgRate

/-!
# Estimates for the mollified circle modes

For the cosine (`b = true`) / sine (`b = false`) weight `modeW b k` (`k ≥ 1`), the potential
`logPot (circW (modeW b k) n z r)` is within `(2r)⁻¹ 2^{-n}` of `-modeKer b k z r` (`abs_logPot_circW_mode_add_le`),
so that the increments `circW (n+1) - circW n` have `logCov` at most `3/(2r) 2^{-n}` (`logCov_incr_le`) and
`logCov (circW n) (circW' m)` is within `(2r')⁻¹ (2^{-n} + 2^{-m})` of the explicit constant `modeCovConst`
(`abs_logCov_circW_mode_sub_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

/-- the weight of the cosine (`true`) or sine (`false`) mode `k` -/
def modeW (b : Bool) (k : ℕ) (θ : ℝ) : ℝ := if b then Real.cos (k * θ) else Real.sin (k * θ)

/-- the kernel of the cosine/sine mode `k` -/
def modeKer (b : Bool) (k : ℕ) (z : ℂ) (r : ℝ) (u : ℂ) : ℝ :=
  if b then kerCos k z r u else kerSin k z r u

@[simp] theorem modeW_true (k : ℕ) (θ : ℝ) : modeW true k θ = Real.cos (k * θ) := by simp [modeW]
@[simp] theorem modeW_false (k : ℕ) (θ : ℝ) : modeW false k θ = Real.sin (k * θ) := by simp [modeW]
@[simp] theorem modeKer_true (k : ℕ) (z : ℂ) (r : ℝ) (u : ℂ) : modeKer true k z r u = kerCos k z r u := by
  rfl
@[simp] theorem modeKer_false (k : ℕ) (z : ℂ) (r : ℝ) (u : ℂ) : modeKer false k z r u = kerSin k z r u := by
  rfl

theorem continuous_modeW (b : Bool) (k : ℕ) : Continuous (modeW b k) := by
  cases b
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.sin (k * θ))
  · exact (by fun_prop : Continuous fun θ : ℝ => Real.cos (k * θ))

theorem abs_modeW_le (b : Bool) (k : ℕ) (θ : ℝ) : |modeW b k θ| ≤ 1 := by
  cases b
  · simpa using Real.abs_sin_le_one _
  · simpa using Real.abs_cos_le_one _

theorem integral_modeW (b : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, modeW b k θ = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  cases b
  · simp only [modeW_false]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hk0]
    simp only [integral_sin, mul_zero, Real.cos_zero, smul_eq_mul]
    rw [Real.cos_nat_mul_two_pi]
    norm_num
  · simp only [modeW_true]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk0]
    simp only [integral_cos, mul_zero, Real.sin_zero, smul_eq_mul]
    rw [show Real.sin (k * (2 * Real.pi)) = 0 by
      have := Real.sin_periodic.nat_mul k 0; simpa using this]
    norm_num

theorem wLogPot_modeW (b : Bool) {z u : ℂ} {r : ℝ} (hr : 0 < r) (hu : ‖u - z‖ ≠ r) {k : ℕ}
    (hk : 1 ≤ k) : wLogPot (modeW b k) z r u = modeKer b k z r u := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨h1, h2⟩ := integral_cos_sin_mul_log_circle hr hu hk
  cases b
  · simp only [wLogPot, modeW_false, modeKer_false, kerSin]
    rw [h2]; field_simp
  · simp only [wLogPot, modeW_true, modeKer_true, kerCos]
    rw [h1]; field_simp

theorem abs_modeKer_sub_le (b : Bool) {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) (u v : ℂ) :
    |modeKer b k z r u - modeKer b k z r v| ≤ ‖u - v‖ / (2 * r) := by
  cases b
  · exact abs_kerSin_sub_le hr hk u v
  · exact abs_kerCos_sub_le hr hk u v

theorem continuous_modeKer (b : Bool) {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    Continuous (modeKer b k z r) := by
  cases b
  · exact continuous_kerSin hr hk
  · exact continuous_kerCos hr hk

theorem abs_modeKer_le (b : Bool) {z : ℂ} {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) (u : ℂ) :
    |modeKer b k z r u| ≤ 1 / (2 * k) := by
  cases b
  · exact abs_kerSin_le hr hk u
  · exact abs_kerCos_le hr hk u

/-- the logarithmic potential of the mollified mode test function, via the Lipschitz kernel -/
theorem logPot_circW_mode (b : Bool) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (x : ℂ) : logPot (circW (modeW b k) n z r) x =
      -∫ t, bumpTest n 0 t * modeKer b k z r (x - t) := by
  rw [logPot_circW (continuous_modeW b k)]
  congr 1
  refine integral_congr_ae ?_
  have hnull : volume (sphere (x - z) r) = 0 := Measure.addHaar_sphere volume _ _
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
  have : ‖x - t - z‖ ≠ r := by
    intro h
    apply ht
    rw [mem_sphere_iff_norm, show t - (x - z) = -(x - t - z) by ring, norm_neg]
    exact h
  rw [wLogPot_modeW b hr this hk]

theorem abs_logPot_circW_mode_add_le (b : Bool) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℂ) {r : ℝ}
    (hr : 0 < r) (x : ℂ) :
    |logPot (circW (modeW b k) n z r) x + modeKer b k z r x| ≤ 1 / (2 * r) * (2 : ℝ)⁻¹ ^ n := by
  rw [logPot_circW_mode b hk n z hr x]
  have h := abs_integral_bumpTest_mul_sub_le n 0
    (F := fun t => modeKer b k z r (x - t))
    ((continuous_modeKer b hr hk).comp (continuous_const.sub continuous_id)) (L := 1 / (2 * r))
    (fun s t => by
      have := abs_modeKer_sub_le b (z := z) hr hk (x - s) (x - t)
      rw [show x - s - (x - t) = -(s - t) by ring, norm_neg] at this
      calc _ ≤ _ := this
        _ = _ := by ring)
  simp only [sub_zero] at h
  rw [neg_add_eq_sub, abs_sub_comm]
  exact h

theorem logCov_incr_le (b : Bool) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    logCov ⇑(circW (modeW b k) (n + 1) z r - circW (modeW b k) n z r)
      ⇑(circW (modeW b k) (n + 1) z r - circW (modeW b k) n z r) ≤
      3 / (2 * r) * (2 : ℝ)⁻¹ ^ n := by
  set d : TestC := circW (modeW b k) (n + 1) z r - circW (modeW b k) n z r with hd
  have hpot : ∀ x, |logPot ⇑d x| ≤ 3 / (4 * r) * (2 : ℝ)⁻¹ ^ n := by
    intro x
    rw [hd, logPot_sub]
    have h1 := abs_logPot_circW_mode_add_le b hk (n + 1) z hr x
    have h0 := abs_logPot_circW_mode_add_le b hk n z hr x
    have : logPot (circW (modeW b k) (n + 1) z r) x - logPot (circW (modeW b k) n z r) x =
        (logPot (circW (modeW b k) (n + 1) z r) x + modeKer b k z r x) -
          (logPot (circW (modeW b k) n z r) x + modeKer b k z r x) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    calc _ ≤ 1 / (2 * r) * (2 : ℝ)⁻¹ ^ (n + 1) + 1 / (2 * r) * (2 : ℝ)⁻¹ ^ n := add_le_add h1 h0
      _ = 3 / (4 * r) * (2 : ℝ)⁻¹ ^ n := by rw [pow_succ]; field_simp; ring
  have hint : Integrable fun x => |d x| := (integrable_testC d).abs
  have hint2 : ∫ x, |d x| ≤ 2 := by
    have h1 := integral_abs_circW_le (continuous_modeW b k) (abs_modeW_le b k) (n + 1) z r
    have h0 := integral_abs_circW_le (continuous_modeW b k) (abs_modeW_le b k) n z r
    calc ∫ x, |d x| ≤ ∫ x, (|circW (modeW b k) (n + 1) z r x| + |circW (modeW b k) n z r x|) :=
          integral_mono hint ((integrable_testC _).abs.add (integrable_testC _).abs)
            fun x => by simpa [hd] using abs_sub (circW (modeW b k) (n + 1) z r x) (circW (modeW b k) n z r x)
      _ = (∫ x, |circW (modeW b k) (n + 1) z r x|) + ∫ x, |circW (modeW b k) n z r x| :=
          integral_add (integrable_testC _).abs (integrable_testC _).abs
      _ ≤ 2 := by linarith
  rw [logCov_eq_integral_logPot]
  have := norm_integral_le_of_norm_le (μ := volume)
    (f := fun x => d x * logPot ⇑d x) (g := fun x => |d x| * (3 / (4 * r) * (2 : ℝ)⁻¹ ^ n))
    (hint.mul_const _) (Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpot x) (abs_nonneg _))
  rw [integral_mul_const, Real.norm_eq_abs] at this
  refine (le_abs_self _).trans (this.trans ?_)
  have hc : 0 ≤ 3 / (4 * r) * (2 : ℝ)⁻¹ ^ n := by positivity
  calc (∫ x, |d x|) * (3 / (4 * r) * (2 : ℝ)⁻¹ ^ n) ≤ 2 * (3 / (4 * r) * (2 : ℝ)⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_right hint2 hc
    _ = 3 / (2 * r) * (2 : ℝ)⁻¹ ^ n := by field_simp; ring

/-- the mean-zero test function `circW (modeW b k) n z r` (zero if `k = 0`) -/
def circWm (b : Bool) (k n : ℕ) (z : ℂ) (r : ℝ) : TestC :=
  if 1 ≤ k then circW (modeW b k) n z r else 0

theorem circWm_of_le (b : Bool) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (z : ℂ) (r : ℝ) :
    circWm b k n z r = circW (modeW b k) n z r := by
  simp [circWm, hk]

/-- the mean-zero test function `circWm`, as an element of `TestC0` -/
def circWm0 (b : Bool) (k n : ℕ) (z : ℂ) (r : ℝ) : TestC0 :=
  ⟨circWm b k n z r, by
    by_cases hk : 1 ≤ k
    · rw [circWm_of_le b hk, integral_circW (continuous_modeW b k), integral_modeW b hk, mul_zero]
    · simp [circWm, hk]⟩

theorem coe_circWm0 (b : Bool) (k n : ℕ) (z : ℂ) (r : ℝ) : (circWm0 b k n z r).1 = circWm b k n z r := rfl

/-- the limit of `logCov` of two mollified mode test functions: `-(2π)⁻¹ ∫ w(θ) Ker'(z + r e^{iθ}) dθ` -/
def modeCovConst (b : Bool) (k : ℕ) (z : ℂ) (r : ℝ) (b' : Bool) (k' : ℕ) (z' : ℂ) (r' : ℝ) : ℝ :=
  -((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, modeW b k θ * modeKer b' k' z' r' (circleMap z r θ))

theorem abs_logCov_circW_mode_sub_le (b : Bool) (k : ℕ) (n : ℕ) (z : ℂ) {r : ℝ}
    (b' : Bool) {k' : ℕ} (hk' : 1 ≤ k') (m : ℕ) (z' : ℂ) {r' : ℝ} (hr' : 0 < r') :
    |logCov ⇑(circW (modeW b k) n z r) ⇑(circW (modeW b' k') m z' r') - modeCovConst b k z r b' k' z' r'| ≤
      1 / (2 * r') * ((2 : ℝ)⁻¹ ^ m + (2 : ℝ)⁻¹ ^ n) := by
  set ψ := circW (modeW b k) n z r with hψ
  set K : ℂ → ℝ := modeKer b' k' z' r' with hK
  have hKc : Continuous K := continuous_modeKer b' hr' hk'
  have hKL : ∀ x y, |K x - K y| ≤ 1 / (2 * r') * ‖x - y‖ := fun x y => by
    have := abs_modeKer_sub_le b' (z := z') hr' hk' x y
    calc _ ≤ _ := this
      _ = _ := by ring
  rw [logCov_eq_integral_logPot]
  set ε : ℝ := 1 / (2 * r') * (2 : ℝ)⁻¹ ^ m with hε
  have hbd : ∀ x, |logPot ⇑(circW (modeW b' k') m z' r') x + K x| ≤ ε := fun x =>
    abs_logPot_circW_mode_add_le b' hk' m z' hr' x
  have hint : Integrable fun x => ψ x * (logPot ⇑(circW (modeW b' k') m z' r') x + K x) := by
    refine Integrable.mono' ((integrable_testC ψ).abs.mul_const ε)
      (((integrable_testC ψ).aestronglyMeasurable).mul
        ((measurable_logPot _).add hKc.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
  have hintK : Integrable fun x => ψ x * K x :=
    (ψ.continuous.mul hKc).integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_right)
  have e1 : ∫ x, ψ x * logPot ⇑(circW (modeW b' k') m z' r') x =
      (∫ x, ψ x * (logPot ⇑(circW (modeW b' k') m z' r') x + K x)) - ∫ x, ψ x * K x := by
    rw [← integral_sub hint hintK]
    congr 1; funext x; ring
  have h1 : |∫ x, ψ x * (logPot ⇑(circW (modeW b' k') m z' r') x + K x)| ≤ ε := by
    have := norm_integral_le_of_norm_le ((integrable_testC ψ).abs.mul_const ε) (f := fun x => ψ x *
      (logPot ⇑(circW (modeW b' k') m z' r') x + K x)) (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _))
    rw [integral_mul_const, Real.norm_eq_abs] at this
    refine this.trans ?_
    have h2 := integral_abs_circW_le (continuous_modeW b k) (abs_modeW_le b k) n z r
    have hε0 : 0 ≤ ε := by positivity
    calc (∫ x, |ψ x|) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right h2 hε0
      _ = ε := one_mul _
  have h2 := abs_integral_circW_mul_sub_le (continuous_modeW b k) (abs_modeW_le b k) n z r hKc hKL
  have e2 : ((∫ x, ψ x * logPot ⇑(circW (modeW b' k') m z' r') x) - modeCovConst b k z r b' k' z' r') =
      (∫ x, ψ x * (logPot ⇑(circW (modeW b' k') m z' r') x + K x)) -
        ((∫ x, ψ x * K x) - (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
          modeW b k θ * K (circleMap z r θ)) := by
    rw [e1, modeCovConst]; ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  have : ε + 1 * (1 / (2 * r') * (2 : ℝ)⁻¹ ^ n) = 1 / (2 * r') * ((2 : ℝ)⁻¹ ^ m + (2 : ℝ)⁻¹ ^ n) := by
    rw [hε]; ring
  rw [← this]
  exact add_le_add h1 h2

end LQGBallBdyDim
