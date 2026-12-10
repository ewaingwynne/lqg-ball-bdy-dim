import LQGBallBdyDim.Internal.Sec6.Trace.ModeFacts

/-!
# Circle modes of the whole-plane GFF about an arbitrary centre `c`

Second-moment facts of `ModeFacts.lean` (`memLp_mode`, `variance_mode_sub`, `tendsto_variance_mode`) for
the modes `circlePair (h ω) c r (trW i)` of a normalized whole-plane GFF about an arbitrary centre `c`
(the normalization `h_1(0) = 0` is only used to express `h_r(c) = cInc h r c 1 0`).

Base theorems used (hard rule 13): `CircleAvg.map_cInc`, `CircleAvg.circCov_center`,
`cov_circlePair_modes` (unconditional).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem circlePair_trW_zero_at {i : ℕ × Bool} (hi : i.1 = 0) (f : DistC) (c : ℂ) (r : ℝ) :
    circlePair f c r (trW i) = circleAvg f r c := by
  rw [trW_of_zero hi, circlePair_one]

theorem measurable_mode_at (hh : IsWholePlaneGFF h P) (c : ℂ) (i : ℕ × Bool) (r : ℝ) :
    Measurable fun ω => circlePair (h ω) c r (trW i) :=
  (measurable_circlePair c r (continuous_trW i)).comp hh.measurable

/-- the modes about `c` are square integrable and centred -/
theorem memLp_mode_at [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (c : ℂ) (i : ℕ × Bool)
    {r : ℝ} (hr : 0 < r) :
    MemLp (fun ω => circlePair (h ω) c r (trW i)) 2 P ∧
      ∫ ω, circlePair (h ω) c r (trW i) ∂P = 0 := by
  have hm := (measurable_mode_at hh.1 c i r).aemeasurable (μ := P)
  by_cases hi : i.1 = 0
  · have he : (fun ω => circlePair (h ω) c r (trW i)) =ᵐ[P] cInc h r c 1 0 := by
      filter_upwards [hh.2] with ω hω
      rw [circlePair_trW_zero_at hi]
      simp [cInc, hω]
    have hmap := (map_cInc hh.1 hr one_pos c 0).1
    rw [← Measure.map_congr he] at hmap
    exact ⟨(gaussianReal_facts hm hmap).2, integral_eq_zero_of_map_gaussian hm hmap⟩
  · have hmap := (cov_circlePair_modes hh.1 i.2 (Nat.one_le_iff_ne_zero.2 hi) c hr i.2
      (Nat.one_le_iff_ne_zero.2 hi) c hr).2.2
    rw [← trW_of_pos hi] at hmap
    exact ⟨(gaussianReal_facts hm hmap).2, integral_eq_zero_of_map_gaussian hm hmap⟩

theorem variance_mode_sub_at [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (c : ℂ)
    (i : ℕ × Bool) {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    Var[fun ω => (ρ / r) ^ i.1 * circlePair (h ω) c r (trW i) - circlePair (h ω) c ρ (trW i); P] =
      if i.1 = 0 then Real.log (ρ / r) else (((ρ / r) ^ i.1) ^ 2 - 1) / (4 * i.1) := by
  have hρ : 0 < ρ := hr.trans hrρ
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true, pow_zero, one_mul]
    have e : (fun ω => circlePair (h ω) c r (trW i) - circlePair (h ω) c ρ (trW i)) =
        cInc h r c ρ c := by
      funext ω
      rw [circlePair_trW_zero_at hi, circlePair_trW_zero_at hi]; rfl
    rw [e, (map_cInc hh.1 hr hρ c c).2, incCov, circCov_center c hr r hr, circCov_center c hr ρ hρ,
      circCov_center c hρ r hr, circCov_center c hρ ρ hρ, inv_mul_cancel₀ hr.ne',
      inv_mul_cancel₀ hρ.ne']
    have h1 : Real.posLog 1 = 0 := by simp [Real.posLog_def]
    have h2 : Real.posLog (ρ⁻¹ * r) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_pos (by positivity)]
      rw [inv_mul_le_iff₀ hρ]; linarith
    have h3 : Real.posLog (r⁻¹ * ρ) = Real.log (ρ / r) := by
      have : r⁻¹ * ρ = ρ / r := by field_simp
      rw [this]
      show max 0 (Real.log (ρ / r)) = Real.log (ρ / r)
      exact max_eq_right (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))
    rw [h1, h2, h3]
    ring
  · simp only [hi, ite_false]
    have hk : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.2 hi
    have hX := (memLp_mode_at hh c i hr).1
    have hY := (memLp_mode_at hh c i hρ).1
    have hcX : MemLp (fun ω => (ρ / r) ^ i.1 * circlePair (h ω) c r (trW i)) 2 P :=
      hX.const_mul _
    rw [variance_fun_sub hcX hY, variance_const_mul, covariance_const_mul_left]
    have hc := cov_circlePair_modes_same hh.1 i.2 i.2 hk hk c hr hρ
    have hvr := cov_circlePair_modes_same hh.1 i.2 i.2 hk hk c hr hr
    have hvρ := cov_circlePair_modes_same hh.1 i.2 i.2 hk hk c hρ hρ
    rw [covariance_self (measurable_circlePair_mode hh.1 i.2 i.1 c r).aemeasurable] at hvr
    rw [covariance_self (measurable_circlePair_mode hh.1 i.2 i.1 c ρ).aemeasurable] at hvρ
    simp only [and_self, ite_true, min_self, max_self] at hc hvr hvρ
    rw [min_eq_left hrρ.le, max_eq_right hrρ.le] at hc
    rw [div_self hr.ne', one_pow] at hvr
    rw [div_self hρ.ne', one_pow] at hvρ
    rw [trW_of_pos hi, hc, hvr, hvρ]
    have hk0 : (i.1 : ℝ) ≠ 0 := by exact_mod_cast hi
    have hprod : (ρ / r) ^ i.1 * (r / ρ) ^ i.1 = 1 := by
      rw [← mul_pow]
      have : ρ / r * (r / ρ) = 1 := by field_simp
      rw [this, one_pow]
    field_simp
    nlinarith [hprod]

theorem tendsto_variance_mode_at [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (c : ℂ)
    (i : ℕ × Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun m => Var[fun ω => (ρ / trR ρ m) ^ i.1 * circlePair (h ω) c (trR ρ m) (trW i) -
      circlePair (h ω) c ρ (trW i); P]) atTop (𝓝 0) := by
  have hq : Tendsto (fun m => ρ / trR ρ m) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := ρ)).div (tendsto_trR ρ) hρ.ne'
    rwa [div_self hρ.ne'] at this
  simp_rw [variance_mode_sub_at hh c i (trR_pos hρ _) (trR_lt hρ _)]
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true]
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    simpa [Function.comp_def] using this
  · simp only [hi, ite_false]
    have h1 : Tendsto (fun m => (((ρ / trR ρ m) ^ i.1) ^ 2 - 1) / (4 * (i.1 : ℝ))) atTop
        (𝓝 ((((1 : ℝ) ^ i.1) ^ 2 - 1) / (4 * (i.1 : ℝ)))) :=
      ((((hq.pow i.1).pow 2).sub_const 1).div_const _)
    simpa using h1

end Trace

end LQGBallBdyDim
