import LQGMetric.Field.CircleAvgIndep2
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Radial test functions against circle-average increments (Newton limit)

Infrastructure for Lemma 6.7 (radial/lateral independence).  For the whole-plane GFF `h` and the
circle-average increments `h_r(0) - h_s(0)`:

* `integral_mul_radial_eq_zero`: a test function with zero mean on every circle about `0` is
  orthogonal in `L²(dx)` to every continuous radial function `g(|x|)` (polar coordinates);
* `tendsto_logCov_newton`: the covariance of the mollified pairing `φ - (∫φ) σ_{0,ρ}^{(n)}` with the
  mollified increment `σ_{0,r}^{(n)} - σ_{0,s}^{(n)}` converges to
  `-(∫ φ f) + (∫ φ) ⨍_{∂B_ρ(0)} f`, where `f(x) = log max(r, |x|) - log max(s, |x|)`
  (Newton's theorem for the logarithmic potential of a circle).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric

namespace LQGBallBdyDim

theorem integral_mul_radial_eq_zero {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hz : ∀ r : ℝ, 0 < r → Real.circleAverage ψ 0 r = 0) :
    ∫ x, ψ x * g ‖x‖ = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hsupp : ∀ x : ℂ, R < ‖x‖ → ψ x = 0 := by
    intro x hx
    by_contra h
    have := hR (subset_tsupport _ h)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hmain := Complex.integral_comp_polarCoord_symm (fun x : ℂ => ψ x * g ‖x‖)
  rw [← hmain, polarCoord_target]
  set Ψ : ℝ × ℝ → ℂ := fun p => circleMap 0 p.1 p.2 with hΨ
  have hΨe : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = Ψ p := by
    intro p
    rw [Complex.polarCoord_symm_apply]
    simp [hΨ, circleMap, Complex.exp_mul_I]
  have hΨc : Continuous Ψ := by
    simp only [hΨ, circleMap]; fun_prop
  have hΨn : ∀ p : ℝ × ℝ, ‖Ψ p‖ = |p.1| := by intro p; simp [hΨ]
  set Φ : ℝ × ℝ → ℝ := fun p => p.1 * (ψ (Ψ p) * g |p.1|) with hΦ
  have hΦc : Continuous Φ := by
    refine continuous_fst.mul ((hψ.comp hΨc).mul (hg.comp continuous_fst.abs))
  have hint : IntegrableOn Φ (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have h1 : IntegrableOn Φ (Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi) :=
      hΦc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h2 : IntegrableOn Φ (Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi) := h1
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) ?_ 
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    · exact h1.mono_set (prod_mono le_rfl Ioo_subset_Icc_self)
    · rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hnot⟩
      have : R < r := by
        by_contra hle
        exact hnot ⟨⟨le_of_lt hr, not_lt.1 hle⟩, hθ⟩
      simp only [hΦ]
      have : ψ (Ψ (r, θ)) = 0 := hsupp _ (by rw [hΨn, abs_of_pos (show (0:ℝ) < r from hr)]; exact this)
      simp [this]
  have hcongr : ∀ p : ℝ × ℝ, p.1 • (ψ (Complex.polarCoord.symm p) * g ‖Complex.polarCoord.symm p‖) = Φ p := by
    intro p
    simp only [hΦ, hΨe, hΨn, smul_eq_mul]
  simp_rw [hcongr]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  have e1 : ∀ θ : ℝ, Φ (r, θ) = (r * g |r|) * ψ (circleMap 0 r θ) := by
    intro θ; simp only [hΦ, hΨ]; ring
  simp_rw [e1]
  rw [integral_const_mul]
  have hper : Function.Periodic (fun θ : ℝ => ψ (circleMap 0 r θ)) (2 * Real.pi) := by
    intro θ
    simp [periodic_circleMap 0 r θ]
  have h3 : ∫ θ in Ioo (-Real.pi) Real.pi, ψ (circleMap 0 r θ) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h4 : (-Real.pi + 2 * Real.pi) = Real.pi := by ring
    rw [h4] at this
    rw [this]
    have h5 := hz r hr'
    rw [Real.circleAverage_def, smul_eq_mul] at h5
    simpa using h5
  rw [h3, mul_zero]


open LQGMetric LQGMetric.CircleAvg LQGMetric.CircleAvgIndep

/-- **Newton limit.**  For `φ ∈ 𝓓(ℂ)`, `ρ, r, s > 0` and `f = circLog 0 r - circLog 0 s`:
`logCov (φ - (∫φ) σ_{0,ρ}^{(n)}) (σ_{0,r}^{(n)} - σ_{0,s}^{(n)}) → -(∫ φ f) + (∫ φ) ⨍_{∂B_ρ(0)} f`. -/
theorem tendsto_logCov_newton {ρ r s : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hs : 0 < s) (φ : TestC) :
    Tendsto (fun n => logCov (fun x => φ x - (∫ y, φ y) * circBump n 0 ρ x)
      (circDiff n 0 r n 0 s).1) atTop
      (𝓝 (-(∫ x, φ x * circLogDiff hr.ne' hs.ne' 0 0 x) +
        (∫ y, φ y) * Real.circleAverage (circLogDiff hr.ne' hs.ne' 0 0) 0 ρ)) := by
  set c := ∫ y, φ y
  set f := circLogDiff hr.ne' hs.ne' 0 0
  set e : ℕ → ℝ := fun n => (2 : ℝ)⁻¹ ^ n / r + (2 : ℝ)⁻¹ ^ n / s
  have hψ : ∀ n x, |φ x - c * circBump n 0 ρ x| ≤ |φ x| + |c| * circBump n 0 ρ x := by
    intro n x
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (circBump_nonneg _ _ _ _)]
  have hint_ψ : ∀ n, Integrable fun x => |φ x| + |c| * circBump n 0 ρ x := fun n =>
    (integrable_testC φ).abs.add ((integrable_testC _).const_mul _)
  have hdec : ∀ n, logCov (fun x => φ x - c * circBump n 0 ρ x) (circDiff n 0 r n 0 s).1 =
      (∫ x, (φ x - c * circBump n 0 ρ x) * (logPot (circDiff n 0 r n 0 s).1 x + f x)) -
        ((∫ x, φ x * f x) - c * mollAvg (ofCont f) n 0 ρ) := by
    intro n
    set D := (circDiff n 0 r n 0 s).1
    have hψi : Integrable fun x => φ x - c * circBump n 0 ρ x :=
      (integrable_testC φ).sub ((integrable_testC _).const_mul _)
    have hψf : Integrable fun x => (φ x - c * circBump n 0 ρ x) * f x := by
      have : (fun x => (φ x - c * circBump n 0 ρ x) * f x) =
          fun x => φ x * f x - c * (circBump n 0 ρ x * f x) := by funext x; ring
      rw [this]
      exact (integrable_test_mul φ f).sub ((integrable_test_mul _ f).const_mul c)
    have hψe : Integrable fun x => (φ x - c * circBump n 0 ρ x) * (logPot D x + f x) := by
      refine Integrable.mono' ((hint_ψ n).mul_const (e n))
        (((integrable_testC φ).sub ((integrable_testC _).const_mul _)).aestronglyMeasurable.mul
          ((measurable_logPot D).add f.continuous.measurable).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hψ n x) (abs_logPot_circDiff_add_le hr hs n 0 0 x) (abs_nonneg _)
        (by have := circBump_nonneg n 0 ρ x; positivity)
    rw [logCov_eq_integral_logPot]
    have e1 : (fun x => (φ x - c * circBump n 0 ρ x) * logPot D x) = fun x =>
        (φ x - c * circBump n 0 ρ x) * (logPot D x + f x) -
          (φ x - c * circBump n 0 ρ x) * f x := by funext x; ring
    rw [e1, integral_sub hψe hψf]
    congr 1
    have e2 : (fun x => (φ x - c * circBump n 0 ρ x) * f x) =
        fun x => φ x * f x - c * (circBump n 0 ρ x * f x) := by funext x; ring
    rw [e2, integral_sub (integrable_test_mul φ f) ((integrable_test_mul _ f).const_mul c),
      integral_const_mul, integral_circBump_mul]
  have hlim2 : Tendsto (fun n => (∫ x, φ x * f x) - c * mollAvg (ofCont f) n 0 ρ) atTop
      (𝓝 ((∫ x, φ x * f x) - c * Real.circleAverage f 0 ρ)) :=
    ((tendsto_mollAvg_ofCont f ρ 0).const_mul c).const_sub _
  have he : Tendsto (fun n => (∫ x, |φ x|) * e n + |c| * e n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    have h2 : Tendsto e atTop (𝓝 0) := by
      simpa [e] using (h1.div_const r).add (h1.div_const s)
    simpa using (h2.const_mul (∫ x, |φ x|)).add (h2.const_mul |c|)
  have hlim1 : Tendsto (fun n => ∫ x, (φ x - c * circBump n 0 ρ x) *
      (logPot (circDiff n 0 r n 0 s).1 x + f x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) he
    have hb : ∀ x, ‖(φ x - c * circBump n 0 ρ x) * (logPot (circDiff n 0 r n 0 s).1 x + f x)‖ ≤
        (|φ x| + |c| * circBump n 0 ρ x) * e n := by
      intro x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hψ n x) (abs_logPot_circDiff_add_le hr hs n 0 0 x) (abs_nonneg _)
        (by have := circBump_nonneg n 0 ρ x; positivity)
    refine (norm_integral_le_of_norm_le ((hint_ψ n).mul_const _)
      (Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [integral_mul_const, integral_add (integrable_testC φ).abs
      ((integrable_testC _).const_mul _), integral_const_mul, integral_circBump]
    ring
  simp_rw [hdec]
  have := hlim1.sub hlim2
  convert this using 2
  ring

end LQGBallBdyDim
