import LQGBallBdyDim.Infrastructure.GFF.RadialNewton
import LQGMetric.Papers.DFGPS.L2_1RadialMain

/-!
# §6.4: the radial average of a test function

For a test function `ψ` and a centre `z`, `radAvg z ψ` is the rotation average
`w ↦ (2π)⁻¹ ∫₀^{2π} ψ(z + e^{iθ}(w - z)) dθ`, a test function (smooth because a parametric interval integral
of a jointly smooth integrand is smooth, `contDiff_intervalIntegral_param`), radial about `z`, with the same
circle averages as `ψ` about `z` (`radAvg_apply`).  Hence the lateral part `latPart z ψ = ψ - radAvg z ψ`
has zero mean on every circle about `z` and is `L²`-orthogonal to every continuous radial function
(`integral_latPart_mul_radial`), and `∫ ψ m = ∫₀^∞ 2π r ψ̄(z+r) m(z+r) dr` for continuous radial `m`
(`integral_mul_radial_polar`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric LQGMetric
open scoped ContDiff

namespace LQGBallBdyDim

theorem contDiff_intervalIntegral_param (a b : ℝ) :
    ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (G : ℝ → ℂ → F), ContDiff ℝ ∞ (fun p : ℝ × ℂ => G p.1 p.2) →
        ContDiff ℝ n (fun x : ℂ => ∫ θ in a..b, G θ x) := by
  intro n
  induction n with
  | zero =>
    intro F _ _ _ G hG
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x θ => G θ x) (hG.continuous.comp (continuous_snd.prodMk continuous_fst)) continuous_const
  | succ n ih =>
    intro F _ _ _ G hG
    set Gu : ℝ × ℂ → F := fun p => G p.1 p.2 with hGu
    set G' : ℝ → ℂ → (ℂ →L[ℝ] F) := fun θ x =>
      (fderiv ℝ Gu (θ, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) with hG'
    have hGu1 : ContDiff ℝ ∞ (fderiv ℝ Gu) := hG.fderiv_right (by simp)
    have hG'c : ContDiff ℝ ∞ (fun p : ℝ × ℂ => G' p.1 p.2) :=
      hGu1.clm_comp contDiff_const
    have hder : ∀ θ x, HasFDerivAt (G θ) (G' θ x) x := by
      intro θ x
      have h1 : HasFDerivAt Gu (fderiv ℝ Gu (θ, x)) (θ, x) :=
        ((hG.differentiable (by simp)) (θ, x)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : ℂ => ((θ, y) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) x :=
        (hasFDerivAt_const θ x).prodMk (hasFDerivAt_id x)
      exact h1.comp x h2
    have hJ : ∀ x₀, HasFDerivAt (fun x : ℂ => ∫ θ in a..b, G θ x) (∫ θ in a..b, G' θ x₀) x₀ := by
      intro x₀
      have hK : IsCompact (uIcc a b ×ˢ closedBall x₀ 1) := isCompact_uIcc.prod (isCompact_closedBall _ _)
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℂ => G' p.1 p.2)
        hG'c.continuous.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (E := F) (H := ℂ) (F := fun x θ => G θ x) (F' := fun x θ => G' θ x) (x₀ := x₀) (bound := fun _ => C)
        (s := ball x₀ 1) (ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Filter.Eventually.of_forall fun x =>
          (hG.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · exact Continuous.intervalIntegrable (μ := volume) (hG.continuous.comp (continuous_id.prodMk continuous_const)) a b
      · exact (hG'c.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun θ hθ x hx => ?_
        exact hC (θ, x) ⟨uIoc_subset_uIcc hθ, ball_subset_closedBall hx⟩
      · exact Filter.Eventually.of_forall fun θ _ x _ => hder θ x
    have hfd : fderiv ℝ (fun x : ℂ => ∫ θ in a..b, G θ x) = fun x => ∫ θ in a..b, G' θ x :=
      funext fun x => (hJ x).fderiv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hJ x).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [hfd]
    exact ih (ℂ →L[ℝ] F) G' hG'c


/-- the rotated test function `w ↦ ψ(z + e^{iθ}(w - z))` -/
def rotG (z : ℂ) (ψ : TestC) (θ : ℝ) (w : ℂ) : ℝ :=
  ψ (z + Complex.exp ((θ : ℂ) * Complex.I) * (w - z))

theorem contDiff_rotG (z : ℂ) (ψ : TestC) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => rotG z ψ p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℂ => z + Complex.exp ((p.1 : ℂ) * Complex.I) * (p.2 - z)) := by
    refine contDiff_const.add (ContDiff.mul ?_ ?_)
    · exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
    · exact contDiff_snd.sub contDiff_const
  exact ψ.contDiff.comp h1

/-- the rotation average of `ψ` about `z` -/
def radAvgFun (z : ℂ) (ψ : TestC) (w : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, rotG z ψ θ w

theorem contDiff_radAvgFun (z : ℂ) (ψ : TestC) : ContDiff ℝ ∞ (radAvgFun z ψ) := by
  rw [contDiff_infty]
  intro n
  exact (contDiff_intervalIntegral_param 0 (2 * Real.pi) n ℝ (rotG z ψ) (contDiff_rotG z ψ)).const_smul
    ((2 * Real.pi)⁻¹)

theorem exists_radius (z : ℂ) (ψ : TestC) : ∃ R : ℝ, ∀ x : ℂ, R < ‖x - z‖ → ψ x = 0 := by
  obtain ⟨R, hR0⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall z
  refine ⟨R, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR0 h
  rw [mem_closedBall, dist_eq_norm] at this
  linarith

theorem norm_rot_sub (z w : ℂ) (θ : ℝ) :
    ‖(z + Complex.exp ((θ : ℂ) * Complex.I) * (w - z)) - z‖ = ‖w - z‖ := by
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem hasCompactSupport_radAvgFun (z : ℂ) (ψ : TestC) : HasCompactSupport (radAvgFun z ψ) := by
  obtain ⟨R, hR⟩ := exists_radius z ψ
  refine HasCompactSupport.intro (isCompact_closedBall z R) fun w hw => ?_
  have hw' : R < ‖w - z‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hw; exact hw
  have : ∀ θ, rotG z ψ θ w = 0 := fun θ => hR _ (by rw [norm_rot_sub]; exact hw')
  simp [radAvgFun, this]

/-- the rotation average of a test function, as a test function -/
def radAvg (z : ℂ) (ψ : TestC) : TestC where
  toFun := radAvgFun z ψ
  contDiff' := contDiff_radAvgFun z ψ
  hasCompactSupport' := hasCompactSupport_radAvgFun z ψ
  tsupport_subset' := subset_univ _

theorem radAvg_apply (z : ℂ) (ψ : TestC) (w : ℂ) :
    radAvg z ψ w = Real.circleAverage ψ z ‖w - z‖ := by
  show radAvgFun z ψ w = _
  have hw : (‖w - z‖ : ℂ) * Complex.exp (Complex.arg (w - z) * Complex.I) = w - z :=
    Complex.norm_mul_exp_arg_mul_I _
  set α := Complex.arg (w - z)
  set r := ‖w - z‖ with hr
  have e : ∀ θ : ℝ, rotG z ψ θ w = ψ (circleMap z r (θ + α)) := by
    intro θ
    unfold rotG
    congr 1
    rw [circleMap, ← hw, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  have hper : Function.Periodic (fun θ : ℝ => ψ (circleMap z r θ)) (2 * Real.pi) := fun θ =>
    by simp only [periodic_circleMap z r θ]
  simp_rw [radAvgFun, e]
  rw [Real.circleAverage_def, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_comp_add_right (fun θ => ψ (circleMap z r θ)) α]
  have := hper.intervalIntegral_add_eq (0 + α) 0
  rw [zero_add, zero_add] at this
  rw [zero_add, add_comm (2 * Real.pi) α]
  exact this


theorem radAvg_radial (z : ℂ) (ψ : TestC) (w : ℂ) :
    radAvg z ψ w = radAvg z ψ (z + ((‖w - z‖ : ℝ) : ℂ)) := by
  rw [radAvg_apply, radAvg_apply, add_sub_cancel_left, Complex.norm_real, norm_norm]

theorem circleAverage_radAvg (z : ℂ) (ψ : TestC) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Real.circleAverage (radAvg z ψ) z ρ = Real.circleAverage ψ z ρ := by
  have h : ∀ θ : ℝ, radAvg z ψ (circleMap z ρ θ) = Real.circleAverage ψ z ρ := by
    intro θ
    rw [radAvg_apply, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hρ]
  rw [Real.circleAverage_def]
  simp_rw [h]
  rw [intervalIntegral.integral_const]
  have : (2 * Real.pi) ≠ 0 := by positivity
  simp only [sub_zero, smul_eq_mul]
  field_simp

/-- the lateral part `ψ - ψ̄` -/
def latPart (z : ℂ) (ψ : TestC) : TestC := ψ - radAvg z ψ

theorem latPart_apply (z : ℂ) (ψ : TestC) (x : ℂ) : latPart z ψ x = ψ x - radAvg z ψ x := rfl

theorem tsupport_radAvg_subset (z : ℂ) (ψ : TestC) {N : Set ℝ} (hN : IsClosed N)
    (hψ : ∀ x, ψ x ≠ 0 → ‖x - z‖ ∈ N) : tsupport (radAvg z ψ) ⊆ {w | ‖w - z‖ ∈ N} := by
  refine closure_minimal (fun w hw => ?_) (hN.preimage (continuous_id.sub continuous_const).norm)
  by_contra hn
  apply hw
  show radAvgFun z ψ w = 0
  have : ∀ θ, rotG z ψ θ w = 0 := by
    intro θ
    by_contra hθ
    have := hψ _ hθ
    rw [norm_rot_sub] at this
    exact hn this
  simp [radAvgFun, this]


theorem circleAverage_latPart (z : ℂ) (ψ : TestC) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Real.circleAverage (latPart z ψ) z ρ = 0 := by
  have hc1 : Continuous ψ := ψ.continuous
  have hc2 : Continuous (radAvg z ψ) := (radAvg z ψ).continuous
  have : (latPart z ψ : ℂ → ℝ) = (ψ : ℂ → ℝ) - (radAvg z ψ : ℂ → ℝ) := funext (latPart_apply z ψ)
  rw [this, Real.circleAverage_sub (hc1.continuousOn.circleIntegrable hρ) (hc2.continuousOn.circleIntegrable hρ),
    circleAverage_radAvg z ψ hρ, sub_self]

/-- translation to the centre `0`: a lateral test function about `z` shifted to `0` -/
theorem circleAverage_shift (z : ℂ) (χ : ℂ → ℝ) (ρ : ℝ) :
    Real.circleAverage (fun x => χ (x + z)) 0 ρ = Real.circleAverage χ z ρ := by
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 2
  funext θ
  show χ (circleMap 0 ρ θ + z) = χ (circleMap z ρ θ)
  congr 1
  simp only [circleMap]
  ring

/-- orthogonality of the lateral part to continuous functions radial about `z` -/
theorem integral_latPart_mul_radial (z : ℂ) (ψ : TestC) {m : ℂ → ℝ} (hm : Continuous m)
    (hmr : ∀ w, m w = m (z + ((‖w - z‖ : ℝ) : ℂ))) :
    ∫ x, latPart z ψ x * m x = 0 := by
  have h1 : ∫ x, latPart z ψ x * m x = ∫ x, latPart z ψ (x + z) * m (x + z) :=
    (integral_add_right_eq_self (fun x => latPart z ψ x * m x) z).symm
  rw [h1]
  have hg : Continuous fun t : ℝ => m (z + (t : ℂ)) := hm.comp (continuous_const.add Complex.continuous_ofReal)
  have e : ∀ x : ℂ, m (x + z) = (fun t : ℝ => m (z + (t : ℂ))) ‖x‖ := by
    intro x
    simp only
    rw [hmr, add_sub_cancel_right]
  simp_rw [e]
  refine integral_mul_radial_eq_zero (ψ := fun x => latPart z ψ (x + z)) ?_ ?_ hg ?_
  · exact (latPart z ψ).continuous.comp (continuous_id.add continuous_const)
  · exact (latPart z ψ).hasCompactSupport.comp_homeomorph (Homeomorph.addRight z)
  · intro ρ hρ
    rw [circleAverage_shift]
    exact circleAverage_latPart z ψ hρ.le

/-- the polar formula for a test function against a continuous function radial about `z` -/
theorem integral_mul_radial_polar (z : ℂ) (ψ : TestC) {m : ℂ → ℝ} (hm : Continuous m)
    (hmr : ∀ w, m w = m (z + ((‖w - z‖ : ℝ) : ℂ))) :
    ∫ x, ψ x * m x =
      ∫ r in Ioi (0 : ℝ), 2 * Real.pi * r * radAvg z ψ (z + (r : ℂ)) * m (z + (r : ℂ)) := by
  have h0 := integral_latPart_mul_radial z ψ hm hmr
  have hi : ∀ φ : TestC, Integrable (fun x => φ x * m x) := fun φ =>
    ((φ.continuous.mul hm).integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_right))
  have hsplit : ∀ x, ψ x * m x = latPart z ψ x * m x + radAvg z ψ x * m x := by
    intro x; rw [latPart_apply]; ring
  have h1 : ∫ x, ψ x * m x = ∫ x, radAvg z ψ x * m x := by
    simp_rw [hsplit]
    rw [integral_add (hi (latPart z ψ)) (hi (radAvg z ψ)), h0, zero_add]
  rw [h1, DFGPS.integral_mul_eq_polar hm (radAvg z ψ) z (radAvg_radial z ψ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  have : Real.circleAverage m z r = m (z + (r : ℂ)) := by
    rw [Real.circleAverage_def]
    have hc : ∀ θ : ℝ, m (circleMap z r θ) = m (z + (r : ℂ)) := by
      intro θ
      rw [hmr, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hr0]
    simp_rw [hc]
    rw [intervalIntegral.integral_const]
    have : (2 * Real.pi) ≠ 0 := by positivity
    simp only [sub_zero, smul_eq_mul]
    field_simp
  rw [this]


end LQGBallBdyDim
