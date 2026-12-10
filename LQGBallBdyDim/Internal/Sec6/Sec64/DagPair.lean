import LQGBallBdyDim.Internal.Sec6.Sec64.DagRadial
import LQGBallBdyDim.Internal.Sec4.HarmExt
import LQGMetric.Papers.DFGPS.L2_3Tail

/-!
# §6.4: the radial pairing identity for the lateral shift

For a whole-plane GFF `h` with a jointly continuous circle-average version `H`, a test function `ψ`
supported in an annulus `{a < |x - z| < b}` about `z`, and the clamped radius `c(r) = clamp_{[lo,hi]}(r)`
with `lo ≤ a`, `b ≤ hi`, almost surely
`∫ ψ(x) (-H_{c(|x-z|)}(z)) dx = - ⟨h, ψ̄⟩`, with `ψ̄ = radAvg z ψ` the radial average
(`ae_integral_clamp_eq`).  This is the base theorem `DFGPS.lem2_1RadialPairing` (the pairing of `h` with a
radial test function is the polar integral of its circle averages) applied to `ψ̄`, together with
`integral_mul_radial_polar` (the lateral part `ψ - ψ̄` is orthogonal to radial functions).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric LQGMetric

namespace LQGBallBdyDim

theorem exists_ne_of_radAvg_ne (z : ℂ) (ψ : TestC) {w : ℂ} (hw : radAvg z ψ w ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ ‖x - z‖ = ‖w - z‖ := by
  by_contra hne
  push Not at hne
  apply hw
  show radAvgFun z ψ w = 0
  have : ∀ θ, rotG z ψ θ w = 0 := fun θ => by
    by_contra hθ
    exact hne _ hθ (norm_rot_sub z w θ)
  simp [radAvgFun, this]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- `-H_{clamp |x - z|}(z)` as a function of `x` is continuous -/
theorem continuous_negH_clamp
    (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) {lo : ℝ} (hlo : 0 < lo) (hi : ℝ) (ω : Ω) :
    Continuous fun x : ℂ => -H (clampR lo hi ‖x - z‖) z ω := by
  have hc := hH.cont ω
  have hg : Continuous fun w : ℂ => (clampR lo hi ‖w - z‖, z) :=
    (continuous_clampR_norm z _ _).prodMk continuous_const
  refine (ContinuousOn.comp_continuous (g := fun p : ℝ × ℂ => H p.1 p.2 ω) (f := fun w : ℂ =>
    (clampR lo hi ‖w - z‖, z)) hc hg fun w => ?_).neg
  refine ⟨?_, mem_univ _⟩
  show 0 < clampR lo hi ‖w - z‖
  unfold clampR
  exact lt_of_lt_of_le hlo (le_max_left _ _)

theorem clampR_of_mem {lo hi a b r : ℝ} (hlo : lo ≤ a) (hb : b ≤ hi) (ha : a < r) (hr : r < b) :
    clampR lo hi r = r := by
  unfold clampR
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **The radial pairing identity**: a.s. `∫ ψ(x) (-H_{clamp|x-z|}(z)) dx = -⟨h, ψ̄⟩`. -/
theorem ae_integral_clamp_eq [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) (ψ : TestC) {lo hi a b : ℝ} (hlo : 0 < lo)
    (hlo' : lo ≤ a) (hb : b ≤ hi) (hψ : ∀ x, ψ x ≠ 0 → a < ‖x - z‖ ∧ ‖x - z‖ < b) :
    ∀ᵐ ω ∂P, ∫ x, ψ x * (-H (clampR lo hi ‖x - z‖) z ω) = - h ω (radAvg z ψ) := by
  have hrad : ∀ w : ℂ, radAvg z ψ w = radAvg z ψ (z + ((‖w - z‖ : ℝ) : ℂ)) := radAvg_radial z ψ
  filter_upwards [DFGPS.lem2_1RadialPairing P h H hh hH z (radAvg z ψ) hrad] with ω hω
  have hm := continuous_negH_clamp hH z hlo hi ω
  have hmr : ∀ w : ℂ, (fun x : ℂ => -H (clampR lo hi ‖x - z‖) z ω) w =
      (fun x : ℂ => -H (clampR lo hi ‖x - z‖) z ω) (z + ((‖w - z‖ : ℝ) : ℂ)) := by
    intro w
    simp only [add_sub_cancel_left, Complex.norm_real, norm_norm]
  rw [integral_mul_radial_polar z ψ hm hmr, hω, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  by_cases h0 : radAvg z ψ (z + (r : ℂ)) = 0
  · simp [h0]
  · obtain ⟨x, hx, hxn⟩ := exists_ne_of_radAvg_ne z ψ h0
    have hn : ‖(z + (r : ℂ)) - z‖ = r := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    rw [hn] at hxn
    have := hψ x hx
    rw [hxn] at this
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      clampR_of_mem hlo' hb this.1 this.2]
    ring

end LQGBallBdyDim
