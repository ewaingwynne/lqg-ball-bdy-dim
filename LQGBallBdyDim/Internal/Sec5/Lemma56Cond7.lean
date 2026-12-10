import LQGBallBdyDim.Internal.Sec5.Lemma56Trace

/-!
# Lemma 5.6: condition 7 is invariant under the shift `x φ_{z,1}`

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359: "for condition 7, we use Lemma 4.4"),
audit S3-04.  For `c7 = traceIn (1/3) ⁻¹' S` (the form of `cond7T` and of the canonical `c7can`), membership of
the rescaled field `h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)` restricted to `B_{1/3}(0)` depends only on the trace on
`∂B_{1/3}(0)`, i.e. on the test functions `trTest (1/3) i m n`, supported in the thin annuli
`{trR - 2^{-n} ≤ |u| ≤ trR + 2^{-n}}` with `trR ≥ 1/6`.  The rescaled shift vanishes there
(`j = 1`: `φ_{z,1}` is supported in `B_{7ε_1/2}(z)`, `7ε_1/(2ε_0) < 1/6`; `j ≥ 2`: it vanishes on `B_{3ε_1/2}(z)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

namespace Trace

/-- the lower support bound of the weighted circle test function -/
theorem tsupport_circW_inner {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    tsupport (circW g n z r : ℂ → ℝ) ⊆ {y | r - (2 : ℝ)⁻¹ ^ n ≤ dist y z} := by
  refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_contra hne
  apply hy
  rw [circW_apply hg]
  have h0 : ∀ θ : ℝ, bumpTest n (circleMap z r θ) y = 0 := by
    intro θ
    apply CircleAvg.bumpTest_eq_zero_of_le
    have h1 : dist y z < r - (2 : ℝ)⁻¹ ^ n := by
      rw [mem_ofPred_eq, not_le] at hne; exact hne
    have h2 : dist (circleMap z r θ) z = r := by
      rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hr]
    have h3 := dist_triangle (circleMap z r θ) y z
    rw [dist_comm y (circleMap z r θ)]
    linarith
  simp [h0]

end Trace

theorem addConst_apply (F : DistC) (c : ℝ) (ψ : TestC) : addConst F c ψ = F ψ + c * ∫ x, ψ x := by
  show (F + ofCont (ContinuousMap.const ℂ c)) ψ = _
  rw [add_apply, show (ofCont (ContinuousMap.const ℂ c)) ψ = _ from ofCont_apply _ ψ]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

theorem affineComp_apply (r : ℝ) (z : ℂ) (F : DistC) (Ψ : TestC) :
    affineComp r z F Ψ = (r ^ 2)⁻¹ * F (testAffinePull r z Ψ) := rfl

theorem affineComp_ofCont_apply_eq_zero (g : C(ℂ, ℝ)) {r : ℝ} (hr : r ≠ 0) (z : ℂ) (Ψ : TestC)
    (h : ∀ v : ℂ, Ψ v ≠ 0 → g (z + (r : ℂ) * v) = 0) : affineComp r z (ofCont g) Ψ = 0 := by
  have : ofCont g (testAffinePull r z Ψ) = 0 := by
    rw [ofCont_apply]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.zero_apply]
    by_cases hy : testAffinePull r z Ψ y = 0
    · rw [hy, zero_mul]
    · rw [testAffinePull_apply r z hr] at hy
      have := h _ hy
      have e : z + (r : ℂ) * ((y - z) / (r : ℂ)) = y := by
        have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
        field_simp; ring
      rw [e] at this
      rw [this, mul_zero]
  rw [affineComp_apply, this, mul_zero]

theorem affineComp_add (r : ℝ) (z : ℂ) (F G : DistC) :
    affineComp r z (F + G) = affineComp r z F + affineComp r z G := by
  refine ContinuousLinearMap.ext fun Ψ => ?_
  show affineComp r z (F + G) Ψ = affineComp r z F Ψ + affineComp r z G Ψ
  rw [affineComp_apply, affineComp_apply, affineComp_apply]
  show (r ^ 2)⁻¹ * (F (testAffinePull r z Ψ) + G (testAffinePull r z Ψ)) = _
  rw [mul_add]

/-- the rescaled fields of `f` and `f + g` agree on a test function `Ψ` on which `g(z + r ·)` vanishes
(the circle average of `g` on `∂B_r(z)` being zero) -/
theorem rescaledField_addFun_apply {f : DistC} {z : ℂ} {r : ℝ} (hr : r ≠ 0) {g : C(ℂ, ℝ)}
    (hav : circleAvg (addFun f g) r z = circleAvg f r z) (Ψ : TestC)
    (h : ∀ v : ℂ, Ψ v ≠ 0 → g (z + (r : ℂ) * v) = 0) :
    rescaledField r z (addFun f g) Ψ = rescaledField r z f Ψ := by
  unfold rescaledField
  rw [addConst_apply, addConst_apply, hav]
  have : affineComp r z (addFun f g) Ψ = affineComp r z f Ψ := by
    unfold addFun
    rw [affineComp_add]
    simp [affineComp_ofCont_apply_eq_zero g hr z Ψ h]
  rw [this]

/-- the radius `ρ₀` below which the rescaled shift may be nonzero -/
def shiftRho (j : ℕ) : ℝ := if j = 1 then 7 * epsJ 1 / (2 * epsJ 0) else 0

theorem shiftRho_nonneg (j : ℕ) : 0 ≤ shiftRho j := by
  unfold shiftRho; split_ifs
  · have := epsJ_pos 1; have := epsJ_pos 0; positivity
  · exact le_rfl

theorem shiftRho_le (j : ℕ) : shiftRho j ≤ 1 / 12 := by
  unfold shiftRho; split_ifs
  · have h1 : epsJ 1 ≤ 1 / 1900 := by
      rw [epsJ_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (19 : ℝ) ≤ ((0 + 19).factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial 19
      nlinarith
    have := epsJ_pos 1
    rw [epsJ_zero, div_le_iff₀ (by norm_num)]
    nlinarith
  · norm_num

theorem shiftFun_rescaled_eq_zero {j : ℕ} (hj : 1 ≤ j) {v : ℂ} (hv1 : shiftRho j < ‖v‖)
    (hv2 : ‖v‖ < 1 / 3) (z : ℂ) (x : ℝ) : shiftFun z x (z + (epsJ (j - 1) : ℂ) * v) = 0 := by
  have hn : ‖z + (epsJ (j - 1) : ℂ) * v - z‖ = epsJ (j - 1) * ‖v‖ := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (epsJ_pos _).le]
  by_cases h1 : j = 1
  · subst h1
    unfold shiftRho at hv1
    simp only [ite_true] at hv1
    refine shiftFun_eq_zero_of_ge ?_
    rw [hn]
    have := epsJ_pos 0
    rw [div_lt_iff₀ (by positivity)] at hv1
    simp only [Nat.sub_self] at *
    nlinarith
  · refine shiftFun_eq_zero_of_le ?_
    rw [hn]
    have hj2 : 1 ≤ j - 1 := by omega
    have := epsJ_le_eps1 hj2; have := epsJ_pos 1; have := epsJ_pos (j - 1)
    nlinarith

theorem trR_third_ge (m : ℕ) : 1 / 6 ≤ Trace.trR (1 / 3) m := by
  unfold Trace.trR
  rw [mul_div_assoc']
  rw [le_div_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem eventually_two_inv_lt {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < δ :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds hδ)

variable {z : ℂ} {f : DistC} {x : ℝ}

/-- **the trace of the rescaled shifted field is that of the rescaled field** -/
theorem traceIn_rescaled_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (hj : 1 ≤ j) :
    Trace.traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3))
      (rescaledField (epsJ (j - 1)) z (shiftBy f (phiZJ z 1) x))) =
    Trace.traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (rescaledField (epsJ (j - 1)) z f)) := by
  have hav : circleAvg (addFun f (shiftFun z x)) (epsJ (j - 1)) z = circleAvg f (epsJ (j - 1)) z :=
    circleAvg_shift (x := x) (epsJ_pos _) (okRadius_eps _) (hS.eps (j - 1))
  have hρ := shiftRho_le j
  have hρ0 := shiftRho_nonneg j
  funext i
  unfold Trace.traceIn
  congr 1
  funext m
  have hev := eventually_two_inv_lt (show 0 < 1 / 6 - shiftRho j by linarith)
  have hr0 : epsJ (j - 1) ≠ 0 := (epsJ_pos _).ne'
  have hrm := trR_third_ge m
  have hEq : ∀ᶠ n : ℕ in atTop,
      (restrictTo (ballO 0 (1 / 3)) (rescaledField (epsJ (j - 1)) z (shiftBy f (phiZJ z 1) x)))
        (Trace.trTest (1 / 3) i m n) =
      (restrictTo (ballO 0 (1 / 3)) (rescaledField (epsJ (j - 1)) z f)) (Trace.trTest (1 / 3) i m n) := by
    filter_upwards [hev] with n hn
    unfold Trace.trTest
    by_cases hsupp : tsupport ((circW (Trace.trW i) n 0 (Trace.trR (1 / 3) m) : TestC) : ℂ → ℝ) ⊆ ((ballO 0 (1 / 3) : TopologicalSpace.Opens ℂ) : Set ℂ)
    · rw [Trace.restrictTo_cutTest hsupp, Trace.restrictTo_cutTest hsupp, shiftBy_eq]
      refine rescaledField_addFun_apply hr0 hav _ fun v hv => ?_
      refine shiftFun_rescaled_eq_zero hj ?_ ?_ z x
      · have hin := Trace.tsupport_circW_inner (Trace.continuous_trW i) n 0 (r := Trace.trR (1 / 3) m)
          (Trace.trR_pos (by norm_num) m).le (subset_tsupport _ hv)
        simp only [mem_ofPred_eq, dist_zero_right] at hin
        linarith
      · have := hsupp (subset_tsupport _ hv)
        simpa [ballO] using this
    · simp only [Trace.cutTest, hsupp, dite_false]
      simp
  show Filter.lim _ = Filter.lim _
  rw [Filter.map_congr hEq]

/-- **condition 7 of `E_{z,j}` is shift invariant** for `c7` of trace form (`cond7T`, `c7can`) -/
theorem cond7Ev_shift_iff {S : Set (ℕ × Bool → ℝ)} {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' S) {j : ℕ} (hS : TraceRegOn f z radiusSet) (hj : 1 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ cond7Ev c7 z j ↔ f ∈ cond7Ev c7 z j := by
  simp only [cond7Ev, hc7, mem_preimage, mem_ofPred_eq]
  rw [traceIn_rescaled_shift hS hj]

end LQGBallBdyDim
