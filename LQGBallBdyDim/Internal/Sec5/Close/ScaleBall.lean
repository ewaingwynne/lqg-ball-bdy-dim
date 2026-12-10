import LQGBallBdyDim.Internal.Sec5.Close.ScaleDet
import LQGBallBdyDim.Internal.Foundations.BallBdy

/-!
# The balls `𝓑_{S'}(D_{f + cφ})` and `𝓑_s(D_f)` coincide (Proposition 5.20, case `s ≤ S`)

Gwynne, arXiv:1909.08588, proof of Proposition 5.20 (`source/paper.txt` L3125-L3160), audits S3-24, S3-25.

With `S' = e^{ξ c} s` (the repaired shift of S3-24: `c = ξ⁻¹ log(S'/s)`) and
`F_{S'}(f + cφ) = {D_{f + cφ}(∂B_{5/6}, ∂B_{7/8}) ≥ S'}`:

* `ball_eq_of_FC`, `ballBdy_eq_of_FC`: `𝓑_{S'}(D_{f+cφ}) = 𝓑_s(D_f)`.  The inclusion `⊆` is the locality step: on
  the event `F_{S'}` the `D_{f+cφ}`-ball is contained in `B_{7/8}(0)` (`setDist_sphere_le_dist`), where it is computed
  by the internal metric of `B_{7/8}(0)` (`internal_eq_of_lt_infEDist_frontier`), on which `φ = 1` so that Weyl scaling
  of the internal metric gives `D_{f+cφ}(·,·; B_{7/8}) = e^{ξ c} D_f(·,·; B_{7/8})` (`internal_shift_le`).  The
  inclusion `⊇` is the global Weyl comparison `D_{f+cφ} ≤ e^{ξ c} D_f`;
* `norm_le_of_mem_ballBdy`: `∂𝓑_{S'} ⊆ B̄_{7/8}(0)` on `F_{S'}`;
* `thickPts_shift_iff`: on `B̄_{7/8}(0)` the thick points are unchanged by adding the constant `c` to the circle
  averages.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar}

/-- the `D_{f'}`-ball of radius `S' = e^{ξ c} s` equals the `D_f`-ball of radius `s` when `D_{f'}(∂B_{5/6}, ∂B_{7/8}) ≥ S'` -/
theorem ball_eq_of_FC {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {c : ℝ} (hc : 0 ≤ c)
    {s S' : ℝ} (hSs : S' = Real.exp (xiGamma p.γ * c) * s)
    (hl' : (p.D (addFun f (shiftFn c))).IsLength)
    (hFC : ENNReal.ofReal S' ≤ Blueprint.setDist (p.D (addFun f (shiftFn c))) (sphere (0 : ℂ) (5 / 6))
      (sphere (0 : ℂ) (7 / 8))) :
    {w : ℂ | (p.D (addFun f (shiftFn c))).1 (0, w) < S'} = {w : ℂ | (p.D f).1 (0, w) < s} := by
  set D' := p.D (addFun f (shiftFn c)) with hD'
  have hE := Real.exp_pos (xiGamma p.γ * c)
  -- far points
  have hfar : ∀ w : ℂ, 7 / 8 ≤ ‖w‖ → S' ≤ D'.1 (0, w) := by
    intro w hw
    have h1 := setDist_sphere_le_dist D' hl' (z := 0) (x := 0) (y := w) (ρ := 5 / 6) (R := 7 / 8)
      (by norm_num) (by norm_num) (by simpa using hw)
    have h2 := hFC.trans h1
    exact (ENNReal.ofReal_le_ofReal_iff (contMetric_nonneg D' _ _)).1 h2
  ext w
  simp only [mem_ofPred_eq]
  constructor
  · intro hw
    have hw78 : ‖w‖ < 7 / 8 := by
      by_contra hcon
      exact absurd (hfar w (not_lt.1 hcon)) (not_le.2 hw)
    have hV : IsOpen (Metric.ball (0 : ℂ) (7 / 8)) := Metric.isOpen_ball
    have hS'pos : 0 < S' := lt_of_le_of_lt (contMetric_nonneg D' _ _) hw
    have hlt : edist (D'.pt 0) (D'.pt w) <
        Metric.infEDist (D'.pt 0) (D'.pt '' frontier (Metric.ball (0 : ℂ) (7 / 8))) := by
      rw [frontier_ball (0 : ℂ) (by norm_num : (7 / 8 : ℝ) ≠ 0)]
      refine lt_of_lt_of_le ?_ (Metric.le_infEDist.2 fun y hy => ?_ : ENNReal.ofReal S' ≤ _)
      · rw [ContMetric.edist_pt]
        exact (ENNReal.ofReal_lt_ofReal_iff hS'pos).2 hw
      · obtain ⟨y', hy', rfl⟩ := hy
        rw [ContMetric.edist_pt]
        have h78 := mem_sphere_iff_norm.1 hy'
        rw [sub_zero] at h78
        exact ENNReal.ofReal_le_ofReal (hfar y' h78.ge)
    obtain ⟨-, hint⟩ := ContMetric.internal_eq_of_lt_infEDist_frontier hl' hV (u := 0) (v := w)
      (by simp) hlt
    have hsh := internal_shift_le hW (g := (0 : C(ℂ, ℝ))) (g' := shiftFn c)
      (k := -(xiGamma p.γ * c)) hV (fun w' hw' => by
        have : closeBump w' = 1 := closeBump_eq_one (by
          have := mem_ball_zero_iff.1 hw'
          linarith)
        rw [shiftFn_apply, this]
        simp) 0 w
    rw [addFun_zero_C, ← hD', hint] at hsh
    have hle : ENNReal.ofReal ((p.D f).1 (0, w)) ≤ (p.D f).internal (Metric.ball (0 : ℂ) (7 / 8)) 0 w := by
      rw [← ContMetric.edist_pt]
      exact MetricGeometry.edist_le_internalEDist _ _ _
    rw [ContMetric.edist_pt, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hsh
    have h3 := hle.trans hsh
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (contMetric_nonneg D' _ _))] at h3
    have h4 : Real.exp (-(xiGamma p.γ * c)) * S' = s := by
      rw [hSs, ← mul_assoc, Real.exp_neg, inv_mul_cancel₀ hE.ne', one_mul]
    have h5 : Real.exp (-(xiGamma p.γ * c)) * D'.1 (0, w) < Real.exp (-(xiGamma p.γ * c)) * S' :=
      mul_lt_mul_of_pos_left hw (Real.exp_pos _)
    linarith
  · intro hw
    have := (dist_cmp_shiftFn hW hξ.le hc 0 w).2
    have h2 : Real.exp (xiGamma p.γ * c) * (p.D f).1 (0, w) < Real.exp (xiGamma p.γ * c) * s :=
      mul_lt_mul_of_pos_left hw hE
    rw [hSs]
    linarith

/-- the boundaries of the two balls agree -/
theorem ballBdy_eq_of_FC {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {c : ℝ} (hc : 0 ≤ c)
    {s S' : ℝ} (hSs : S' = Real.exp (xiGamma p.γ * c) * s)
    (hl' : (p.D (addFun f (shiftFn c))).IsLength)
    (hFC : ENNReal.ofReal S' ≤ Blueprint.setDist (p.D (addFun f (shiftFn c))) (sphere (0 : ℂ) (5 / 6))
      (sphere (0 : ℂ) (7 / 8))) :
    ballBdy (p.D (addFun f (shiftFn c))) S' = ballBdy (p.D f) s := by
  unfold ballBdy
  rw [ball_eq_of_FC hW hξ hc hSs hl' hFC]

/-- the `D_{f'}`-ball lies in `B_{7/8}(0)` once `D_{f'}(∂B_{5/6}, ∂B_{7/8}) ≥ S'`; so its boundary lies in `B̄_{7/8}` -/
theorem norm_le_of_mem_ballBdy {D : ContMetric} (hl : D.IsLength) {S' : ℝ}
    (hFC : ENNReal.ofReal S' ≤ Blueprint.setDist D (sphere (0 : ℂ) (5 / 6)) (sphere (0 : ℂ) (7 / 8)))
    {z : ℂ} (hz : z ∈ ballBdy D S') : ‖z‖ ≤ 7 / 8 := by
  have hfar : ∀ w : ℂ, 7 / 8 ≤ ‖w‖ → S' ≤ D.1 (0, w) := by
    intro w hw
    have h1 := setDist_sphere_le_dist D hl (z := 0) (x := 0) (y := w) (ρ := 5 / 6) (R := 7 / 8)
      (by norm_num) (by norm_num) (by simpa using hw)
    exact (ENNReal.ofReal_le_ofReal_iff (contMetric_nonneg D _ _)).1 (hFC.trans h1)
  have hsub : closure {w : ℂ | D.1 (0, w) < S'} ⊆ closedBall (0 : ℂ) (7 / 8) := by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    have hw' : D.1 (0, w) < S' := hw
    have : ‖w‖ < 7 / 8 := by
      by_contra hcon
      exact absurd (hfar w (not_lt.1 hcon)) (not_le.2 hw')
    simpa using this.le
  have := hsub (frontier_subset_closure hz)
  simpa using this

/-- thick points are unchanged on `B̄_{7/8}` when `c φ` is added -/
theorem thickPts_shift_iff {H : ℝ → ℂ → ℝ} (c α : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 7 / 8) :
    z ∈ LQGMetricKPZ.thickPts (fun ε z => H ε z + Real.circleAverage (shiftFn c) z ε) α ↔
      z ∈ LQGMetricKPZ.thickPts H α := by
  have hL : Tendsto (fun ε : ℝ => Real.log ε⁻¹) (𝓝[>] 0) atTop := by
    have := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    simpa [Function.comp_def, Real.log_inv] using this
  have hc : Tendsto (fun ε : ℝ => c / Real.log ε⁻¹) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.circleAverage (shiftFn c) z ε = c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with ε hε
    exact circleAverage_closeBump hε.1 (by linarith [hε.2])
  simp only [LQGMetricKPZ.thickPts, mem_ofPred_eq]
  have e : (fun ε : ℝ => (H ε z + Real.circleAverage (shiftFn c) z ε) / Real.log ε⁻¹) =ᶠ[𝓝[>] 0]
      fun ε => H ε z / Real.log ε⁻¹ + c / Real.log ε⁻¹ := by
    filter_upwards [hev] with ε hε
    rw [hε, add_div]
  constructor
  · intro h
    have h1 := (h.congr' e).sub hc
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards with ε using by ring
  · intro h
    have h1 := h.add hc
    rw [add_zero] at h1
    exact h1.congr' e.symm

end LQGBallBdyDim
end
