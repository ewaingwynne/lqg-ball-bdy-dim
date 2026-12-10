import LQGBallBdyDim.Internal.Sec5.Close.ShiftField
import LQGBallBdyDim.Internal.Sec5.Lemma55FC
import LQGBallBdyDim.Internal.Sec4.Lemma415Aux
import LQGBallBdyDim.Internal.Sec2.Lemma26
import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Lemma28
import LQGBallBdyDim.Frozen.Defs.BallBdy
import LQGBallBdyDim.Frozen.Defs.MetricThickPts
import LQGMetric.Metric.InternalC

/-!
# Deterministic comparison of `D_{h + cφ}` with `D_h` (Proposition 5.20, case `s ≤ S`)

Gwynne, arXiv:1909.08588, proof of Proposition 5.20 (`source/paper.txt` L3125-L3160), audits S3-24, S3-25.

Let `f` satisfy Weyl scaling, `c ≥ 0` and `f' = f + c φ` (`φ = closeBump`: `0 ≤ φ ≤ 1`, `φ = 1` on `B̄_{15/16}`).
Pointwise `D_f ≤ D_{f'} ≤ e^{ξ c} D_f` (Weyl scaling, `dist_le_shift`, `dist_shift_le_zero`).  Consequently:

* `metricThickPts` of `D_f` and of `D_{f'}` agree (`metricThickPts_eq_of_cmp`), and so do `dimQ` (`dimQ_eq_of_cmp`);
* if `D_{f'}(∂B_{5/6}, ∂B_{7/8}) ≥ S' = e^{ξ c} s` then the `D_{f'}`-ball of radius `S'` about `0` equals the `D_f`-ball of
  radius `s` (`ball_eq_of_FC`; here locality is the *internal* Weyl scaling on `B_{7/8}` where `φ = 1`), hence the
  boundaries `∂𝓑` agree (`ballBdy_eq_of_FC`);
* for `z ∈ B̄_{7/8}`, `z ∈ 𝒯^α` for the circle averages of `f'` iff for those of `f` (`thickPts_shift_iff`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar}

theorem shiftFn_le {c : ℝ} (hc : 0 ≤ c) (w : ℂ) : shiftFn c w ≤ c := by
  rw [shiftFn_apply]
  nlinarith [closeBump_le_one w, closeBump_nonneg w]

theorem shiftFn_nonneg {c : ℝ} (hc : 0 ≤ c) (w : ℂ) : 0 ≤ shiftFn c w := by
  rw [shiftFn_apply]; exact mul_nonneg hc (closeBump_nonneg w)

/-- `D_f ≤ D_{f + cφ} ≤ e^{ξ c} D_f` -/
theorem dist_cmp_shiftFn {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 ≤ xiGamma p.γ) {c : ℝ} (hc : 0 ≤ c)
    (u v : ℂ) :
    (p.D f).1 (u, v) ≤ (p.D (addFun f (shiftFn c))).1 (u, v) ∧
      (p.D (addFun f (shiftFn c))).1 (u, v) ≤ Real.exp (xiGamma p.γ * c) * (p.D f).1 (u, v) := by
  refine ⟨?_, dist_shift_le_zero hW (shiftFn_le hc) hξ u v⟩
  have := dist_le_shift hW (g := shiftFn c) (L := 0) (fun w => by simpa using shiftFn_nonneg hc w) hξ u v
  simpa using this

/-! ### `metricThickPts` and `dimQ` under a bounded distortion of the metric -/

/-- logarithmic ratios that differ by a bounded amount have the same limits -/
theorem tendsto_log_ratio_of_bdd {S S' : ℝ → ℝ} {B a : ℝ}
    (hB : ∀ ε : ℝ, 0 < ε → |Real.log (S' ε) - Real.log (S ε)| ≤ B)
    (h : Tendsto (fun ε : ℝ => Real.log (S ε) / Real.log ε) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun ε : ℝ => Real.log (S' ε) / Real.log ε) (𝓝[>] 0) (𝓝 a) := by
  have hlog : Tendsto (fun ε : ℝ => Real.log ε) (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have habs : Tendsto (fun ε : ℝ => |Real.log ε|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp hlog
  have h0 : Tendsto (fun ε : ℝ => B / |Real.log ε|) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop habs
  have hd : Tendsto (fun ε : ℝ => (Real.log (S' ε) - Real.log (S ε)) / Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (hB ε hε) (abs_nonneg _)
  have := h.add hd
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  ring

/-- `metricThickPts` is unchanged by a metric `D'` with `D ≤ D' ≤ e^b D` -/
theorem metricThickPts_eq_of_cmp {γ : ℝ} {D D' : ContMetric} {b : ℝ} (h1 : ∀ u v, D.1 (u, v) ≤ D'.1 (u, v))
    (h2 : ∀ u v, D'.1 (u, v) ≤ Real.exp b * D.1 (u, v)) (α : ℝ) :
    metricThickPts γ D' α = metricThickPts γ D α := by
  have key : ∀ z : ℂ, ∀ ε : ℝ, 0 < ε → |Real.log (supDistBall D' z ε) - Real.log (supDistBall D z ε)| ≤ |b| := by
    intro z ε hε
    obtain ⟨c1, c2⟩ := supDistBall_cmp (z := z) (b := b) hε h1 h2
    have p0 := supDistBall_pos D z hε
    have p1 := lt_of_lt_of_le p0 c1
    have l1 : Real.log (supDistBall D z ε) ≤ Real.log (supDistBall D' z ε) := Real.log_le_log p0 c1
    have l2 : Real.log (supDistBall D' z ε) ≤ b + Real.log (supDistBall D z ε) := by
      calc Real.log (supDistBall D' z ε) ≤ Real.log (Real.exp b * supDistBall D z ε) :=
            Real.log_le_log p1 c2
        _ = b + Real.log (supDistBall D z ε) := by rw [Real.log_mul (Real.exp_pos b).ne' p0.ne', Real.log_exp]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le b, le_abs_self b]
  ext z
  simp only [metricThickPts, mem_ofPred_eq]
  constructor
  · intro h
    refine tendsto_log_ratio_of_bdd (S := fun ε => supDistBall D' z ε) (S' := fun ε => supDistBall D z ε)
      (B := |b|) (fun ε hε => ?_) h
    rw [abs_sub_comm]; exact key z ε hε
  · intro h
    exact tendsto_log_ratio_of_bdd (S := fun ε => supDistBall D z ε) (S' := fun ε => supDistBall D' z ε)
      (B := |b|) (fun ε hε => key z ε hε) h

/-- `dimQ` is unchanged by a metric `D'` with `D ≤ D' ≤ e^b D` -/
theorem dimQ_eq_of_cmp {D D' : ContMetric} {b : ℝ} (h1 : ∀ u v, D.1 (u, v) ≤ D'.1 (u, v))
    (h2 : ∀ u v, D'.1 (u, v) ≤ Real.exp b * D.1 (u, v)) (X : Set ℂ) :
    LQGMetricKPZ.dimQ D' X = LQGMetricKPZ.dimQ D X := by
  unfold LQGMetricKPZ.dimQ
  apply le_antisymm
  · -- the identity `(ℂ, D) → (ℂ, D')` is `e^b`-Lipschitz
    set F : D.Space → D'.Space := fun x => D'.pt (D.unpt x) with hF
    have hL : LipschitzWith (Real.exp b).toNNReal F := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have : dist (F x) (F y) = D'.1 (D.unpt x, D.unpt y) := rfl
      rw [this, Real.coe_toNNReal _ (Real.exp_pos b).le]
      exact (h2 _ _)
    have := hL.dimH_image_le (D.pt '' X)
    have e : F '' (D.pt '' X) = D'.pt '' X := by
      ext y; simp only [mem_image, hF]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rwa [e] at this
  · set F : D'.Space → D.Space := fun x => D.pt (D'.unpt x) with hF
    have hL : LipschitzWith 1 F := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      have : dist (F x) (F y) = D.1 (D'.unpt x, D'.unpt y) := rfl
      rw [this, show dist x y = D'.1 (D'.unpt x, D'.unpt y) from rfl, NNReal.coe_one, one_mul]
      exact h1 _ _
    have := hL.dimH_image_le (D'.pt '' X)
    have e : F '' (D'.pt '' X) = D.pt '' X := by
      ext y; simp only [mem_image, hF]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rwa [e] at this

end LQGBallBdyDim
