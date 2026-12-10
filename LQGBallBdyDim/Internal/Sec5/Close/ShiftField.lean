import LQGBallBdyDim.Internal.Sec5.Close.Reweight
import LQGBallBdyDim.Internal.Sec5.WeylCompare
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetric.Papers.CONF.S3D108M7

/-!
# The shift field `h + c φ` of Proposition 5.20: bump function and circle averages

Gwynne, arXiv:1909.08588, proof of Proposition 5.20 (`source/paper.txt` L3135-L3160), audit S3-24, S3-25.

* `closeBump`: a smooth bump `φ ∈ [0, 1]`, `φ = 1` on `B̄_{15/16}(0)`, supported in `B_{31/32}(0)`;
  in particular it vanishes on `∂𝔻`, so `h + cφ` stays normalized (`circleAverage_testCont_closeBump_smul`);
* `circleAverage_closeBump`: the circle average of `c φ` over `∂B_ε(z)` equals `c` when `|z| + ε ≤ 15/16`;
* `isCircleAvgVersion_addFun`: if `H` is a continuous version of the circle-average process of `h`, then
  `H + (classical circle average of g)` is one for `h + g` (for continuous `g`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- the bump function behind `closeBump` -/
def closeBumpFn : ContDiffBump (0 : ℂ) := ⟨15 / 16, 31 / 32, by norm_num, by norm_num⟩

/-- smooth bump `= 1` on `B̄_{15/16}(0)`, supported in `B_{31/32}(0)`, with values in `[0, 1]` -/
def closeBump : TestC where
  toFun := fun w => closeBumpFn w
  contDiff' := closeBumpFn.contDiff
  hasCompactSupport' := closeBumpFn.hasCompactSupport
  tsupport_subset' := subset_univ _

theorem closeBump_apply (w : ℂ) : closeBump w = closeBumpFn w := rfl

theorem closeBump_nonneg (w : ℂ) : 0 ≤ closeBump w := closeBumpFn.nonneg

theorem closeBump_le_one (w : ℂ) : closeBump w ≤ 1 := closeBumpFn.le_one

theorem closeBump_eq_one {w : ℂ} (h : ‖w‖ ≤ 15 / 16) : closeBump w = 1 :=
  closeBumpFn.one_of_mem_closedBall (by simpa [closeBumpFn] using h)

theorem closeBump_eq_zero {w : ℂ} (h : 31 / 32 ≤ ‖w‖) : closeBump w = 0 :=
  closeBumpFn.zero_of_le_dist (by simpa [dist_eq_norm, closeBumpFn] using h)

/-- the shift `c φ` as a continuous function -/
def shiftFn (c : ℝ) : C(ℂ, ℝ) := testCont (c • closeBump)

theorem shiftFn_apply (c : ℝ) (w : ℂ) : shiftFn c w = c * closeBump w := rfl

theorem circleAverage_testCont_closeBump_smul (c : ℝ) :
    Real.circleAverage (testCont (c • closeBump)) 0 1 = 0 :=
  circleAverage_testCont_eq_zero_of_sphere fun x hx => by
    have h1 : ‖x‖ = 1 := by simpa using hx
    show c * closeBump x = 0
    rw [closeBump_eq_zero (by rw [h1]; norm_num), mul_zero]

/-- the circle average of `c φ` over `∂B_ε(z)` is `c` when the circle lies in `B̄_{15/16}(0)` -/
theorem circleAverage_closeBump {c : ℝ} {z : ℂ} {ε : ℝ} (hε : 0 < ε) (h : ‖z‖ + ε ≤ 15 / 16) :
    Real.circleAverage (shiftFn c) z ε = c := by
  rw [Real.circleAverage_congr_sphere (f₂ := fun _ => c) fun x hx => ?_, Real.circleAverage_const]
  have hx' : ‖x - z‖ = ε := by
    simpa [abs_of_pos hε] using hx
  have : ‖x‖ ≤ 15 / 16 := by
    have := norm_le_norm_add_norm_sub' x z
    linarith [norm_sub_rev x z]
  rw [shiftFn_apply, closeBump_eq_one this, mul_one]

/-- The classical circle average of a continuous function is jointly continuous in (radius, centre). -/
theorem continuous_circleAverage_param (f : C(ℂ, ℝ)) :
    Continuous fun p : ℝ × ℂ => Real.circleAverage f p.2 p.1 := by
  have hc : Continuous fun q : (ℝ × ℂ) × ℝ => f (circleMap q.1.2 q.1.1 q.2) := by
    unfold circleMap
    fun_prop
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (p : ℝ × ℂ) (θ : ℝ) => f (circleMap p.2 p.1 θ)) hc 0 (2 * Real.pi)
  simp only [Real.circleAverage_def, smul_eq_mul]
  exact continuous_const.mul this

variable {Ω : Type} [MeasurableSpace Ω]

/-- A continuous version of the circle-average process of `h + g` is obtained from one of `h` by adding the
classical circle averages of `g`; it works under any measure `Q ≪ P`. -/
theorem isCircleAvgVersion_addFun {P Q : Measure Ω} (hQP : Q ≪ P) {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    (g : C(ℂ, ℝ)) :
    DFGPS.IsCircleAvgVersion (fun ω => addFun (h ω) g) Q
      (fun r z ω => H r z ω + Real.circleAverage g z r) := by
  refine ⟨fun ω => (hH.cont ω).add (continuous_circleAverage_param g).continuousOn, fun r hr z => ?_⟩
  refine hQP.ae_le ?_
  filter_upwards [hH.ae_eq r hr z, CONF.ae_circleAvg_addFun_rz hh g z hr] with ω h1 h2
  have := h2 0
  rw [GM.addConst_zero_eq] at this
  simp only [h1] at this ⊢
  rw [this]; ring

end LQGBallBdyDim
