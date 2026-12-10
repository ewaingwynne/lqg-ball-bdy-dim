import LQGBallBdyDim.Internal.Sec5.Lemma56Basic
import LQGBallBdyDim.Internal.Sec6.Trace.Cond7T

/-!
# Lemma 5.6 (trace-determined conditions): conditions 7, 10 and the scale-0 event

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359), audit S3-04 (i)-(ii).

* `annTrace_shift` : the two-circle trace of the centred field is unchanged by adding `x φ_{z,1}`; hence
  condition 10 (`cond10`, AUTO-13) and condition 10 of `E_{z,0}` (`cond10Zero`) are shift invariant, for every
  `x` at once (`cond10_shift_iff`, `cond10Zero_shift_iff`), by `mem_cond10_iff_of_annTrace_eq`.
* `cond7Ev_shift_iff` : condition 7 for `c7` of trace form (`c7 = traceIn (1/3) ⁻¹' S`, the form of
  `cond7T` and `c7can`) is shift invariant.  The test functions `trTest` defining the trace live on thin
  annuli at radii `≥ 1/6`, where the rescaled shift vanishes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable {z : ℂ} {f : DistC} {x : ℝ}

theorem centerAt_shift {r : ℝ} (hr : 0 < r) (hok : OkRadius r) (hreg : TraceReg f z r) :
    centerAt r z (shiftBy f (phiZJ z 1) x) = shiftBy (centerAt r z f) (phiZJ z 1) x := by
  have h : circleAvg (addFun f (shiftFun z x)) r z = circleAvg f r z := circleAvg_shift (x := x) hr hok hreg
  unfold centerAt addConst
  rw [shiftBy_eq, shiftBy_eq, h, addFun_addFun_eq, addFun_addFun_eq, add_comm]

theorem traceReg_centerAt {r s : ℝ} (hf : TraceReg f z s) : TraceReg (centerAt r z f) z s :=
  hf.addFun _

theorem annTrace_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (hj : 1 ≤ j) :
    annTrace z j (shiftBy f (phiZJ z 1) x) = annTrace z j f := by
  unfold annTrace
  rw [centerAt_shift (epsJ_pos _) (okRadius_eps _) (hS.eps (j - 1))]
  have hp : 0 < epsJ (j - 1) / 3 := by have := epsJ_pos (j - 1); positivity
  rw [circTrace_shift (epsJ_pos j) (okRadius_eps j) (traceReg_centerAt (hS.eps j)),
    circTrace_shift hp (okRadius_eps_third (j - 1)) (traceReg_centerAt (hS.eps_third (j - 1)))]

theorem cond10_shift_iff (p : EvPar) (μ : Measure DistC) {j : ℕ} (hS : TraceRegOn f z radiusSet)
    (hj : 1 ≤ j) : shiftBy f (phiZJ z 1) x ∈ cond10 p μ z j ↔ f ∈ cond10 p μ z j :=
  mem_cond10_iff_of_annTrace_eq p μ z j (annTrace_shift hS hj)

theorem cond10Zero_shift_iff (p : EvPar) (μ : Measure DistC) (hS : TraceRegOn f z radiusSet) :
    shiftBy f (phiZJ z 1) x ∈ cond10Zero p μ z ↔ f ∈ cond10Zero p μ z := by
  have h := circTrace_shift (x := x) (epsJ_pos 0) (okRadius_eps 0) (hS.eps 0)
  simp only [cond10Zero, mem_ofPred_eq]
  rw [(stronglyMeasurable_condExp (m := traceSigma z (epsJ 0))).measurable.factorsThrough h]

theorem cond1Zero_shift (p : EvPar) (hS : TraceRegOn f z radiusSet) :
    shiftBy f (phiZJ z 1) x ∈ cond1Zero p z ↔ f ∈ cond1Zero p z := by
  simp only [cond1Zero, mem_ofPred_eq]
  rw [circleAvg_shift (x := x) (epsJ_pos 0) (okRadius_eps 0) (hS.eps 0)]

end LQGBallBdyDim
