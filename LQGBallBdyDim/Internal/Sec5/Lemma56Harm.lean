import LQGBallBdyDim.Internal.Sec5.Lemma56Metric

/-!
# Lemma 5.6: the events `H^{out}_{z,i}`, `H^{in}_{z,i}` (`i ≥ 0`)

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359: "the occurrence of the event
`E_{z,0} ∩ H^{out}_{z,0} ∩ H^{in}_{z,0}` is unaffected by adding a multiple of `φ_{z,1}`"), audit S3-04.

The continuous extensions `harmOutExt`, `harmInExt` depend on `f` through the traces on the boundary circles
`∂B_{ε_i}(z)` resp. `∂B_{ε_i/3}(z)`, `∂B_{ε_i}(z)` only; these are unchanged by the shift, so
`fieldOut z i (f + xφ_{z,1}) = fieldOut z i f + xφ_{z,1}` (`fieldOut_shift`), and the internal diameter on the
annulus where `φ_{z,1} = 0` does not change (`internalDiam_addFun_le_of_vanish`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus)

namespace LQGBallBdyDim

variable {z : ℂ} {f : DistC} {x : ℝ} (p : EvPar)

theorem harmOutExt_congr {f f' : DistC} {z : ℂ} (a b m : ℝ) (hc : ∀ k, cmode f' z b k = cmode f z b k)
    (hs : ∀ k, smode f' z b k = smode f z b k) : harmOutExt f' z a b m = harmOutExt f z a b m := by
  unfold harmOutExt
  congr 1
  funext N
  unfold partOut
  split_ifs
  · ext u; simp only [ContinuousMap.coe_mk, outTerm, hc, hs]
  · rfl

theorem harmInExt_congr {f f' : DistC} {z : ℂ} (a b m : ℝ) (hc : ∀ k, cmode f' z a k = cmode f z a k)
    (hs : ∀ k, smode f' z a k = smode f z a k) (ha : circleAvg f' a z = circleAvg f a z)
    (hb : circleAvg f' b z = circleAvg f b z) : harmInExt f' z a b m = harmInExt f z a b m := by
  unfold harmInExt
  congr 1
  funext N
  unfold partIn
  split_ifs
  · ext u; simp only [ContinuousMap.coe_mk, inTerm, inLog, hc, hs, ha, hb]
  · rfl

/-- `fieldOut` as a continuous shift of `f` -/
def outShift (f : DistC) (z : ℂ) (i : ℕ) : C(ℂ, ℝ) :=
  ContinuousMap.const ℂ (-circleAvg f (epsJ i) z) + -(harmOutExt f z (epsJ i / 3) (epsJ i) (epsJ i / 2))

def inShift (f : DistC) (z : ℂ) (i : ℕ) : C(ℂ, ℝ) :=
  ContinuousMap.const ℂ (-circleAvg f (epsJ i) z) + -(harmInExt f z (epsJ i / 3) (epsJ i) (epsJ i / 2))

theorem fieldOut_eq (f : DistC) (z : ℂ) (i : ℕ) : fieldOut z i f = addFun f (outShift f z i) := by
  unfold fieldOut outShift centerAt addConst
  rw [addFun_addFun_eq]

theorem fieldIn_eq (f : DistC) (z : ℂ) (i : ℕ) : fieldIn z i f = addFun f (inShift f z i) := by
  unfold fieldIn inShift centerAt addConst
  rw [addFun_addFun_eq]

theorem outShift_shift (hS : TraceRegOn f z radiusSet) (i : ℕ) :
    outShift (shiftBy f (phiZJ z 1) x) z i = outShift f z i := by
  unfold outShift
  rw [harmOutExt_congr _ _ _ (f := f) (fun k => cmode_shift (epsJ_pos i) (okRadius_eps i) (hS.eps i) k)
    (fun k => smode_shift (epsJ_pos i) (okRadius_eps i) (hS.eps i) k),
    circleAvg_shift (epsJ_pos i) (okRadius_eps i) (hS.eps i)]

theorem inShift_shift (hS : TraceRegOn f z radiusSet) (i : ℕ) :
    inShift (shiftBy f (phiZJ z 1) x) z i = inShift f z i := by
  have hp : 0 < epsJ i / 3 := by have := epsJ_pos i; positivity
  unfold inShift
  rw [harmInExt_congr _ _ _ (f := f) (fun k => cmode_shift hp (okRadius_eps_third i) (hS.eps_third i) k)
    (fun k => smode_shift hp (okRadius_eps_third i) (hS.eps_third i) k)
    (circleAvg_shift hp (okRadius_eps_third i) (hS.eps_third i))
    (circleAvg_shift (epsJ_pos i) (okRadius_eps i) (hS.eps i)),
    circleAvg_shift (epsJ_pos i) (okRadius_eps i) (hS.eps i)]

theorem okAnn_out (i : ℕ) : OkAnn (epsJ i / 3) (epsJ i / 2) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · right; have := seven_eps1_le; linarith
  · left; have := epsJ_le_eps1 hi; have := epsJ_pos 1; have := epsJ_pos i; linarith

theorem okAnn_in (i : ℕ) : OkAnn (epsJ i / 2) (epsJ i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · right; have := seven_eps1_le; have := epsJ_pos 0; linarith
  · left; have := epsJ_le_eps1 hi; have := epsJ_pos 1; linarith

theorem okRadius_of_mem_out {i : ℕ} {r : ℝ} (hr : r ∈ ratRadii (epsJ i / 3) (epsJ i / 2)) : OkRadius r := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · right; have := seven_eps1_le; have := hr.1; linarith
  · left; have := epsJ_le_eps1 hi; have := epsJ_pos 1; have := hr.2.1; linarith

theorem okRadius_of_mem_in {i : ℕ} {r : ℝ} (hr : r ∈ ratRadii (epsJ i / 2) (epsJ i)) : OkRadius r := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · right; have := seven_eps1_le; have := hr.1; have := epsJ_pos 0; linarith
  · left; have := epsJ_le_eps1 hi; have := epsJ_pos 1; have := hr.2.1; linarith

theorem Hout_shift (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) (i : ℕ) (h : f ∈ Hout p z i) :
    shiftBy f (phiZJ z 1) x ∈ Hout p z i := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [mem_ofPred_eq] at h1 ⊢
    have e : fieldOut z i (shiftBy f (phiZJ z 1) x) = addFun f (outShift f z i + shiftFun z x) := by
      rw [fieldOut_eq, outShift_shift hS, shiftBy_eq, addFun_addFun_eq, add_comm (shiftFun z x)]
    rw [e]
    have := internalDiam_addFun_le_of_vanish p hW (outShift f z i) (shiftFun z x)
      (annulus z (epsJ i / 3) (epsJ i / 2)).isOpen (shiftFun_vanish_annulus (okAnn_out i))
      (annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ)
    rw [← fieldOut_eq] at this
    exact this.trans h1
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by have := epsJ_pos i; positivity) hr.1
    have := h2 r hr
    rw [circleAvg_shift hr0 (okRadius_of_mem_out hr) (hS r (ratRadii_subset_radiusSet _ _ hr) hr0),
      circleAvg_shift (epsJ_pos i) (okRadius_eps i) (hS.eps i)]
    exact this

theorem Hin_shift (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) (i : ℕ) (h : f ∈ Hin p z i) :
    shiftBy f (phiZJ z 1) x ∈ Hin p z i := by
  obtain ⟨h1, h2⟩ := h
  have hp : 0 < epsJ i / 3 := by have := epsJ_pos i; positivity
  refine ⟨?_, ?_⟩
  · simp only [mem_ofPred_eq] at h1 ⊢
    have e : fieldIn z i (shiftBy f (phiZJ z 1) x) = addFun f (inShift f z i + shiftFun z x) := by
      rw [fieldIn_eq, inShift_shift hS, shiftBy_eq, addFun_addFun_eq, add_comm (shiftFun z x)]
    rw [e]
    have := internalDiam_addFun_le_of_vanish p hW (inShift f z i) (shiftFun z x)
      (annulus z (epsJ i / 2) (epsJ i)).isOpen (shiftFun_vanish_annulus (okAnn_in i))
      (annulus z (epsJ i / 2) (epsJ i) : Set ℂ)
    rw [← fieldIn_eq] at this
    exact this.trans h1
  · intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by have := epsJ_pos i; positivity) hr.1
    have := h2 r hr
    rw [circleAvg_shift hr0 (okRadius_of_mem_in hr) (hS r (ratRadii_subset_radiusSet _ _ hr) hr0),
      circleAvg_shift (epsJ_pos i) (okRadius_eps i) (hS.eps i),
      circleAvg_shift hp (okRadius_eps_third i) (hS.eps_third i)]
    exact this

end LQGBallBdyDim
