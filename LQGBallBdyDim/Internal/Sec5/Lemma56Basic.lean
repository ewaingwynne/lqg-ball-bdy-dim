import LQGBallBdyDim.Internal.Sec5.ShiftModes
import LQGBallBdyDim.Internal.Sec6.Sec64.Defs

/-!
# Lemma 5.6 (basics): the shift `x φ_{z,1}` and the circle conditions

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359), audit S3-04.

`shiftFun z x = x φ_{z,1}` (so `shiftBy f φ_{z,1} x = addFun f (shiftFun z x)`) vanishes on
`‖u - z‖ ≤ 3ε_1/2` and on `‖u - z‖ ≥ 7ε_1/2`, and takes values in `[0, x]`.  Every circle used by the events
`E_{z,0}`, `E_{z,j}`, `H^{out}_{z,j-1}`, `H^{in}_{z,j-1}` (`j ≥ 1`), except the rational radii of condition 2 at
`j = 1`, is of one of these two kinds (`OkRadius`), so the trace of the shifted field there is that of `f`
(`circTrace_shift`).  This file treats the conditions which depend on the circle traces only: 1, 2, 4, 8, 9, 10
and the scale-0 event.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {z : ℂ} {f : DistC} {x : ℝ}

/-- the shift `x φ_{z,1}` as a continuous function -/
def shiftFun (z : ℂ) (x : ℝ) : C(ℂ, ℝ) := x • testCont (phiZJ z 1)

theorem shiftBy_eq (f : DistC) (z : ℂ) (x : ℝ) : shiftBy f (phiZJ z 1) x = addFun f (shiftFun z x) := rfl

theorem shiftFun_apply (z : ℂ) (x : ℝ) (u : ℂ) : shiftFun z x u = x * phiZJ z 1 u := rfl

theorem shiftFun_eq_zero_of_le {u : ℂ} (h : ‖u - z‖ ≤ 3 * epsJ 1 / 2) : shiftFun z x u = 0 := by
  rw [shiftFun_apply, phiZJ_eq_zero_of_le h, mul_zero]

theorem shiftFun_eq_zero_of_ge {u : ℂ} (h : 7 * epsJ 1 / 2 ≤ ‖u - z‖) : shiftFun z x u = 0 := by
  rw [shiftFun_apply, phiZJ_eq_zero_of_ge h, mul_zero]

theorem shiftFun_nonneg (hx : 0 ≤ x) (u : ℂ) : 0 ≤ shiftFun z x u := by
  rw [shiftFun_apply]; exact mul_nonneg hx (by simpa using (phiZJ_apply z 1 u ▸ bumpPhi42_nonneg _))

theorem shiftFun_le (hx : 0 ≤ x) (u : ℂ) : shiftFun z x u ≤ x := by
  rw [shiftFun_apply]
  have h1 : phiZJ z 1 u ≤ 1 := by rw [phiZJ_apply]; exact bumpPhi42_le_one _
  nlinarith

theorem abs_shiftFun_le (hx : 0 ≤ x) (u : ℂ) : |shiftFun z x u| ≤ x := by
  rw [abs_of_nonneg (shiftFun_nonneg hx u)]; exact shiftFun_le hx u

/-- a radius at which the shift vanishes on the whole circle -/
def OkRadius (r : ℝ) : Prop := r ≤ 3 * epsJ 1 / 2 ∨ 7 * epsJ 1 / 2 ≤ r

theorem shiftFun_vanish_sphere {r : ℝ} (hr : 0 ≤ r) (hok : OkRadius r) :
    ∀ u ∈ sphere z r, shiftFun z x u = 0 := by
  intro u hu
  have h : ‖u - z‖ = r := mem_sphere_iff_norm.1 hu
  rcases hok with h1 | h1
  · exact shiftFun_eq_zero_of_le (by rw [h]; exact h1)
  · exact shiftFun_eq_zero_of_ge (by rw [h]; exact h1)

theorem seven_eps1_le : 7 * epsJ 1 / 2 ≤ epsJ 0 / 3 := by
  have := epsJ_succ_mul_le 0; have := epsJ_pos 1
  linarith

theorem epsJ_le_eps1 {j : ℕ} (hj : 1 ≤ j) : epsJ j ≤ epsJ 1 := epsJ_strictAnti.antitone hj

theorem okRadius_eps (j : ℕ) : OkRadius (epsJ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · right; have := seven_eps1_le; have := epsJ_pos 0; linarith
  · left; have := epsJ_le_eps1 hj; have := epsJ_pos 1; linarith

theorem okRadius_eps_half (j : ℕ) : OkRadius (epsJ j / 2) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · right; have := seven_eps1_le; have := epsJ_pos 0; linarith
  · left; have := epsJ_le_eps1 hj; have := epsJ_pos 1; have := epsJ_pos j; linarith

theorem okRadius_eps_third (j : ℕ) : OkRadius (epsJ j / 3) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · right; have := seven_eps1_le; linarith
  · left; have := epsJ_le_eps1 hj; have := epsJ_pos 1; have := epsJ_pos j; linarith

/-- the countable set of radii at which regularity is needed -/
def radiusSet : Set ℝ :=
  range ((↑) : ℚ → ℝ) ∪ range epsJ ∪ range (fun j => epsJ j / 2) ∪ range (fun j => epsJ j / 3)

theorem countable_radiusSet : radiusSet.Countable :=
  (((countable_range _).union (countable_range _)).union (countable_range _)).union (countable_range _)

theorem eps_mem_radiusSet (j : ℕ) : epsJ j ∈ radiusSet := Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
theorem eps_half_mem_radiusSet (j : ℕ) : epsJ j / 2 ∈ radiusSet := Or.inl (Or.inr ⟨j, rfl⟩)
theorem eps_third_mem_radiusSet (j : ℕ) : epsJ j / 3 ∈ radiusSet := Or.inr ⟨j, rfl⟩
theorem ratRadii_subset_radiusSet (a b : ℝ) : ratRadii a b ⊆ radiusSet :=
  fun r hr => Or.inl (Or.inl (Or.inl hr.2.2))

/-- regularity at `ε_j` etc. from regularity on `radiusSet` -/
theorem TraceRegOn.eps (hS : TraceRegOn f z radiusSet) (j : ℕ) : TraceReg f z (epsJ j) :=
  hS _ (eps_mem_radiusSet j) (epsJ_pos j)
theorem TraceRegOn.eps_half (hS : TraceRegOn f z radiusSet) (j : ℕ) : TraceReg f z (epsJ j / 2) :=
  hS _ (eps_half_mem_radiusSet j) (by have := epsJ_pos j; positivity)
theorem TraceRegOn.eps_third (hS : TraceRegOn f z radiusSet) (j : ℕ) : TraceReg f z (epsJ j / 3) :=
  hS _ (eps_third_mem_radiusSet j) (by have := epsJ_pos j; positivity)

/-! ### Traces of the shifted field -/

theorem circTrace_shift {r : ℝ} (hr : 0 < r) (hok : OkRadius r) (hreg : TraceReg f z r) :
    circTrace z r (shiftBy f (phiZJ z 1) x) = circTrace z r f :=
  circTrace_addFun_of_zero hr hreg (shiftFun_vanish_sphere hr.le hok)

theorem circleAvg_shift {r : ℝ} (hr : 0 < r) (hok : OkRadius r) (hreg : TraceReg f z r) :
    circleAvg (shiftBy f (phiZJ z 1) x) r z = circleAvg f r z := by
  have := congrArg (fun t => t.1.1) (circTrace_shift (x := x) hr hok hreg)
  exact this

theorem cmode_shift {r : ℝ} (hr : 0 < r) (hok : OkRadius r) (hreg : TraceReg f z r) (k : ℕ) :
    cmode (shiftBy f (phiZJ z 1) x) z r k = cmode f z r k := by
  have := congrArg (fun t => t.1.2 k) (circTrace_shift (x := x) hr hok hreg)
  exact this

theorem smode_shift {r : ℝ} (hr : 0 < r) (hok : OkRadius r) (hreg : TraceReg f z r) (k : ℕ) :
    smode (shiftBy f (phiZJ z 1) x) z r k = smode f z r k := by
  have := congrArg (fun t => t.2 k) (circTrace_shift (x := x) hr hok hreg)
  exact this

theorem circleAvg_shift_general {r : ℝ} (hreg : CircReg f z r) :
    circleAvg (shiftBy f (phiZJ z 1) x) r z = circleAvg f r z + Real.circleAverage (shiftFun z x) z r :=
  circleAvg_addFun hreg _

theorem abs_circleAverage_shiftFun_le (hx : 0 ≤ x) (r : ℝ) :
    |Real.circleAverage (shiftFun z x) z r| ≤ x :=
  abs_circleAverage_le (abs_shiftFun_le hx) z r

theorem circleAverage_shiftFun_eq_zero {r : ℝ} (hr : 0 < r) (hok : OkRadius r) :
    Real.circleAverage (shiftFun z x) z r = 0 :=
  circleAverage_eq_zero_of_vanish _ hr.le (shiftFun_vanish_sphere hr.le hok)

/-! ### Conditions 1, 2, 4, 8, 9 -/

variable (p : EvPar)

theorem cond1_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (hj : 1 ≤ j) (h : f ∈ cond1 p z j) :
    shiftBy f (phiZJ z 1) x ∈ cond1 p z j := by
  have h1 := circleAvg_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)
  have h2 := circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))
  simp only [cond1, mem_ofPred_eq] at h ⊢
  rw [h1, h2]; exact h

theorem cond4_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (hξ : 0 ≤ xiGamma p.γ) (hx : 0 ≤ x)
    (hW : WeylScalingAt p f) (h : f ∈ cond4 p z j) : shiftBy f (phiZJ z 1) x ∈ cond4 p z j := by
  have h1 := circleAvg_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)
  simp only [cond4, mem_ofPred_eq] at h ⊢
  rw [h1]
  refine h.trans ?_
  rw [shiftBy_eq]
  have := setDist_le_mul (p.D f) (p.D (addFun f (shiftFun z x))) (c := 1) one_pos
    (fun u v => by
      have := dist_le_shift hW (g := shiftFun z x) (L := 0) (fun w => by
        simpa using shiftFun_nonneg hx w) hξ u v
      simpa using this) (sphere z (2 * epsJ j)) (sphere z (3 * epsJ j))
  simpa using this

theorem cond2_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (hj : 1 ≤ j) (hx : 0 ≤ x) {R : ℝ}
    (hxR : x ≤ R) (hKA : p.A + R ≤ p.K) (hA : 0 ≤ p.A) (h : f ∈ cond2 p.withK z j) :
    shiftBy f (phiZJ z 1) x ∈ cond2 p z j := by
  intro r hr
  have h0 := h r hr
  have hr0 : 0 < r := lt_of_lt_of_le (epsJ_pos j) hr.1
  have h2 := circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))
  have hreg : CircReg f z r := (hS r (ratRadii_subset_radiusSet _ _ hr) hr0).1
  have h1 := circleAvg_shift_general (x := x) hreg
  rw [h1, h2]
  have hT : 1 ≤ logGap j ^ ((3 : ℝ) / 4) := by
    refine Real.one_le_rpow ?_ (by norm_num)
    have := logGap_ge j hj
    have : (1 : ℝ) ≤ Real.log 19 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by
        have := Real.exp_one_lt_d9; linarith)
    linarith
  have hδ := abs_circleAverage_shiftFun_le (z := z) hx r
  simp only [EvPar.kA, EvPar.withK] at h0 ⊢
  have e : circleAvg f r z + Real.circleAverage (shiftFun z x) z r - circleAvg f (epsJ (j - 1)) z -
      p.α * Real.log (epsJ (j - 1) / r) =
      (circleAvg f r z - circleAvg f (epsJ (j - 1)) z - p.α * Real.log (epsJ (j - 1) / r)) +
        Real.circleAverage (shiftFun z x) z r := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  by_cases hj1 : j = 1
  · subst hj1
    simp only [ite_true] at h0 ⊢
    have : Real.circleAverage (shiftFun z x) z r ≤ x := (le_abs_self _).trans hδ
    calc _ ≤ p.A * logGap 1 ^ ((3 : ℝ) / 4) + x := add_le_add h0 hδ
      _ ≤ p.K * logGap 1 ^ ((3 : ℝ) / 4) := by nlinarith
  · -- `ε_{j-1} ≤ ε_1`: the circle average of the shift vanishes
    have hrle : r ≤ epsJ (j - 1) / 3 := hr.2.1
    have hj2 : 1 ≤ j - 1 := by omega
    have hok : OkRadius r := by
      left
      have := epsJ_le_eps1 hj2; have := epsJ_pos 1; linarith
    rw [circleAverage_shiftFun_eq_zero hr0 hok]
    simp only [hj1, ite_false] at h0 ⊢
    simpa using h0

theorem cond8_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (h : f ∈ cond8 p z j) :
    shiftBy f (phiZJ z 1) x ∈ cond8 p z j := by
  intro u hu
  have := h u hu
  unfold harmBall at this ⊢
  simp only [cmode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j),
    smode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)]
  exact this

theorem cond9Out_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (h : f ∈ cond9Out p z j) :
    shiftBy f (phiZJ z 1) x ∈ cond9Out p z j := by
  intro u hu
  have := h u hu
  unfold harmOut at this ⊢
  simp only [cmode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j),
    smode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)]
  exact this

theorem cond9In_shift {j : ℕ} (hS : TraceRegOn f z radiusSet) (h : f ∈ cond9In p z j) :
    shiftBy f (phiZJ z 1) x ∈ cond9In p z j := by
  intro u hu
  have := h u hu
  have hp : 0 < epsJ (j - 1) / 3 := by have := epsJ_pos (j - 1); positivity
  unfold harmIn at this ⊢
  simp only [cmode_shift (x := x) hp (okRadius_eps_third (j - 1)) (hS.eps_third (j - 1)),
    smode_shift (x := x) hp (okRadius_eps_third (j - 1)) (hS.eps_third (j - 1)),
    circleAvg_shift (x := x) hp (okRadius_eps_third (j - 1)) (hS.eps_third (j - 1)),
    circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))]
  exact this

end LQGBallBdyDim
