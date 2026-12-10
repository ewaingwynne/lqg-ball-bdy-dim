import LQGBallBdyDim.Internal.Sec5.Lemma56
import LQGBallBdyDim.Internal.Sec5.Lemma55FC

/-!
# Lemma 5.16 (tool): the events `E^n_2(z)` are invariant under the shift `x φ_{z,1}` (both directions)

Gwynne, arXiv:1909.08588, proof of Lemma 5.16 (`source/paper.txt` L2806-L2825), audit S3-10.

`Lemma 5.6` (`Lemma56*.lean`) shows that the shift `x φ_{z,1}`, `x ≥ 0`, maps `E^n(z)` (for `K = A`) into
`E^n(z)` (for `K`).  Every condition of `E_{z,j} ∩ H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}` with `j ≥ 2` only sees the field
on the ball `B_{3ε_1/2}(z)` (circle traces, internal metrics of annuli inside it), where `φ_{z,1}` vanishes, so for
these scales the shift is invisible, for every `x ∈ ℝ`.  Hence `E^n_2(z)` (`Enm p μ c7 n 2 z`) is shift invariant:

* `enm_two_shift_iff`: for a field `f` with regular traces (`TraceRegOn`), Weyl scaling (`WeylScalingAt`) and length
  metric: `f + xφ_{z,1} ∈ E^n_2(z) ↔ f ∈ E^n_2(z)`.

This is the replacement of the (uncountable-existential) event `E^{n,1}(z)` of the paper: `E^{n,1}(z) ⊂ E^n_2(z)`
(for the family of fields `f + xφ_{z,1}`, `x ∈ ℝ`) holds deterministically.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

variable {z : ℂ} {f : DistC} {x : ℝ} {p : EvPar}

/-! ### Geometry of the scales -/

theorem six_epsJ_le_ok {j : ℕ} (hj : 2 ≤ j) : 6 * epsJ j ≤ 3 * epsJ 1 / 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 := six_epsJ_lt i
  have h2 := epsJ_le_eps1 (by omega : 1 ≤ i)
  have := epsJ_pos 1
  linarith

theorem epsJ_pred_third_le_ok {j : ℕ} (hj : 2 ≤ j) : epsJ (j - 1) / 3 ≤ 3 * epsJ 1 / 2 := by
  have h2 := epsJ_le_eps1 (by omega : 1 ≤ j - 1)
  have := epsJ_pos 1
  linarith

theorem shiftFun_vanish_of_norm_le {j : ℕ} (hj : 2 ≤ j) {w : ℂ} (hw : ‖w - z‖ ≤ 6 * epsJ j) :
    shiftFun z x w = 0 :=
  shiftFun_eq_zero_of_le (hw.trans (six_epsJ_le_ok hj))

/-! ### Internal metrics and diameters -/

theorem internal_addFun_add_eq_of_vanish {f : DistC} (hW : WeylScalingAt p f) (c g : C(ℂ, ℝ)) {U : Set ℂ}
    (hU : IsOpen U) (hg : ∀ w ∈ U, g w = 0) (a b : ℂ) :
    (p.D (addFun f (c + g))).internal U a b = (p.D (addFun f c)).internal U a b := by
  have h1 := internal_shift_le hW (g := c + g) (g' := c) (k := 0) hU (fun w hw => by simp [hg w hw]) a b
  have h2 := internal_shift_le hW (g := c) (g' := c + g) (k := 0) hU (fun w hw => by simp [hg w hw]) a b
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1 h2
  exact le_antisymm h1 h2

theorem internalDiam_addFun_add_eq_of_vanish {f : DistC} (hW : WeylScalingAt p f) (c g : C(ℂ, ℝ)) {U : Set ℂ}
    (hU : IsOpen U) (hg : ∀ w ∈ U, g w = 0) (S : Set ℂ) :
    Blueprint.internalDiam (p.D (addFun f (c + g))) S U = Blueprint.internalDiam (p.D (addFun f c)) S U := by
  unfold Blueprint.internalDiam
  refine iSup_congr fun u => iSup_congr fun _ => iSup_congr fun v => iSup_congr fun _ => ?_
  exact internal_addFun_add_eq_of_vanish hW c g hU hg u v

theorem internalDiam_shift_eq {f : DistC} (hW : WeylScalingAt p f) {U : Set ℂ} (hU : IsOpen U)
    (hg : ∀ w ∈ U, shiftFun z x w = 0) (S : Set ℂ) :
    Blueprint.internalDiam (p.D (shiftBy f (phiZJ z 1) x)) S U = Blueprint.internalDiam (p.D f) S U := by
  have := internalDiam_addFun_add_eq_of_vanish hW 0 (shiftFun z x) hU hg S
  simpa [shiftBy_eq, addFun_zero_C] using this

/-! ### The conditions of `E_{z,j}`, `j ≥ 2` -/

theorem cond1_shift_iff {j : ℕ} (hS : TraceRegOn f z radiusSet) (_hj : 1 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ cond1 p z j ↔ f ∈ cond1 p z j := by
  have h1 := circleAvg_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)
  have h2 := circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))
  simp only [cond1, mem_ofPred_eq]
  rw [h1, h2]

theorem cond2_shift_iff_ge_two {j : ℕ} (hS : TraceRegOn f z radiusSet) (hj : 2 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ cond2 p z j ↔ f ∈ cond2 p z j := by
  have h2 := circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))
  have hkey : ∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3), circleAvg (shiftBy f (phiZJ z 1) x) r z =
      circleAvg f r z := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (epsJ_pos j) hr.1
    have hreg : CircReg f z r := (hS r (ratRadii_subset_radiusSet _ _ hr) hr0).1
    have hok : OkRadius r := Or.inl (hr.2.1.trans (epsJ_pred_third_le_ok hj))
    rw [circleAvg_shift_general (x := x) hreg, circleAverage_shiftFun_eq_zero hr0 hok, add_zero]
  constructor
  · intro h r hr
    have := h r hr
    rw [hkey r hr, h2] at this
    exact this
  · intro h r hr
    have := h r hr
    rw [hkey r hr, h2]
    exact this

theorem cond3_shift_iff_ge_two {j : ℕ} (hW : WeylScalingAt p f) (hl : (p.D f).IsLength) (hj : 2 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ cond3 p z j ↔ f ∈ cond3 p z j := by
  have hε := epsJ_pos j
  have e1 := internalDiam_shift_eq (z := z) (x := x) hW
    (annulus z (5 * epsJ j) (6 * epsJ j)).isOpen
    (fun w hw => shiftFun_vanish_of_norm_le hj (le_of_lt (show ‖w - z‖ < 6 * epsJ j from hw.2)))
    (sphere z (11 * epsJ j / 2))
  have e2 := setDist_spheres_addFun_eq_of_vanish hW hl (c := z) (a := 4 * epsJ j) (b := 5 * epsJ j)
    (a' := 3 * epsJ j) (b' := 6 * epsJ j) (g := shiftFun z x) (by linarith) (by linarith) (by linarith)
    (fun w _ h2 => shiftFun_vanish_of_norm_le hj h2.le)
  rw [← shiftBy_eq] at e2
  simp only [cond3, mem_ofPred_eq]
  rw [e1, e2]

theorem cond4_shift_iff_ge_two {j : ℕ} (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f)
    (hl : (p.D f).IsLength) (hj : 2 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ cond4 p z j ↔ f ∈ cond4 p z j := by
  have hε := epsJ_pos j
  have h1 := circleAvg_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)
  have e2 := setDist_spheres_addFun_eq_of_vanish hW hl (c := z) (a := 2 * epsJ j) (b := 3 * epsJ j)
    (a' := epsJ j) (b' := 4 * epsJ j) (g := shiftFun z x) (by linarith) (by linarith) (by linarith)
    (fun w _ h2 => shiftFun_vanish_of_norm_le hj (by linarith))
  simp only [cond4, mem_ofPred_eq]
  rw [h1, shiftBy_eq, e2]

theorem cond5_shift_iff_ge_two {j : ℕ} (hj : 2 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ cond5 p z j ↔ f ∈ cond5 p z j := by
  have hz : ∫ y, cmTest (phiZJ z j) y * shiftFun z x y = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.zero_apply]
    by_cases hy : cmTest (phiZJ z j) y = 0
    · rw [hy, zero_mul]
    · have hy1 : y ∈ tsupport (cmTest (phiZJ z j) : ℂ → ℝ) := subset_tsupport _ (by simpa using hy)
      have h2 := tsupport_phiZJ_subset z j (GM.tsupport_cmTest_subset_m2m4 _ hy1)
      have h19 := epsJ_succ_mul_le 1
      have h4 : epsJ j ≤ epsJ 2 := epsJ_strictAnti.antitone hj
      have := epsJ_pos 2
      have := epsJ_pos 1
      have h3 : ‖y - z‖ ≤ 3 * epsJ 1 / 2 := by
        have := h2.2
        linarith
      rw [shiftFun_eq_zero_of_le h3, mul_zero]
  simp only [cond5, mem_ofPred_eq]
  rw [shiftBy_eq, dirInner_addFun, hz, add_zero]

theorem cond6_shift_iff_ge_two {j : ℕ} (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) (hj : 2 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ cond6 p z j ↔ f ∈ cond6 p z j := by
  have hav := circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))
  have hvan : ∀ w ∈ annJ z j, shiftFun z x w = 0 := by
    refine shiftFun_vanish_annulus (a := epsJ j) (b := epsJ (j - 1) / 3) (Or.inl ?_)
    exact epsJ_pred_third_le_ok hj
  have e := internalDiam_shift_eq (z := z) (x := x) hW (annulus z (epsJ j) (epsJ (j - 1) / 3)).isOpen
    hvan (annJ z j)
  simp only [cond6, mem_ofPred_eq]
  unfold annJ at e ⊢
  rw [hav, e]

theorem cond8_shift_iff {j : ℕ} (hS : TraceRegOn f z radiusSet) :
    shiftBy f (phiZJ z 1) x ∈ cond8 p z j ↔ f ∈ cond8 p z j := by
  constructor
  · intro h u hu
    have := h u hu
    unfold harmBall at this ⊢
    simp only [cmode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j),
      smode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)] at this
    exact this
  · exact fun h => cond8_shift p hS h

theorem cond9Out_shift_iff {j : ℕ} (hS : TraceRegOn f z radiusSet) :
    shiftBy f (phiZJ z 1) x ∈ cond9Out p z j ↔ f ∈ cond9Out p z j := by
  constructor
  · intro h u hu
    have := h u hu
    unfold harmOut at this ⊢
    simp only [cmode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j),
      smode_shift (x := x) (epsJ_pos j) (okRadius_eps j) (hS.eps j)] at this
    exact this
  · exact fun h => cond9Out_shift p hS h

theorem cond9In_shift_iff {j : ℕ} (hS : TraceRegOn f z radiusSet) :
    shiftBy f (phiZJ z 1) x ∈ cond9In p z j ↔ f ∈ cond9In p z j := by
  have hp : 0 < epsJ (j - 1) / 3 := by have := epsJ_pos (j - 1); positivity
  constructor
  · intro h u hu
    have := h u hu
    unfold harmIn at this ⊢
    simp only [cmode_shift (x := x) hp (okRadius_eps_third (j - 1)) (hS.eps_third (j - 1)),
      smode_shift (x := x) hp (okRadius_eps_third (j - 1)) (hS.eps_third (j - 1)),
      circleAvg_shift (x := x) hp (okRadius_eps_third (j - 1)) (hS.eps_third (j - 1)),
      circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))] at this
    exact this
  · exact fun h => cond9In_shift p hS h

/-- `E_{z,j}` for `j ≥ 2` is invariant under the shift (any sign of `x`) -/
theorem Ezj_shift_iff {μ : Measure DistC} {S : Set (ℕ × Bool → ℝ)} {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' S) {j : ℕ} (hS : TraceRegOn f z radiusSet)
    (hW : WeylScalingAt p f) (hl : (p.D f).IsLength) (hj : 2 ≤ j) :
    shiftBy f (phiZJ z 1) x ∈ Ezj p μ c7 z j ↔ f ∈ Ezj p μ c7 z j := by
  have hj1 : 1 ≤ j := by omega
  simp only [Ezj, Ezj16, cond9, mem_inter_iff]
  rw [cond1_shift_iff hS hj1, cond2_shift_iff_ge_two hS hj, cond3_shift_iff_ge_two hW hl hj,
    cond4_shift_iff_ge_two hS hW hl hj, cond5_shift_iff_ge_two hj, cond6_shift_iff_ge_two hS hW hj,
    cond7Ev_shift_iff hc7 hS hj1, cond8_shift_iff hS, cond9Out_shift_iff hS, cond9In_shift_iff hS,
    cond10_shift_iff p μ hS hj1]

theorem Hout_shift_iff (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) {i : ℕ} (_hi : 1 ≤ i) :
    shiftBy f (phiZJ z 1) x ∈ Hout p z i ↔ f ∈ Hout p z i := by
  have e : fieldOut z i (shiftBy f (phiZJ z 1) x) = addFun f (outShift f z i + shiftFun z x) := by
    rw [fieldOut_eq, outShift_shift hS, shiftBy_eq, addFun_addFun_eq, add_comm (shiftFun z x)]
  have hd := internalDiam_addFun_add_eq_of_vanish (p := p) hW (outShift f z i) (shiftFun z x)
    (annulus z (epsJ i / 3) (epsJ i / 2)).isOpen (shiftFun_vanish_annulus (okAnn_out i))
    (annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ)
  rw [← fieldOut_eq] at hd
  have hr : ∀ r ∈ ratRadii (epsJ i / 3) (epsJ i / 2), circleAvg (shiftBy f (phiZJ z 1) x) r z = circleAvg f r z := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by have := epsJ_pos i; positivity) hr.1
    exact circleAvg_shift hr0 (okRadius_of_mem_out hr) (hS r (ratRadii_subset_radiusSet _ _ hr) hr0)
  have h0 := circleAvg_shift (x := x) (epsJ_pos i) (okRadius_eps i) (hS.eps i)
  unfold Hout
  simp only [mem_inter_iff, mem_ofPred_eq]
  rw [e, hd]
  refine and_congr Iff.rfl (forall₂_congr fun r hr' => ?_)
  rw [hr r hr', h0]

theorem Hin_shift_iff (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) {i : ℕ} (_hi : 1 ≤ i) :
    shiftBy f (phiZJ z 1) x ∈ Hin p z i ↔ f ∈ Hin p z i := by
  have hp : 0 < epsJ i / 3 := by have := epsJ_pos i; positivity
  have e : fieldIn z i (shiftBy f (phiZJ z 1) x) = addFun f (inShift f z i + shiftFun z x) := by
    rw [fieldIn_eq, inShift_shift hS, shiftBy_eq, addFun_addFun_eq, add_comm (shiftFun z x)]
  have hd := internalDiam_addFun_add_eq_of_vanish (p := p) hW (inShift f z i) (shiftFun z x)
    (annulus z (epsJ i / 2) (epsJ i)).isOpen (shiftFun_vanish_annulus (okAnn_in i))
    (annulus z (epsJ i / 2) (epsJ i) : Set ℂ)
  rw [← fieldIn_eq] at hd
  have hr : ∀ r ∈ ratRadii (epsJ i / 2) (epsJ i), circleAvg (shiftBy f (phiZJ z 1) x) r z = circleAvg f r z := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by have := epsJ_pos i; positivity) hr.1
    exact circleAvg_shift hr0 (okRadius_of_mem_in hr) (hS r (ratRadii_subset_radiusSet _ _ hr) hr0)
  have h0 := circleAvg_shift (x := x) (epsJ_pos i) (okRadius_eps i) (hS.eps i)
  have h3 := circleAvg_shift (x := x) hp (okRadius_eps_third i) (hS.eps_third i)
  unfold Hin
  simp only [mem_inter_iff, mem_ofPred_eq]
  rw [e, hd]
  refine and_congr Iff.rfl (forall₂_congr fun r hr' => ?_)
  rw [hr r hr', h0, h3]

/-- **`E^n_2(z)` is invariant under the shift `x φ_{z,1}`**, for every `x ∈ ℝ` -/
theorem enm_two_shift_iff {μ : Measure DistC} {S : Set (ℕ × Bool → ℝ)}
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' S) {n : ℕ}
    (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) (hl : (p.D f).IsLength) :
    shiftBy f (phiZJ z 1) x ∈ Enm p μ c7 n 2 z ↔ f ∈ Enm p μ c7 n 2 z := by
  simp only [Enm, mem_ofPred_eq]
  refine forall₂_congr fun j hj => ?_
  have hj2 : 2 ≤ j := (Finset.mem_Icc.1 hj).1
  rw [mem_inter_iff, mem_inter_iff, mem_inter_iff, mem_inter_iff,
    Ezj_shift_iff hc7 hS hW hl hj2, Hout_shift_iff hS hW (by omega : 1 ≤ j - 1),
    Hin_shift_iff hS hW (by omega : 1 ≤ j - 1)]

end LQGBallBdyDim
