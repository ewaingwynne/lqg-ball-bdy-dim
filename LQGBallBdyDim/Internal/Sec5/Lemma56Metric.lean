import LQGBallBdyDim.Internal.Sec5.Lemma56Trace

/-!
# Lemma 5.6: the metric conditions 3, 4, 6 and the Dirichlet condition 5

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359), audit S3-04.

Weyl scaling at the field `f` (`WeylScalingAt p f`, a.s. true) gives, for `g = x φ_{z,1}` with `0 ≤ g ≤ x`:

* `internalDiam_addFun_le_of_vanish` : if `g = 0` on the open set `U`, the internal diameter in `U` does not
  increase (conditions 3, 6 for `j ≥ 2`, `H^{out}`, `H^{in}`);
* `internalDiam_addFun_le_exp` : in general it increases by at most `e^{ξ x}` (condition 6 at `j = 1`);
* `dist_le_shift` (`WeylCompare`): distances do not decrease (conditions 3, 4: lower bounds for `D_h`-distances).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus)

namespace LQGBallBdyDim

variable {z : ℂ} {f : DistC} {x : ℝ} (p : EvPar)

/-! ### Internal diameters -/

theorem internalDiam_addFun_le_of_vanish {f : DistC} (hW : WeylScalingAt p f) (c g : C(ℂ, ℝ)) {U : Set ℂ}
    (hU : IsOpen U) (hg : ∀ w ∈ U, g w = 0) (S : Set ℂ) :
    Blueprint.internalDiam (p.D (addFun f (c + g))) S U ≤ Blueprint.internalDiam (p.D (addFun f c)) S U := by
  unfold Blueprint.internalDiam
  refine iSup₂_mono fun u _ => iSup₂_mono fun v _ => ?_
  have := internal_shift_le hW (g := c + g) (g' := c) (k := 0) hU (fun w hw => by
    simp [hg w hw]) u v
  simpa using this

theorem internalDiam_addFun_le_exp {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 ≤ xiGamma p.γ)
    (hx : 0 ≤ x) {U : Set ℂ} (hU : IsOpen U) (S : Set ℂ) :
    Blueprint.internalDiam (p.D (addFun f (shiftFun z x))) S U ≤
      ENNReal.ofReal (Real.exp (xiGamma p.γ * x)) * Blueprint.internalDiam (p.D f) S U := by
  unfold Blueprint.internalDiam
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  have := internal_shift_le hW (g := shiftFun z x) (g' := 0) (k := xiGamma p.γ * x) hU (fun w _ => by
    have := mul_le_mul_of_nonneg_left (shiftFun_le (z := z) hx w) hξ
    simpa using this) u v
  rw [addFun_zero_C] at this
  refine this.trans ?_
  gcongr
  exact le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl)

/-- an annulus on which the shift vanishes -/
def OkAnn (a b : ℝ) : Prop := b ≤ 3 * epsJ 1 / 2 ∨ 7 * epsJ 1 / 2 ≤ a

theorem shiftFun_vanish_annulus {a b : ℝ} (h : OkAnn a b) :
    ∀ w ∈ (annulus z a b : Set ℂ), shiftFun z x w = 0 := by
  intro w hw
  have hw' : a < ‖w - z‖ ∧ ‖w - z‖ < b := hw
  rcases h with h | h
  · exact shiftFun_eq_zero_of_le (by linarith [hw'.2])
  · exact shiftFun_eq_zero_of_ge (by linarith [hw'.1])

theorem shiftFun_vanish_ball {r : ℝ} (h : r ≤ 3 * epsJ 1 / 2) :
    ∀ w ∈ (annulus z 0 r : Set ℂ), shiftFun z x w = 0 :=
  shiftFun_vanish_annulus (Or.inl h)

/-! ### Condition 3 -/

theorem cond3_shift {j : ℕ} (hj : 1 ≤ j) (hξ : 0 ≤ xiGamma p.γ) (hx : 0 ≤ x) (hW : WeylScalingAt p f)
    (h : f ∈ cond3 p z j) : shiftBy f (phiZJ z 1) x ∈ cond3 p z j := by
  have hann : OkAnn (5 * epsJ j) (6 * epsJ j) := by
    by_cases hj1 : j = 1
    · subst hj1; right; have := epsJ_pos 1; linarith
    · left
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have h1 := six_epsJ_lt (i + 1)
      have h2 := epsJ_le_eps1 (j := i + 1) (by omega)
      have := epsJ_pos 1
      linarith
  simp only [cond3, mem_ofPred_eq] at h ⊢
  rw [shiftBy_eq]
  have e1 := internalDiam_addFun_le_of_vanish p hW 0 (shiftFun z x)
    (annulus z (5 * epsJ j) (6 * epsJ j)).isOpen (shiftFun_vanish_annulus hann) (sphere z (11 * epsJ j / 2))
  simp only [zero_add, addFun_zero_C] at e1
  refine (e1.trans h).trans ?_
  gcongr
  have := setDist_le_mul (p.D f) (p.D (addFun f (shiftFun z x))) (c := 1) one_pos
    (fun u v => by
      have := dist_le_shift hW (g := shiftFun z x) (L := 0) (fun w => by
        simpa using shiftFun_nonneg hx w) hξ u v
      simpa using this) (sphere z (4 * epsJ j)) (sphere z (5 * epsJ j))
  simpa using this

/-! ### Condition 6 -/

theorem cond6_shift {j : ℕ} (hj : 1 ≤ j) (hS : TraceRegOn f z radiusSet) (hξ : 0 ≤ xiGamma p.γ)
    (hx : 0 ≤ x) {R : ℝ} (hxR : x ≤ R) (hA : 0 ≤ p.A) (hK : p.A * Real.exp (xiGamma p.γ * R) ≤ p.K)
    (hW : WeylScalingAt p f) (h : f ∈ cond6 p.withK z j) : shiftBy f (phiZJ z 1) x ∈ cond6 p z j := by
  have hav := circleAvg_shift (x := x) (epsJ_pos (j - 1)) (okRadius_eps (j - 1)) (hS.eps (j - 1))
  simp only [cond6, mem_ofPred_eq] at h ⊢
  rw [shiftBy_eq] at hav ⊢
  rw [hav]
  have hQ : 0 ≤ epsJ (j - 1) ^ (xiGamma p.γ * Q p.γ) := Real.rpow_nonneg (epsJ_pos _).le _
  by_cases hj1 : j = 1
  · subst hj1
    have e := internalDiam_addFun_le_exp (z := z) p hW hξ hx (Blueprint.annulus z (epsJ 1) (epsJ (1 - 1) / 3)).isOpen (annJ z 1)
    refine e.trans ((mul_le_mul' le_rfl h).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [c6, ite_true, EvPar.withK]
    have h1 : Real.exp (xiGamma p.γ * x) ≤ Real.exp (xiGamma p.γ * R) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxR hξ)
    have h2 : 0 ≤ epsJ (1 - 1) ^ (xiGamma p.γ * Q p.γ) *
        Real.exp (xiGamma p.γ * circleAvg f (epsJ (1 - 1)) z) := mul_nonneg hQ (Real.exp_pos _).le
    calc Real.exp (xiGamma p.γ * x) * (p.A * epsJ (1 - 1) ^ (xiGamma p.γ * Q p.γ) *
          Real.exp (xiGamma p.γ * circleAvg f (epsJ (1 - 1)) z))
        = (Real.exp (xiGamma p.γ * x) * p.A) * (epsJ (1 - 1) ^ (xiGamma p.γ * Q p.γ) *
          Real.exp (xiGamma p.γ * circleAvg f (epsJ (1 - 1)) z)) := by ring
      _ ≤ p.K * (epsJ (1 - 1) ^ (xiGamma p.γ * Q p.γ) *
          Real.exp (xiGamma p.γ * circleAvg f (epsJ (1 - 1)) z)) := by
        refine mul_le_mul_of_nonneg_right ?_ h2
        calc Real.exp (xiGamma p.γ * x) * p.A ≤ Real.exp (xiGamma p.γ * R) * p.A :=
              mul_le_mul_of_nonneg_right h1 hA
          _ = p.A * Real.exp (xiGamma p.γ * R) := mul_comm _ _
          _ ≤ p.K := hK
      _ = _ := by ring
  · have hvan : ∀ w ∈ annJ z j, shiftFun z x w = 0 := by
      refine shiftFun_vanish_annulus (a := epsJ j) (b := epsJ (j - 1) / 3) (Or.inl ?_)
      have hj2 : 1 ≤ j - 1 := by omega
      have := epsJ_le_eps1 hj2; have := epsJ_pos 1; linarith
    have e := internalDiam_addFun_le_of_vanish p hW 0 (shiftFun z x) (Blueprint.annulus z (epsJ j) (epsJ (j - 1) / 3)).isOpen hvan (annJ z j)
    simp only [zero_add, addFun_zero_C] at e
    refine e.trans (h.trans (le_of_eq ?_))
    simp [c6, hj1, EvPar.withK]

/-! ### Condition 5 -/

/-- `(φ_{z,1}, φ_{z,1})_∇ = ∫ φ_{z,1} · (-Δφ_{z,1}/(2π))` -/
def dirSelf (z : ℂ) : ℝ := ∫ y, cmTest (phiZJ z 1) y * phiZJ z 1 y

theorem dirInner_addFun (f : DistC) (g : C(ℂ, ℝ)) (ψ : TestC) :
    GM.dirInner (addFun f g) ψ = GM.dirInner f ψ + ∫ y, cmTest ψ y * g y := by
  unfold GM.dirInner addFun
  show (f + ofCont g) (cmTest ψ) = _
  rw [show (f + ofCont g) (cmTest ψ) = f (cmTest ψ) + ofCont g (cmTest ψ) from rfl, ofCont_apply]

theorem dirInner_shift_one (f : DistC) (z : ℂ) (x : ℝ) :
    GM.dirInner (shiftBy f (phiZJ z 1) x) (phiZJ z 1) = GM.dirInner f (phiZJ z 1) + x * dirSelf z := by
  rw [shiftBy_eq, dirInner_addFun]
  congr 1
  unfold dirSelf
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [shiftFun_apply]
  ring

theorem cond5_shift_one (hx : 0 ≤ x) {R : ℝ} (hxR : x ≤ R) (hKA : p.A + R * |dirSelf z| ≤ p.K)
    (h : f ∈ cond5 p.withK z 1) : shiftBy f (phiZJ z 1) x ∈ cond5 p z 1 := by
  simp only [cond5, mem_ofPred_eq, EvPar.kA, EvPar.withK, ite_true] at h ⊢
  rw [dirInner_shift_one]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hx]
  have : x * |dirSelf z| ≤ R * |dirSelf z| := mul_le_mul_of_nonneg_right hxR (abs_nonneg _)
  linarith

theorem cond5_shift_ge_two {j : ℕ} (hj : 2 ≤ j) (h : f ∈ cond5 p.withK z j) :
    shiftBy f (phiZJ z 1) x ∈ cond5 p z j := by
  have hz : ∫ y, cmTest (phiZJ z j) y * shiftFun z x y = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    simp only [Pi.zero_apply]
    by_cases hy : cmTest (phiZJ z j) y = 0
    · rw [hy, zero_mul]
    · have hy1 : y ∈ tsupport (cmTest (phiZJ z j) : ℂ → ℝ) := subset_tsupport _ (by simpa using hy)
      have h2 := tsupport_phiZJ_subset z j (GM.tsupport_cmTest_subset_m2m4 _ hy1)
      have hε : epsJ j ≤ epsJ 2 := epsJ_strictAnti.antitone hj
      have h19 := epsJ_succ_mul_le 1
      have := epsJ_pos 2
      have h3 : ‖y - z‖ ≤ 3 * epsJ 1 / 2 := by
        have := h2.2
        have h4 : epsJ 2 ≤ epsJ 1 / 19 := by
          have := epsJ_succ_mul_le 1; linarith
        have := epsJ_pos 1
        linarith
      rw [shiftFun_eq_zero_of_le h3, mul_zero]
  simp only [cond5, mem_ofPred_eq] at h ⊢
  rw [shiftBy_eq, dirInner_addFun, hz, add_zero]
  have : p.kA j = p.withK.kA j := by
    have hj1 : j ≠ 1 := by omega
    simp [EvPar.kA, EvPar.withK, hj1]
  rw [this]; exact h

end LQGBallBdyDim
