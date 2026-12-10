import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48OutBase
import LQGBallBdyDim.Internal.Sec6.Trace.Cond7TLocal
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Indep

/-!
# Proposition 4.8: the outer events are a.s. events of the outer field of the rescaled field

Gwynne, arXiv:1909.08588, proof of Proposition 4.8.  `E^{out}_{z,j}` is a.s. an event of
`σ(h̃|_{ℂ ∖ cl B_{1/3}(0)})`, `h̃ = h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)`.  Item e (`H^{out} ∩ H^{in}`) is kept as an
explicit named hypothesis (locality of `H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}`, Lemma 4.6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem restrictTo_addConst_neg_self {U : TopologicalSpace.Opens ℂ} (G : DistC) (x : ℝ) (φ : TestOn U) :
    restrictTo U (addConst G (-(x - x))) φ = restrictTo U G φ := by
  show (addConst G (-(x - x))) (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ) = _
  rw [GFFInv.addConst_apply]; simp; rfl

omit [MeasurableSpace Ω] in
/-- exact inclusion `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_{j-1}/3,ε_{j-1}}(z)}) ⊆ σ(h̃|_{|w|>1/3})` -/
theorem outSig_le_outer (z : ℂ) (j : ℕ) :
    outSig h z j ≤ outerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (1 / 3) := by
  have hR := epsJ_pos (j - 1)
  have hU : ∀ w ∈ (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1)) : Set ℂ),
      (w - z) / (epsJ (j - 1) : ℂ) ∈ (outerOpen (1 / 3) : Set ℂ) := by
    intro w hw
    have h1 : epsJ (j - 1) / 3 < ‖w - z‖ := hw.1
    show (w - z) / (epsJ (j - 1) : ℂ) ∈ (closedBall (0 : ℂ) (1 / 3))ᶜ
    rw [mem_compl_iff, mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, not_le, lt_div_iff₀ hR]
    linarith
  suffices hm : Measurable[outerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (1 / 3)]
      fun ω => restrictTo (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1))) (centerAt (epsJ (j - 1)) z (h ω))
    from hm.comap_le
  refine (@measurable_distOn_iff (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1))) Ω
    (outerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (1 / 3)) _).2 fun ψ => ?_
  have hm0 : Measurable[outerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (1 / 3)]
      fun ω => (epsJ (j - 1)) ^ 2 * restrictTo (outerOpen (1 / 3)) (rescaledField (epsJ (j - 1)) z (h ω))
        (unitTestG hR z hU ψ) :=
    ((measurable_distOn_apply (unitTestG hR z hU ψ)).comp (comap_measurable _)).const_mul _
  have heq : (fun ω => restrictTo (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1)))
      (centerAt (epsJ (j - 1)) z (h ω)) ψ) = fun ω => (epsJ (j - 1)) ^ 2 *
        restrictTo (outerOpen (1 / 3)) (rescaledField (epsJ (j - 1)) z (h ω)) (unitTestG hR z hU ψ) := by
    funext ω
    rw [centerAt_pair_gen hR z hU ψ (epsJ (j - 1)) (h ω), restrictTo_addConst_neg_self]
  rw [heq]; exact hm0

/-- locality of the trace-type condition 7 in the outer field of the rescaled field -/
theorem aeEventIn_cond7Ev_outer (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ)
    {S : Set (ℕ × Bool → ℝ)} (hS : MeasurableSet S) :
    AEEventIn P (outerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (1 / 3))
      (h ⁻¹' cond7Ev (Trace.traceIn (1 / 3) ⁻¹' S) z j) := by
  have hr : 0 < epsJ (j - 1) := epsJ_pos _
  have hX := isWholePlaneGFF_rescaledField hh hr z
  obtain ⟨F, hFm, hFe⟩ := Trace.aeEventIn_trace_annulus hX (a := 1 / 3) (b := 1) (by norm_num)
    (by norm_num) ⟨le_rfl, by norm_num⟩ hS
  refine ⟨F, ?_, hFe⟩
  refine (GM.fieldSigma_mono _ ?_) _ hFm
  intro w hw
  have h1 : 1 / 3 < ‖w‖ := by simpa using hw.1
  show w ∈ (closedBall (0 : ℂ) (1 / 3))ᶜ
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
  exact h1

/-- **outer events**: `E^{out}_{z,j}` is a.s. an event of the outer field of the rescaled field, given the
locality (Lemma 4.6) of `H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}` in `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_{j-1}/3,ε_{j-1}}(z)})`
and `c7` of trace type. -/
theorem aeEventIn_outer_events (p : EvPar) (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (z : ℂ)
    (j : ℕ) {S : Set (ℕ × Bool → ℝ)} (hS : MeasurableSet S)
    (hHH : AEEventIn P (outSig h z j) (h ⁻¹' (Hout p z (j - 1) ∩ Hin p z (j - 1)))) :
    AEEventIn P (outerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (1 / 3))
      (h ⁻¹' Eout p μ (Trace.traceIn (1 / 3) ⁻¹' S) z j) := by
  have key : ∀ {E : Set DistC}, AEEventIn P (outSig h z j) (h ⁻¹' E) →
      AEEventIn P (outerFieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (1 / 3))
        (h ⁻¹' E) := fun hE => aeEventIn_mono (outSig_le_outer z j) hE
  have c7 := aeEventIn_cond7Ev_outer hh z j hS
  have cB := key (aeEventIn_EoutB_out p hh z j)
  have c9 := key (aeEventIn_cond9In_out p hh z j)
  have cD := key (aeEventIn_EoutD_out p hh μ z j)
  have cH := key hHH
  simp only [Eout, preimage_inter]
  exact aeEventIn_inter_gen (aeEventIn_inter_gen (aeEventIn_inter_gen
    (aeEventIn_inter_gen c7 cB) c9) cD) (by simpa [preimage_inter] using cH)

end LQGBallBdyDim
