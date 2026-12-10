import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48InD
import LQGBallBdyDim.Internal.Sec4.Sec42.BallSigma
import LQGBallBdyDim.Internal.Sec6.Lemma67
import LQGBallBdyDim.Internal.Sec6.Lemma63Version

/-!
# Proposition 4.8: transport between the `z`-coordinates and the rescaled field

Gwynne, arXiv:1909.08588, proof of Proposition 4.8.  For `g = h(R·+z) - h_R(z)`, the pairing of the centred
field `h - h_c(z)` with a test function `ψ` on `U` equals `R²` times the pairing of
`g - (h_c(z) - h_R(z))` with the rescaled test function on `U'' ⊇ (U - z)/R`.  Consequently
`inSig h z j ≤ aeSigma (innerFieldSigma g (6ε_j/R))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric LQGMetric.CircleAvg
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

/-- the rescaled test function `φ(y) = ψ(r y + z)` -/
def unitTestG {r : ℝ} (hr : 0 < r) (z : ℂ) {U U'' : TopologicalSpace.Opens ℂ}
    (hU : ∀ w ∈ (U : Set ℂ), (w - z) / (r : ℂ) ∈ (U'' : Set ℂ)) (ψ : TestOn U) : TestOn U'' :=
  let ψC : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) ψ
  let φC : TestC := testAffinePull (1 / r) (-(z / (r : ℂ))) ψC
  ⟨φC, φC.contDiff, φC.hasCompactSupport, by
    have hc : IsClosed {x : ℂ | (x - (-(z / (r : ℂ)))) / ((1 / r : ℝ) : ℂ) ∈ tsupport (ψC : ℂ → ℝ)} :=
      (isClosed_tsupport _).preimage (by fun_prop)
    have h1 : tsupport (φC : ℂ → ℝ) ⊆
        {x : ℂ | (x - (-(z / (r : ℂ)))) / ((1 / r : ℝ) : ℂ) ∈ tsupport (ψC : ℂ → ℝ)} := by
      refine closure_minimal (fun x hx => ?_) hc
      have hx' : (ψC : ℂ → ℝ) ((x - (-(z / (r : ℂ)))) / ((1 / r : ℝ) : ℂ)) ≠ 0 := by
        rwa [← testAffinePull_apply (1 / r) (-(z / (r : ℂ))) (one_div_pos.2 hr).ne' ψC x]
      exact subset_tsupport _ hx'
    intro x hx
    have hxs := h1 hx
    have hψ : tsupport (ψC : ℂ → ℝ) ⊆ (U : Set ℂ) := by
      have e : (ψC : ℂ → ℝ) = ψ := by funext x; simp [ψC, TestFunction.monoCLM_apply]
      rw [e]; exact ψ.tsupport_subset
    have := hψ hxs
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e2 : (x - (-(z / (r : ℂ)))) / ((1 / r : ℝ) : ℂ) = (r : ℂ) * x + z := by
      push_cast; field_simp; ring
    rw [e2] at this
    have := hU _ this
    have e3 : ((r : ℂ) * x + z - z) / (r : ℂ) = x := by field_simp; ring
    rwa [e3] at this⟩

theorem unitTestG_coe {r : ℝ} (hr : 0 < r) (z : ℂ) {U U'' : TopologicalSpace.Opens ℂ}
    (hU : ∀ w ∈ (U : Set ℂ), (w - z) / (r : ℂ) ∈ (U'' : Set ℂ)) (ψ : TestOn U) (x : ℂ) :
    (unitTestG hr z hU ψ : ℂ → ℝ) x = ψ ((r : ℂ) * x + z) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  show testAffinePull (1 / r) (-(z / (r : ℂ))) _ x = _
  rw [testAffinePull_apply _ _ (one_div_pos.2 hr).ne']
  have e2 : (x - (-(z / (r : ℂ)))) / ((1 / r : ℝ) : ℂ) = (r : ℂ) * x + z := by
    push_cast; field_simp; ring
  rw [e2]
  simp [TestFunction.monoCLM_apply]

/-- the pairing of the field centred at `c` with `ψ`, in terms of the rescaled field -/
theorem centerAt_pair_gen {r : ℝ} (hr : 0 < r) (z : ℂ) {U U'' : TopologicalSpace.Opens ℂ}
    (hU : ∀ w ∈ (U : Set ℂ), (w - z) / (r : ℂ) ∈ (U'' : Set ℂ)) (ψ : TestOn U) (c : ℝ) (f : DistC) :
    restrictTo U (centerAt c z f) ψ =
      r ^ 2 * restrictTo U'' (addConst (rescaledField r z f) (-(circleAvg f c z - circleAvg f r z)))
        (unitTestG hr z hU ψ) := by
  set ψC : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) ψ with hψC
  set φC : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U'') (Ω₂ := ⊤)
    (unitTestG hr z hU ψ) with hφC
  have hφ : (φC : ℂ → ℝ) = (unitTestG hr z hU ψ : ℂ → ℝ) := by
    funext x; simp [hφC, TestFunction.monoCLM_apply]
  have hpull : testAffinePull r z φC = ψC := by
    ext x
    rw [testAffinePull_apply r z hr.ne' φC x, hφ, unitTestG_coe hr z hU ψ]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have : (r : ℂ) * ((x - z) / r) + z = x := by field_simp; ring
    rw [this]
    simp [hψC, TestFunction.monoCLM_apply]
  have hint : ∫ x, ψC x = r ^ 2 * ∫ x, φC x := by
    have h1 := LQGMetric.CircleAvg.integral_affTest hr z φC
    have h2 : ∀ y, LQGMetric.CircleAvg.affTest r z φC y = (r ^ 2)⁻¹ * ψC y := by
      intro y
      rw [LQGMetric.CircleAvg.affTest_apply hr, ← hpull, testAffinePull_apply r z hr.ne']
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    have : (r ^ 2) ≠ 0 := by positivity
    field_simp at h1 ⊢
    linarith
  show centerAt c z f ψC = r ^ 2 * (addConst (rescaledField r z f) (-(circleAvg f c z - circleAvg f r z))) φC
  rw [centerAt_apply, GFFInv.addConst_apply, rescaledField, GFFInv.addConst_apply,
    GFFInv.affineComp_apply, hpull, hint]
  have : (r ^ 2) ≠ 0 := by positivity
  field_simp
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- a.s. the circle average of the rescaled field -/
theorem ae_circleAvg_rescaled {R : ℝ} (hh : IsWholePlaneGFF h P) (hR : 0 < R) (z : ℂ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, circleAvg (rescaledField R z (h ω)) ρ 0 =
      circleAvg (h ω) (R * ρ) z - circleAvg (h ω) R z := by
  filter_upwards [CircleAvg.ae_circleAvg_addConst (hh.affineComp hR z) 0 hρ,
    ae_circleAvg_affineComp_zero hh hR z hρ] with ω h1 h2
  show circleAvg (addConst (affineComp R z (h ω)) (-circleAvg (h ω) R z)) ρ 0 = _
  rw [h1, h2]; ring

/-- **transport**: the field on `A_{ε_j,6ε_j}(z)` centred at `6ε_j` is a.s. determined by the inner field of
the rescaled field -/
theorem inSig_le_aeSigma_inner (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {R : ℝ} (hR : 0 < R) :
    inSig h z j ≤ aeSigma P (innerFieldSigma (fun ω => rescaledField R z (h ω)) (6 * epsJ j / R)) := by
  have hεj := epsJ_pos j
  have hU : ∀ w ∈ (inV z j : Set ℂ), (w - z) / (R : ℂ) ∈ (ballOpen (6 * epsJ j / R) : Set ℂ) := by
    intro w hw
    have h2 : ‖w - z‖ < 6 * epsJ j := hw.2
    show (w - z) / (R : ℂ) ∈ ball (0 : ℂ) (6 * epsJ j / R)
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact div_lt_div_of_pos_right h2 hR
  have hρ : 0 < 6 * epsJ j / R := by positivity
  suffices hm : Measurable[aeSigma P
      (innerFieldSigma (fun ω => rescaledField R z (h ω)) (6 * epsJ j / R))]
      fun ω => restrictTo (inV z j) (centerAt (6 * epsJ j) z (h ω)) from hm.comap_le
  refine (@measurable_distOn_iff (inV z j) Ω
    (aeSigma P (innerFieldSigma (fun ω => rescaledField R z (h ω)) (6 * epsJ j / R))) _).2
    fun ψ => ?_
  set φ := unitTestG hR z hU ψ
  have hm0 : Measurable[innerFieldSigma (fun ω => rescaledField R z (h ω)) (6 * epsJ j / R)]
      fun ω => R ^ 2 * restrictTo (ballOpen (6 * epsJ j / R))
        (addConst (rescaledField R z (h ω)) (-circleAvg (rescaledField R z (h ω)) (6 * epsJ j / R) 0)) φ :=
    ((measurable_distOn_apply φ).comp (comap_measurable _)).const_mul _
  refine measurable_aeSigma_of_ae_eq (measurable_aeSigma hm0 Filter.EventuallyEq.rfl) ?_
  filter_upwards [ae_circleAvg_rescaled hh hR z hρ] with ω hω
  rw [centerAt_pair_gen hR z hU ψ (6 * epsJ j) (h ω), hω]
  have : R * (6 * epsJ j / R) = 6 * epsJ j := by field_simp
  rw [this]

end LQGBallBdyDim
