import LQGBallBdyDim.Internal.Sec6.Sec64.DagPair
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Main
import LQGBallBdyDim.Internal.Sec4.Sec42.AeSigma

/-!
# §6.4: the lateral pairings of `h + latF` are `latSigma`-measurable

Let `R = ε_{j-1}`, `g = h(R·+z) - h_R(z)` the rescaled field and `V` an open set on which the clamp of `latF`
is the identity.  For a test function `ψ` supported in `V`, a.s.
`⟨h + latF, ψ⟩ = ⟨h, ψ - ψ̄⟩ = R² ⟨g, φ_ψ⟩` with `φ_ψ(y) = (ψ - ψ̄)(R y + z)` a test function with zero mean
on every circle about `0`.  Consequently the restriction `ω ↦ (h ω + latF ω)|_V` is measurable for the a.s.
completion of `latSigma g` (`measurable_restrict_aeSigma`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (annulus AEEventIn)

namespace LQGBallBdyDim

/-- the rescaled test function `y ↦ χ(R y + z)` -/
def resTest {R : ℝ} (_hR : 0 < R) (z : ℂ) (χ : TestC) : TestC :=
  testAffinePull (1 / R) (-(z / (R : ℂ))) χ

theorem resTest_apply {R : ℝ} (hR : 0 < R) (z : ℂ) (χ : TestC) (x : ℂ) :
    resTest hR z χ x = χ ((R : ℂ) * x + z) := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [resTest, testAffinePull_apply _ _ (one_div_pos.2 hR).ne']
  have e2 : (x - (-(z / (R : ℂ)))) / ((1 / R : ℝ) : ℂ) = (R : ℂ) * x + z := by
    push_cast; field_simp; ring
  rw [e2]

theorem testAffinePull_resTest {R : ℝ} (hR : 0 < R) (z : ℂ) (χ : TestC) :
    testAffinePull R z (resTest hR z χ) = χ := by
  ext x
  rw [testAffinePull_apply R z hR.ne', resTest_apply hR]
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have : (R : ℂ) * ((x - z) / R) + z = x := by field_simp; ring
  rw [this]

theorem integral_resTest {R : ℝ} (hR : 0 < R) (z : ℂ) (χ : TestC) :
    ∫ x, χ x = R ^ 2 * ∫ x, resTest hR z χ x := by
  have h1 := LQGMetric.CircleAvg.integral_affTest hR z (resTest hR z χ)
  have h2 : ∀ y, LQGMetric.CircleAvg.affTest R z (resTest hR z χ) y = (R ^ 2)⁻¹ * χ y := by
    intro y
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have e : (R : ℂ) * ((y - z) / R) + z = y := by field_simp; ring
    rw [LQGMetric.CircleAvg.affTest_apply hR, resTest_apply hR, e]
  simp_rw [h2] at h1
  rw [integral_const_mul] at h1
  have : (R ^ 2) ≠ 0 := by positivity
  field_simp at h1 ⊢
  linarith

/-- the pairing of `f` with a mean-zero `χ` in terms of the rescaled field -/
theorem pair_rescaled {R : ℝ} (hR : 0 < R) (z : ℂ) (χ : TestC) (hχ : ∫ x, χ x = 0) (f : DistC) :
    f χ = R ^ 2 * rescaledField R z f (resTest hR z χ) := by
  have hint := integral_resTest hR z χ
  have h0 : ∫ x, resTest hR z χ x = 0 := by
    have : (R ^ 2) ≠ 0 := by positivity
    rw [hχ] at hint
    exact (mul_eq_zero.1 hint.symm).resolve_left this
  rw [rescaledField, GFFInv.addConst_apply, GFFInv.affineComp_apply, testAffinePull_resTest hR, h0]
  have : (R ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- the rescaled lateral part has zero circle means about `0` -/
theorem circleAverage_resTest {R : ℝ} (hR : 0 < R) (z : ℂ) (χ : TestC)
    (hχ : ∀ ρ : ℝ, 0 < ρ → Real.circleAverage χ z ρ = 0) :
    ∀ ρ : ℝ, 0 < ρ → Real.circleAverage (resTest hR z χ) 0 ρ = 0 := by
  intro ρ hρ
  rw [← hχ (R * ρ) (mul_pos hR hρ), Real.circleAverage_def, Real.circleAverage_def]
  congr 2
  funext θ
  rw [resTest_apply hR]
  congr 1
  simp only [circleMap]
  push_cast
  ring

theorem integral_latPart_eq_zero (z : ℂ) (ψ : TestC) : ∫ x, latPart z ψ x = 0 := by
  have := integral_latPart_mul_radial z ψ (m := fun _ => (1 : ℝ)) continuous_const (fun _ => rfl)
  simpa using this

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- **lateral measurability of the shifted field on a good set `V`**: the restriction to `V` of `h + f'`,
`f' = latF` a.s., is measurable for the a.s. completion of `latSigma` of the rescaled field. -/
theorem measurable_restrict_aeSigma [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) {j : ℕ} {f' : Ω → C(ℂ, ℝ)}
    (hf' : f' =ᵐ[P] latF hH z j) (V : TopologicalSpace.Opens ℂ) {a b : ℝ}
    (hV : ∀ x ∈ (V : Set ℂ), a < ‖x - z‖ ∧ ‖x - z‖ < b) (ha : epsJ j ≤ a)
    (hb : b ≤ epsJ (j - 1) / 3) :
    Measurable[aeSigma P (latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)))]
      (fun ω => restrictTo V (addFun (h ω) (f' ω))) := by
  have hR : 0 < epsJ (j - 1) := epsJ_pos (j - 1)
  have hεj := epsJ_pos j
  refine (@measurable_distOn_iff V Ω
    (aeSigma P (latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)))) _).2 fun ψ => ?_
  set ψC : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := ⊤) ψ with hψC
  have hψx : ∀ x, ψC x ≠ 0 → x ∈ (V : Set ℂ) := by
    intro x hx
    have e : (ψC : ℂ → ℝ) = ψ := by funext x; simp [hψC, TestFunction.monoCLM_apply]
    rw [e] at hx
    exact ψ.tsupport_subset (subset_tsupport _ hx)
  set χ : TestC := latPart z ψC with hχ
  set φ : TestC := resTest hR z χ with hφ
  have hlat : ∀ ρ : ℝ, 0 < ρ → Real.circleAverage φ 0 ρ = 0 :=
    circleAverage_resTest hR z χ fun ρ hρ => circleAverage_latPart z ψC hρ.le
  have hm : Measurable[latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω))]
      fun ω => epsJ (j - 1) ^ 2 * rescaledField (epsJ (j - 1)) z (h ω) φ := by
    have h1 : Measurable[MeasurableSpace.comap
        (fun ω => rescaledField (epsJ (j - 1)) z (h ω) φ) inferInstance]
        fun ω => rescaledField (epsJ (j - 1)) z (h ω) φ := comap_measurable _
    have h2 : MeasurableSpace.comap (fun ω => rescaledField (epsJ (j - 1)) z (h ω) φ) inferInstance ≤
        latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) :=
      le_iSup (fun ι : LatIdx =>
        MeasurableSpace.comap (fun ω => rescaledField (epsJ (j - 1)) z (h ω) ι.1) inferInstance)
        ⟨φ, hlat⟩
    exact (h1.mono h2 le_rfl).const_mul _
  refine measurable_aeSigma_of_ae_eq (measurable_aeSigma hm Filter.EventuallyEq.rfl) ?_
  have hψ : ∀ x, ψC x ≠ 0 → a < ‖x - z‖ ∧ ‖x - z‖ < b := fun x hx => hV x (hψx x hx)
  filter_upwards [hf', ae_integral_clamp_eq hh hH z ψC hεj ha hb hψ] with ω h1 h2
  show (h ω + ofCont (f' ω)) ψC = _
  rw [add_apply, ofCont_apply, h1]
  have h3 : ∫ x, ψC x * (latF hH z j ω) x = -h ω (radAvg z ψC) := by
    rw [← h2]; rfl
  rw [h3, ← pair_rescaled hR z χ (integral_latPart_eq_zero z ψC)]
  show _ = h ω (ψC - radAvg z ψC)
  rw [map_sub]
  ring

end LQGBallBdyDim
