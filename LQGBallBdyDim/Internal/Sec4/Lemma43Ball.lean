import LQGBallBdyDim.Internal.Sec4.Events
import LQGMetric.Field.CircleAvgAffine

/-!
# Condition 7 is measurable w.r.t. the field on the ball `B_{ε_{j-1}/3}(z)`

Gwynne, arXiv:1909.08588, Lemma 4.3 (`source/paper.txt` L1441-L1457), condition 7 only.

`cond7Ev c7 z j` is the event that the rescaled field `h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)` restricted to `B_{1/3}(0)`
lies in the measurable set `c7`.  For *every* measurable `c7` this event is measurable w.r.t.
`ballSigma z j = σ((f - f_{ε_{j-1}}(z))|_{B_{ε_{j-1}/3}(z)})` (`measurableSet_cond7Ev_ballSigma`).  The
*annulus* statement of the paper (`σ(... |_{A_{ε_j,ε_{j-1}/3}(z)})`) is Lemma 4.4 and needs `c7` to be the
Radon-Nikodym good set, which is not proved here.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

/-- `σ((f - f_{ε_{j-1}}(z))|_{B_{ε_{j-1}/3}(z)})` -/
def ballSigma (z : ℂ) (j : ℕ) : MeasurableSpace DistC :=
  MeasurableSpace.comap (fun f : DistC => restrictTo (ballO z (epsJ (j - 1) / 3))
    (centerAt (epsJ (j - 1)) z f)) inferInstance

theorem ballSigma_le (z : ℂ) (j : ℕ) : ballSigma z j ≤ (inferInstance : MeasurableSpace DistC) :=
  ((measurable_restrictTo _).comp (measurable_centerAt _ z)).comap_le

theorem tsupport_pull_subset {r : ℝ} (hr : 0 < r) (z : ℂ) (φ : TestC)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ ball (0 : ℂ) (1 / 3)) :
    tsupport (testAffinePull r z φ : ℂ → ℝ) ⊆ ball z (r / 3) := by
  have hc : IsClosed {x : ℂ | (x - z) / r ∈ tsupport (φ : ℂ → ℝ)} :=
    (isClosed_tsupport _).preimage (by fun_prop)
  have h1 : tsupport (testAffinePull r z φ : ℂ → ℝ) ⊆ {x : ℂ | (x - z) / r ∈ tsupport (φ : ℂ → ℝ)} := by
    refine closure_minimal (fun x hx => ?_) hc
    have hx' : (φ : ℂ → ℝ) ((x - z) / r) ≠ 0 := by
      rwa [← testAffinePull_apply r z hr.ne' φ x]
    exact subset_tsupport _ hx'
  intro x hx
  have := hφ (h1 hx)
  rw [mem_ball_zero_iff] at this
  rw [mem_ball_iff_norm]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_iff₀ hr] at this
  linarith

theorem measurableSet_cond7Ev_ballSigma {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc : MeasurableSet c7)
    (z : ℂ) (j : ℕ) : MeasurableSet[ballSigma z j] (cond7Ev c7 z j) := by
  set r := epsJ (j - 1) with hrdef
  have hr : 0 < r := epsJ_pos _
  have hm : Measurable[ballSigma z j] fun f : DistC =>
      restrictTo (ballO 0 (1 / 3)) (rescaledField r z f) := by
    refine (@measurable_distOn_iff _ DistC (ballSigma z j) _).2 ?_
    intro φ
    set φt : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := ballO 0 (1 / 3)) (Ω₂ := ⊤) φ with hφt
    set χ : TestC := testAffinePull r z φt with hχ
    have hsupp : tsupport (χ : ℂ → ℝ) ⊆ (ballO z (r / 3) : Set ℂ) :=
      tsupport_pull_subset hr z φt (by
        have e : (φt : ℂ → ℝ) = φ := by funext x; simp [hφt, TestFunction.monoCLM_apply]
        rw [e]; exact φ.tsupport_subset)
    let ψ : TestOn (ballO z (r / 3)) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hsupp⟩
    have key : ∀ f : DistC, restrictTo (ballO 0 (1 / 3)) (rescaledField r z f) φ =
        (r ^ 2)⁻¹ * (restrictTo (ballO z (r / 3)) (centerAt r z f)) ψ := by
      intro f
      have hint : ∫ x, χ x = r ^ 2 * ∫ x, φt x := by
        have h1 := LQGMetric.CircleAvg.integral_affTest hr z φt
        have h2 : ∀ y, LQGMetric.CircleAvg.affTest r z φt y = (r ^ 2)⁻¹ * χ y := by
          intro y
          rw [LQGMetric.CircleAvg.affTest_apply hr, hχ, testAffinePull_apply r z hr.ne']
        simp_rw [h2] at h1
        rw [integral_const_mul] at h1
        field_simp at h1 ⊢
        linarith
      have hψ : (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := ballO z (r / 3)) (Ω₂ := ⊤) ψ) = χ := by
        ext x; simp [TestFunction.monoCLM_apply, ψ]
      show (rescaledField r z f) φt = (r ^ 2)⁻¹ * (centerAt r z f)
        (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := ballO z (r / 3)) (Ω₂ := ⊤) ψ)
      rw [hψ, centerAt_apply, rescaledField, GFFInv.addConst_apply, GFFInv.affineComp_apply, hint]
      have : (r ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [key]
    exact (((measurable_distOn_apply ψ).comp (comap_measurable (fun f : DistC =>
      restrictTo (ballO z (epsJ (j - 1) / 3)) (centerAt (epsJ (j - 1)) z f)))).const_mul _)
  exact hm hc

theorem aeEventIn_cond7_ball {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc : MeasurableSet c7) (z : ℂ) (j : ℕ) :
    Blueprint.AEEventIn P (MeasurableSpace.comap h (ballSigma z j)) (h ⁻¹' cond7Ev c7 z j) :=
  have hm : MeasurableSet[MeasurableSpace.comap h (ballSigma z j)] (h ⁻¹' cond7Ev c7 z j) :=
    ⟨_, measurableSet_cond7Ev_ballSigma hc z j, rfl⟩
  ⟨h ⁻¹' cond7Ev c7 z j, hm, Filter.EventuallyEq.rfl⟩

end LQGBallBdyDim
