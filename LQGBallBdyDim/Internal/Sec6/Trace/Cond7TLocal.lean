import LQGBallBdyDim.Internal.Sec6.Trace.Cond7T
import LQGBallBdyDim.Internal.Sec4.Events
import LQGMetric.Field.CircleAvgAffine

/-!
# Locality of the trace-determined condition 7 at scale `(z, ε_{j-1})`

Gwynne, arXiv:1909.08588, Lemma 4.3 (condition 7 part, `source/paper.txt` L1441-L1457, via Lemma 4.4)
and (6.25).  For a measurable set `S` of traces, the event `cond7Ev (traceIn (1/3) ⁻¹' S) z j`
(in particular with `S = RN.goodSet lo hi L`, i.e. `c7 = cond7T lo hi L`) is a.s. equal to an event of

* `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j, ε_{j-1}/3}(z)})` (`annSigma z j`; inner collar, the hypothesis `h7` of
  `lemma_4_3_of_cond7`): `aeEventIn_cond7Ev_trace`;
* `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_{j-1} a, ε_{j-1} b}(z)})` for every `0 < a ≤ 1/3 ≤ b`, `a < b` (outer collars
  `a = 1/3`, the form of (6.25)): `aeEventIn_cond7Ev_trace_annulus`.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open LQGMetric.Blueprint (ballO annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

namespace Trace

theorem tsupport_pull_subset_annulus {r : ℝ} (hr : 0 < r) (z : ℂ) {a b : ℝ} (φ : TestC)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ ((annulus 0 a b : TopologicalSpace.Opens ℂ) : Set ℂ)) :
    tsupport (testAffinePull r z φ : ℂ → ℝ) ⊆
      ((annulus z (r * a) (r * b) : TopologicalSpace.Opens ℂ) : Set ℂ) := by
  have hc : IsClosed {x : ℂ | (x - z) / r ∈ tsupport (φ : ℂ → ℝ)} :=
    (isClosed_tsupport _).preimage (by fun_prop)
  have h1 : tsupport (testAffinePull r z φ : ℂ → ℝ) ⊆ {x : ℂ | (x - z) / r ∈ tsupport (φ : ℂ → ℝ)} := by
    refine closure_minimal (fun x hx => ?_) hc
    have hx' : (φ : ℂ → ℝ) ((x - z) / r) ≠ 0 := by
      rwa [← testAffinePull_apply r z hr.ne' φ x]
    exact subset_tsupport _ hx'
  intro x hx
  have h2 : a < ‖(x - z) / (r : ℂ) - 0‖ ∧ ‖(x - z) / (r : ℂ) - 0‖ < b := hφ (h1 hx)
  rw [sub_zero, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h2
  show r * a < ‖x - z‖ ∧ ‖x - z‖ < r * b
  constructor
  · have := (lt_div_iff₀ hr).1 h2.1
    linarith
  · have := (div_lt_iff₀ hr).1 h2.2
    linarith

/-- `σ((f - f_r(z))|_{A_{ra, rb}(z)})` -/
def rescAnnSigma (r : ℝ) (z : ℂ) (a b : ℝ) : MeasurableSpace DistC :=
  MeasurableSpace.comap (fun f : DistC => restrictTo (annulus z (r * a) (r * b)) (centerAt r z f))
    inferInstance

/-- the rescaled field on `A_{a,b}(0)` is a function of `(f - f_r(z))|_{A_{ra,rb}(z)}` -/
theorem measurable_rescaled_annulus {r : ℝ} (hr : 0 < r) (z : ℂ) (a b : ℝ) :
    Measurable[rescAnnSigma r z a b] fun f : DistC =>
      restrictTo (annulus 0 a b) (rescaledField r z f) := by
  refine (@measurable_distOn_iff _ DistC (rescAnnSigma r z a b) _).2 ?_
  intro φ
  set φt : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := annulus 0 a b) (Ω₂ := ⊤) φ
    with hφt
  set χ : TestC := testAffinePull r z φt with hχ
  have hsupp : tsupport (χ : ℂ → ℝ) ⊆
      ((annulus z (r * a) (r * b) : TopologicalSpace.Opens ℂ) : Set ℂ) :=
    tsupport_pull_subset_annulus hr z φt (by
      have e : (φt : ℂ → ℝ) = φ := by funext x; simp [hφt, TestFunction.monoCLM_apply]
      rw [e]; exact φ.tsupport_subset)
  let ψ : TestOn (annulus z (r * a) (r * b)) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hsupp⟩
  have key : ∀ f : DistC, restrictTo (annulus 0 a b) (rescaledField r z f) φ =
      (r ^ 2)⁻¹ * (restrictTo (annulus z (r * a) (r * b)) (centerAt r z f)) ψ := by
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
    have hψ : (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := annulus z (r * a) (r * b))
        (Ω₂ := ⊤) ψ) = χ := by
      ext x; simp [TestFunction.monoCLM_apply, ψ]
    show (rescaledField r z f) φt = (r ^ 2)⁻¹ * (centerAt r z f)
      (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := annulus z (r * a) (r * b)) (Ω₂ := ⊤) ψ)
    rw [hψ, centerAt_apply, rescaledField, GFFInv.addConst_apply, GFFInv.affineComp_apply, hint]
    have : (r ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [key]
  exact (((measurable_distOn_apply ψ).comp (comap_measurable (fun f : DistC =>
    restrictTo (annulus z (r * a) (r * b)) (centerAt r z f)))).const_mul _)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- **Locality of trace-determined condition 7** at scale `(z, ε_{j-1})`, general annulus. -/
theorem aeEventIn_cond7Ev_trace_annulus (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (h3 : (1 / 3 : ℝ) ∈ Icc a b) {S : Set (ℕ × Bool → ℝ)}
    (hS : MeasurableSet S) :
    AEEventIn P (MeasurableSpace.comap h (rescAnnSigma (epsJ (j - 1)) z a b))
      (h ⁻¹' cond7Ev (traceIn (1 / 3) ⁻¹' S) z j) := by
  have hr : 0 < epsJ (j - 1) := epsJ_pos _
  have hX := isWholePlaneGFF_rescaledField hh hr z
  obtain ⟨F, hFm, hFe⟩ := aeEventIn_trace_annulus hX ha hab h3 hS
  refine ⟨F, ?_, hFe⟩
  have hle : fieldSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) (annulus 0 a b) ≤
      MeasurableSpace.comap h (rescAnnSigma (epsJ (j - 1)) z a b) := by
    unfold fieldSigma
    rw [show (fun ω => restrictTo (annulus 0 a b) (rescaledField (epsJ (j - 1)) z (h ω))) =
      (fun f : DistC => restrictTo (annulus 0 a b) (rescaledField (epsJ (j - 1)) z f)) ∘ h from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_rescaled_annulus hr z a b).comap_le
  exact hle _ hFm

/-- **Lemma 4.3, condition 7** (the hypothesis `h7` of `lemma_4_3_of_cond7`) for trace-determined
`c7 = traceIn (1/3) ⁻¹' S`. -/
theorem aeEventIn_cond7Ev_trace (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j)
    {S : Set (ℕ × Bool → ℝ)} (hS : MeasurableSet S) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j))
      (h ⁻¹' cond7Ev (traceIn (1 / 3) ⁻¹' S) z j) := by
  have hr : 0 < epsJ (j - 1) := epsJ_pos _
  have hlt : epsJ j < epsJ (j - 1) / 3 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := epsJ_succ_mul_le i
    simp only [Nat.add_sub_cancel]
    linarith [epsJ_pos (i + 1)]
  have ha : 0 < epsJ j / epsJ (j - 1) := div_pos (epsJ_pos _) hr
  have hab : epsJ j / epsJ (j - 1) < 1 / 3 := by
    rw [div_lt_iff₀ hr]; linarith
  have key := aeEventIn_cond7Ev_trace_annulus hh z j ha hab ⟨hab.le, le_rfl⟩ hS
  have e : rescAnnSigma (epsJ (j - 1)) z (epsJ j / epsJ (j - 1)) (1 / 3) = annSigma z j := by
    unfold rescAnnSigma annSigma
    have e1 : epsJ (j - 1) * (epsJ j / epsJ (j - 1)) = epsJ j := by field_simp
    have e2 : epsJ (j - 1) * (1 / 3) = epsJ (j - 1) / 3 := by ring
    rw [e1, e2]
  rwa [e] at key

end Trace

end LQGBallBdyDim
