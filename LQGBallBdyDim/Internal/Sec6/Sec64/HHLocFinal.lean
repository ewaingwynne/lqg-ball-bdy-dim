import LQGBallBdyDim.Internal.Sec6.Sec64.HHLocal
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Main

/-!
# `Prop48HHLoc` is proved (Lemma 4.6)

Gwynne, arXiv:1909.08588, Lemma 4.6: `H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}` is a.s. an event of
`σ((h - h_{ε_{j-1}}(z))|_{A_{ε_{j-1}/3,ε_{j-1}}(z)})`.  The four conjuncts (two internal-diameter bounds, two
families of circle-average bounds on rational radii) are handled by `aeEventIn_diam_centered` and
`aeEventIn_forall_mem_abs_le` of `HHLocal.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

/-- **Lemma 4.6** (`Prop48HHLoc`) for every strong LQG metric. -/
theorem prop48_hhloc {γ : ℝ} {Dm : DistC → ContMetric} (hD : IsStrongLQGMetric γ Dm) :
    Prop48HHLoc γ Dm := by
  intro ps hγ hDm Ω _ P _ h hn z j hj
  have hh := hn.1
  have hD' : IsStrongLQGMetric ps.γ ps.D := by rw [hγ, hDm]; exact hD
  have he : 0 < epsJ (j - 1) := epsJ_pos _
  have he3 : 0 < epsJ (j - 1) / 3 := by positivity
  have hne : ∀ {a b : ℝ}, a < b → 0 ≤ a → ((annulus z a b : TopologicalSpace.Opens ℂ) : Set ℂ).Nonempty :=
    fun hab ha => Trace.nonempty_annulus hab ha
  -- diameter conjunct of `H^{out}`
  have A1 : AEEventIn P (hhSig h z (epsJ (j - 1)))
      {ω | Blueprint.internalDiam (ps.D (fieldOut z (j - 1) (h ω)))
        (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2) : Set ℂ)
        (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2) : Set ℂ) ≤
          ENNReal.ofReal (ps.A * epsJ (j - 1) ^ (xiGamma ps.γ * Q ps.γ))} := by
    obtain ⟨G, hG, hae⟩ := exists_measurable_harmOutExt hh z he (epsJ (j - 1) / 2)
    exact aeEventIn_diam_centered hD' hh z (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2))
      (fun w hw => ⟨hw.1, by have := hw.2; linarith⟩) (hne (by linarith) he3.le)
      ((measurable_harmOutExt z _ _ _).comp hh.measurable) hG hae _
  -- diameter conjunct of `H^{in}`
  have A2 : AEEventIn P (hhSig h z (epsJ (j - 1)))
      {ω | Blueprint.internalDiam (ps.D (fieldIn z (j - 1) (h ω)))
        (annulus z (epsJ (j - 1) / 2) (epsJ (j - 1)) : Set ℂ)
        (annulus z (epsJ (j - 1) / 2) (epsJ (j - 1)) : Set ℂ) ≤
          ENNReal.ofReal (ps.A * epsJ (j - 1) ^ (xiGamma ps.γ * Q ps.γ))} := by
    obtain ⟨G, hG, hae⟩ := exists_measurable_harmInExt hh z he (epsJ (j - 1) / 2)
    exact aeEventIn_diam_centered hD' hh z (annulus z (epsJ (j - 1) / 2) (epsJ (j - 1)))
      (fun w hw => ⟨by have := hw.1; linarith, hw.2⟩) (hne (by linarith) (by linarith))
      ((measurable_harmInExt z _ _ _).comp hh.measurable) hG hae _
  -- circle conjunct of `H^{out}`
  have B1 : AEEventIn P (hhSig h z (epsJ (j - 1)))
      {ω | ∀ r ∈ ratRadii (epsJ (j - 1) / 3) (epsJ (j - 1) / 2),
        |circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z| ≤ ps.A} :=
    aeEventIn_forall_mem_abs_le (hhSig h z (epsJ (j - 1))) (countable_ratRadii _ _)
      (fun r ω => circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z) ps.A fun r hr =>
      exists_measurable_avgdiff hh z he ⟨hr.1, by linarith [hr.2.1]⟩
  -- circle conjunct of `H^{in}`
  have B2 : AEEventIn P (hhSig h z (epsJ (j - 1)))
      {ω | ∀ r ∈ ratRadii (epsJ (j - 1) / 2) (epsJ (j - 1)),
        |circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z -
          (circleAvg (h ω) (epsJ (j - 1) / 3) z - circleAvg (h ω) (epsJ (j - 1)) z) *
            (Real.log (epsJ (j - 1) / r) / Real.log 3)| ≤ ps.A} := by
    refine aeEventIn_forall_mem_abs_le (hhSig h z (epsJ (j - 1))) (countable_ratRadii _ _)
      (fun r ω => circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z -
        (circleAvg (h ω) (epsJ (j - 1) / 3) z - circleAvg (h ω) (epsJ (j - 1)) z) *
          (Real.log (epsJ (j - 1) / r) / Real.log 3)) ps.A fun r hr => ?_
    obtain ⟨F1, hF1, e1⟩ := exists_measurable_avgdiff hh z he (r := r) ⟨by linarith [hr.1], hr.2.1⟩
    obtain ⟨F2, hF2, e2⟩ := exists_measurable_avgdiff hh z he (r := epsJ (j - 1) / 3) ⟨le_rfl, by linarith⟩
    refine ⟨fun ω => F1 ω - F2 ω * (Real.log (epsJ (j - 1) / r) / Real.log 3), hF1.sub (hF2.mul_const _), ?_⟩
    filter_upwards [e1, e2] with ω a1 a2
    simp only [a1, a2]
  show AEEventIn P (hhSig h z (epsJ (j - 1))) (h ⁻¹' (Hout ps z (j - 1) ∩ Hin ps z (j - 1)))
  unfold Hout Hin
  simp only [Set.preimage_inter]
  exact aeEventIn_inter_gen' _ (aeEventIn_inter_gen' _ A1 B1) (aeEventIn_inter_gen' _ A2 B2)

end LQGBallBdyDim
