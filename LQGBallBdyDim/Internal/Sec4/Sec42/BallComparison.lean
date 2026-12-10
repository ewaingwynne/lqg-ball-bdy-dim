import LQGBallBdyDim.Internal.Sec6.Trace.ScaleComparison
import LQGBallBdyDim.Internal.Sec6.Trace.Canon7

/-!
# §4.2: the one-scale comparison in integrated form (core of Lemma 4.11)

Gwynne, arXiv:1909.08588, proof of Lemma 4.11 (`source/paper.txt` L1705-L1750), equations (4.16)-(4.17).

`ball_comparison` : for a normalized whole-plane GFF `h`, a ball `B_ε(z)` disjoint from `∂𝔻`, a measurable
`G' ⊆ c7can A L` of fields on `B_{1/3}(0)`, and an event `S` of `σ(h|_{ℂ∖B_ε(z)})` on which condition 8 holds
(`cond8At A z ε`, a.s.), with `Y = {rescaled field ∈ G'}`:
`L⁻¹ P[Y] P[S] ≤ P[S ∩ Y] ≤ L P[Y] P[S]`.
This is the integrated (a.s.-free) form of "`P[Y | h|_{ℂ∖B_ε(z)}] ≍ P[Y]` on `{cond 8}`" (the conditional
probabilities are recovered by letting `S` range over `σ(h|_{ℂ∖B_ε(z)})`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal
open LQGMetric
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- the preimage of `G'` under the rescaled field restricted to `B_{1/3}(0)` (the event "the rescaled field is in `G'`") -/
def rescPre (h : Ω → DistC) (ε : ℝ) (z : ℂ) (G' : Set (DistOn (ballO 0 (1 / 3)))) : Set Ω :=
  (fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) ⁻¹' G'

/-- **Integrated one-scale comparison (4.17)**. -/
theorem ball_comparison [IsProbabilityMeasure P] (A L : ℝ) (hh : IsNormalizedWPGFF h P) (z : ℂ)
    {ε : ℝ} (hε : 0 < ε) (hV : Disjoint ((ballO z ε : TopologicalSpace.Opens ℂ) : Set ℂ) (sphere (0 : ℂ) 1))
    {G' : Set (DistOn (ballO 0 (1 / 3)))} (hG' : MeasurableSet G') (hsub : G' ⊆ c7can A L)
    {S : Set Ω} (hS : MeasurableSet[outSig h z ε] S)
    (hS8 : ∀ᵐ ω ∂P, ω ∈ S → h ω ∈ cond8At A z ε) :
    ENNReal.ofReal L⁻¹ * P (rescPre h ε z G') * P S ≤ P (S ∩ rescPre h ε z G') ∧
      P (S ∩ rescPre h ε z G') ≤ ENNReal.ofReal L * P (rescPre h ε z G') * P S := by
  obtain ⟨hhar, hz, H⟩ := exists_markovDecomp P hh (ballO z ε) hV
  obtain ⟨a'', ha''m, hint, hbd⟩ := comparison_4_17_can_at A L hh z hε H hG' hsub
  have hSm : MeasurableSet S :=
    GM.fieldSigmaClosed_le_gm hh.1.measurable _ S hS
  have hmarg : (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) G' =
      P (rescPre h ε z G') := by
    have hmeas : Measurable fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω)) :=
      (measurable_restrictTo _).comp ((measurable_rescaledField ε z).comp hh.1.measurable)
    rw [Measure.map_apply hmeas hG']; rfl
  have hI : P (S ∩ rescPre h ε z G') = _ := hint S hS
  rw [hmarg] at hbd
  constructor
  · rw [hI]
    calc ENNReal.ofReal L⁻¹ * P (rescPre h ε z G') * P S
        = ∫⁻ _ in S, ENNReal.ofReal L⁻¹ * P (rescPre h ε z G') ∂P := by
          rw [setLIntegral_const]
      _ ≤ _ := by
          refine lintegral_mono_ae ?_
          have : ∀ᵐ ω ∂(P.restrict S), h ω ∈ cond8At A z ε :=
            (ae_restrict_iff' hSm).2 (by filter_upwards [hS8] with ω hω hωS using hω hωS)
          have hb' : ∀ᵐ ω ∂(P.restrict S), h ω ∈ cond8At A z ε → _ :=
            ae_restrict_of_ae hbd
          filter_upwards [this, hb'] with ω h1 h2 using (h2 h1).1
  · rw [hI]
    calc _ ≤ ∫⁻ _ in S, ENNReal.ofReal L * P (rescPre h ε z G') ∂P := by
          refine lintegral_mono_ae ?_
          have : ∀ᵐ ω ∂(P.restrict S), h ω ∈ cond8At A z ε :=
            (ae_restrict_iff' hSm).2 (by filter_upwards [hS8] with ω hω hωS using hω hωS)
          have hb' : ∀ᵐ ω ∂(P.restrict S), h ω ∈ cond8At A z ε → _ :=
            ae_restrict_of_ae hbd
          filter_upwards [this, hb'] with ω h1 h2 using (h2 h1).2
      _ = _ := by rw [setLIntegral_const]

end Trace

end LQGBallBdyDim
