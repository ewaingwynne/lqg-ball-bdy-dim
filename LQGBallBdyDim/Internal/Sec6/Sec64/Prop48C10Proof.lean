import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Main
import LQGBallBdyDim.Internal.Sec6.Sec64.InclusionCond10Final

/-!
# `Prop48C10` is proved

Gwynne, arXiv:1909.08588, Lemmas 4.5/4.6 (Markov property).  `Prop48C10 γ Dm` is the statement
`cond10_ae` (`InclusionCond10Final.lean`) transported from the canonical space `(DistC, P.map h)` to
an arbitrary normalized whole-plane GFF `h`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory LQGMetric

namespace LQGBallBdyDim

/-- The law of a normalized whole-plane GFF is a normalized GFF law on the canonical space. -/
theorem isNormalizedWPGFF_id_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hn : IsNormalizedWPGFF h P) : IsNormalizedWPGFF id (P.map h) :=
  ⟨GM.isWholePlaneGFF_id_map hn.1, (ae_map_iff hn.1.measurable.aemeasurable
      (measurableSet_eq_fun (measurable_circleAvg_left 1 0) measurable_const)).2 hn.2⟩

/-- **Condition 10 from items d** (`Prop48C10`) holds for every strong LQG metric. -/
theorem prop48_c10 {γ : ℝ} {Dm : DistC → ContMetric} (hD : IsStrongLQGMetric γ Dm) :
    Prop48C10 γ Dm := by
  intro ps hγ hDm Ω _ P _ h hn μ hμ z j hj
  subst hμ
  have : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hn.1.measurable.aemeasurable).2 ‹_›
  have hD' : IsStrongLQGMetric ps.γ ps.D := by rw [hγ, hDm]; exact hD
  exact cond10_ae ps hD' (P.map h) (isNormalizedWPGFF_id_map hn) z hj

end LQGBallBdyDim
