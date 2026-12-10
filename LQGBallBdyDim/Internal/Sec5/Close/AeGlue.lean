import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Gluing almost-sure facts to events of positive probability

* `exists_event_inter_ae`: a measurable event of positive probability can be shrunk to a measurable event of positive
  probability on which a given almost-sure statement holds *pointwise*;
* `exists_event_of_absolutelyContinuous`: positivity of `Q E` for `Q ≪ P` gives positivity of `P E`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exists_event_inter_ae {P : Measure Ω} {E : Set Ω} (hE : MeasurableSet E) (hP : 0 < P E)
    {q : Ω → Prop} (hq : ∀ᵐ ω ∂P, q ω) :
    ∃ E' : Set Ω, MeasurableSet E' ∧ E' ⊆ E ∧ 0 < P E' ∧ ∀ ω ∈ E', q ω := by
  have h0 : P {ω | ¬ q ω} = 0 := ae_iff.1 hq
  obtain ⟨M, hMsub, hMm, hM0⟩ := exists_measurable_superset_of_null h0
  refine ⟨E \ M, hE.diff hMm, sdiff_subset, ?_, fun ω hω => ?_⟩
  · rw [measure_sdiff_null (by rw [hM0])]; exact hP
  · by_contra hq'
    exact hω.2 (hMsub hq')

theorem pos_of_absolutelyContinuous {P Q : Measure Ω} (hQP : Q ≪ P) {E : Set Ω} (hE : 0 < Q E) :
    0 < P E := by
  by_contra h
  have : P E = 0 := le_antisymm (not_lt.1 h) bot_le
  exact absurd (hQP this) hE.ne'

end LQGBallBdyDim
