import LQGBallBdyDim.Internal.Sec6.Lemma67
import LQGBallBdyDim.Internal.Sec4.Sec42.AeSigma

/-!
# Proposition 4.8: the independence step (6.34) × Lemma 6.13

Gwynne, arXiv:1909.08588, proof of Proposition 4.8 (`source/paper.txt` L3690-L3705): by Lemma 6.7 applied to the
rescaled field `h̃ = h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)`, the event `E^∘` (a function of the middle circle
increments of `h̃`) is independent of the intersection of the events depending on the inner field, the outer
field and the lateral part of `h̃`.  Here the abstract measure-theoretic form: all four events are only a.s.
events of the respective σ-algebras (`AEEventIn`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set LQGMetric
open LQGMetric.Blueprint (AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} {m1 m2 m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {P : Measure Ω}

/-- the product formula for a.s. events of independent σ-algebras -/
theorem prob_inter_eq_mul_ae (hind : Indep m1 m2 P) {E F : Set Ω}
    (hE : AEEventIn P m1 E) (hF : AEEventIn P m2 F) : P (E ∩ F) = P E * P F := by
  obtain ⟨E', hE', eE⟩ := hE
  obtain ⟨F', hF', eF⟩ := hF
  rw [measure_congr (eE.inter eF), measure_congr eE, measure_congr eF]
  exact (Indep_iff _ _ _).1 hind E' F' hE' hF'

theorem aeEventIn_sup_left {E : Set Ω} (hE : AEEventIn P m1 E) :
    AEEventIn P (m1 ⊔ m2) E := by
  obtain ⟨F, hF, e⟩ := hE
  exact ⟨F, le_sup_left (a := m1) (b := m2) F hF, e⟩

theorem aeEventIn_sup_right {E : Set Ω} (hE : AEEventIn P m2 E) :
    AEEventIn P (m1 ⊔ m2) E := by
  obtain ⟨F, hF, e⟩ := hE
  exact ⟨F, le_sup_right (a := m1) (b := m2) F hF, e⟩

theorem aeEventIn_inter_gen {E F : Set Ω} (hE : AEEventIn P m E)
    (hF : AEEventIn P m F) : AEEventIn P m (E ∩ F) := by
  obtain ⟨E', hE', e⟩ := hE
  obtain ⟨F', hF', f⟩ := hF
  exact ⟨E' ∩ F', hE'.inter hF', e.inter f⟩

/-- **Independence of `E^∘` from `E^3 ∩ E^{in} ∩ E^{out} ∩ E^†` (Lemma 6.7).**  `g` is the rescaled field
`h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)`; `Fi`, `Fo`, `Fl`, `C` are a.s. events of the inner-field, outer-field,
lateral and middle-increment σ-algebras of `g` (`a = 6ε_j/ε_{j-1}`, `b = 1/3`). -/
theorem prop48_indep {g : Ω → DistC} (hg : IsNormalizedWPGFF g P) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) {C Fi Fo Fl : Set Ω} (hC : AEEventIn P (midSigma g a b) C)
    (hFi : AEEventIn P (innerFieldSigma g a) Fi) (hFo : AEEventIn P (outerFieldSigma g b) Fo)
    (hFl : AEEventIn P (latSigma g) Fl) :
    P (Fi ∩ Fo ∩ Fl ∩ C) = P (Fi ∩ Fo ∩ Fl) * P C := by
  have hind := lemma_6_7 hg ha hab hb
  have hF : AEEventIn P (innerFieldSigma g a ⊔ outerFieldSigma g b ⊔ latSigma g) (Fi ∩ Fo ∩ Fl) :=
    aeEventIn_inter_gen (aeEventIn_inter_gen (aeEventIn_sup_left (aeEventIn_sup_left hFi))
      (aeEventIn_sup_left (aeEventIn_sup_right hFo))) (aeEventIn_sup_right hFl)
  rw [Set.inter_comm, prob_inter_eq_mul_ae hind hC hF, mul_comm]

end LQGBallBdyDim
