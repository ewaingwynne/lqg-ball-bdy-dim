import LQGBallBdyDim.Frozen.Defs.EsssupP

/-!
# Essential supremum: the two halves and the bounds criterion

For the sealed definition `LQGBallBdyDim.esssupP` (`ess sup X = sup {x | 0 < P {x ≤ X}}`, with `P` applied
as an outer measure, ruling R2), we prove:

* `esssupP_le_of_ae_le`: an a.e. upper bound bounds the essential supremum;
* `le_esssupP_of_pos`: if `{x ≤ X}` has positive outer measure then `x ≤ esssupP P X`;
* `esssupP_eq_ofReal_of_bounds`: the criterion `esssupP P X = ENNReal.ofReal c` from an a.e. upper bound and
  positive-probability lower bounds at every `Δ < c`.

No measurability of `X` is needed anywhere.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An a.e. upper bound bounds the essential supremum. -/
theorem esssupP_le_of_ae_le (P : Measure Ω) (X : Ω → ℝ≥0∞) {b : ℝ≥0∞}
    (h : ∀ᵐ ω ∂P, X ω ≤ b) : esssupP P X ≤ b := by
  refine sSup_le fun x hx => ?_
  by_contra hxb
  push Not at hxb
  have hx' : 0 < P {ω | x ≤ X ω} := hx
  refine hx'.ne' (measure_mono_null (fun ω hω => ?_) (ae_iff.1 h))
  simp only [mem_ofPred_eq, not_le] at hω ⊢
  exact lt_of_lt_of_le hxb hω

/-- If `{x ≤ X}` has positive (outer) measure then `x ≤ ess sup X`. -/
theorem le_esssupP_of_pos (P : Measure Ω) (X : Ω → ℝ≥0∞) {x : ℝ≥0∞}
    (h : 0 < P {ω | x ≤ X ω}) : x ≤ esssupP P X :=
  le_sSup h

/-- **`aux:esssup-of-bounds`.** If `X ≤ ofReal c` a.e. and for every `Δ < c` the event `{ofReal Δ ≤ X}`
contains a measurable set of positive measure, then `ess sup X = ofReal c`. (For `c ≤ 0`, `ofReal c = 0` and the lower bound is trivial; the statement holds as is.) -/
theorem esssupP_eq_ofReal_of_bounds (P : Measure Ω) (X : Ω → ℝ≥0∞) (c : ℝ)
    (hup : ∀ᵐ ω ∂P, X ω ≤ ENNReal.ofReal c)
    (hlow : ∀ Δ : ℝ, Δ < c → ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ X ω) :
    esssupP P X = ENNReal.ofReal c := by
  refine le_antisymm (esssupP_le_of_ae_le P X hup) ?_
  refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
  have hyt : y ≠ ∞ := ne_top_of_lt hy
  have hΔ : y.toReal < c := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hy
    by_cases hc : 0 ≤ c
    · rwa [ENNReal.toReal_ofReal hc] at this
    · exfalso
      push Not at hc
      rw [ENNReal.ofReal_of_nonpos hc.le] at hy
      exact not_lt_zero hy
  obtain ⟨E, -, hE, hEX⟩ := hlow _ hΔ
  rw [ENNReal.ofReal_toReal hyt] at hEX
  have hEX' : E ⊆ {ω | y ≤ X ω} := fun ω hω => hEX ω hω
  exact le_esssupP_of_pos P X (lt_of_lt_of_le hE (measure_mono hEX'))

end LQGBallBdyDim

end
