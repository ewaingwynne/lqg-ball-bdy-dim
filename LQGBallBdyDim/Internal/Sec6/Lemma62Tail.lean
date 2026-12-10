import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# From a polynomial tail bound to a finite moment

`lintegral_rpow_lt_top_of_tail`: if `X : Ω → [0, ∞]` is a.e.-measurable and
`P[t < X] ≤ K t^{-β}` for all `t ≥ t₁`, then `∫⁻ X^η < ∞` for `0 < η < β` (layer cake formula).
Used for Lemma 6.2 (S4-G3d).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

/-- the explicit moment constant of a polynomial tail bound -/
def tailConst (t₁ K β η : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal η * ((∫⁻ t in Ioc 0 t₁, ENNReal.ofReal (t ^ (η - 1))) +
    ∫⁻ t in Ioi t₁, ENNReal.ofReal (K * t ^ (η - 1 - β)))

/-- A polynomial tail bound `P[t < X] ≤ K t^{-β}` for large `t` gives a finite `η`-th moment, `η < β`. -/
theorem lintegral_rpow_le_tailConst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {t₁ K β η : ℝ}
    (ht₁ : 0 < t₁) (hK : 0 ≤ K) (hη : 0 < η) (hηβ : η < β)
    (htail : ∀ t : ℝ, t₁ ≤ t → P {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (K * t ^ (-β))) :
    ∫⁻ ω, X ω ^ η ∂P ≤ tailConst t₁ K β η := by
  have hβ : 0 < β := hη.trans hηβ
  -- X is a.s. finite
  have hfin : ∀ᵐ ω ∂P, X ω < ∞ := by
    have h1 : P {ω | X ω = ∞} = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (x := Filter.atTop) (f := fun n : ℕ => ENNReal.ofReal (K * ((n : ℝ) + t₁) ^ (-β))) ?_ ?_
      · have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + t₁)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have h1 := (tendsto_rpow_neg_atTop hβ).comp h0
        have h2 := (h1.const_mul K)
        rw [mul_zero] at h2
        have := ENNReal.tendsto_ofReal h2
        simpa using this
      · intro n
        refine le_trans (measure_mono ?_) (htail ((n : ℝ) + t₁) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        intro ω hω
        simp only [mem_ofPred_eq] at hω ⊢
        rw [hω]; exact ENNReal.ofReal_lt_top
    exact measure_eq_zero_iff_ae_notMem.1 h1 |>.mono fun ω hω => lt_top_iff_ne_top.2 hω
  set f : Ω → ℝ := fun ω => (X ω).toReal with hf
  have hfm : AEMeasurable f P := hX.ennreal_toReal
  have hf0 : 0 ≤ᵐ[P] f := Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hcongr : ∫⁻ ω, X ω ^ η ∂P = ∫⁻ ω, ENNReal.ofReal (f ω ^ η) ∂P := by
    refine lintegral_congr_ae (hfin.mono fun ω hω => ?_)
    simp only [hf]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hη.le, ENNReal.ofReal_toReal hω.ne]
  rw [hcongr, lintegral_rpow_eq_lintegral_meas_lt_mul P hf0 hfm hη]
  unfold tailConst
  refine mul_le_mul' le_rfl ?_
  have hsub : ∀ t : ℝ, 0 < t → P {ω | t < f ω} ≤ P {ω | ENNReal.ofReal t < X ω} := by
    intro t ht
    refine measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq] at hω ⊢
    by_cases hx : X ω = ∞
    · rw [hx]; exact ENNReal.ofReal_lt_top
    · exact (ENNReal.ofReal_lt_iff_lt_toReal ht.le hx).2 hω
  rw [← Ioc_union_Ioi_eq_Ioi ht₁.le, lintegral_union measurableSet_Ioi (Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'))]
  refine add_le_add ?_ ?_
  · refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    calc P {ω | t < f ω} * ENNReal.ofReal (t ^ (η - 1))
        ≤ 1 * ENNReal.ofReal (t ^ (η - 1)) := by gcongr; exact prob_le_one
      _ = _ := one_mul _
  · refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans ht₁ ht
    calc P {ω | t < f ω} * ENNReal.ofReal (t ^ (η - 1))
        ≤ ENNReal.ofReal (K * t ^ (-β)) * ENNReal.ofReal (t ^ (η - 1)) := by
          gcongr
          exact (hsub t ht0).trans (htail t (le_of_lt ht))
      _ = ENNReal.ofReal (K * t ^ (η - 1 - β)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; ring

theorem tailConst_lt_top {t₁ K β η : ℝ} (ht₁ : 0 < t₁) (hη : 0 < η) (hηβ : η < β) :
    tailConst t₁ K β η < ∞ := by
  unfold tailConst
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · have hint : IntegrableOn (fun t : ℝ => t ^ (η - 1)) (Ioc 0 t₁) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t₁) (r := η - 1)
        (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁.le).1 this
    exact hint.lintegral_lt_top
  · have hint : IntegrableOn (fun t : ℝ => K * t ^ (η - 1 - β)) (Ioi t₁) :=
      (_root_.integrableOn_Ioi_rpow_of_lt (by linarith) ht₁).const_mul K
    exact hint.lintegral_lt_top

/-- A polynomial tail bound `P[t < X] ≤ K t^{-β}` for large `t` gives a finite `η`-th moment, `η < β`. -/
theorem lintegral_rpow_lt_top_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {t₁ K β η : ℝ}
    (ht₁ : 0 < t₁) (hK : 0 ≤ K) (hη : 0 < η) (hηβ : η < β)
    (htail : ∀ t : ℝ, t₁ ≤ t → P {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (K * t ^ (-β))) :
    ∫⁻ ω, X ω ^ η ∂P < ∞ :=
  lt_of_le_of_lt (lintegral_rpow_le_tailConst hX ht₁ hK hη hηβ htail) (tailConst_lt_top ht₁ hη hηβ)

end LQGBallBdyDim
