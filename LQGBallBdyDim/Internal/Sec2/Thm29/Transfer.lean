import LQGBallBdyDim.Internal.Sec2.Thm29.Lemma26F

/-!
# The reverse Hölder transfer in `η`-form

Gwynne, arXiv:1909.08588, proof of Proposition 2.2 (paper.txt:L764-L795), last step, isolated for reuse by
Proposition 2.10: for a bump `φ` with zero circle average on `∂𝔻`, `T ∈ ℝ`, `η > 0`, there is `ε₀` such that
for `ε < ε₀` and every measurable `A ⊆ DistC`,
`(P ⊗ Leb)[h + Xφ ∈ A] ≤ ε^{T - η/2}` implies `P[h ∈ A] ≤ ε^{T - η}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem transfer_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {φ : TestC}
    (hφ : Real.circleAverage (testCont φ) 0 1 = 0) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ A : Set DistC, MeasurableSet A →
      (P.prod unitIccMeasure) (randomShift h φ ⁻¹' A) ≤ ENNReal.ofReal (ε ^ (T - η / 2)) →
      P (h ⁻¹' A) ≤ ENNReal.ofReal (ε ^ (T - η)) := by
  set B : ℝ := |T| + η + 1 with hB
  have hB0 : 1 ≤ B := by rw [hB]; have := abs_nonneg T; linarith
  set t : ℝ := η / (4 * B) with ht
  have ht0 : 0 < t := div_pos hη (by linarith)
  have htB : t * B = η / 4 := by rw [ht]; field_simp [show B ≠ 0 by linarith]
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by linarith)]
    have := abs_nonneg T
    linarith
  set p : ℝ := 1 / t with hp
  have hp1 : 1 < p := by rw [hp, lt_div_iff₀ ht0]; linarith
  have hpt : 1 - 1 / p = 1 - t := by rw [hp, one_div_one_div]
  set C : ℝ := Real.exp ((p - 1) * gradEnergy φ / 2) with hC
  have hC1 : 1 ≤ C := by
    rw [hC]; apply Real.one_le_exp
    have := gradEnergy_nonneg φ
    have : 0 < p - 1 := by linarith
    positivity
  refine ⟨min (1 / 2) (C ^ (-(4 / η))), lt_min (by norm_num) (by positivity), ?_⟩
  intro ε hε hεlt A hA hbound
  have hε12 : ε < 1 / 2 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεC : ε ≤ C ^ (-(4 / η)) := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
  have hε1 : ε < 1 := by linarith
  have h1 := measure_le_rpow_randomShift hh hφ hp1 hA
  rw [hpt] at h1
  have hτ : 0 ≤ 1 - t := by linarith
  refine h1.trans ?_
  calc ENNReal.ofReal C * ((P.prod unitIccMeasure) (randomShift h φ ⁻¹' A)) ^ (1 - t)
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (ε ^ (T - η / 2))) ^ (1 - t) := by gcongr
    _ = ENNReal.ofReal (C * ε ^ ((T - η / 2) * (1 - t))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hτ,
          ← Real.rpow_mul hε.le, ENNReal.ofReal_mul (by linarith)]
    _ ≤ ENNReal.ofReal (ε ^ (T - η)) := by
        apply ENNReal.ofReal_le_ofReal
        have hexp : T - 3 * η / 4 ≤ (T - η / 2) * (1 - t) := by
          have : |T - η / 2| ≤ B := by
            rw [hB]; calc |T - η / 2| ≤ |T| + |η / 2| := abs_sub _ _
              _ ≤ _ := by rw [abs_of_pos (half_pos hη)]; linarith
          have h4 : (T - η / 2) * t ≤ B * t :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans this) ht0.le
          nlinarith
        have h5 : ε ^ ((T - η / 2) * (1 - t)) ≤ ε ^ (T - 3 * η / 4) :=
          Real.rpow_le_rpow_of_exponent_ge hε hε1.le hexp
        have e : ε ^ (T - 3 * η / 4) = ε ^ (T - η) * ε ^ (η / 4) := by
          rw [← Real.rpow_add hε]; congr 1; ring
        calc C * ε ^ ((T - η / 2) * (1 - t)) ≤ C * (ε ^ (T - η) * ε ^ (η / 4)) := by
              rw [← e]; exact mul_le_mul_of_nonneg_left h5 (by linarith)
          _ = (C * ε ^ (η / 4)) * ε ^ (T - η) := by ring
          _ ≤ 1 * ε ^ (T - η) :=
              mul_le_mul_of_nonneg_right (exp_mul_rpow_le hC1 hε hη hεC) (Real.rpow_nonneg hε.le _)
          _ = _ := one_mul _

end LQGBallBdyDim

end
