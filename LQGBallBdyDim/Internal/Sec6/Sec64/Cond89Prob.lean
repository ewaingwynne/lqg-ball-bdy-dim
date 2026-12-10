import LQGBallBdyDim.Internal.Sec6.Sec64.ModeMoment
import LQGBallBdyDim.Internal.Sec4.HarmConds

/-!
# §6.4: uniform lower bounds for conditions 8 and 9 (and the circle-average parts)

Gwynne, arXiv:1909.08588, proofs of Lemmas 6.10, 6.11: conditions 8 and 9 of `E_{z,j}` bound a.s. finite random
variables by `A`.  `prob_cond8_compl_le`, `prob_cond9Out_compl_le`, `prob_cond9In_compl_le`: for every `δ ≠ 0` there is
`A₀` with `P[h ∉ cond8 p z j] ≤ δ` etc. for all `p` with `A₀ ≤ p.A`, all whole-plane GFFs `h`, `z`, `j`.
The harmonic parts are dominated by `modeAbsSum` (`ModeMoment.lean`), the circle-average increments by `psiRad`
(`Unif.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem ofReal_le_of_le_ofReal {x A : ℝ} (hA : 0 ≤ A) (h : ENNReal.ofReal x ≤ ENNReal.ofReal A) : x ≤ A :=
  (ENNReal.ofReal_le_ofReal_iff hA).1 h

/-- **Condition 8, uniform bound.** -/
theorem prob_cond8_compl_le {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' cond8 p z j)ᶜ ≤ δ := by
  obtain ⟨t, ht0, ht⟩ := exists_modeAbsSum_tail (C := 1) (q := 1 / 2) zero_le_one (by norm_num) (by norm_num) hδ
  refine ⟨t, ht0.le, fun p hp Ω _ P _ h hh z j => ?_⟩
  have hε := epsJ_pos j
  refine le_trans (measure_mono ?_) (ht P hh z hε)
  intro ω hω
  by_contra hnot
  apply hω
  intro u hu
  have hu' : ‖u - z‖ ≤ epsJ j / 2 := by
    have := hu.2; rw [mem_ball_iff_norm] at this; exact this.le
  have h1 := ofReal_abs_harmBall_le (h ω) z hε hu'
  have h2 : ¬ ENNReal.ofReal t < modeAbsSum 1 (1 / 2) (h ω) z (epsJ j) := hnot
  rw [not_lt] at h2
  exact ofReal_le_of_le_ofReal (ht0.le.trans hp) ((h1.trans h2).trans (ENNReal.ofReal_le_ofReal hp))

/-- **Condition 9 (out), uniform bound.** -/
theorem prob_cond9Out_compl_le {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' cond9Out p z j)ᶜ ≤ δ := by
  obtain ⟨t, ht0, ht⟩ := exists_modeAbsSum_tail (C := 1 / (1 - (1 / 3) ^ 2)) (q := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) hδ
  refine ⟨t, ht0.le, fun p hp Ω _ P _ h hh z j => ?_⟩
  have hε := epsJ_pos j
  refine le_trans (measure_mono ?_) (ht P hh z hε)
  intro ω hω
  by_contra hnot
  apply hω
  intro u hu
  have hu1 : epsJ j / 3 < ‖u - z‖ := hu.2.1
  have hu2 : ‖u - z‖ < epsJ j / 2 := hu.2.2
  have h1 := ofReal_abs_harmOut_le (h ω) z (a := epsJ j / 3) (b := epsJ j) (m := epsJ j / 2)
    (by positivity) (by linarith) (by linarith) hu1.le hu2.le
  have e1 : epsJ j / 3 / epsJ j = 1 / 3 := by field_simp
  have e2 : epsJ j / 2 / epsJ j = 1 / 2 := by field_simp
  rw [e1, e2] at h1
  have h2 : ¬ ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) (h ω) z (epsJ j) := hnot
  rw [not_lt] at h2
  exact ofReal_le_of_le_ofReal (ht0.le.trans hp) ((h1.trans h2).trans (ENNReal.ofReal_le_ofReal hp))

/-- the circle-average increment `|h_{ε/3} - h_ε|` is `≤ t` outside `psiRad > t` -/
theorem abs_circleAvg_third_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ENNReal.ofReal |circleAvg (h ω) (ε / 3) z - circleAvg (h ω) ε z| ≤
      psiRad (rescaledField ε z (h ω)) := by
  filter_upwards [ae_abs_circleAvg_sub_le_psiRad hh z hε (R := {ε / 3}) (countable_singleton _)] with ω hω
  exact hω (ε / 3) rfl le_rfl (by linarith)

/-- **Condition 9 (in), uniform bound.** -/
theorem prob_cond9In_compl_le {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' cond9In p z j)ᶜ ≤ δ := by
  have hδ2 : δ / 2 ≠ 0 := by simpa using hδ
  obtain ⟨t1, ht1⟩ := exists_psi_tail hδ2
  obtain ⟨t2, ht20, ht2⟩ := exists_modeAbsSum_tail (C := 1 / (1 - (1 / 3) ^ 2)) (q := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num) hδ2
  set t := max (max t1 t2) 0 with htdef
  refine ⟨2 * t, by positivity, fun p hp Ω _ P _ h hh z j => ?_⟩
  set ε := epsJ (j - 1) with hεdef
  have hε : 0 < ε := epsJ_pos _
  have ht1' : t1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht2' : t2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht0 : 0 ≤ t := le_max_right _ _
  have hA : 2 * t ≤ p.A := hp
  have hB1 : P {ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ≤ δ / 2 :=
    le_trans (measure_mono fun ω (hω : ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))) =>
      (show ENNReal.ofReal t1 < psiRad (rescaledField ε z (h ω)) from lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal ht1') hω)) (ht1 P hh z hε)
  have hB2 : P {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)} ≤ δ / 2 :=
    le_trans (measure_mono fun ω (hω : ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)) =>
      (show ENNReal.ofReal t2 < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3) from lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal ht2') hω)) (ht2 P hh z (by positivity))
  have hsub : (h ⁻¹' cond9In p z j)ᶜ ≤ᵐ[P] ({ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ∪
      {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)}) := by
    filter_upwards [abs_circleAvg_third_le hh z hε] with ω hω hω'
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    apply hω'
    intro u hu
    have hu1 : ε / 2 < ‖u - z‖ := hu.2.1
    have hu2 : ‖u - z‖ < ε := hu.2.2
    have h1 := ofReal_abs_harmIn_le (h ω) z (a := ε / 3) (b := ε) (m := ε / 2)
      (by positivity) (by linarith) (by linarith) hu1.le hu2.le
    have e1 : ε / 3 / ε = 1 / 3 := by field_simp
    have e2 : ε / 3 / (ε / 2) = 2 / 3 := by field_simp
    rw [e1, e2] at h1
    have h3 : ENNReal.ofReal |circleAvg (h ω) (ε / 3) z - circleAvg (h ω) ε z| ≤ ENNReal.ofReal t :=
      hω.trans hnot.1
    have : ENNReal.ofReal |harmIn (h ω) z (ε / 3) ε u| ≤ ENNReal.ofReal (2 * t) := by
      refine h1.trans ?_
      calc _ ≤ ENNReal.ofReal t + ENNReal.ofReal t := add_le_add h3 hnot.2
        _ = ENNReal.ofReal (2 * t) := by
            rw [← ENNReal.ofReal_add ht0 ht0]; congr 1; ring
    exact ofReal_le_of_le_ofReal (by linarith) (this.trans (ENNReal.ofReal_le_ofReal hA))
  calc P (h ⁻¹' cond9In p z j)ᶜ ≤ P ({ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ∪
        {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)}) :=
        measure_mono_ae hsub
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add hB1 hB2)
    _ = δ := ENNReal.add_halves δ

end LQGBallBdyDim
