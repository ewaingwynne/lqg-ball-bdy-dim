import LQGBallBdyDim.Internal.Sec6.Sec64.DiamTail
import LQGBallBdyDim.Internal.Sec6.Sec64.Cond89Prob

/-!
# §6.4: `P[H^{out}_{z,j}] ≥ q` and `P[H^{in}_{z,j}] ≥ q` uniformly in `(z, j)` (first half of Lemma 6.9)

Gwynne, arXiv:1909.08588, Lemma 6.9 (`source/paper.txt` L3467-L3500): "by Lemma 6.2 and Markov's inequality, together
with the continuity of the circle average process".

`prob_Hout_compl_le`, `prob_Hin_compl_le`: for every `δ ≠ 0` there is `A₀` such that
`P[h ∉ Hout p z j] ≤ δ` (resp. `Hin`) for every `p` with `p.D = Dm`, `p.γ = γ`, `A₀ ≤ p.A`, every whole-plane GFF `h`,
every `z`, `j`.  The sup of the harmonic extensions on the annulus is dominated by `modeAbsSum` (a.s. `harmOutExt = harmOut`
there), the circle-average increments by `psiRad`, and the internal diameter by the a.s. bound `ae_internalDiam_addFun_centerAt_le`
plus the Lemma 6.2 tail `exists_internalDiam_tail`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem abs_harmOut_le_of_not_lt {f : DistC} {z : ℂ} {ε t : ℝ} (hε : 0 < ε)
    (hf : ¬ ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) f z ε) (ht0 : 0 ≤ t) {u : ℂ}
    (h1 : ε / 3 ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ ε / 2) : |harmOut f z (ε / 3) ε u| ≤ t := by
  have h := ofReal_abs_harmOut_le f z (a := ε / 3) (b := ε) (m := ε / 2) (by positivity) (by linarith)
    (by linarith) h1 h2
  have e1 : ε / 3 / ε = 1 / 3 := by field_simp
  have e2 : ε / 2 / ε = 1 / 2 := by field_simp
  rw [e1, e2] at h
  rw [not_lt] at hf
  exact ofReal_le_of_le_ofReal ht0 (h.trans hf)

theorem abs_harmIn_le_of_not_lt {f : DistC} {z : ℂ} {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t)
    (hc : ENNReal.ofReal |circleAvg f (ε / 3) z - circleAvg f ε z| ≤ ENNReal.ofReal t)
    (hf : ¬ ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) f z (ε / 3)) {u : ℂ}
    (h1 : ε / 2 ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ ε) : |harmIn f z (ε / 3) ε u| ≤ 2 * t := by
  have h := ofReal_abs_harmIn_le f z (a := ε / 3) (b := ε) (m := ε / 2) (by positivity) (by linarith)
    (by linarith) h1 h2
  have e1 : ε / 3 / ε = 1 / 3 := by field_simp
  have e2 : ε / 3 / (ε / 2) = 2 / 3 := by field_simp
  rw [e1, e2] at h
  rw [not_lt] at hf
  have : ENNReal.ofReal |harmIn f z (ε / 3) ε u| ≤ ENNReal.ofReal (2 * t) := by
    refine h.trans ?_
    calc _ ≤ ENNReal.ofReal t + ENNReal.ofReal t := add_le_add hc hf
      _ = ENNReal.ofReal (2 * t) := by
          rw [← ENNReal.ofReal_add ht0 ht0]; congr 1; ring
  exact ofReal_le_of_le_ofReal (by linarith) this

theorem abs_log_ratio_le_one {ε r : ℝ} (hε : 0 < ε) (h1 : ε / 2 ≤ r) (h2 : r ≤ ε) :
    |Real.log (ε / r) / Real.log 3| ≤ 1 := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h1
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hn : 0 ≤ Real.log (ε / r) := Real.log_nonneg ((one_le_div hr).2 h2)
  have hle : Real.log (ε / r) ≤ Real.log 3 := by
    refine Real.log_le_log (div_pos hε hr) ?_
    rw [div_le_iff₀ hr]; linarith
  rw [abs_of_nonneg (div_nonneg hn hl3.le), div_le_one hl3]
  exact hle

theorem exists_expfac_bound {γ : ℝ} (hγ0 : 0 < γ) {ε t s A : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    {u v : ℝ} (hu : u ≤ t) (hv : 0 < v) (hv1 : v ≤ ε)
    (hA : Real.exp (xiGamma γ * (2 * t)) * s ≤ A) :
    Real.exp (xiGamma γ * t + xiGamma γ * u) * v ^ (xiGamma γ * Q γ) * s ≤ A * ε ^ (xiGamma γ * Q γ) := by
  have hξ := Params.xi_pos hγ0
  have hQ : 0 < Q γ := by unfold Q; positivity
  have hexp : Real.exp (xiGamma γ * t + xiGamma γ * u) ≤ Real.exp (xiGamma γ * (2 * t)) := by
    apply Real.exp_le_exp.2
    nlinarith
  have hvq : v ^ (xiGamma γ * Q γ) ≤ ε ^ (xiGamma γ * Q γ) :=
    Real.rpow_le_rpow hv.le hv1 (by positivity)
  have hvq0 : 0 ≤ v ^ (xiGamma γ * Q γ) := by positivity
  have hεq0 : 0 ≤ ε ^ (xiGamma γ * Q γ) := by positivity
  calc Real.exp (xiGamma γ * t + xiGamma γ * u) * v ^ (xiGamma γ * Q γ) * s
      ≤ Real.exp (xiGamma γ * (2 * t)) * ε ^ (xiGamma γ * Q γ) * s := by
        gcongr
    _ = (Real.exp (xiGamma γ * (2 * t)) * s) * ε ^ (xiGamma γ * Q γ) := by ring
    _ ≤ A * ε ^ (xiGamma γ * Q γ) := by gcongr

theorem three_quarters_le (δ : ℝ≥0∞) : δ / 4 + δ / 4 + δ / 4 ≤ δ := by
  have h : δ / 4 + δ / 4 + δ / 4 + δ / 4 = δ := by
    rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same, ENNReal.div_add_div_same]
    rw [show δ + δ + δ + δ = δ * 4 by ring]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  exact le_trans le_self_add h.le

/-- **`P[h ∉ Hout p z j] ≤ δ`, uniformly.** -/
theorem prob_Hout_compl_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), p.D = Dm → p.γ = γ → A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' (Hout p z j)ᶜ) ≤ δ := by
  have hδ4 : δ / 4 ≠ 0 := by simpa using hδ
  obtain ⟨t1, ht1⟩ := exists_psi_tail hδ4
  obtain ⟨t2, ht20, ht2⟩ := exists_modeAbsSum_tail (C := 1 / (1 - (1 / 3) ^ 2)) (q := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) hδ4
  obtain ⟨s, hs0, hs⟩ := exists_internalDiam_tail hγ0 hγ2 hD (a := 2 / 3) (by norm_num) (by norm_num) hδ4
  set t := max (max t1 t2) 0 with htdef
  have ht1' : t1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht2' : t2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht0 : 0 ≤ t := le_max_right _ _
  have hξ := Params.xi_pos hγ0
  have hE0 : 0 ≤ Real.exp (xiGamma γ * (2 * t)) * s := by positivity
  refine ⟨2 * t + Real.exp (xiGamma γ * (2 * t)) * s, by positivity, fun p hDp hγp hp Ω _ P _ h hh z j => ?_⟩
  have hA1 : 2 * t ≤ p.A := by linarith
  have hA2 : Real.exp (xiGamma γ * (2 * t)) * s ≤ p.A := by linarith
  set ε := epsJ j with hεdef
  have hε : 0 < ε := epsJ_pos j
  have hB1 : P {ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ≤ δ / 4 :=
    le_trans (measure_mono fun ω (hω : ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))) =>
      (show ENNReal.ofReal t1 < psiRad (rescaledField ε z (h ω)) from lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal ht1') hω)) (ht1 P hh z hε)
  have hB2 : P {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) (h ω) z ε} ≤ δ / 4 :=
    le_trans (measure_mono fun ω (hω : ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) (h ω) z ε) =>
      (show ENNReal.ofReal t2 < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) (h ω) z ε from lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal ht2') hω)) (ht2 P hh z hε)
  have hB3 := hs P hh z (r := ε / 2) (by positivity)
  have hsub : (h ⁻¹' (Hout p z j)ᶜ) ≤ᵐ[P] ({ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ∪
      {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) (h ω) z ε} ∪
      {ω | ENNReal.ofReal s < Blueprint.internalDiam (Dm (rescaledField (ε / 2) z (h ω)))
        (Blueprint.annulus 0 (2 / 3) 1 : Set ℂ) (Blueprint.annulus 0 (2 / 3) 1 : Set ℂ)}) := by
    have hR : (insert (ε / 2) (ratRadii (ε / 3) (ε / 2))).Countable := (countable_ratRadii _ _).insert _
    filter_upwards [ae_abs_circleAvg_sub_le_psiRad hh z hε hR,
      ae_harmOutExt_apply hh z (a := ε / 3) (b := ε) (m := ε / 2) (by positivity) (by linarith) (by linarith),
      ae_internalDiam_addFun_centerAt_le hD hh z (ε := ε) (r := ε / 2) (a := 2 / 3) (by positivity)]
      with ω hω1 hω2 hω3 hω'
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hnot
    apply hω'
    have hn2' : ¬ ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) (h ω) z ε := not_lt.2 hn2
    have hcirc : ∀ r ∈ insert (ε / 2) (ratRadii (ε / 3) (ε / 2)), ε / 3 ≤ r → r ≤ ε / 2 →
        |circleAvg (h ω) r z - circleAvg (h ω) ε z| ≤ t := by
      intro r hr h1 h2
      exact ofReal_le_of_le_ofReal ht0 ((hω1 r hr h1 (by linarith)).trans hn1)
    refine ⟨?_, ?_⟩
    · -- diameter
      have hdiff := hcirc (ε / 2) (mem_insert _ _) (by linarith) le_rfl
      have key := hω3 (-(harmOutExt (h ω) z (ε / 3) ε (ε / 2))) (xiGamma γ * t) (by
        intro x hx
        have hx1 : 2 / 3 * (ε / 2) < ‖x - z‖ := hx.1
        have hx2 : ‖x - z‖ < ε / 2 := hx.2
        have e : 2 / 3 * (ε / 2) = ε / 3 := by ring
        rw [e] at hx1
        have hext := hω2 x hx1.le hx2.le
        have hb := abs_harmOut_le_of_not_lt hε hn2' ht0 hx1.le hx2.le
        simp only [ContinuousMap.neg_apply, hext]
        exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (harmOut (h ω) z (ε / 3) ε x)]) hξ.le)
      have e : 2 / 3 * (ε / 2) = ε / 3 := by ring
      rw [e] at key
      show Blueprint.internalDiam (p.D (fieldOut z j (h ω))) _ _ ≤ _
      rw [hDp, hγp]
      have hfo : fieldOut z j (h ω) = addFun (centerAt ε z (h ω)) (-(harmOutExt (h ω) z (ε / 3) ε (ε / 2))) := rfl
      rw [hfo]
      refine key.trans ?_
      have hbound := exists_expfac_bound hγ0 hε hs0.le (abs_le.1 hdiff).2 (by positivity : 0 < ε / 2)
        (by linarith) hA2
      calc _ ≤ ENNReal.ofReal (Real.exp (xiGamma γ * t + xiGamma γ * (circleAvg (h ω) (ε / 2) z - circleAvg (h ω) ε z)) *
            (ε / 2) ^ (xiGamma γ * Q γ)) * ENNReal.ofReal s := mul_le_mul' le_rfl hn3
        _ = ENNReal.ofReal (Real.exp (xiGamma γ * t + xiGamma γ * (circleAvg (h ω) (ε / 2) z - circleAvg (h ω) ε z)) *
            (ε / 2) ^ (xiGamma γ * Q γ) * s) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hbound
    · intro r hr
      exact (hcirc r (mem_insert_of_mem _ hr) hr.1 hr.2.1).trans (by linarith)
  calc P (h ⁻¹' (Hout p z j)ᶜ) ≤ P ({ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ∪
      {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (1 / 2) (h ω) z ε} ∪
      {ω | ENNReal.ofReal s < Blueprint.internalDiam (Dm (rescaledField (ε / 2) z (h ω)))
        (Blueprint.annulus 0 (2 / 3) 1 : Set ℂ) (Blueprint.annulus 0 (2 / 3) 1 : Set ℂ)}) := measure_mono_ae hsub
    _ ≤ δ / 4 + δ / 4 + δ / 4 := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hB1 hB2)) hB3)
    _ ≤ δ := three_quarters_le δ

/-- **`P[h ∉ Hin p z j] ≤ δ`, uniformly.** -/
theorem prob_Hin_compl_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), p.D = Dm → p.γ = γ → A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' (Hin p z j)ᶜ) ≤ δ := by
  have hδ4 : δ / 4 ≠ 0 := by simpa using hδ
  obtain ⟨t1, ht1⟩ := exists_psi_tail hδ4
  obtain ⟨t2, ht20, ht2⟩ := exists_modeAbsSum_tail (C := 1 / (1 - (1 / 3) ^ 2)) (q := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num) hδ4
  obtain ⟨s, hs0, hs⟩ := exists_internalDiam_tail hγ0 hγ2 hD (a := 1 / 2) (by norm_num) (by norm_num) hδ4
  set t := max (max t1 t2) 0 with htdef
  have ht1' : t1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht2' : t2 ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have ht0 : 0 ≤ t := le_max_right _ _
  have hξ := Params.xi_pos hγ0
  have hE0 : 0 ≤ Real.exp (xiGamma γ * (2 * t)) * s := by positivity
  refine ⟨2 * t + Real.exp (xiGamma γ * (2 * t)) * s, by positivity, fun p hDp hγp hp Ω _ P _ h hh z j => ?_⟩
  have hA1 : 2 * t ≤ p.A := by linarith
  have hA2 : Real.exp (xiGamma γ * (2 * t)) * s ≤ p.A := by linarith
  set ε := epsJ j with hεdef
  have hε : 0 < ε := epsJ_pos j
  have hB1 : P {ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ≤ δ / 4 :=
    le_trans (measure_mono fun ω (hω : ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))) =>
      (show ENNReal.ofReal t1 < psiRad (rescaledField ε z (h ω)) from lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal ht1') hω)) (ht1 P hh z hε)
  have hB2 : P {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)} ≤ δ / 4 :=
    le_trans (measure_mono fun ω (hω : ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)) =>
      (show ENNReal.ofReal t2 < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3) from lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal ht2') hω)) (ht2 P hh z (by positivity))
  have hB3 := hs P hh z (r := ε) hε
  have hsub : (h ⁻¹' (Hin p z j)ᶜ) ≤ᵐ[P] ({ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ∪
      {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)} ∪
      {ω | ENNReal.ofReal s < Blueprint.internalDiam (Dm (rescaledField ε z (h ω)))
        (Blueprint.annulus 0 (1 / 2) 1 : Set ℂ) (Blueprint.annulus 0 (1 / 2) 1 : Set ℂ)}) := by
    have hR : (insert (ε / 3) (ratRadii (ε / 2) ε)).Countable := (countable_ratRadii _ _).insert _
    filter_upwards [ae_abs_circleAvg_sub_le_psiRad hh z hε hR,
      ae_harmInExt_apply hh z (a := ε / 3) (b := ε) (m := ε / 2) (by positivity) (by linarith) (by linarith),
      ae_internalDiam_addFun_centerAt_le hD hh z (ε := ε) (r := ε) (a := 1 / 2) hε]
      with ω hω1 hω2 hω3 hω'
    by_contra hnot
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hnot
    apply hω'
    have hn2' : ¬ ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3) := not_lt.2 hn2
    have hcirc : ∀ r ∈ insert (ε / 3) (ratRadii (ε / 2) ε), ε / 3 ≤ r →
        |circleAvg (h ω) r z - circleAvg (h ω) ε z| ≤ t := by
      intro r hr h1
      have h2 : r ≤ ε := by
        rcases hr with rfl | hr
        · linarith
        · exact hr.2.1
      exact ofReal_le_of_le_ofReal ht0 ((hω1 r hr h1 (by linarith)).trans hn1)
    have hthird := hcirc (ε / 3) (mem_insert _ _) le_rfl
    have hthird' : ENNReal.ofReal |circleAvg (h ω) (ε / 3) z - circleAvg (h ω) ε z| ≤ ENNReal.ofReal t :=
      (hω1 (ε / 3) (mem_insert _ _) le_rfl (by linarith)).trans hn1
    refine ⟨?_, ?_⟩
    · -- diameter
      have key := hω3 (-(harmInExt (h ω) z (ε / 3) ε (ε / 2))) (xiGamma γ * (2 * t)) (by
        intro x hx
        have hx1 : 1 / 2 * ε < ‖x - z‖ := hx.1
        have hx2 : ‖x - z‖ < ε := hx.2
        have e : 1 / 2 * ε = ε / 2 := by ring
        rw [e] at hx1
        have hext := hω2 x hx1.le hx2.le
        have hb := abs_harmIn_le_of_not_lt hε ht0 hthird' hn2' hx1.le hx2.le
        simp only [ContinuousMap.neg_apply, hext]
        exact mul_le_mul_of_nonneg_left (by linarith [neg_abs_le (harmIn (h ω) z (ε / 3) ε x)]) hξ.le)
      have e : 1 / 2 * ε = ε / 2 := by ring
      rw [e] at key
      show Blueprint.internalDiam (p.D (fieldIn z j (h ω))) _ _ ≤ _
      rw [hDp, hγp]
      have hfo : fieldIn z j (h ω) = addFun (centerAt ε z (h ω)) (-(harmInExt (h ω) z (ε / 3) ε (ε / 2))) := rfl
      rw [hfo]
      simp only [sub_self, mul_zero, add_zero] at key
      refine key.trans ?_
      have hq0 : 0 ≤ ε ^ (xiGamma γ * Q γ) := by positivity
      calc _ ≤ ENNReal.ofReal (Real.exp (xiGamma γ * (2 * t)) * ε ^ (xiGamma γ * Q γ)) * ENNReal.ofReal s :=
            mul_le_mul' le_rfl hn3
        _ = ENNReal.ofReal (Real.exp (xiGamma γ * (2 * t)) * ε ^ (xiGamma γ * Q γ) * s) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            calc _ = (Real.exp (xiGamma γ * (2 * t)) * s) * ε ^ (xiGamma γ * Q γ) := by ring
              _ ≤ p.A * ε ^ (xiGamma γ * Q γ) := by gcongr)
    · intro r hr
      have h1 := hcirc r (mem_insert_of_mem _ hr) (by linarith [hr.1])
      have hlog := abs_log_ratio_le_one hε hr.1 hr.2.1
      calc _ ≤ |circleAvg (h ω) r z - circleAvg (h ω) ε z| +
            |(circleAvg (h ω) (ε / 3) z - circleAvg (h ω) ε z) * (Real.log (ε / r) / Real.log 3)| := abs_sub _ _
        _ ≤ t + t := by
          refine add_le_add h1 ?_
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) hlog).trans hthird
        _ ≤ p.A := by linarith
  calc P (h ⁻¹' (Hin p z j)ᶜ) ≤ P ({ω | ENNReal.ofReal t < psiRad (rescaledField ε z (h ω))} ∪
      {ω | ENNReal.ofReal t < modeAbsSum (1 / (1 - (1 / 3) ^ 2)) (2 / 3) (h ω) z (ε / 3)} ∪
      {ω | ENNReal.ofReal s < Blueprint.internalDiam (Dm (rescaledField ε z (h ω)))
        (Blueprint.annulus 0 (1 / 2) 1 : Set ℂ) (Blueprint.annulus 0 (1 / 2) 1 : Set ℂ)}) := measure_mono_ae hsub
    _ ≤ δ / 4 + δ / 4 + δ / 4 := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hB1 hB2)) hB3)
    _ ≤ δ := three_quarters_le δ

end LQGBallBdyDim
