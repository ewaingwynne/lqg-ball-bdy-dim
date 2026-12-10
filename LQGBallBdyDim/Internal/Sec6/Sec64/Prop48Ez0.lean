import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma613
import LQGBallBdyDim.Internal.Sec6.Sec64.Cond89Prob
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma69
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma610
import LQGMetric.Field.CircleAvgProc

/-!
# Proposition 4.8: the scale-0 event `E_{z,0}`

Gwynne, arXiv:1909.08588, Proposition 4.8 (`source/paper.txt` L3387-L3733), the case `j = 0`: there is `b > 0`
with `P[E_{z,0}] ≥ b` for every normalized whole-plane GFF and every `z` with `‖z‖ < 1/3`.
The conditions `cond8`, `cond9Out` come from `Cond89Prob`, `cond10Zero` from Lemma 6.9 (arbitrary conditioning
σ-algebra, here `σ(h|_{∂B_{ε_0}(z)})`) and `cond1Zero` from Chebyshev for the Gaussian `h_{1/3}(z) - h_1(0)`,
whose variance is `log 3` (exact computation of the circle-average covariance).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set LQGMetric LQGMetric.CircleAvg
open scoped ENNReal

namespace LQGBallBdyDim

theorem incCov_zero_third (z : ℂ) (hz : ‖z‖ < 1 / 3) :
    incCov z (1 / 3) 0 1 z (1 / 3) 0 1 = Real.log 3 := by
  have hr : (1 / 3 : ℝ) ≠ 0 := by norm_num
  have e1 : circCov z (1 / 3) z (1 / 3) = Real.log (1 / 3) := by
    unfold circCov
    have : Set.EqOn (circLog z (1 / 3)) (fun _ => Real.log (1 / 3)) (Metric.sphere z |1 / 3|) := by
      intro a ha
      rw [circLog_eq hr]
      have : ‖z - a‖ = 1 / 3 := by
        rw [Metric.mem_sphere, abs_of_pos (by norm_num : (0:ℝ) < 1/3), dist_eq_norm] at ha
        rw [norm_sub_rev]; exact ha
      simp [this]
    rw [Real.circleAverage_congr_sphere this, Real.circleAverage_const]
  have e2 : circCov z (1 / 3) 0 1 = 0 := by
    unfold circCov
    have : Set.EqOn (circLog 0 1) (fun _ => (0:ℝ)) (Metric.sphere z |1 / 3|) := by
      intro a ha
      rw [circLog_eq one_ne_zero]
      have h1 : ‖a‖ ≤ ‖z‖ + 1 / 3 := by
        rw [Metric.mem_sphere, abs_of_pos (by norm_num : (0:ℝ) < 1/3), dist_eq_norm] at ha
        calc ‖a‖ = ‖(a - z) + z‖ := by simp
          _ ≤ ‖a - z‖ + ‖z‖ := norm_add_le _ _
          _ = _ := by rw [ha]; ring
      have : Real.posLog (1⁻¹ * ‖0 - a‖) = 0 := by
        rw [Real.posLog_eq_zero_iff, inv_one, one_mul, zero_sub, norm_neg, abs_of_nonneg (norm_nonneg _)]
        linarith
      show Real.log 1 + _ = 0
      rw [this, Real.log_one, add_zero]
    rw [Real.circleAverage_congr_sphere this, Real.circleAverage_const]
  have e3 : circCov 0 1 z (1 / 3) = 0 := by
    unfold circCov
    have : Set.EqOn (circLog z (1 / 3)) (fun a => Real.log ‖a - z‖) (Metric.sphere (0:ℂ) |1|) := by
      intro a ha
      rw [circLog_eq hr]
      rw [Metric.mem_sphere, abs_one, dist_zero_right] at ha
      have h2 : 1 / 3 < ‖z - a‖ := by
        have : ‖a‖ ≤ ‖z - a‖ + ‖z‖ := by
          calc ‖a‖ = ‖z - (z - a)‖ := by simp
            _ ≤ ‖z‖ + ‖z - a‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        linarith
      have h3 : 1 ≤ (1 / 3 : ℝ)⁻¹ * ‖z - a‖ := by
        rw [one_div, inv_inv]; linarith
      have hpos : 0 < ‖z - a‖ := by linarith
      show _ = Real.log ‖a - z‖
      rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact h3), norm_sub_rev a z,
        ← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      field_simp
    rw [Real.circleAverage_congr_sphere this]
    exact circleAverage_log_norm_sub_const₀ (by linarith)
  have e4 : circCov 0 1 0 1 = 0 := by
    unfold circCov
    have : Set.EqOn (circLog 0 1) (fun _ => (0:ℝ)) (Metric.sphere (0:ℂ) |1|) := by
      intro a ha
      rw [Metric.mem_sphere, abs_one, dist_zero_right] at ha
      rw [circLog_eq one_ne_zero]
      simp [ha]
    rw [Real.circleAverage_congr_sphere this, Real.circleAverage_const]
  unfold incCov
  rw [e1, e2, e3, e4]
  rw [one_div, Real.log_inv]; ring

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- Chebyshev for `h_{1/3}(z)` of a normalized whole-plane GFF, `‖z‖ < 1/3` -/
theorem prob_circleAvg_third_gt [IsProbabilityMeasure P] (hn : IsNormalizedWPGFF h P) (z : ℂ)
    (hz : ‖z‖ < 1 / 3) {A : ℝ} (hA : 0 < A) :
    P {ω | A < |circleAvg (h ω) (1 / 3) z|} ≤ ENNReal.ofReal (Real.log 3 / A ^ 2) := by
  have hh := hn.1
  have hmap := (map_cInc hh (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1) z 0).1
  rw [incCov_zero_third z hz] at hmap
  have hX : Measurable (cInc h (1 / 3) z 1 0) := measurable_cInc hh _ _ _ _
  have hL : MemLp (cInc h (1 / 3) z 1 0) 2 P := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).1 ?_
    rw [hmap]; exact memLp_id_gaussianReal 2
  have hmean : P[cInc h (1 / 3) z 1 0] = 0 := by
    have : ∫ x, x ∂(P.map (cInc h (1 / 3) z 1 0)) = ∫ ω, cInc h (1 / 3) z 1 0 ω ∂P :=
      integral_map hX.aemeasurable aestronglyMeasurable_id
    rw [← this, hmap, integral_id_gaussianReal]
  have hvar : Var[cInc h (1 / 3) z 1 0; P] = Real.log 3 := by
    rw [(map_cInc hh (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1) z 0).2,
      incCov_zero_third z hz]
  have hch := meas_ge_le_variance_div_sq hL hA
  rw [hmean, hvar] at hch
  refine le_trans (measure_mono_ae ?_) hch
  filter_upwards [hn.2] with ω h0 hω
  have : cInc h (1 / 3) z 1 0 ω = circleAvg (h ω) (1 / 3) z := by
    unfold cInc; rw [h0]; ring
  show A ≤ |cInc h (1 / 3) z 1 0 ω - 0|
  rw [this, sub_zero]; exact le_of_lt hω

end

/-- **Proposition 4.8, `j = 0`**: `P[E_{z,0}] ≥ 1/2` for `A` large (normalized whole-plane GFF, `‖z‖ < 1/3`). -/
theorem prop48_Ez0_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ A₀ : ℝ, ∀ p : EvPar, p.D = Dm → p.γ = γ → A₀ ≤ p.A →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC},
      IsNormalizedWPGFF h P → ∀ z : ℂ, ‖z‖ < 1 / 3 →
        ENNReal.ofReal (1 / 2) ≤ P (h ⁻¹' Ez0 p (P.map h) z) := by
  have hδ : ENNReal.ofReal (1 / 12) ≠ 0 := (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  obtain ⟨A8, -, H8⟩ := prob_cond8_compl_le hδ
  obtain ⟨A9, -, H9⟩ := prob_cond9Out_compl_le hδ
  obtain ⟨A69, H69⟩ := lemma_6_9 hγ0 hγ2 hD (q := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨max (max (max A8 A9) A69) (max 1 (12 * Real.log 3)), fun p hDp hγp hp Ω _ P _ h hn z hz => ?_⟩
  have hA8 : A8 ≤ p.A := le_trans (by simp) hp
  have hA9 : A9 ≤ p.A := le_trans (by simp) hp
  have hA69 : A69 ≤ p.A := le_trans (by simp) hp
  have hA1 : 1 ≤ p.A := le_trans (by simp) hp
  have hA12 : 12 * Real.log 3 ≤ p.A := le_trans (by simp) hp
  have hh := hn.1
  have b8 := H8 p hA8 P hh z 0
  have b9 := H9 p hA9 P hh z 0
  have b1 : P (h ⁻¹' (cond1Zero p z)ᶜ) ≤ ENNReal.ofReal (1 / 12) := by
    have := prob_circleAvg_third_gt hn z hz (A := p.A) (by linarith)
    refine le_trans (measure_mono ?_) (this.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      simp only [mem_preimage, mem_compl_iff, cond1Zero, mem_ofPred_eq, not_le] at hω
      exact hω
    · rw [div_le_iff₀ (by positivity)]
      have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      nlinarith
  have hq' := (H69 p hDp hγp hA69 P hh (μ := P.map h) rfl z 0).2.2 (traceSigma z (epsJ 0)) (traceSigma_le z _)
  have hμ : IsProbabilityMeasure (P.map h) := ⟨by rw [Measure.map_apply hh.measurable MeasurableSet.univ]; simp⟩
  have b10 : P (h ⁻¹' (cond10Zero p (P.map h) z)ᶜ) ≤ ENNReal.ofReal (1 / 4) := by
    rw [← Measure.map_apply hh.measurable (measurableSet_cond10Zero p _ z).compl,
      prob_compl_eq_one_sub (measurableSet_cond10Zero p _ z)]
    have e1 : (ENNReal.ofReal (3 / 4) : ℝ≥0∞) ≤ (P.map h) (cond10Zero p (P.map h) z) := hq'
    calc (1 : ℝ≥0∞) - (P.map h) (cond10Zero p (P.map h) z) ≤ 1 - ENNReal.ofReal (3 / 4) :=
          tsub_le_tsub_left e1 1
      _ = ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; congr 1; norm_num
  have hmain : P (h ⁻¹' (Ez0 p (P.map h) z)ᶜ) ≤ ENNReal.ofReal (1 / 2) := by
    unfold Ez0
    refine (prob_preimage_compl_inter_le P h _ _).trans ?_
    have e : ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 12) + ENNReal.ofReal (1 / 12) +
        ENNReal.ofReal (1 / 12) + ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num
    rw [e]
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) b10
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) b9
    exact add_le_add b1 b8
  have hmeas : MeasurableSet (Ez0 p (P.map h) z) :=
    (((measurableSet_cond1Zero p z).inter (measurableSet_cond8 p z 0)).inter
      (measurableSet_cond9Out p z 0)).inter (measurableSet_cond10Zero p _ z)
  have := ofReal_one_sub_le_of_compl_le (hmeas.preimage hh.measurable).nullMeasurableSet
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hmain
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this

end LQGBallBdyDim
