import LQGBallBdyDim.Internal.Sec2.Thm29.AlphaEuclid
import LQGBallBdyDim.Frozen.Defs.MetricThickPts

/-!
# Theorem 2.9, display (2.43) (for each `α`, almost surely)

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1027-L1072), ruling R6 (`∀ α, ∀ᵐ ω`).

* `α ∈ [-2, 2]`: the Euclidean bound `ae_dimH_gen_inter_metricThick_le`; the quantum bound is Lemma 2.8
  (`dimQ_inter_metricThickPts_le`) applied to the generalised boundary set;
* `α ∉ [-2, 2]`: `T̂^α ∩ ∂𝓑_s = ∅` a.s. (S1-37), so both dimensions are `0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem max_zero_div_eq {L e : ℝ} (he : 0 < e) : max 0 L / e = max 0 (L / e) := by
  rcases le_total 0 L with h | h
  · rw [max_eq_right h, max_eq_right (div_nonneg h he.le)]
  · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h he.le), zero_div]

theorem dimQ_empty (D : ContMetric) : LQGMetricKPZ.dimQ D (∅ : Set ℂ) = 0 := by
  simp [LQGMetricKPZ.dimQ]

theorem thm29_alpha {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (hq : ∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α)
    (h1 : ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rζ : ℝ → ℝ, Tendsto rζ (𝓝[>] 0) (𝓝 0) ∧
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
        ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
          P {ω | h ω ∈ F ε z ∧ supDistBall (D (h ω)) z ε ∈
              Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
            ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ ζ + rε ε)))
    (h2 : ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∃ δ > 0, ∀ u ∈ U, ∀ v ∈ V, δ ≤ dist u v) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V, Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    {s : ℝ} (hs : 0 < s) (α : ℝ) :
    ∀ᵐ ω ∂P,
      dimH (genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α) ≤
        ENNReal.ofReal (max 0 (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α)) ∧
      LQGMetricKPZ.dimQ (D (h ω)) (genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α) ≤
        ENNReal.ofReal (max 0 ((2 - α ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) - 1)) := by
  by_cases hα : α ∈ Icc (-2 : ℝ) 2
  · have hb : 0 < xiGamma γ * (Q γ - α) :=
      mul_pos (Params.xi_pos hγ0) (by linarith [Params.Q_gt_two hγ0 hγ2, hα.2])
    filter_upwards [ae_dimH_gen_inter_metricThick_le hγ0 hγ2 hD P hh F hFm q hs hα (h1 α hα) h2]
      with ω hω
    refine ⟨hω, ?_⟩
    refine (dimQ_inter_metricThickPts_le γ (D (h ω)) α _ hb).trans ?_
    have e : max 0 (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) =
        max 0 ((2 - α ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) - 1) := by
      rw [max_zero_div_eq hb]
      congr 1
      have e2 : 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α =
          (2 - α ^ 2 / 2 - q α) - xiGamma γ * (Q γ - α) := by ring
      rw [e2, sub_div, div_self hb.ne']
    calc _ ≤ ENNReal.ofReal (max 0 (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α)) /
          ENNReal.ofReal (xiGamma γ * (Q γ - α)) := by gcongr
      _ = ENNReal.ofReal (max 0 (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α) /
          (xiGamma γ * (Q γ - α))) := (ENNReal.ofReal_div_of_pos hb).symm
      _ = _ := by rw [e]
  · have hemp : ∀ᵐ ω ∂P, ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) α = ∅ := by
      have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, metricThickPts γ (D (h ω)) α ∩ upperAnnV n = ∅ := by
        rw [ae_all_iff]; intro n
        exact ae_metricThickPts_inter_annV_empty hγ0 hγ2 hD P hh (by simpa using hα) n
      filter_upwards [hall] with ω hω
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hzB, hzT⟩ => ?_
      obtain ⟨n, hn⟩ := mem_iUnion.1 ((ballBdy_eq_iUnion hs (D := D (h ω))) ▸ hzB)
      have : z ∈ metricThickPts γ (D (h ω)) α ∩ upperAnnV n := ⟨hzT, hn.2⟩
      rw [hω n] at this
      exact this
    filter_upwards [hemp] with ω hω
    have hsub : genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α = ∅ :=
      Set.eq_empty_of_subset_empty (hω ▸ Set.inter_subset_inter_left _
        (genBdySet_subset_ballBdy _ _ _ _))
    rw [hsub, dimH_empty, dimQ_empty]
    exact ⟨by simp, by simp⟩

end LQGBallBdyDim

end
