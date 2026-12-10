import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Euclid
import LQGBallBdyDim.Internal.Sec2.Upper.Final

/-!
# The interval of Theorem 1.2 and metric thick points with `|α| > 2`

* `mem_Icc_iff_expC_nonneg`: `α ∈ [ξ - √R, ξ + √R] ↔ 0 ≤ 2 - ξ(Q-α) - α²/2`, `R = 4 - 2ξQ + ξ²`
  (`R = 2(2 - ξQ + ξ²/2) > 0`);
* `expC_neg_of_gt_two`, `expC_neg_of_lt_neg_two`: the interval lies in `(-2, 2)`;
* `ae_metricThickPts_empty_of_not_mem_Icc_two`: a.s. `T̂^α = ∅` on `∂𝓑_s` for `α ∉ [-2, 2]`, from the
  repaired Hölder event (S1-07).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem expC_eq (γ α : ℝ) :
    expC γ α = ((4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2) - (α - xiGamma γ) ^ 2) / 2 := by
  unfold expC; ring

theorem radicand_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    0 < 4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2 := by
  have := Params.two_sub_xiQ_add_sq_pos hγ0 hγ2
  linarith

theorem mem_Icc_iff_expC_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (α : ℝ) :
    α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)) ↔ 0 ≤ expC γ α := by
  have hR := radicand_pos hγ0 hγ2
  set R := 4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2 with hRdef
  rw [expC_eq, ← hRdef]
  constructor
  · rintro ⟨h1, h2⟩
    have : |α - xiGamma γ| ≤ Real.sqrt R := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : (α - xiGamma γ) ^ 2 ≤ R := by
      have := (Real.le_sqrt (abs_nonneg _) hR.le).1 this
      rwa [sq_abs] at this
    linarith
  · intro h
    have h3 : (α - xiGamma γ) ^ 2 ≤ R := by linarith
    have := Real.abs_le_sqrt h3
    obtain ⟨a, b⟩ := abs_le.1 this
    exact ⟨by linarith, by linarith⟩

theorem expC_neg_of_gt_two {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α : ℝ} (hα : 2 < α) :
    expC γ α < 0 := by
  have h1 := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  have h2 := Params.xi_lt_one hγ0 hγ2
  unfold expC
  nlinarith [mul_pos (sub_pos.2 hα) (show 0 < (α + 2) / 2 - xiGamma γ by linarith)]

theorem expC_neg_of_lt_neg_two {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α : ℝ} (hα : α < -2) :
    expC γ α < 0 := by
  have h0 := Params.xi_pos hγ0
  have h2 := Params.Q_gt_two hγ0 hγ2
  unfold expC
  nlinarith [mul_pos (show 0 < -2 - α by linarith) (show 0 < xiGamma γ + (2 - α) / 2 by linarith),
    mul_pos h0 (show 0 < Q γ + 2 by linarith)]

theorem two_mem_of_mem_Icc {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {α : ℝ}
    (hα : α ∈ Icc (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) : -2 ≤ α ∧ α ≤ 2 := by
  have h := (mem_Icc_iff_expC_nonneg hγ0 hγ2 α).1 hα
  constructor
  · by_contra hc
    exact absurd h (not_le.2 (expC_neg_of_lt_neg_two hγ0 hγ2 (not_le.1 hc)))
  · by_contra hc
    exact absurd h (not_le.2 (expC_neg_of_gt_two hγ0 hγ2 (not_le.1 hc)))

theorem ae_metricThickPts_inter_annV_empty {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {α : ℝ}
    (hα : ¬ (-2 ≤ α ∧ α ≤ 2)) (n : ℕ) :
    ∀ᵐ ω ∂P, metricThickPts γ (Dm (h ω)) α ∩ upperAnnV n = ∅ := by
  have hξ := Params.xi_pos hγ0
  have hbd : Bornology.IsBounded (upperAnnV n) :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (n : ℝ) + 1)).subset (annV_subset_closedBall n)
  rcases not_and_or.1 hα with hlow | hhigh
  · -- α < -2
    have hα : α < -2 := not_le.1 hlow
    set ζ : ℝ := xiGamma γ * (-α - 2) / 4 with hζ
    have hζ0 : 0 < ζ := by
      have : 0 < -α - 2 := by linarith
      rw [hζ]; positivity
    filter_upwards [ae_eventually_holderEvent hγ0 hγ2 hD P hh hbd hζ0] with ω hω
    refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzV⟩ => ?_
    have hband := metricThickPts_eventually_band hz hζ0
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := (((hω.and hband).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists)
    have hH := (hr1 z hzV).1
    have hS := hr2.2
    have hle : r ^ (xiGamma γ * (Q γ + 2) + ζ) ≤ r ^ (xiGamma γ * (Q γ - α) - ζ) := hH.trans hS
    have := (Real.rpow_le_rpow_left_iff_of_base_lt_one hr0.1 hr0.2).1 hle
    rw [hζ] at this
    nlinarith
  · have hα : 2 < α := not_le.1 hhigh
    set ζ : ℝ := xiGamma γ * (α - 2) / 4 with hζ
    have hζ0 : 0 < ζ := by
      have : 0 < α - 2 := by linarith
      rw [hζ]; positivity
    filter_upwards [ae_eventually_holderEvent hγ0 hγ2 hD P hh hbd hζ0] with ω hω
    refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzV⟩ => ?_
    have hband := metricThickPts_eventually_band hz hζ0
    obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := (((hω.and hband).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists)
    have hH := (hr1 z hzV).2
    have hS := hr2.1
    have hle : r ^ (xiGamma γ * (Q γ - α) + ζ) ≤ r ^ (xiGamma γ * (Q γ - 2) - ζ) := hS.trans hH
    have := (Real.rpow_le_rpow_left_iff_of_base_lt_one hr0.1 hr0.2).1 hle
    rw [hζ] at this
    nlinarith

end LQGBallBdyDim

end
