import LQGBallBdyDim.Internal.Sec2.Upper.Euclid
import LQGBallBdyDim.Internal.Sec2.Upper.Quantum
import LQGMetricKPZ.Internal.Sec2.Lem21

/-!
# Theorem 1.1, upper bounds: reduction to bounded regions away from `0`

Gwynne, arXiv:1909.08588, proof of Theorem 1.1 upper bound (paper.txt:L853-L860; S1-29 (a)).

`∂𝓑_s` does not contain `0` (`D(0,0) = 0 ≠ s`), so it is covered by the countably many annular regions
`V_n = {1/(n+1) < |z| < n+1}`; countable stability of `dim_H` and of `dim^γ_H` (`dimQ_iUnion_eq`) reduce
the two statements to `ae_dimH_ballBdy_inter_le_add` / `ae_dimQ_ballBdy_inter_le` on each `V_n`, and the
tolerances `κ_m = 1/(m+1)` resp. `p_m ↓ d_γ - 1` are removed by a countable intersection.

* `upper_euclid`: a.s. `dim_H ∂𝓑_s ≤ 2 - ξQ + ξ²/2`;
* `upper_quantum`: a.s. `dim^γ_H ∂𝓑_s ≤ d_γ - 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- The annular region `V_n = {1/(n+1) < |z| < n+1}`. -/
def upperAnnV (n : ℕ) : Set ℂ := {z | 1 / ((n : ℝ) + 1) < ‖z‖ ∧ ‖z‖ < (n : ℝ) + 1}

/-- The compact annulus `K_n = {1/(2(n+1)) ≤ |z| ≤ n+2}` (contains the `δ_n`-neighbourhood of `V_n`). -/
def annK (n : ℕ) : Set ℂ := {z | 1 / (2 * ((n : ℝ) + 1)) ≤ ‖z‖ ∧ ‖z‖ ≤ (n : ℝ) + 2}

theorem isCompact_annK (n : ℕ) : IsCompact (annK n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (n : ℝ) + 2)).subset fun z hz => ?_
    simpa using hz.2

theorem zero_notMem_annK (n : ℕ) : (0 : ℂ) ∉ annK n := by
  intro h
  have := h.1
  simp only [norm_zero] at this
  have : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
  linarith

theorem annV_subset_closedBall (n : ℕ) : upperAnnV n ⊆ closedBall (0 : ℂ) ((n : ℝ) + 1) := by
  intro z hz
  simpa using hz.2.le

theorem annV_nbhd (n : ℕ) : ∀ y ∈ upperAnnV n, ∀ z : ℂ,
    dist y z < min (1 / (2 * ((n : ℝ) + 1))) 1 → z ∈ annK n := by
  intro y hy z hz
  have h1 : dist y z < 1 / (2 * ((n : ℝ) + 1)) := hz.trans_le (min_le_left _ _)
  have h2 : dist y z < 1 := hz.trans_le (min_le_right _ _)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e1 : ‖y‖ - ‖z‖ ≤ dist y z := by
    rw [dist_eq_norm]; exact norm_sub_norm_le _ _
  have e2 : ‖z‖ - ‖y‖ ≤ dist y z := by
    rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
  have e3 : 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) - 1 / (2 * ((n : ℝ) + 1)) := by
    field_simp; ring
  constructor
  · linarith [hy.1]
  · linarith [hy.2]

theorem ballBdy_eq_iUnion {D : ContMetric} {s : ℝ} (hs : 0 < s) :
    ballBdy D s = ⋃ n : ℕ, (ballBdy D s ∩ upperAnnV n) := by
  refine Set.Subset.antisymm (fun w hw => ?_) (Set.iUnion_subset fun n => Set.inter_subset_left)
  have hw0 : w ≠ 0 := by
    intro h0
    have := ballBdy_subset_sphere D s hw
    simp only [Set.mem_ofPred_eq, h0] at this
    rw [D.2.self_eq_zero 0] at this
    linarith
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨n, hn1⟩ := exists_nat_ge (max ‖w‖ (1 / ‖w‖))
  refine Set.mem_iUnion.2 ⟨n, hw, ?_, ?_⟩
  · have : 1 / ‖w‖ ≤ n := (le_max_right _ _).trans hn1
    rw [div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ hn] at this
    nlinarith
  · have : ‖w‖ ≤ n := (le_max_left _ _).trans hn1
    linarith

/-- **Theorem 1.1, Euclidean upper bound.** -/
theorem upper_euclid {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P, dimH (ballBdy (D (h ω)) s) ≤
      ENNReal.ofReal (2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2) := by
  set c : ℝ := 2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2 with hc
  have hall : ∀ᵐ ω ∂P, ∀ (n m : ℕ), dimH (ballBdy (D (h ω)) s ∩ upperAnnV n) ≤
      ENNReal.ofReal (c + 1 / ((m : ℝ) + 1)) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro m
    exact ae_dimH_ballBdy_inter_le_add hγ0 hγ2 hD P hh s (V := upperAnnV n) (K := annK n)
      (R := (n : ℝ) + 1) (δ := min (1 / (2 * ((n : ℝ) + 1))) 1) (by positivity) (isCompact_annK n)
      (zero_notMem_annK n) (annV_subset_closedBall n) (lt_min (by positivity) one_pos) (annV_nbhd n)
      (κ := 1 / ((m : ℝ) + 1)) (by positivity)
  filter_upwards [hall] with ω hω
  rw [ballBdy_eq_iUnion hs, dimH_iUnion]
  refine iSup_le fun n => ?_
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (c + 1 / ((m : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal c)) := by
    have h1 : Tendsto (fun m : ℕ => c + 1 / ((m : ℝ) + 1)) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  exact ge_of_tendsto' hlim fun m => hω n m

/-- **Theorem 1.1, quantum upper bound.** -/
theorem upper_quantum {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s) ≤
      ENNReal.ofReal (dGamma γ - 1) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  have hQg : 0 < (Q γ - γ) / xiGamma γ := div_pos (Params.Q_sub_gamma_pos hγ0 hγ2) hξ
  set τ : ℝ := (Q γ - γ) / xiGamma γ with hτ
  have hall : ∀ᵐ ω ∂P, ∀ (n m : ℕ), LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ upperAnnV n) ≤
      ENNReal.ofReal (dGamma γ - 1 + τ / ((m : ℝ) + 1)) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro m
    have hm : 0 < τ / ((m : ℝ) + 1) := by positivity
    refine ae_dimQ_ballBdy_inter_le hγ0 hγ2 hD P hh s (V := upperAnnV n) (K := annK n)
      (R := (n : ℝ) + 1) (δ := min (1 / (2 * ((n : ℝ) + 1))) 1) (by positivity) (isCompact_annK n)
      (zero_notMem_annK n) (annV_subset_closedBall n) (lt_min (by positivity) one_pos) (annV_nbhd n)
      (p := dGamma γ - 1 + τ / ((m : ℝ) + 1)) (by linarith) ?_
    have : τ / ((m : ℝ) + 1) ≤ τ := div_le_self hQg.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    linarith
  filter_upwards [hall] with ω hω
  rw [ballBdy_eq_iUnion hs, LQGMetricKPZ.Internal.dimQ_iUnion_eq]
  refine iSup_le fun n => ?_
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (dGamma γ - 1 + τ / ((m : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal (dGamma γ - 1))) := by
    have h1 : Tendsto (fun m : ℕ => dGamma γ - 1 + τ * (1 / ((m : ℝ) + 1))) atTop
        (𝓝 (dGamma γ - 1 + τ * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at h1
    have h2 : (fun m : ℕ => dGamma γ - 1 + τ * (1 / ((m : ℝ) + 1))) =
        fun m : ℕ => dGamma γ - 1 + τ / ((m : ℝ) + 1) := by
      funext m; rw [mul_one_div]
    rw [h2] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1
  exact ge_of_tendsto' hlim fun m => hω n m

end LQGBallBdyDim

end
