import LQGBallBdyDim.Infrastructure.EssSup
import LQGBallBdyDim.Frozen.Anchors.thm_1_1_euclid_ae_le
import LQGBallBdyDim.Frozen.Anchors.thm_1_1_quantum_ae_le
import LQGBallBdyDim.Frozen.Anchors.xi_gamma_mem_interval
import LQGBallBdyDim.Frozen.Defs.MetricThickPts

/-!
# Theorem 1.1 from Theorem 1.2 at `α = ξ` (Euclidean) and `α = γ` (quantum)

Conditional helpers (distinct names).  The hypothesis `hlower` is the frozen statement
`thm_1_2_euclid_metric_lower` (resp. `thm_1_2_quantum_metric_lower`) specialised to `α = ξ` (resp. `α = γ`),
quantified over `Δ` as in the anchor.

* `thm_1_1_euclid_lower_of`, `thm_1_1_quantum_lower_of`: the Theorem 1.1 lower statements
  (`dimH ∂𝓑_s ≥ dimH (∂𝓑_s ∩ T̂^ξ)`, `dim^γ ∂𝓑_s ≥ dim^γ (∂𝓑_s ∩ T̂^γ)`, by monotonicity).
  The exponents agree: `2 - ξ(Q-ξ) - ξ²/2 = 2 - ξQ + ξ²/2` and
  `(2 - γ²/2)/(ξ(Q-γ)) - 1 = d_γ - 1` (`quantum_exponent_eq_dGamma`).
* `thm_1_1_euclid_of`, `thm_1_1_quantum_of`: the essential-supremum statements, with the sealed `_ae_le`.
* `thm_1_1_euclid_of_lower`, `thm_1_1_quantum_of_lower`: the same from the Theorem 1.1 `_lower` statement.
* `thm_1_1_sqrt83_of`: the values `5/4` and `3` at `γ = √(8/3)` from `d_γ = 4`.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- `ξ > 0` and `d_γ > 2` for `γ ∈ (0,2)`, in the form needed below. -/
theorem xiGamma_mul_dGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    xiGamma γ * dGamma γ = γ ∧ 2 < dGamma γ := by
  have hd := LQGMetricKPZ.Internal.Cor.two_lt_dGamma hγ0 hγ2
  refine ⟨?_, hd⟩
  unfold xiGamma
  field_simp [(by linarith : dGamma γ ≠ 0)]

/-- Euclidean exponent of Theorem 1.2 at `α = ξ` is the exponent of Theorem 1.1. -/
theorem euclid_exponent_eq (γ : ℝ) :
    2 - xiGamma γ * (Q γ - xiGamma γ) - xiGamma γ ^ 2 / 2 = 2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2 := by
  ring

/-- Quantum exponent of Theorem 1.2 at `α = γ` is `d_γ`. -/
theorem quantum_exponent_eq_dGamma {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) :
    (2 - γ ^ 2 / 2) / (xiGamma γ * (Q γ - γ)) - 1 = dGamma γ - 1 := by
  obtain ⟨hxd, hd⟩ := xiGamma_mul_dGamma hγ0 hγ2
  have hd0 : dGamma γ ≠ 0 := by linarith
  have hx0 : xiGamma γ ≠ 0 := by
    intro h; rw [h, zero_mul] at hxd; exact hγ0.ne' hxd.symm
  have hγne : γ ≠ 0 := hγ0.ne'
  have h4 : (4 - γ ^ 2) ≠ 0 := by nlinarith
  have hQ : Q γ - γ = (4 - γ ^ 2) / (2 * γ) := by unfold Q; field_simp; ring
  rw [hQ]
  have : (2 - γ ^ 2 / 2) / (xiGamma γ * ((4 - γ ^ 2) / (2 * γ))) = dGamma γ := by
    rw [div_eq_iff (mul_ne_zero hx0 (div_ne_zero h4 (by positivity)))]
    field_simp
    linear_combination (-(4 - γ ^ 2)) * hxd
  rw [this]

/-- the Euclidean Theorem 1.1 lower statement from Theorem 1.2 (`∂𝓑_s ∩ T̂^ξ`) -/
theorem thm_1_1_euclid_lower_of {γ : ℝ} {D : DistC → ContMetric}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {h : Ω → DistC} {s : ℝ}
    (hlower : ∀ {Δ : ℝ}, Δ < 2 - xiGamma γ * (Q γ - xiGamma γ) - xiGamma γ ^ 2 / 2 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤
          dimH (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) (xiGamma γ)))
    {Δ : ℝ} (hΔ : Δ < 2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (ballBdy (D (h ω)) s) := by
  rw [← euclid_exponent_eq γ] at hΔ
  obtain ⟨E, hE, hPE, hEΔ⟩ := hlower hΔ
  exact ⟨E, hE, hPE, fun ω hω => (hEΔ ω hω).trans (dimH_mono inter_subset_left)⟩

/-- the quantum Theorem 1.1 lower statement from Theorem 1.2 (`∂𝓑_s ∩ T̂^γ`) -/
theorem thm_1_1_quantum_lower_of {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {h : Ω → DistC} {s : ℝ}
    (hlower : ∀ {Δ : ℝ}, Δ < (2 - γ ^ 2 / 2) / (xiGamma γ * (Q γ - γ)) - 1 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤
          LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) γ))
    {Δ : ℝ} (hΔ : Δ < dGamma γ - 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s) := by
  rw [← quantum_exponent_eq_dGamma hγ0 hγ2] at hΔ
  obtain ⟨E, hE, hPE, hEΔ⟩ := hlower hΔ
  exact ⟨E, hE, hPE, fun ω hω => (hEΔ ω hω).trans
    (dimH_mono (Set.image_mono inter_subset_left))⟩

/-- Theorem 1.1, Euclidean (essential supremum), from Theorem 1.2's lower bound at `α = ξ`. -/
theorem thm_1_1_euclid_of {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    (hlower : ∀ {Δ : ℝ}, Δ < 2 - xiGamma γ * (Q γ - xiGamma γ) - xiGamma γ ^ 2 / 2 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤
          dimH (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) (xiGamma γ))) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s)) =
      ENNReal.ofReal (2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2) :=
  esssupP_eq_ofReal_of_bounds P _ _ (thm_1_1_euclid_ae_le hγ0 hγ2 hD P hh hs)
    (fun _ hΔ => thm_1_1_euclid_lower_of P hlower hΔ)

/-- Theorem 1.1, quantum (essential supremum), from Theorem 1.2's lower bound at `α = γ`. -/
theorem thm_1_1_quantum_of {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    (hlower : ∀ {Δ : ℝ}, Δ < (2 - γ ^ 2 / 2) / (xiGamma γ * (Q γ - γ)) - 1 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤
          LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s ∩ metricThickPts γ (D (h ω)) γ)) :
    esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s)) =
      ENNReal.ofReal (dGamma γ - 1) :=
  esssupP_eq_ofReal_of_bounds P _ _ (thm_1_1_quantum_ae_le hγ0 hγ2 hD P hh hs)
    (fun _ hΔ => thm_1_1_quantum_lower_of hγ0 hγ2 P hlower hΔ)

/-- Theorem 1.1, Euclidean (essential supremum), from the Theorem 1.1 `_lower` statement. -/
theorem thm_1_1_euclid_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    (hlower : ∀ {Δ : ℝ}, Δ < 2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (ballBdy (D (h ω)) s)) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s)) =
      ENNReal.ofReal (2 - xiGamma γ * Q γ + xiGamma γ ^ 2 / 2) :=
  esssupP_eq_ofReal_of_bounds P _ _ (thm_1_1_euclid_ae_le hγ0 hγ2 hD P hh hs)
    (fun _ hΔ => hlower hΔ)

/-- Theorem 1.1, quantum (essential supremum), from the Theorem 1.1 `_lower` statement. -/
theorem thm_1_1_quantum_of_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s)
    (hlower : ∀ {Δ : ℝ}, Δ < dGamma γ - 1 →
      ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧
        ∀ ω ∈ E, ENNReal.ofReal Δ ≤ LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s)) :
    esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s)) =
      ENNReal.ofReal (dGamma γ - 1) :=
  esssupP_eq_ofReal_of_bounds P _ _ (thm_1_1_quantum_ae_le hγ0 hγ2 hD P hh hs)
    (fun _ hΔ => hlower hΔ)

/-- `2 - ξQ + ξ²/2 = 5/4` at `γ = √(8/3)`, `d_γ = 4`. -/
theorem euclid_value_sqrt83 (hd : dGamma (Real.sqrt (8 / 3)) = 4) :
    2 - xiGamma (Real.sqrt (8 / 3)) * Q (Real.sqrt (8 / 3)) + xiGamma (Real.sqrt (8 / 3)) ^ 2 / 2 =
      5 / 4 := by
  have hx : xiGamma (Real.sqrt (8 / 3)) = Real.sqrt (8 / 3) / 4 := by unfold xiGamma; rw [hd]
  have h83 : Real.sqrt (8 / 3) ^ 2 = 8 / 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (8 / 3) := Real.sqrt_pos.2 (by norm_num)
  have hQ : Q (Real.sqrt (8 / 3)) = 2 / Real.sqrt (8 / 3) + Real.sqrt (8 / 3) / 2 := rfl
  rw [hx, hQ, div_pow, h83]
  field_simp
  nlinarith [h83]

/-- Theorem 1.1 at `γ = √(8/3)`: the values `5/4` and `3` from `d_γ = 4` and the Theorem 1.1
essential-supremum statements (Euclidean and quantum). -/
theorem thm_1_1_sqrt83_of (hd : dGamma (Real.sqrt (8 / 3)) = 4) {D : DistC → ContMetric}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {h : Ω → DistC} {s : ℝ}
    (heuclid : esssupP P (fun ω => dimH (ballBdy (D (h ω)) s)) =
      ENNReal.ofReal (2 - xiGamma (Real.sqrt (8 / 3)) * Q (Real.sqrt (8 / 3)) +
        xiGamma (Real.sqrt (8 / 3)) ^ 2 / 2))
    (hquantum : esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s)) =
      ENNReal.ofReal (dGamma (Real.sqrt (8 / 3)) - 1)) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s)) = ENNReal.ofReal (5 / 4) ∧
      esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s)) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [heuclid, euclid_value_sqrt83 hd]
  · rw [hquantum, hd]
    norm_num

end LQGBallBdyDim

end
