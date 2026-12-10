import LQGBallBdyDim.Internal.Sec5.Close.Prop519Witness
import LQGBallBdyDim.Internal.Sec5.TwoPt.Htwo

/-!
# Proposition 5.19, unconditionally (with the witnessing perfect set)

Gwynne, arXiv:1909.08588, Proposition 5.19.  `prop_5_19_witness` discharges the hypothesis `htwo` of
`prop_5_19_witness_of_htwo` with `htwo_of_prop52_pkg` (packet S5b), for the *same* constants `(A₀, L₀)` of
`section4_package` (the two-point theorem is stated for any `(A₀, L₀)` with the package property).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

theorem frostman_centre_mem_annulus : ∀ z : ℂ, dist z frostmanCentre ≤ epsJ 6 →
    z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) := by
  intro z hz
  have h6 := epsJ_six_le
  have hd : ‖z - frostmanCentre‖ ≤ 1 / 100 := by rw [← dist_eq_norm]; exact hz.trans h6
  have hc := norm_frostmanCentre
  have h1 : ‖z‖ ≤ ‖z - frostmanCentre‖ + ‖frostmanCentre‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub z frostmanCentre 0
    simpa using this
  have h2 : ‖frostmanCentre‖ ≤ ‖frostmanCentre - z‖ + ‖z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub frostmanCentre z 0
    simpa using this
  rw [norm_sub_rev] at h2
  show 1 / 4 < ‖z - 0‖ ∧ ‖z - 0‖ < 1 / 3
  rw [sub_zero]
  constructor <;> linarith

/-- **Proposition 5.19** (unconditional), with the witnessing closed set `𝒫 ⊆ ∂𝓑_s ∩ 𝒯^α ∩ 𝒯̂^α`. -/
theorem prop_5_19_witness {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm)
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}, DFGPS.IsCircleAvgVersion h P H →
        ∀ {Δ : ℝ}, Δ < 2 - α ^ 2 / 2 - xiGamma γ * (Q γ - α) →
        ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E,
          ENNReal.ofReal s ≤ Blueprint.setDist (Dm (h ω)) (sphere (0 : ℂ) (5 / 6)) (sphere (0 : ℂ) (7 / 8)) ∧
          ∃ X : Set ℂ, IsClosed X ∧
            X ⊆ ballBdy (Dm (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩
              metricThickPts γ (Dm (h ω)) α ∧ ENNReal.ofReal Δ ≤ dimH X := by
  have hαQ : α < Q γ := lt_Q_of_mem_Icc hγ0 hγ2 (Ioo_subset_Icc_self hα)
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hβ0 : 0 ≤ xiGamma γ * (Q γ - α) / 2 := by have := mul_pos hξ (sub_pos.2 hαQ); positivity
  refine prop_5_19_witness_of_htwo hγ0 hγ2 hD hα fun A₀ L₀ hA₀ hL₀ hpkg => ?_
  obtain ⟨S₂, -, hS₂⟩ := htwo_of_prop52_pkg hγ0 hγ2 hD hαQ hβ0 hA₀ hL₀ hpkg
  refine ⟨S₂, fun s hs => ?_⟩
  obtain ⟨R, -, hR⟩ := hS₂ s hs
  exact ⟨kZero A₀ γ R, fun p hpγ hpD hpα hpA hK Ω _ P _ h hh =>
    hR p hpγ hpD hpα hpA hK P h hh epsJ epsJ_zero epsJ_succ frostmanCentre frostman_centre_mem_annulus⟩

end LQGBallBdyDim
