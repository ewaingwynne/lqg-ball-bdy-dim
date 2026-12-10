import LQGBallBdyDim.Internal.Sec5.Close.Prop519Inst

/-!
# Proposition 5.19 with the witnessing perfect set (conditional on the two-point estimate)

Gwynne, arXiv:1909.08588, Proposition 5.19 and Lemma 5.18 (`source/paper.txt` L2865-L3010).

`prop_5_19_witness_of_htwo`: from `prop_5_19_inst_of_htwo` and Lemma 5.18 (`lemma_5_18`): there is `S > 1` such that for
every `s > S`, every normalized whole-plane GFF `h` with a continuous version `H` of its circle-average process, and
`Δ < 2 - α²/2 - ξ(Q - α)`, there is a measurable event `E` of positive probability on which
`D_h(∂B_{5/6}, ∂B_{7/8}) ≥ s` and the *closed* set `𝒫 ⊆ ∂𝓑_s ∩ 𝒯^α ∩ 𝒯̂^α` has `dim_H 𝒫 ≥ Δ`.

The two-point estimate is the hypothesis `htwo`: Proposition 5.2 in the `htwo` shape of `prop_5_19_of_estimates`,
for the constants `(A₀, L₀)` of Proposition 4.8 (any `(A₀, L₀)` with the property `section4_package` provides) and
`K ≥ K₁`.  It is the output expected of packet S5b (`Internal/Sec5/TwoPt/`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

/-- **Proposition 5.19 with the witnessing perfect set**, conditional on the two-point estimate `htwo`. -/
theorem prop_5_19_witness_of_htwo {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm)
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)))
    (htwo : ∀ A₀ L₀ : ℝ, 0 < A₀ → 1 ≤ L₀ →
      (∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → A₀ ≤ p.K → Prop48Lower p L₀) →
      ∃ S₂ : ℝ, ∀ s : ℝ, S₂ < s → ∃ K₁ : ℝ, ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → K₁ ≤ p.K →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
          IsNormalizedWPGFF h P →
          ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧ (∃ B, ∀ t, |ρ t| ≤ B) ∧
            ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice epsJ frostmanCentre n,
              ∀ w ∈ frostmanLattice epsJ frostmanCentre n, z ≠ w →
                P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n z ∩
                    h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n w) ≤
                  ENNReal.ofReal (dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α)) - ρ (dist z w))) *
                    (P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n z) *
                      P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n w))) :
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
  set β : ℝ := xiGamma γ * (Q γ - α) / 2 with hβdef
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hβ0 : 0 < β := by have := mul_pos hξ (sub_pos.2 hαQ); positivity
  obtain ⟨A₀, L₀, S, hA₀, hL₀, hpkg, hS, H519⟩ := prop_5_19_inst_of_htwo hγ0 hγ2 hD hα
  obtain ⟨S₂, hS₂⟩ := htwo A₀ L₀ hA₀ hL₀ hpkg
  refine ⟨max S S₂, lt_max_of_lt_left hS, fun s hs Ω _ P _ h hh H hH Δ hΔ => ?_⟩
  obtain ⟨K₀, hK₀nn, hK₀⟩ := H519 s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨K₁, hK₁⟩ := hS₂ s (lt_of_le_of_lt (le_max_right _ _) hs)
  set p : EvPar := ⟨γ, Dm, α, A₀, max K₀ K₁⟩ with hp
  have hKp : K₀ ≤ p.K := le_max_left _ _
  have hKp1 : K₁ ≤ p.K := le_max_right _ _
  obtain ⟨E, hEm, hEP, hEF, hE⟩ := hK₀ p rfl rfl rfl rfl hKp P h hh (hK₁ p rfl rfl rfl rfl hKp1 P h hh) hΔ
  have hDp : IsStrongLQGMetric p.γ p.D := hD
  have hae := lemma_5_18 hDp hγ0 hA₀ (le_trans hK₀nn hKp) hαQ (s := s) (β := β) (by linarith [lt_of_le_of_lt (le_max_left S S₂) hs, hS])
    hβ0 P h hh hH (P.map h) (Trace.c7can p.A L₀)
  obtain ⟨E', hE'm, hE'E, hE'P, hE'⟩ := exists_event_inter_ae hEm hEP hae
  refine ⟨E', hE'm, hE'P, fun ω hω => ⟨hEF (hE'E hω), _, isClosed_perfectSet _ _ _, hE' ω hω, hE ω (hE'E hω)⟩⟩

end LQGBallBdyDim
end
