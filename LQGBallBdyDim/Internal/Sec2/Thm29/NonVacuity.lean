import LQGBallBdyDim.Internal.Sec2.Lemma26
import LQGBallBdyDim.Internal.Sec2.Thm29.RateLemma
import LQGBallBdyDim.Frozen.Defs.SupDistBall

/-!
# Non-vacuity of the hypotheses of Theorem 2.9

`F ≡ univ`, `q ≡ 0` satisfy both hypotheses (S1-38), with the `α`-uniform rate
`rζ ζ = -(r_ζ(ζ) - ζ)` (`rateZeta`), from `lemma_2_6_G` (the `η`-form of Lemma 2.3 for the band) and the
conversion `exists_rate_of_eta`.  Condition (2) holds with `U = B_r(0)`, `r` half the distance from `0` to `V`
(the event `univ` is trivially `σ(h|_{ℂ∖U})`-measurable).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

theorem tendsto_neg_rateZeta_sub (γ : ℝ) :
    Tendsto (fun ζ : ℝ => -(rateZeta γ ζ - ζ)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun ζ : ℝ => -(rateZeta γ ζ - ζ) := by unfold rateZeta; fun_prop
  have h0 : -(rateZeta γ 0 - 0) = 0 := by simp [rateZeta]
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [h0] at this

theorem exists_open_far {V : Set ℂ} (h0 : (0 : ℂ) ∉ closure V) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ V, 2 * r ≤ ‖v‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_closure.isOpen_compl) 0 h0
  refine ⟨r / 2, by linarith, fun v hv => ?_⟩
  by_contra hlt
  push_neg at hlt
  have : v ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  exact hball this (subset_closure hv)

theorem thm29_hyp_satisfiable {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) :
    ( ∃ rζ : ℝ → ℝ, Tendsto rζ (𝓝[>] 0) (𝓝 0) ∧ ∀ α ∈ Icc (-2 : ℝ) 2,
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
        ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
          P {ω | h ω ∈ (univ : Set DistC) ∧ supDistBall (D (h ω)) z ε ∈
              Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
            ENNReal.ofReal (ε ^ (α ^ 2 / 2 + 0 + rζ ζ + rε ε))) ∧
    ( ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∃ δ > 0, ∀ u ∈ U, ∀ v ∈ V, δ ≤ dist u v) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V, Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' (univ : Set DistC))) := by
  refine ⟨⟨fun ζ => -(rateZeta γ ζ - ζ), tendsto_neg_rateZeta_sub γ, ?_⟩, ?_⟩
  · intro α hα ζ hζ V hV hVb hV0
    have hK : IsCompact (closure V) := hVb.isCompact_closure
    set c : ℝ := α ^ 2 / 2 + -(rateZeta γ ζ - ζ) with hc
    set f : V → ℝ → ℝ := fun z ε => (P {ω | h ω ∈ (univ : Set DistC) ∧ supDistBall (D (h ω)) (z : ℂ) ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))}).toReal with hf
    have hf0 : ∀ z ε, 0 ≤ f z ε := fun z ε => ENNReal.toReal_nonneg
    have hf1 : ∀ z ε, f z ε ≤ 1 := fun z ε => by
      have := prob_le_one (μ := P) (s := {ω | h ω ∈ (univ : Set DistC) ∧ supDistBall (D (h ω)) (z : ℂ) ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))})
      exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
    have hη : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z : V, f z ε ≤ ε ^ (c - η) := by
      intro η hη
      obtain ⟨ε₁, hε₁, -, H⟩ := lemma_2_6_G hγ0 hγ2 hD hK hα.2 hα.1 hζ.1 hη
      filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε z
      have := H P h hh ε hε.1 hε.2 z (subset_closure z.2)
      have h2 : P {ω | h ω ∈ (univ : Set DistC) ∧ supDistBall (D (h ω)) (z : ℂ) ε ∈
          Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
          ENNReal.ofReal (ε ^ (α ^ 2 / 2 - (rateZeta γ ζ - ζ) - η)) := by
        refine le_trans (measure_mono ?_) this
        rintro ω ⟨-, h1, h2⟩
        refine ⟨le_trans ?_ h1, h2⟩
        have := Real.exp_le_one_iff.2 (neg_nonpos.2 (Params.xi_pos hγ0).le)
        exact mul_le_of_le_one_left (Real.rpow_nonneg hε.1.le _) this
      have e : c - η = α ^ 2 / 2 - (rateZeta γ ζ - ζ) - η := by rw [hc]; ring
      rw [e]
      exact ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hε.1.le _) h2
    obtain ⟨r, hr, hbound⟩ := exists_rate_of_eta f c hf0 hf1 hη
    refine ⟨r, hr, fun z hz ε hε => ?_⟩
    have := hbound ⟨z, hz⟩ ε hε
    rw [hf] at this
    have e : α ^ 2 / 2 + 0 + -(rateZeta γ ζ - ζ) + r ε = c + r ε := by rw [hc]; ring
    show P _ ≤ ENNReal.ofReal (ε ^ (α ^ 2 / 2 + 0 + -(rateZeta γ ζ - ζ) + r ε))
    rw [e]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg hε.le _)).2 this
  · intro V hV hVb hV0
    obtain ⟨r, hr, hfar⟩ := exists_open_far hV0
    refine ⟨Metric.ball 0 r, Metric.isOpen_ball, Metric.mem_ball_self hr, ⟨r, hr, fun u hu v hv => ?_⟩,
      1, one_pos, fun ε _ z _ => ⟨univ, MeasurableSet.univ, by simp⟩⟩
    rw [Metric.mem_ball, dist_zero_right] at hu
    have := hfar v hv
    rw [dist_eq_norm, norm_sub_rev]
    have := norm_sub_norm_le v u
    linarith

end LQGBallBdyDim

end
