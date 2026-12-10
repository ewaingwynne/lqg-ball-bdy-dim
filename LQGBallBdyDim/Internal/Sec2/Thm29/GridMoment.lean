import LQGBallBdyDim.Internal.Sec2.Thm29.FullEuclid

/-!
# The weighted first moment on the `α`-grid with `F`

Gwynne, arXiv:1909.08588, Theorem 2.9 and Proposition 2.7 (2.25) with `F` (paper.txt:L804-L852,
L1027-L1072): `E[S_ε(z)^p 1_{worstEventF}] ≤ (N+1) ε^{2+b}` provided the exponents
`(ξ(Q-α)-ζ)p + ξ(Q-α) + α²/2 + q_α + rζ(2ζ) - ζ - η` are `≥ 2 + b` on `[-2,2]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem grid_moment_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (rζ : ℝ → ℝ)
    {V K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hKV : K ⊆ V) {ζ : ℝ} (hζ : 0 < ζ)
    (h1V : ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + 2 * ζ)) (ε ^ (xiGamma γ * (Q γ - α) - 2 * ζ))} ≤
        ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ (2 * ζ) + rε ε)))
    (h2V : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
      Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    (s : ℝ) {η p b : ℝ} (hη : 0 < η) (hp : 0 ≤ p)
    (hE : ∀ α ∈ Icc (-2 : ℝ) 2, 2 + b ≤ (xiGamma γ * (Q γ - α) - ζ) * p +
      (xiGamma γ * (Q γ - α) + (α ^ 2 / 2 + q α + rζ (2 * ζ)) - ζ - η)) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ z ∈ K,
      ∫⁻ ω, (h ⁻¹' worstEventF γ Dm s ζ F z ε).indicator
        (fun ω => ENNReal.ofReal (supDistBall (Dm (h ω)) z ε) ^ p) ω ∂P ≤
        ENNReal.ofReal (((gridN γ ζ : ℝ) + 1) * ε ^ (2 + b)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  obtain ⟨ε₁, hε₁, H⟩ := grid_prop_210 hγ0 hγ2 hD hh F hFm q rζ hK hK0 hKV hζ h1V h2V s hη
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, fun ε hε hεlt z hz => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hεε : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  set N := gridN γ ζ with hN
  set c : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - gridAlpha γ ζ j) - ζ)) ^ p with hc
  have hmeasE : ∀ j, MeasurableSet (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)) :=
    fun j => hh.1.measurable ((measurableSet_onePointEvent hD.measurable s ζ _ z hε).inter (hFm ε z))
  have hpt : ∀ ω, (h ⁻¹' worstEventF γ Dm s ζ F z ε).indicator
      (fun ω => ENNReal.ofReal (supDistBall (Dm (h ω)) z ε) ^ p) ω ≤
      ∑ j ∈ Finset.range (N + 1),
        (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)).indicator (fun _ => c j) ω := by
    intro ω
    by_cases hω : ω ∈ h ⁻¹' worstEventF γ Dm s ζ F z ε
    · rw [Set.indicator_of_mem hω]
      have hω' := worstEventF_subset_biUnion γ Dm s ζ F z ε hω
      simp only [Set.mem_iUnion, Set.mem_preimage] at hω'
      obtain ⟨j, hj, hjω⟩ := hω'
      refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
        (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)).indicator (fun _ => c j) ω)
        (fun _ _ => zero_le) hj)
      rw [Set.indicator_of_mem (show ω ∈ h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)
        from hjω)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hjω.1.2.2) hp
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  calc _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range (N + 1),
        (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)).indicator (fun _ => c j) ω ∂P :=
        lintegral_mono hpt
    _ = ∑ j ∈ Finset.range (N + 1),
          c j * P (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)) := by
        rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hmeasE j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const (hmeasE j)]
    _ ≤ ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal (ε ^ (2 + b)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := H ε hε hεε z hz j hj
        have hαj : gridAlpha γ ζ j ∈ Icc (-2 : ℝ) 2 :=
          ⟨neg_two_le_gridAlpha γ ζ hξ hζ j, gridAlpha_le_two γ ζ j⟩
        set a := gridAlpha γ ζ j with ha
        calc c j * P (h ⁻¹' (onePointEvent γ Dm s ζ a z ε ∩ F ε z))
            ≤ ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - a) - ζ)) ^ p *
                ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - a) + (a ^ 2 / 2 + q a + rζ (2 * ζ)) - ζ - η)) := by
              gcongr
          _ = ENNReal.ofReal ((ε ^ (xiGamma γ * (Q γ - a) - ζ)) ^ p *
                ε ^ (xiGamma γ * (Q γ - a) + (a ^ 2 / 2 + q a + rζ (2 * ζ)) - ζ - η)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hp,
                ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hε.le _) _)]
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]
              exact Real.rpow_le_rpow_of_exponent_ge hε hε1.le (hE a hαj)
    _ = ENNReal.ofReal (((N : ℝ) + 1) * ε ^ (2 + b)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one]
        simp

end LQGBallBdyDim

end
