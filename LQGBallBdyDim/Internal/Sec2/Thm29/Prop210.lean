import LQGBallBdyDim.Internal.Sec2.Thm29.Transfer

/-!
# Proposition 2.10 (one-point estimate for `E^α_ε(z) ∩ F^ε(z)`)

Gwynne, arXiv:1909.08588, Proposition 2.10 (paper.txt:L1073-L1099), `η`-form, with the slack of S1-31 (i):
hypothesis (1) of Theorem 2.9 at the band parameter `ζ' > ζ` controls the "short range" event
`{h ∈ F^ε(z), S_ε(z) ∈ [e^{-ξ} ε^{e+ζ}, ε^{e-ζ}]}` once `ε` is small; `F^ε(z)` is invariant under the shift
`h ↦ h + xφ` (hypothesis (2), `shift_inv_ae`, S1-31 (ii), S1-35); the rest is `lemma_2_6_F` and `transfer_bound`.

* `prop_2_10`: for `K ⊆ V` compact, `0 ∉ K`, `ε` small, `z ∈ K`:
  `P[h ∈ E^α_ε(z) ∩ F^ε(z)] ≤ ε^{ξ(Q-α) + c - ζ - η}` where `ε^c` is the exponent of hypothesis (1).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem prop_2_10 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) {V K : Set ℂ} (hK : IsCompact K)
    (hK0 : (0 : ℂ) ∉ K) (hKV : K ⊆ V) {α c ζ ζ' : ℝ} (hζ : 0 < ζ) (hζζ' : ζ < ζ')
    (h1V : ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ')) (ε ^ (xiGamma γ * (Q γ - α) - ζ'))} ≤
        ENNReal.ofReal (ε ^ (c + rε ε)))
    (h2V : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
      Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    (s : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ z ∈ K,
      P (h ⁻¹' (onePointEvent γ Dm s ζ α z ε ∩ F ε z)) ≤
        ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - α) + c - ζ - η)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  obtain ⟨rε, hrε, hbd⟩ := h1V
  obtain ⟨U, hU, h0U, ε₂, hε₂, hAE⟩ := h2V
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0U
  obtain ⟨r₀, hr₀, hr₀K⟩ := exists_min_norm_pos hK hK0
  set ρ : ℝ := min (min (r / 4) (1 / 4)) (r₀ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
  have hρ4 : ρ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hKρ : ∀ z ∈ K, ρ < ‖z‖ := fun z hz =>
    lt_of_le_of_lt (min_le_right _ _) (by linarith [hr₀K z hz])
  obtain ⟨φ', hφ0, hφ1, hφA, hφS⟩ := exists_bump_phi_supp hρ0 hρ4
  have hcirc : Real.circleAverage (testCont φ') 0 1 = 0 :=
    circleAverage_testCont_eq_zero_of_sphere (fun w hw => by
      have : ‖w‖ = 1 := by simpa using hw
      exact hφS w (by linarith))
  have hφr : ∀ w : ℂ, r / 2 ≤ ‖w‖ → testCont φ' w = 0 := fun w hw => hφS w (by linarith)
  set X : ℝ := c - η / 4 with hX
  -- thresholds
  obtain ⟨ε₃, hε₃, hε₃'⟩ : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₃, -(η / 4) < rε ε := by
    have := hrε.eventually (lt_mem_nhds (show -(η / 4) < 0 by linarith))
    rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at this
    obtain ⟨u, hu, hsub⟩ := this
    exact ⟨u, hu, fun ε hε => hsub hε⟩
  set ε₄ : ℝ := min (min ε₂ ε₃) (min (Real.exp (-(ξ / (ζ' - ζ)))) (1 / 2)) with hε₄
  have hε₄0 : 0 < ε₄ := lt_min (lt_min hε₂ hε₃) (lt_min (Real.exp_pos _) (by norm_num))
  -- the short-range bound
  have hG : ∀ ε : ℝ, 0 < ε → ε < ε₄ → ∀ z ∈ K,
      P {ω | h ω ∈ F ε z ∧ (Real.exp (-ξ) * ε ^ (ξ * (Q γ - α) + ζ) ≤
          supDistBall (Dm (h ω)) z ε ∧ supDistBall (Dm (h ω)) z ε ≤ ε ^ (ξ * (Q γ - α) - ζ))} ≤
        ENNReal.ofReal (ε ^ X) := by
    intro ε hε hεlt z hz
    have hε3 : ε < ε₃ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
    have hεe : ε ≤ Real.exp (-(ξ / (ζ' - ζ))) := (lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))).le
    have hε1 : ε < 1 := by
      have := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _)); linarith
    refine le_trans (measure_mono ?_) ((hbd z (hKV hz) ε hε).trans ?_)
    · rintro ω ⟨hF, hlo, hup⟩
      refine ⟨hF, ?_, ?_⟩
      · refine le_trans ?_ hlo
        have hdd : 0 < ζ' - ζ := by linarith
        have e1 : ε ^ (ζ' - ζ) ≤ Real.exp (-ξ) := by
          calc ε ^ (ζ' - ζ) ≤ (Real.exp (-(ξ / (ζ' - ζ)))) ^ (ζ' - ζ) := Real.rpow_le_rpow hε.le hεe hdd.le
            _ = Real.exp (-ξ) := by
                rw [← Real.exp_mul]; congr 1; field_simp
        have e2 : ε ^ (ξ * (Q γ - α) + ζ') = ε ^ (ξ * (Q γ - α) + ζ) * ε ^ (ζ' - ζ) := by
          rw [← Real.rpow_add hε]; congr 1; ring
        calc ε ^ (ξ * (Q γ - α) + ζ') = ε ^ (ξ * (Q γ - α) + ζ) * ε ^ (ζ' - ζ) := e2
          _ ≤ ε ^ (ξ * (Q γ - α) + ζ) * Real.exp (-ξ) :=
              mul_le_mul_of_nonneg_left e1 (Real.rpow_nonneg hε.le _)
          _ = _ := mul_comm _ _
      · exact hup.trans (Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith))
    · apply ENNReal.ofReal_le_ofReal
      exact Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by
        have := hε₃' ε ⟨hε, hε3⟩; rw [hX]; linarith)
  -- F-invariance
  have hinv : ∀ ε : ℝ, 0 < ε → ε < ε₄ → ∀ z ∈ K,
      ∀ᵐ p ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))),
        addFun (h p.1) (p.2 • testCont φ') ∈ F ε z → h p.1 ∈ F ε z := by
    intro ε hε hεlt z hz
    have hε2 : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
    have := shift_inv_ae hh hr hrU hφr hcirc (hFm ε z) (hAE ε ⟨hε, hε2⟩ z (hKV hz))
    filter_upwards [this] with p hp hx
    exact hp.1 hx
  obtain ⟨ε₅, hε₅, H5⟩ := lemma_2_6_F hγ0 hγ2 hD hh hρ0 (testCont φ') (fun w => hφ0 w)
    (fun w => hφ1 w) hφA hKρ s F hFm hε₄0 hε₄0 hinv hG (θ := η / 4) (by linarith)
  obtain ⟨ε₆, hε₆, H6⟩ := transfer_bound hh hcirc (ξ * (Q γ - α) - ζ + X - η / 4 + η / 4) (η := η / 2)
    (by linarith)
  refine ⟨min (min ε₅ ε₆) (min ε₄ 1), lt_min (lt_min hε₅ hε₆) (lt_min hε₄0 one_pos), ?_⟩
  intro ε hε hεlt z hz
  have hε5 : ε < ε₅ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hε6 : ε < ε₆ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hε4 : ε < ε₄ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  have hA : MeasurableSet (onePointEvent γ Dm s ζ α z ε ∩ F ε z) :=
    (measurableSet_onePointEvent hD.measurable s ζ α z hε).inter (hFm ε z)
  have h5 := H5 ε hε hε5 z hz
  have h6 := H6 ε hε hε6 _ hA (by
    have e : ξ * (Q γ - α) - ζ + X - η / 4 + η / 4 - η / 2 / 2 = ξ * (Q γ - α) - ζ + X - η / 4 := by ring
    rw [e]
    exact h5)
  refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
  exact Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by rw [hX]; linarith)

end LQGBallBdyDim

end
