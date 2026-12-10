import LQGBallBdyDim.Internal.Sec2.Thm29.FullQuantum
import LQGBallBdyDim.Internal.Sec2.Thm29.AlphaEuclid

/-!
# Theorem 2.9, display (2.44) (the supremum over `α ∈ [-2, 2]`)

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1027-L1072), ruling R7 (`α`-uniform rate `rζ`).

`thm29_full` assembles `ae_dimH_genLevel_le` (Euclidean) and `ae_dimQ_genLevel_le` (quantum) over the strata
`𝒴_s^{(k)}`, the regions `V_n` and the parameters `ζ_i = 1/(i+3)`, `η_i = τ_i = 1/(i+1)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem bddAbove_euclid_exponent {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (q : ℝ → ℝ)
    (hq : ∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α) :
    BddAbove (range fun α : Icc (-2 : ℝ) 2 =>
      (2 - xiGamma γ * (Q γ - (α : ℝ)) - (α : ℝ) ^ 2 / 2 - q α)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨α, rfl⟩
  have h1 : 0 ≤ xiGamma γ * (Q γ - (α : ℝ)) :=
    mul_nonneg (Params.xi_pos hγ0).le (by linarith [Params.Q_gt_two hγ0 hγ2, α.2.2])
  have h2 := hq α α.2
  have h3 : 0 ≤ (α : ℝ) ^ 2 / 2 := by positivity
  show _ ≤ (2 : ℝ)
  linarith

theorem bddAbove_quantum_exponent {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (q : ℝ → ℝ)
    (hq : ∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α) :
    BddAbove (range fun α : Icc (-2 : ℝ) 2 =>
      ((2 - (α : ℝ) ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - (α : ℝ))) - 1)) := by
  have he₀ : 0 < xiGamma γ * (Q γ - 2) := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  refine ⟨2 / (xiGamma γ * (Q γ - 2)) - 1, ?_⟩
  rintro _ ⟨α, rfl⟩
  have hξ := Params.xi_pos hγ0
  have hQ := Params.Q_gt_two hγ0 hγ2
  have heα : xiGamma γ * (Q γ - 2) ≤ xiGamma γ * (Q γ - (α : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith [α.2.2]) hξ.le
  have hepos : 0 < xiGamma γ * (Q γ - (α : ℝ)) := lt_of_lt_of_le he₀ heα
  have h2 := hq α α.2
  have h3 : 0 ≤ (α : ℝ) ^ 2 / 2 := by positivity
  show _ ≤ 2 / (xiGamma γ * (Q γ - 2)) - 1
  have : (2 - (α : ℝ) ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - (α : ℝ))) ≤
      2 / (xiGamma γ * (Q γ - 2)) := by
    rcases le_total (2 - (α : ℝ) ^ 2 / 2 - q α) 0 with hN | hN
    · exact (div_nonpos_of_nonpos_of_nonneg hN hepos.le).trans (by positivity)
    · calc (2 - (α : ℝ) ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - (α : ℝ)))
          ≤ 2 / (xiGamma γ * (Q γ - (α : ℝ))) :=
            div_le_div_of_nonneg_right (by linarith) hepos.le
        _ ≤ 2 / (xiGamma γ * (Q γ - 2)) := div_le_div_of_nonneg_left (by norm_num) he₀ heα
  linarith

theorem thm29_full {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (hq : ∀ α ∈ Icc (-2 : ℝ) 2, 0 ≤ q α)
    (h1 : ∃ rζ : ℝ → ℝ, Tendsto rζ (𝓝[>] 0) (𝓝 0) ∧ ∀ α ∈ Icc (-2 : ℝ) 2,
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
        ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
          P {ω | h ω ∈ F ε z ∧ supDistBall (D (h ω)) z ε ∈
              Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
            ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ ζ + rε ε)))
    (h2 : ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∃ δ > 0, ∀ u ∈ U, ∀ v ∈ V, δ ≤ dist u v) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V, Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P,
      dimH (genBdySet (D (h ω)) s F (h ω)) ≤
        ENNReal.ofReal (max 0 (⨆ α : Icc (-2 : ℝ) 2,
          (2 - xiGamma γ * (Q γ - α) - (α : ℝ) ^ 2 / 2 - q α))) ∧
      LQGMetricKPZ.dimQ (D (h ω)) (genBdySet (D (h ω)) s F (h ω)) ≤
        ENNReal.ofReal (max 0 (⨆ α : Icc (-2 : ℝ) 2,
          ((2 - (α : ℝ) ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) - 1))) := by
  obtain ⟨rζ, hrζ, h1'⟩ := h1
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  have hQ := Params.Q_gt_two hγ0 hγ2
  have he₀ : 0 < xiGamma γ * (Q γ - 2) := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  set M₁ : ℝ := ⨆ α : Icc (-2 : ℝ) 2, (2 - xiGamma γ * (Q γ - (α : ℝ)) - (α : ℝ) ^ 2 / 2 - q α) with hM₁
  set M₂ : ℝ := ⨆ α : Icc (-2 : ℝ) 2,
    ((2 - (α : ℝ) ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - (α : ℝ))) - 1) with hM₂
  have hM₁le : ∀ α ∈ Icc (-2 : ℝ) 2, 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α ≤ M₁ :=
    fun α hα => le_ciSup (f := fun α : Icc (-2 : ℝ) 2 =>
      (2 - xiGamma γ * (Q γ - (α : ℝ)) - (α : ℝ) ^ 2 / 2 - q α))
      (bddAbove_euclid_exponent hγ0 hγ2 q hq) ⟨α, hα⟩
  have hM₂le : ∀ α ∈ Icc (-2 : ℝ) 2, (2 - α ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) - 1 ≤ M₂ :=
    fun α hα => le_ciSup (f := fun α : Icc (-2 : ℝ) 2 =>
      ((2 - (α : ℝ) ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - (α : ℝ))) - 1))
      (bddAbove_quantum_exponent hγ0 hγ2 q hq) ⟨α, hα⟩
  set ζs : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 3) with hζs
  set ηs : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1) with hηs
  have hζ0 : ∀ i, 0 < ζs i := fun i => by positivity
  have hη0 : ∀ i, 0 < ηs i := fun i => by positivity
  have hζ' : ∀ i, 2 * ζs i ∈ Ioo (0 : ℝ) 1 := fun i => by
    refine ⟨by have := hζ0 i; linarith, ?_⟩
    have : ζs i ≤ 1 / 3 := by
      rw [hζs]; simp only; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  -- common data of the strata
  have hdata : ∀ (i n : ℕ), (∀ α ∈ Icc (-2 : ℝ) 2, ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧
        ∀ z ∈ bigV n, ∀ ε : ℝ, 0 < ε →
        P {ω | h ω ∈ F ε z ∧ supDistBall (D (h ω)) z ε ∈
          Icc (ε ^ (xiGamma γ * (Q γ - α) + 2 * ζs i)) (ε ^ (xiGamma γ * (Q γ - α) - 2 * ζs i))} ≤
          ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ (2 * ζs i) + rε ε))) ∧
      (∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ bigV n,
        Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z)) := by
    intro i n
    refine ⟨fun α hα => h1' α hα (2 * ζs i) (hζ' i) (bigV n) (isOpen_bigV n) (isBounded_bigV n)
      (zero_notMem_closure_bigV n), ?_⟩
    obtain ⟨U, hU, h0U, -, ε₀, hε₀, hAE⟩ := h2 (bigV n) (isOpen_bigV n) (isBounded_bigV n)
      (zero_notMem_closure_bigV n)
    exact ⟨U, hU, h0U, ε₀, hε₀, hAE⟩
  -- Euclidean part
  have hEuc : ∀ᵐ ω ∂P, ∀ (i n k : ℕ), dimH (genLevel (D (h ω)) s F (h ω) k ∩ upperAnnV n) ≤
      ENNReal.ofReal (max 0 (M₁ - rζ (2 * ζs i) + ζs i + 3 * ηs i)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    obtain ⟨h1V, h2V⟩ := hdata i n
    exact ae_dimH_genLevel_le hγ0 hγ2 hD hh F hFm q rζ s (V := bigV n) (K := annK n) (Vr := upperAnnV n)
      (R := (n : ℝ) + 1) (δV := min (1 / (2 * ((n : ℝ) + 1))) 1) (by positivity) (isCompact_annK n)
      (zero_notMem_annK n) (annK_subset_bigV n) (annV_subset_closedBall n)
      (lt_min (by positivity) one_pos) (annV_nbhd n) (hζ0 i) (hη0 i) h1V h2V hM₁le k
  -- quantum part
  set τs : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1) with hτs
  have hτ0 : ∀ i, 0 < τs i := fun i => by positivity
  have hQua : ∀ᵐ ω ∂P, ∀ (i n k : ℕ), LQGMetricKPZ.dimQ (D (h ω))
      (genLevel (D (h ω)) s F (h ω) k ∩ upperAnnV n) ≤ ENNReal.ofReal (max 0 M₂ + τs i) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    obtain ⟨h1V, h2V⟩ := hdata i n
    have hp : 0 < max 0 M₂ + τs i := by have := hτ0 i; have := le_max_left 0 M₂; linarith
    refine ae_dimQ_genLevel_le hγ0 hγ2 hD hh F hFm q rζ hrζ s (V := bigV n) (K := annK n)
      (Vr := upperAnnV n) (R := (n : ℝ) + 1) (δV := min (1 / (2 * ((n : ℝ) + 1))) 1) (by positivity)
      (isCompact_annK n) (zero_notMem_annK n) (annK_subset_bigV n) (annV_subset_closedBall n)
      (lt_min (by positivity) one_pos) (annV_nbhd n) ?_ ?_ hp (hτ0 i) ?_ k
    · intro ζ hζ α hα
      exact h1' α hα ζ hζ (bigV n) (isOpen_bigV n) (isBounded_bigV n) (zero_notMem_closure_bigV n)
    · exact (hdata i n).2
    · intro α hα
      have hepos : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (by linarith [hα.2])
      have heα : xiGamma γ * (Q γ - 2) ≤ xiGamma γ * (Q γ - α) :=
        mul_le_mul_of_nonneg_left (by linarith [hα.2]) hξ.le
      have hG := hM₂le α hα
      have hmax := le_max_right 0 M₂
      have hN : 2 - α ^ 2 / 2 - q α ≤ (max 0 M₂ + τs i) * (xiGamma γ * (Q γ - α)) +
          xiGamma γ * (Q γ - α) - τs i * (xiGamma γ * (Q γ - α)) := by
        have : (2 - α ^ 2 / 2 - q α) / (xiGamma γ * (Q γ - α)) ≤ max 0 M₂ + 1 := by linarith
        rw [div_le_iff₀ hepos] at this
        nlinarith
      have h5 : xiGamma γ * (Q γ - 2) * τs i ≤ τs i * (xiGamma γ * (Q γ - α)) := by
        have := hτ0 i
        nlinarith
      nlinarith
  filter_upwards [hEuc, hQua] with ω hE hQ'
  have hsub : genBdySet (D (h ω)) s F (h ω) ⊆
      ⋃ n : ℕ, ⋃ k : ℕ, (genLevel (D (h ω)) s F (h ω) k ∩ upperAnnV n) := by
    intro z hzG
    obtain ⟨k, hk⟩ := mem_iUnion.1 (genBdySet_subset_iUnion _ _ _ _ hzG)
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((ballBdy_eq_iUnion hs (D := D (h ω))) ▸
      (genBdySet_subset_ballBdy _ _ _ _ hzG))
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, hk, hn.2⟩⟩
  constructor
  · have hlim := tendsto_bound_seq rζ hrζ M₁
    refine ge_of_tendsto' hlim fun i => ?_
    refine (dimH_mono hsub).trans ?_
    rw [dimH_iUnion]
    refine iSup_le fun n => ?_
    rw [dimH_iUnion]
    exact iSup_le fun k => hE i n k
  · have hlim : Tendsto (fun i : ℕ => ENNReal.ofReal (max 0 M₂ + τs i)) atTop
        (𝓝 (ENNReal.ofReal (max 0 M₂))) := by
      have : Tendsto (fun i : ℕ => max 0 M₂ + τs i) atTop (𝓝 (max 0 M₂ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at this
      exact (ENNReal.continuous_ofReal.tendsto _).comp this
    refine ge_of_tendsto' hlim fun i => ?_
    unfold LQGMetricKPZ.dimQ at hQ' ⊢
    refine (dimH_mono (image_mono hsub)).trans ?_
    rw [image_iUnion, dimH_iUnion]
    refine iSup_le fun n => ?_
    rw [image_iUnion, dimH_iUnion]
    exact iSup_le fun k => hQ' i n k

end LQGBallBdyDim

end
