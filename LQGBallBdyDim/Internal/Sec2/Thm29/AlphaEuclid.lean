import LQGBallBdyDim.Internal.Sec2.Thm29.FixedAlpha
import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Main

/-!
# Theorem 2.9 at fixed `α ∈ [-2, 2]`: the Euclidean bound for `𝒴_s ∩ T̂^α`

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1027-L1072), display (2.43), Euclidean part, assembled from
`ae_dimH_genband_le` exactly as `ae_dimH_ballBdy_inter_metricThick_le` is assembled for Theorem 1.2:
`𝒴_s ∩ T̂^α ⊆ ⋃_{n,k,p} 𝒴_s^{(k)} ∩ T̂^α_ζ(1/(p+1)) ∩ V_n`, countable stability and `ζ, η → 0`.

* `bigV n`: an open bounded region containing the compact annulus `annK n` and at positive distance from `0`
  (the `V` of hypotheses (1), (2));
* `ae_dimH_gen_inter_metricThick_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- The open region `{1/(4(n+1)) < |z| < n+3}` used as the `V` of hypotheses (1), (2) of Theorem 2.9. -/
def bigV (n : ℕ) : Set ℂ := {z | 1 / (4 * ((n : ℝ) + 1)) < ‖z‖ ∧ ‖z‖ < (n : ℝ) + 3}

theorem isOpen_bigV (n : ℕ) : IsOpen (bigV n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isBounded_bigV (n : ℕ) : Bornology.IsBounded (bigV n) :=
  (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (n : ℝ) + 3)).subset fun z hz => by
    simpa using hz.2.le

theorem zero_notMem_closure_bigV (n : ℕ) : (0 : ℂ) ∉ closure (bigV n) := by
  intro h
  have hcl : closure (bigV n) ⊆ {z : ℂ | 1 / (4 * ((n : ℝ) + 1)) ≤ ‖z‖} :=
    closure_minimal (fun z hz => hz.1.le) (isClosed_le continuous_const continuous_norm)
  have this : 1 / (4 * ((n : ℝ) + 1)) ≤ ‖(0 : ℂ)‖ := hcl h
  rw [norm_zero] at this
  have : 0 < 1 / (4 * ((n : ℝ) + 1)) := by positivity
  linarith

theorem annK_subset_bigV (n : ℕ) : annK n ⊆ bigV n := by
  intro z hz
  refine ⟨lt_of_lt_of_le ?_ hz.1, by linarith [hz.2]⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem tendsto_two_div_add_three :
    Tendsto (fun i : ℕ => 2 * (1 / ((i : ℝ) + 3))) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i => ?_⟩
  · have : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 3)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      refine this.congr fun i => ?_
      simp only [Function.comp, Nat.cast_add]; congr 1; push_cast; ring
    simpa using this.const_mul 2
  · simp only [mem_Ioi]; positivity

theorem tendsto_bound_seq (rζ : ℝ → ℝ) (hrζ : Tendsto rζ (𝓝[>] 0) (𝓝 0)) (L : ℝ) :
    Tendsto (fun i : ℕ => ENNReal.ofReal (max 0 (L - rζ (2 * (1 / ((i : ℝ) + 3))) +
      1 / ((i : ℝ) + 3) + 3 * (1 / ((i : ℝ) + 1))))) atTop (𝓝 (ENNReal.ofReal (max 0 L))) := by
  have h1 : Tendsto (fun i : ℕ => rζ (2 * (1 / ((i : ℝ) + 3)))) atTop (𝓝 0) :=
    hrζ.comp tendsto_two_div_add_three
  have h2 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 3)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun i => ?_
    simp only [Function.comp, Nat.cast_add]; congr 1; push_cast; ring
  have h3 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 := ((((tendsto_const_nhds (x := L)).sub h1).add h2).add (h3.const_mul 3))
  simp only [sub_zero, add_zero, mul_zero] at h4
  exact (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_const.max continuous_id).tendsto _ |>.comp h4)

theorem ae_dimH_gen_inter_metricThick_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) {s : ℝ} (hs : 0 < s)
    {α : ℝ} (_hα : α ∈ Icc (-2 : ℝ) 2)
    (h1 : ∃ rζ : ℝ → ℝ, Tendsto rζ (𝓝[>] 0) (𝓝 0) ∧
      ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
        ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
          P {ω | h ω ∈ F ε z ∧ supDistBall (D (h ω)) z ε ∈
              Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
            ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ ζ + rε ε)))
    (h2 : ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → (0 : ℂ) ∉ closure V →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ (∃ δ > 0, ∀ u ∈ U, ∀ v ∈ V, δ ≤ dist u v) ∧
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
          Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z)) :
    ∀ᵐ ω ∂P, dimH (genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α) ≤
      ENNReal.ofReal (max 0 (2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α)) := by
  obtain ⟨rζ, hrζ, h1'⟩ := h1
  set L : ℝ := 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2 - q α with hL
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
  have hall : ∀ᵐ ω ∂P, ∀ (i n k p : ℕ), dimH (genLevel (D (h ω)) s F (h ω) k ∩
      thickBand γ (D (h ω)) α (ζs i) (1 / ((p : ℝ) + 1)) ∩ upperAnnV n) ≤
      ENNReal.ofReal (max 0 (L - rζ (2 * ζs i) + ζs i + 3 * ηs i)) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro p
    obtain ⟨rε, hrε, hbd⟩ := h1' (2 * ζs i) (hζ' i) (bigV n) (isOpen_bigV n) (isBounded_bigV n)
      (zero_notMem_closure_bigV n)
    obtain ⟨U, hU, h0U, -, ε₀, hε₀, hAE⟩ := h2 (bigV n) (isOpen_bigV n) (isBounded_bigV n)
      (zero_notMem_closure_bigV n)
    have := ae_dimH_genband_le hγ0 hγ2 hD hh F hFm s (V := bigV n) (K := annK n) (Vr := upperAnnV n)
      (R := (n : ℝ) + 1) (δV := min (1 / (2 * ((n : ℝ) + 1))) 1) (by positivity) (isCompact_annK n)
      (zero_notMem_annK n) (annK_subset_bigV n) (annV_subset_closedBall n)
      (lt_min (by positivity) one_pos) (annV_nbhd n) (α := α) (c := α ^ 2 / 2 + q α + rζ (2 * ζs i))
      (ζ := ζs i) (ζ' := 2 * ζs i) (δ := 1 / ((p : ℝ) + 1)) (η := ηs i) (hζ0 i)
      (by have := hζ0 i; linarith) (by positivity) (hη0 i) ⟨rε, hrε, hbd⟩ ⟨U, hU, h0U, ε₀, hε₀, hAE⟩ k
    refine this.mono fun ω hω => hω.trans (le_of_eq ?_)
    congr 2
    rw [hL]; ring
  filter_upwards [hall] with ω hω
  have hsub : ∀ i : ℕ, genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α ⊆
      ⋃ n : ℕ, ⋃ k : ℕ, ⋃ p : ℕ, (genLevel (D (h ω)) s F (h ω) k ∩
        thickBand γ (D (h ω)) α (ζs i) (1 / ((p : ℝ) + 1)) ∩ upperAnnV n) := by
    intro i z ⟨hzG, hzT⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (genBdySet_subset_iUnion _ _ _ _ hzG)
    have h1 := ballBdy_eq_iUnion hs (D := D (h ω))
    obtain ⟨n, hn⟩ := mem_iUnion.1 (h1 ▸ (genBdySet_subset_ballBdy _ _ _ _ hzG))
    obtain ⟨p, hp⟩ := mem_iUnion.1 (subset_iUnion_thickBand (γ := γ) (D := D (h ω)) (α := α) (hζ0 i) hzT)
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨p, ⟨hk, hp⟩, hn.2⟩⟩⟩
  have hlim := tendsto_bound_seq rζ hrζ L
  refine ge_of_tendsto' hlim fun i => ?_
  calc dimH (genBdySet (D (h ω)) s F (h ω) ∩ metricThickPts γ (D (h ω)) α)
      ≤ dimH (⋃ n : ℕ, ⋃ k : ℕ, ⋃ p : ℕ, (genLevel (D (h ω)) s F (h ω) k ∩
        thickBand γ (D (h ω)) α (ζs i) (1 / ((p : ℝ) + 1)) ∩ upperAnnV n)) := dimH_mono (hsub i)
    _ ≤ _ := by
        rw [dimH_iUnion]
        refine iSup_le fun n => ?_
        rw [dimH_iUnion]
        refine iSup_le fun k => ?_
        rw [dimH_iUnion]
        exact iSup_le fun p => hω i n k p

end LQGBallBdyDim

end
