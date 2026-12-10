import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditional-probability lemmas for §6.4 (abstract)

Pure measure theory, used for Lemmas 6.9-6.11 and for condition 10 of `E_{z,j}`:

* `condExp_inter_ge` : `P[A ∩ B | 𝒢] ≥ P[A | 𝒢] + P[B | 𝒢] - 1` a.e. (union bound for conditional probabilities);
* `condProb_ge_prob_ge` (the second half of Lemma 6.9): if `P[Bᶜ] ≤ (1-p)²` then
  `P[ P[B | 𝒢] ≥ p ] ≥ p` (tower property and Markov's inequality);
* `measure_inter_ge`: union bound for the probability of a finite intersection.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}

theorem integrable_indicator_one {A : Set Ω} [IsFiniteMeasure μ] (hA : NullMeasurableSet A μ) :
    Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator₀ hA

/-- the union bound for conditional probabilities -/
theorem condExp_inter_ge (hm : m ≤ m0) [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ) :
    (fun ω => μ[A.indicator (fun _ => (1 : ℝ)) | m] ω + μ[B.indicator (fun _ => (1 : ℝ)) | m] ω - 1) ≤ᵐ[μ]
      μ[(A ∩ B).indicator (fun _ => (1 : ℝ)) | m] := by
  have iA := integrable_indicator_one hA
  have iB := integrable_indicator_one hB
  have iAB := integrable_indicator_one (hA.inter hB)
  have hle : (A.indicator (fun _ => (1 : ℝ)) + B.indicator (fun _ => (1 : ℝ)) - fun _ => (1 : ℝ)) ≤ᵐ[μ]
      (A ∩ B).indicator (fun _ => (1 : ℝ)) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb, indicator]
  have h1 := condExp_mono (m := m) ((iA.add iB).sub (integrable_const (1 : ℝ))) iAB hle
  have h2 := condExp_sub (m := m) (iA.add iB) (integrable_const (1 : ℝ))
  have h3 := condExp_add (m := m) iA iB
  have h4 : μ[fun _ : Ω => (1 : ℝ) | m] = fun _ => (1 : ℝ) := condExp_const hm 1
  filter_upwards [h1, h2, h3] with ω a b c
  have := b.symm ▸ a
  simp only [Pi.sub_apply, Pi.add_apply, h4] at *
  linarith

/-- **Lemma 6.9, conditional part.**  If `P[Bᶜ] ≤ (1-p)²` then `P[ P[B | 𝒢] ≥ p ] ≥ p`. -/
theorem condProb_ge_prob_ge (hm : m ≤ m0) [IsProbabilityMeasure μ] {B : Set Ω}
    (hB : NullMeasurableSet B μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hBc : μ Bᶜ ≤ ENNReal.ofReal ((1 - p) ^ 2)) :
    ENNReal.ofReal p ≤ μ {ω | p ≤ (μ[B.indicator (fun _ => (1 : ℝ)) | m]) ω} := by
  set g : Ω → ℝ := μ[B.indicator (fun _ => (1 : ℝ)) | m] with hg
  have iB := integrable_indicator_one hB
  have hgm : Measurable g := (stronglyMeasurable_condExp (m := m)).mono hm |>.measurable
  have hgi : Integrable g μ := integrable_condExp
  have hg1 : g ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    have h1 := condExp_mono (m := m) iB (integrable_const (1 : ℝ))
      (Filter.Eventually.of_forall fun ω => by by_cases h : ω ∈ B <;> simp [h, indicator] :
        B.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] fun _ => (1 : ℝ))
    have h2 : μ[fun _ : Ω => (1 : ℝ) | m] = fun _ => (1 : ℝ) := condExp_const hm 1
    filter_upwards [h1] with ω h
    simpa [h2] using h
  have hint : ∫ ω, g ω ∂μ = μ.real B := by
    rw [hg, integral_condExp hm]
    obtain ⟨B', -, hB'm, hBB'⟩ := hB.exists_measurable_superset_ae_eq
    rw [← integral_congr_ae (indicator_ae_eq_of_ae_eq_set (f := fun _ : Ω => (1 : ℝ)) hBB'),
      show (B'.indicator fun _ : Ω => (1 : ℝ)) = B'.indicator 1 from rfl, integral_indicator_one hB'm,
      measureReal_congr hBB']
  have hBc' : μ.real Bᶜ ≤ (1 - p) ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBc
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hBcB : μ.real Bᶜ = 1 - μ.real B := by
    rw [probReal_compl_eq_one_sub₀ hB]
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => 1 - g ω)
    (hg1.mono fun ω h => by simpa using h) (integrable_const (1 : ℝ) |>.sub hgi) (1 - p)
  have hint2 : ∫ ω, (1 - g ω) ∂μ = μ.real Bᶜ := by
    rw [integral_sub (integrable_const _) hgi, hint, hBcB]; simp
  rw [hint2] at hmark
  have hS : MeasurableSet {ω | g ω ≤ p} := measurableSet_le hgm measurable_const
  have hle : {ω | 1 - p ≤ 1 - g ω} = {ω | g ω ≤ p} := by ext ω; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [hle] at hmark
  have h3 : μ.real {ω | g ω ≤ p} ≤ 1 - p := by
    have : (1 - p) * μ.real {ω | g ω ≤ p} ≤ (1 - p) * (1 - p) :=
      hmark.trans (by nlinarith)
    exact le_of_mul_le_mul_left this (by linarith)
  have h4 : μ.real {ω | g ω ≤ p}ᶜ = 1 - μ.real {ω | g ω ≤ p} := probReal_compl_eq_one_sub hS
  have h5 : {ω | g ω ≤ p}ᶜ ⊆ {ω | p ≤ g ω} := fun ω hω => by
    simp only [mem_compl_iff, mem_setOf_eq, not_le] at hω; exact hω.le
  have h6 : p ≤ μ.real {ω | p ≤ g ω} :=
    (by linarith : p ≤ μ.real {ω | g ω ≤ p}ᶜ).trans (measureReal_mono h5)
  calc ENNReal.ofReal p ≤ ENNReal.ofReal (μ.real {ω | p ≤ g ω}) := ENNReal.ofReal_le_ofReal h6
    _ = μ {ω | p ≤ g ω} := ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- union bound for finitely many events: `μ(⋂ Eᵢ) ≥ 1 - Σ μ(Eᵢᶜ)` (no measurability needed) -/
theorem measure_inter_ge [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (E : ι → Set Ω) :
    1 - ∑ i ∈ s, μ (E i)ᶜ ≤ μ (⋂ i ∈ s, E i) := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
    _ ≤ μ (⋂ i ∈ s, E i) + μ (⋂ i ∈ s, E i)ᶜ := by
        refine le_trans (measure_mono ?_) (measure_union_le _ _)
        intro ω _; by_cases h : ω ∈ ⋂ i ∈ s, E i
        · exact Or.inl h
        · exact Or.inr h
    _ ≤ μ (⋂ i ∈ s, E i) + ∑ i ∈ s, μ (E i)ᶜ := by
        gcongr
        rw [compl_iInter₂]
        exact measure_biUnion_finset_le s _

end LQGBallBdyDim
