import LQGBallBdyDim.Internal.Sec6.Sec64.CondProb
import LQGBallBdyDim.Internal.Sec4.Sec42.AeSigma
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusCondIndep

/-!
# Abstract tools for the Markov step (4.18)-(4.22)

Gwynne, arXiv:1909.08588, proof of Lemma 4.11 (`source/paper.txt` L1750-L1815).

* `tower_ge`: if `W` is a.s. an event of `𝒥` and `P[1_B | 𝒥] ≥ c` a.s. on `W`, then `c P[W] ≤ P[W ∩ B]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} {𝒥 𝒜 : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {P : Measure Ω}

theorem tower_ge [IsProbabilityMeasure P] (h𝒥 : 𝒥 ≤ m0) {B W : Set Ω}
    (hB : MeasurableSet B) (hW : AEEventIn P 𝒥 W) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ ω ∂P, ω ∈ W → c ≤ (P[B.indicator (fun _ => (1 : ℝ)) | 𝒥]) ω) :
    ENNReal.ofReal c * P W ≤ P (W ∩ B) := by
  obtain ⟨W', hW', hae⟩ := hW
  have hWW' : P W = P W' := measure_congr hae
  have hWB : P (W ∩ B) = P (W' ∩ B) := measure_congr (hae.inter Filter.EventuallyEq.rfl)
  rw [hWW', hWB]
  have hint : Integrable (B.indicator (fun _ : Ω => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hB
  have hW'm : MeasurableSet W' := h𝒥 _ hW'
  have : SigmaFinite (P.trim h𝒥) := inferInstance
  have h1 : ∫ ω in W', (P[B.indicator (fun _ => (1 : ℝ)) | 𝒥]) ω ∂P =
      ∫ ω in W', B.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P := setIntegral_condExp h𝒥 hint hW'
  have h2 : ∫ ω in W', B.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = (P (W' ∩ B)).toReal := by
    rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have h3 : ∫ ω in W', c ∂P ≤ ∫ ω in W', (P[B.indicator (fun _ => (1 : ℝ)) | 𝒥]) ω ∂P := by
    refine setIntegral_mono_ae_restrict (integrable_const c).integrableOn integrable_condExp.integrableOn ?_
    refine (ae_restrict_iff' hW'm).2 ?_
    filter_upwards [hc, Filter.eventuallyEqSet_iff.1 hae] with ω h1 h2 hω
    exact h1 (h2.2 hω)
  have h4 : ∫ ω in W', c ∂P = c * (P W').toReal := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  rw [h4, h1, h2] at h3
  have hfin : P (W' ∩ B) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top P W'), ← ENNReal.ofReal_mul hc0,
    ← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal h3

/-- transfer of conditional probabilities along the field: `P[1_{h⁻¹B} | h⁻¹𝒜] = μ[1_B | 𝒜] ∘ h` a.s. -/
theorem condExp_indicator_comap_map [IsProbabilityMeasure P] {β : Type} {𝒜 : MeasurableSpace β}
    [mβ : MeasurableSpace β] {h : Ω → β} (hh : Measurable h) (h𝒜 : 𝒜 ≤ mβ) {B : Set β}
    (hB : MeasurableSet B) :
    P[(h ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap h 𝒜] =ᵐ[P]
      fun ω => ((P.map h)[B.indicator (fun _ => (1 : ℝ)) | 𝒜]) (h ω) := by
  have hle : MeasurableSpace.comap h 𝒜 ≤ m0 := fun s ⟨t, ht, e⟩ => e ▸ hh (h𝒜 _ ht)
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 ‹_›
  have hcm : @Measurable Ω β (MeasurableSpace.comap h 𝒜) 𝒜 h := comap_measurable h
  have hsm : AEStronglyMeasurable ((P.map h)[B.indicator (fun _ : β => (1 : ℝ)) | 𝒜]) (P.map h) :=
    (stronglyMeasurable_condExp.mono h𝒜).aestronglyMeasurable
  have hI : Integrable (fun ω => ((P.map h)[B.indicator (fun _ : β => (1 : ℝ)) | 𝒜]) (h ω)) P :=
    (integrable_map_measure hsm hh.aemeasurable).1 integrable_condExp
  have : SigmaFinite (P.trim hle) := inferInstance
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle ?_ (fun s _ _ => hI.integrableOn) ?_ ?_
  · exact (integrable_const (1 : ℝ)).indicator (hh hB)
  · intro s hs _
    obtain ⟨t, ht, rfl⟩ := hs
    have h1 : ∫ ω in h ⁻¹' t, ((P.map h)[B.indicator (fun _ : β => (1 : ℝ)) | 𝒜]) (h ω) ∂P =
        ∫ x in t, ((P.map h)[B.indicator (fun _ : β => (1 : ℝ)) | 𝒜]) x ∂(P.map h) :=
      (setIntegral_map (h𝒜 _ ht) hsm hh.aemeasurable).symm
    have hint : Integrable (B.indicator (fun _ : β => (1 : ℝ))) (P.map h) :=
      (integrable_const (1 : ℝ)).indicator hB
    have h2 := setIntegral_condExp h𝒜 hint ht
    have h3 : ∫ x in t, B.indicator (fun _ : β => (1 : ℝ)) x ∂(P.map h) =
        ∫ ω in h ⁻¹' t, (h ⁻¹' B).indicator (fun _ : Ω => (1 : ℝ)) ω ∂P := by
      rw [setIntegral_map (h𝒜 _ ht) hint.aestronglyMeasurable hh.aemeasurable]
      rfl
    rw [h1, h2, h3]
  · exact (@StronglyMeasurable.comp_measurable β ℝ Ω _ 𝒜 (MeasurableSpace.comap h 𝒜) _ h
      stronglyMeasurable_condExp hcm).aestronglyMeasurable

/-- two σ-algebras independent of the zero-boundary part, each containing (a.s.) the trace variable `τ`,
give the same conditional probability of an event determined by `(hz, τ)` -/
theorem markov_bound [IsProbabilityMeasure P] (h𝒥 : 𝒥 ≤ m0) (h𝒜 : 𝒜 ≤ m0)
    {hz Y : Ω → LQGMetric.DistC} (hhz : Measurable hz)
    (i𝒥 : Indep (MeasurableSpace.comap hz inferInstance) 𝒥 P)
    (i𝒜 : Indep (MeasurableSpace.comap hz inferInstance) 𝒜 P)
    {E' : Type} [MeasurableSpace E'] {Fm : E' → ℂ → ℝ} (hFm : Measurable fun p : E' × ℂ => Fm p.1 p.2)
    {τ τ𝒥 τ𝒜 : Ω → E'} (e𝒥 : τ =ᵐ[P] τ𝒥) (m𝒥 : Measurable[𝒥] τ𝒥) (e𝒜 : τ =ᵐ[P] τ𝒜)
    (m𝒜 : Measurable[𝒜] τ𝒜) (U : TopologicalSpace.Opens ℂ)
    (hY : ∀ᵐ ω ∂P, ∀ ψ : LQGMetric.TestC, tsupport (ψ : ℂ → ℝ) ⊆ (U : Set ℂ) →
      Y ω ψ = hz ω ψ + ∫ u, Fm (τ ω) u * ψ u)
    {S : Set (LQGMetric.DistOn U)} (hS : MeasurableSet S) {R : Set (LQGMetric.DistC × E')}
    (hR : MeasurableSet R) :
    P[{ω | LQGMetric.restrictTo U (Y ω) ∈ S ∧ (hz ω, τ ω) ∈ R}.indicator (fun _ => (1 : ℝ)) | 𝒥] =ᵐ[P]
      P[{ω | LQGMetric.restrictTo U (Y ω) ∈ S ∧ (hz ω, τ ω) ∈ R}.indicator (fun _ => (1 : ℝ)) | 𝒜] := by
  obtain ⟨ψ, -, hψ⟩ := Trace.exists_condExp_eq_comp (P := P) hhz U Fm hFm hY hS hR
  exact (hψ 𝒥 h𝒥 i𝒥 τ𝒥 m𝒥 e𝒥).trans (hψ 𝒜 h𝒜 i𝒜 τ𝒜 m𝒜 e𝒜).symm

end LQGBallBdyDim
