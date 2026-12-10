import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sufficiency of a trace statistic for a Radon–Nikodym derivative (abstract form of Lemma 4.4)

Gwynne, arXiv:1909.08588, Lemma 4.4 (`source/paper.txt` L1458-L1470).  The paper's argument: two fields with
the same conditional law given their boundary trace have a Radon–Nikodym derivative that is a function of
the trace.  Here is the measure-theoretic core, without disintegration kernels.

Let `α, α'` be independent of `ζ` (all `E`-valued), `τ : E → Y` a statistic and `Ψ : Y → E` a reconstruction
with `Ψ (τ α) = α`, `Ψ (τ α') = α'` and `τ (α + ζ) = τ α` almost surely.  If `m` is a density of the law of
`τ α'` with respect to the law of `τ α`, then `m ∘ τ` is a density of the law of `α' + ζ` with respect to
the law of `α + ζ` (`withDensity_comp_stat_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E Y : Type*} [MeasurableSpace E]
  [MeasurableSpace Y]

/-- Fubini for a pair of independent variables. -/
theorem lintegral_indep_pair [IsProbabilityMeasure P] {β ζ : Ω → E} (hβ : Measurable β)
    (hζ : Measurable ζ) (hi : IndepFun β ζ P) {F : E × E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (β ω, ζ ω) ∂P = ∫⁻ ω, (∫⁻ z, F (β ω, z) ∂(P.map ζ)) ∂P := by
  have hprod : P.map (fun ω => (β ω, ζ ω)) = (P.map β).prod (P.map ζ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hβ.aemeasurable hζ.aemeasurable).1 hi
  rw [← lintegral_map hF (hβ.prodMk hζ), hprod, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' hβ]

/-- **Sufficiency**: the density of `law(α' + ζ)` w.r.t. `law(α + ζ)` is the density of the laws of the
statistic, composed with the statistic. -/
theorem withDensity_comp_stat_eq [IsProbabilityMeasure P] [Add E]
    (hadd : Measurable fun p : E × E => p.1 + p.2) {α α' ζ : Ω → E} (hα : Measurable α)
    (hα' : Measurable α') (hζ : Measurable ζ) (hi : IndepFun α ζ P) (hi' : IndepFun α' ζ P)
    {τ : E → Y} (hτ : Measurable τ) {Ψ : Y → E} (hΨ : Measurable Ψ)
    (h1 : ∀ᵐ ω ∂P, Ψ (τ (α ω)) = α ω) (h1' : ∀ᵐ ω ∂P, Ψ (τ (α' ω)) = α' ω)
    (h2 : ∀ᵐ ω ∂P, τ (α ω + ζ ω) = τ (α ω)) {m : Y → ℝ≥0∞} (hm : Measurable m)
    (hden : (P.map fun ω => τ (α ω)).withDensity m = P.map fun ω => τ (α' ω)) :
    (P.map fun ω => α ω + ζ ω).withDensity (fun x => m (τ x)) = P.map fun ω => α' ω + ζ ω := by
  have hsum : Measurable fun ω => α ω + ζ ω := hadd.comp (hα.prodMk hζ)
  have hsum' : Measurable fun ω => α' ω + ζ ω := hadd.comp (hα'.prodMk hζ)
  ext S hS
  set Φ : E → ℝ≥0∞ := fun a => ∫⁻ z, S.indicator 1 (a + z) ∂(P.map ζ) with hΦ
  have hind : Measurable fun p : E × E => S.indicator (1 : E → ℝ≥0∞) (p.1 + p.2) :=
    (measurable_one.indicator hS).comp hadd
  have hΦm : Measurable Φ := hind.lintegral_prod_right'
  -- right side
  have hR : P.map (fun ω => α' ω + ζ ω) S = ∫⁻ ω, Φ (α' ω) ∂P := by
    rw [Measure.map_apply hsum' hS, ← lintegral_indicator_one (hsum' hS)]
    exact lintegral_indep_pair hα' hζ hi' hind
  -- left side
  have hL : (P.map fun ω => α ω + ζ ω).withDensity (fun x => m (τ x)) S =
      ∫⁻ ω, m (τ (α ω)) * Φ (α ω) ∂P := by
    rw [withDensity_apply _ hS, ← lintegral_indicator hS,
      lintegral_map (f := S.indicator fun x => m (τ x)) ((hm.comp hτ).indicator hS) hsum]
    have hF : Measurable fun p : E × E => m (τ p.1) * S.indicator (1 : E → ℝ≥0∞) (p.1 + p.2) :=
      (hm.comp (hτ.comp measurable_fst)).mul hind
    have := lintegral_indep_pair hα hζ hi hF
    simp only at this
    have e1 : ∫⁻ ω, S.indicator (fun x => m (τ x)) (α ω + ζ ω) ∂P =
        ∫⁻ ω, m (τ (α ω)) * S.indicator (1 : E → ℝ≥0∞) (α ω + ζ ω) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [h2] with ω hω
      by_cases hmem : α ω + ζ ω ∈ S <;> simp [Set.indicator, hmem, hω]
    rw [e1, this]
    refine lintegral_congr fun ω => ?_
    exact lintegral_const_mul _ (hind.comp (measurable_const.prodMk measurable_id))
  rw [hL, hR]
  calc ∫⁻ ω, m (τ (α ω)) * Φ (α ω) ∂P
      = ∫⁻ ω, m (τ (α ω)) * Φ (Ψ (τ (α ω))) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with ω hω
        rw [hω]
    _ = ∫⁻ y, m y * Φ (Ψ y) ∂(P.map fun ω => τ (α ω)) := by
        exact (lintegral_map (f := fun y => m y * Φ (Ψ y)) (hm.mul (hΦm.comp hΨ)) (hτ.comp hα)).symm
    _ = ∫⁻ y, Φ (Ψ y) ∂((P.map fun ω => τ (α ω)).withDensity m) := by
        exact (lintegral_withDensity_eq_lintegral_mul _ hm (g := fun y => Φ (Ψ y)) (hΦm.comp hΨ)).symm
    _ = ∫⁻ ω, Φ (Ψ (τ (α' ω))) ∂P := by
        rw [hden]
        exact lintegral_map (f := fun y => Φ (Ψ y)) (hΦm.comp hΨ) (hτ.comp hα')
    _ = ∫⁻ ω, Φ (α' ω) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1'] with ω hω
        rw [hω]

end Trace

end LQGBallBdyDim
