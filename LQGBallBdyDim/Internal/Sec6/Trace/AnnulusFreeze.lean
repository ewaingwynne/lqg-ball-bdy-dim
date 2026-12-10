import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Freezing lemma for conditional expectations

Gwynne, arXiv:1909.08588, Lemma 4.5 (`source/paper.txt` L1480-L1600).  If `X` is independent of a σ-algebra
`𝒢` and `T` is measurable w.r.t. a sub-σ-algebra `𝒦 ≤ 𝒢`, then for bounded measurable `Φ`

`E[Φ(X, T) | 𝒦] = ψ(T)` a.s., where `ψ(t) = E Φ(X, t)`

(`condExp_freeze`).  In particular the left side is the same for every `𝒦 ≤ 𝒢` making `T` measurable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace LQGBallBdyDim

namespace Trace

theorem condExp_freeze {Ω E E' : Type*} {𝒢 𝒦 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) (h𝒦 : 𝒦 ≤ 𝒢)
    [MeasurableSpace E] [MeasurableSpace E'] {X : Ω → E} (hX : Measurable X)
    (hind : Indep (MeasurableSpace.comap X inferInstance) 𝒢 P)
    {T : Ω → E'} (hT : Measurable[𝒦] T) {Φ : E × E' → ℝ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ q, |Φ q| ≤ C) :
    P[fun ω => Φ (X ω, T ω) | 𝒦] =ᵐ[P] fun ω => ∫ x, Φ (x, T ω) ∂(P.map X) := by
  have hT' : Measurable T := hT.mono (h𝒦.trans h𝒢) le_rfl
  have hmeasψ : Measurable fun t : E' => ∫ x, Φ (x, t) ∂(P.map X) :=
    (hΦ.stronglyMeasurable.integral_prod_left' (μ := P.map X)).measurable
  have hΦbd : ∀ q, |Φ q| ≤ C := hC
  have hint : Integrable (fun ω => Φ (X ω, T ω)) P := by
    refine Integrable.of_bound (C := C) ((hΦ.comp (hX.prodMk hT')).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω => by simpa using hC (X ω, T ω)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (h𝒦.trans h𝒢) hint ?_ ?_ ?_).symm
  · intro s hs _
    refine Integrable.integrableOn ?_
    refine Integrable.of_bound (C := C) ?_ ?_
    · exact (hmeasψ.comp hT').aestronglyMeasurable
    · refine Eventually.of_forall fun ω => ?_
      have : ‖∫ x, Φ (x, T ω) ∂(P.map X)‖ ≤ C := by
        refine (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun x => ?_)).trans ?_
        · simpa using hC (x, T ω)
        · simp
      simpa using this
  · intro s hs _
    have hs𝒢 : MeasurableSet[𝒢] s := h𝒦 _ hs
    have hsm : MeasurableSet s := h𝒢 _ hs𝒢
    -- joint law of `(X, (1_s, T))`
    set R : Ω → ℝ × E' := fun ω => (s.indicator (fun _ => (1 : ℝ)) ω, T ω) with hR
    have hRm𝒢 : Measurable[𝒢] R := by
      refine Measurable.prodMk ?_ (hT.mono h𝒦 le_rfl)
      exact measurable_const.indicator hs𝒢
    have hRm : Measurable R := hRm𝒢.mono h𝒢 le_rfl
    have hXR : IndepFun X R P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right hind hRm𝒢.comap_le
    set G : E × (ℝ × E') → ℝ := fun q => q.2.1 * Φ (q.1, q.2.2) with hG
    have hGm : Measurable G := by
      refine (measurable_fst.comp measurable_snd).mul (hΦ.comp (measurable_fst.prodMk
        (measurable_snd.comp measurable_snd)))
    have hGbd : ∀ q : E × (ℝ × E'), q.2.1 ∈ Set.Icc (0 : ℝ) 1 → ‖G q‖ ≤ C := by
      intro q hq
      simp only [hG, norm_mul, Real.norm_eq_abs]
      have := hC (q.1, q.2.2)
      have h1 : |q.2.1| ≤ 1 := by rw [abs_of_nonneg hq.1]; exact hq.2
      calc |q.2.1| * |Φ (q.1, q.2.2)| ≤ 1 * C :=
            mul_le_mul h1 this (abs_nonneg _) zero_le_one
        _ = C := one_mul C
    have e1 : ∫ ω in s, Φ (X ω, T ω) ∂P = ∫ ω, G (X ω, R ω) ∂P := by
      rw [← integral_indicator hsm]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ s <;> simp [hG, hR, hω]
    have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hRm.aemeasurable).1 hXR
    have e2 : ∫ ω, G (X ω, R ω) ∂P = ∫ q, G q ∂((P.map X).prod (P.map R)) := by
      rw [← hlaw, integral_map (hX.prodMk hRm).aemeasurable hGm.aestronglyMeasurable]
    have hGint : Integrable G ((P.map X).prod (P.map R)) := by
      rw [← hlaw]
      refine Integrable.of_bound (C := C) hGm.aestronglyMeasurable ?_
      refine ae_map_iff (hX.prodMk hRm).aemeasurable (measurableSet_le hGm.norm measurable_const) |>.2 ?_ |>.mono fun q hq => hq
      refine Eventually.of_forall fun ω => hGbd _ ⟨?_, ?_⟩
      · by_cases hω : ω ∈ s <;> simp [hR, hω]
      · by_cases hω : ω ∈ s <;> simp [hR, hω]
    rw [e1, e2, integral_prod_symm _ hGint]
    have e3 : ∫ ω in s, ∫ x, Φ (x, T ω) ∂(P.map X) ∂P =
        ∫ r, r.1 * ∫ x, Φ (x, r.2) ∂(P.map X) ∂(P.map R) := by
      rw [← integral_indicator hsm]
      have hm2 : Measurable fun r : ℝ × E' => r.1 * ∫ x, Φ (x, r.2) ∂(P.map X) :=
        measurable_fst.mul (hmeasψ.comp measurable_snd)
      rw [integral_map hRm.aemeasurable hm2.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ s <;> simp [hR, hω]
    rw [e3]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    show r.1 * ∫ x, Φ (x, r.2) ∂(P.map X) = ∫ x, G (x, r) ∂(P.map X)
    simp only [hG]
    exact (integral_const_mul (μ := P.map X) r.1 (fun x => Φ (x, r.2))).symm
  · exact (hmeasψ.comp hT).aestronglyMeasurable

end Trace

end LQGBallBdyDim
