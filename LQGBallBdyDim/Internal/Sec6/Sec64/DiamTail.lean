import LQGBallBdyDim.Internal.Sec6.Sec64.Cond45Prob
import LQGBallBdyDim.Internal.Sec4.AeGood
import LQGBallBdyDim.Internal.Sec6.Lemma63Unit
import LQGBallBdyDim.Internal.Sec6.Lemma62

/-!
# §6.4: the internal diameters of `D_{h^{out}}`, `D_{h^{in}}` on the annuli (a.s. bound and uniform tail)

Gwynne, arXiv:1909.08588, Lemma 6.9 ("by Lemma 6.2 and Markov's inequality, together with the continuity of the circle
average process"), Lemma 6.2 (`source/paper.txt` L3155-L3205).

* `ae_internalDiam_addFun_centerAt_le`: a.s., for every continuous `F` with `ξ F ≤ B` on the annulus
  `A_{a r, r}(z)`: `sup_{u,v} D_{h - h_ε(z) + F}(u,v; A) ≤ e^{B + ξ(h_r(z) - h_ε(z))} r^{ξQ} · X(h(r·+z) - h_r(z))`
  with `X(g) = sup D_g(·,·; A_{a,1}(0))` (Axioms III, IV; Weyl scaling `internalDiam_addFun_le`).
  No transport of `F` is needed: `F` enters only through the bound `B`.
* `exists_internalDiam_tail`: the `η`-th moment of `X` is bounded uniformly (`lemma_6_2_unif`), so
  `P[X(h(r·+z) - h_r(z)) > s] ≤ M s^{-η}` for every whole-plane GFF, `z`, `r > 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal
open LQGMetric.DFGPS.L32M (internalDiam_of_scale)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

theorem ae_internalDiam_addFun_centerAt_le {γ : ℝ} {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D)
    (hh : IsWholePlaneGFF h P) (z : ℂ) {ε r a : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∀ (F : C(ℂ, ℝ)) (B : ℝ), (∀ x ∈ (Blueprint.annulus z (a * r) r : Set ℂ), xiGamma γ * F x ≤ B) →
      Blueprint.internalDiam (D (addFun (centerAt ε z (h ω)) F)) (Blueprint.annulus z (a * r) r : Set ℂ)
          (Blueprint.annulus z (a * r) r : Set ℂ) ≤
        ENNReal.ofReal (Real.exp (B + xiGamma γ * (circleAvg (h ω) r z - circleAvg (h ω) ε z)) *
          r ^ (xiGamma γ * Q γ)) *
        Blueprint.internalDiam (D (rescaledField r z (h ω))) (Blueprint.annulus 0 a 1 : Set ℂ)
          (Blueprint.annulus 0 a 1 : Set ℂ) := by
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh
  filter_upwards [ae_weyl_centerAt hD hh z ε, hD.ae_dist_addConst hgp, ae_dist_affine hD hh hr z] with ω h1 h2 h3
  intro F B hB
  obtain ⟨hco, hsc⟩ := h3
  set ξ := xiGamma γ with hξ
  set ψ := affEquiv r hr z with hψ
  set S : Set ℂ := (Blueprint.annulus z (a * r) r : Set ℂ) with hS
  have hSψ : S = ψ '' (Blueprint.annulus 0 a 1 : Set ℂ) := by
    rw [hψ, affEquiv_image_annulus, hS, mul_comm r a, mul_one]
  -- step 1: Weyl scaling by `F`
  have step1 : Blueprint.internalDiam (D (addFun (centerAt ε z (h ω)) F)) S S ≤
      ENNReal.ofReal (Real.exp B) * Blueprint.internalDiam (D (centerAt ε z (h ω))) S S :=
    internalDiam_addFun_le (Blueprint.annulus z (a * r) r).isOpen
      (fun x y => (h1 F x y).symm) hB
  -- step 2: the additive constant `-h_ε(z)`
  have hsc2 : ∀ u v, (D (centerAt ε z (h ω))).1 (u, v) =
      Real.exp (ξ * (-circleAvg (h ω) ε z)) * (D (h ω)).1 (u, v) := fun u v => h2 _ u v
  have step2 : Blueprint.internalDiam (D (centerAt ε z (h ω))) S S =
      ENNReal.ofReal (Real.exp (ξ * (-circleAvg (h ω) ε z))) * Blueprint.internalDiam (D (h ω)) S S :=
    internalDiam_of_scale (Real.exp_pos _) hsc2 S S
  -- step 3: coordinate change and scaling to `g_r`
  have step3 : Blueprint.internalDiam (D (h ω)) S S =
      ENNReal.ofReal (Real.exp (ξ * (Q γ * Real.log r + circleAvg (h ω) r z))) *
        Blueprint.internalDiam (D (rescaledField r z (h ω))) (Blueprint.annulus 0 a 1 : Set ℂ)
          (Blueprint.annulus 0 a 1 : Set ℂ) := by
    rw [hSψ, internalDiam_image_eq ψ hco]
    exact internalDiam_of_scale (Real.exp_pos _) (fun u v => hsc u v) _ _
  rw [step3] at step2
  rw [step2] at step1
  refine step1.trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **Uniform tail of the unit internal diameter** (Lemma 6.2 and Markov's inequality). -/
theorem exists_internalDiam_tail {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) {r : ℝ}, 0 < r →
      P {ω | ENNReal.ofReal s < Blueprint.internalDiam (Dm (rescaledField r z (h ω)))
        (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)} ≤ δ := by
  obtain ⟨η, hη, H⟩ := lemma_6_2_unif hγ0 hγ2 hD
  obtain ⟨M, hM, HM⟩ := H a ha0 ha1
  obtain ⟨t, ht0, htδ⟩ := exists_pos_div_le hM.ne hδ
  refine ⟨t ^ (1 / η), Real.rpow_pos_of_pos ht0 _, fun {Ω} _ P _ {h} hh z r hr => ?_⟩
  obtain ⟨hAm, hint⟩ := HM P (isNormalizedWPGFF_rescaledField hh hr z)
  set X : Ω → ℝ≥0∞ := fun ω => Blueprint.internalDiam (Dm (rescaledField r z (h ω)))
    (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ) with hX
  have hs0 : 0 < t ^ (1 / η) := Real.rpow_pos_of_pos ht0 _
  have hse : ENNReal.ofReal (t ^ (1 / η)) ^ η = ENNReal.ofReal t := by
    rw [ENNReal.ofReal_rpow_of_pos hs0, ← Real.rpow_mul ht0.le, one_div_mul_cancel hη.ne', Real.rpow_one]
  have hsub : {ω | ENNReal.ofReal (t ^ (1 / η)) < X ω} ⊆ {ω | ENNReal.ofReal t ≤ X ω ^ η} := by
    intro ω hω
    show ENNReal.ofReal t ≤ X ω ^ η
    rw [← hse]
    exact ENNReal.rpow_le_rpow (le_of_lt (show ENNReal.ofReal (t ^ (1 / η)) < X ω from hω)) hη.le
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div (hAm.pow_const η) (by simpa using ht0) ENNReal.ofReal_ne_top).trans ?_
  exact (ENNReal.div_le_div_right hint _).trans htδ

end LQGBallBdyDim
