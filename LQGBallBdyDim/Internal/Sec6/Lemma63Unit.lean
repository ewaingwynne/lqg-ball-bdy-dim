import LQGBallBdyDim.Internal.Sec6.Lemma62
import LQGBallBdyDim.Internal.Sec6.Lemma63Gauss
import LQGMetric.Metric.WeylLength
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# Lemma 6.3 for `z = 0`, `r = 1`: the moment bound for `D_{h - h_{|·|}(0)}(·,·; A_{a,1}(0))`

Gwynne, arXiv:1909.08588, Lemma 6.3 (`source/paper.txt` L3207-L3243), proof of the case `z = 0`, `r = 1`
(S4-G4, (6.9), Weyl scaling plus Hölder).

`D_{h - h_{|·|}(0)}(·,·; A)` is not a metric of a GFF plus a continuous function on `ℂ` (log singularity of the
radial part at `0`), so, as in S4-G4, it is *defined on the open annulus* `A = A_{a,1}(0)` through
Axiom III with a random continuous function `F` that agrees on `A` with `-H_{|·|}(0)`, where `H` is a jointly
continuous version of the circle averages (`DFGPS.IsCircleAvgVersion`).  Concretely the random variable is
`internalDiam (Dm (addFun (h ω) (F ω))) A A`, the supremum over `u, v ∈ A` of `D_{h+F}(u, v; A)`.

* `internalDiam_addFun_le`: `ξ F ≤ b` on the open set `A` and `D' = e^{ξ F}·D` give
  `sup D'(·,·;A) ≤ e^b sup D(·,·;A)`.
* `lemma_6_3_unit`: with `η = η_{6.2}/2` the `η`-th moment of that supremum is finite.  Proof: (6.9)
  `D_{h+F}(·,·;A) ≤ e^{ξ sup_{s ∈ [a,1]} (-h_s(0))} D_h(·,·;A)`, then Hölder, Lemma 6.2 for `D_h`, and the Gaussian
  tail of the sup of the circle-average process (`Lemma63Gauss`) for the exponential factor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.DFGPS
open scoped ENNReal

namespace LQGBallBdyDim

/-- `D_{h+F}(·,·;A)` is at most `e^{ξ b}` times `D_h(·,·;A)` when `F ≤ b` on the open set `A`
(Weyl scaling, Axiom III, via `internal_mem_Icc_of_le`). -/
theorem internalDiam_addFun_le {ξ : ℝ} {D D' : ContMetric} {F : C(ℂ, ℝ)} {A : Set ℂ} (hA : IsOpen A)
    (hD' : ∀ x y : ℂ, ENNReal.ofReal (D'.1 (x, y)) = weylScale ξ F D x y) {b : ℝ}
    (hb : ∀ x ∈ A, ξ * F x ≤ b) :
    Blueprint.internalDiam D' A A ≤ ENNReal.ofReal (Real.exp b) * Blueprint.internalDiam D A A := by
  unfold Blueprint.internalDiam
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  refine (le_of_eq (weylScaleOn_eq_internal D' hD' hA u v).symm).trans ?_
  refine (weylScaleOn_le_of_le hb).trans ?_
  exact mul_le_mul' le_rfl (le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl))

theorem lemma_6_3_unit {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsNormalizedWPGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}, IsCircleAvgVersion h P H →
      ∀ a : ℝ, 0 < a → a < 1 → ∀ F : Ω → C(ℂ, ℝ),
      (∀ᵐ ω ∂P, ∀ w ∈ (Blueprint.annulus 0 a 1 : Set ℂ), F ω w = -H ‖w‖ 0 ω) →
      ∫⁻ ω, (Blueprint.internalDiam (Dm (addFun (h ω) (F ω)))
        (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)) ^ η ∂P < ∞ := by
  obtain ⟨η₂, hη₂, hL⟩ := lemma_6_2 hγ0 hγ2 hD
  refine ⟨η₂ / 2, by positivity, ?_⟩
  intro Ω _ P _ h hh H hH a ha0 ha1 F hF
  obtain ⟨hXm, hXfin⟩ := hL P hh a ha0 ha1
  set A : Set ℂ := (Blueprint.annulus 0 a 1 : Set ℂ) with hA
  set ξ : ℝ := xiGamma γ with hξdef
  have hξ : 0 < ξ := Params.xi_pos hγ0
  have hgp := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  have hbound : ∀ᵐ ω ∂P, Blueprint.internalDiam (Dm (addFun (h ω) (F ω))) A A ≤
      ENNReal.ofReal (Real.exp (ξ * avgSup H a ω)) * Blueprint.internalDiam (Dm (h ω)) A A := by
    filter_upwards [hD.weyl P h hgp, hF, hh.2, hH.ae_eq 1 one_pos 0] with ω hw hFω h0 h1
    refine internalDiam_addFun_le (Blueprint.annulus 0 a 1).isOpen
      (fun x y => (hw (F ω) x y).symm) (fun x hx => ?_)
    have hx' : x ∈ annSet a := by rw [← annulus_coe_eq]; exact hx
    have hH10 : H 1 0 ω = 0 := by rw [h1]; exact h0
    have hle : avgProc H a ⟨‖x‖, hx'.1.le, hx'.2.le⟩ ω ≤ avgSup H a ω :=
      le_ciSup (isCompact_range (continuous_avgProc hH ha0 ω)).bddAbove _
    have : F ω x = avgProc H a ⟨‖x‖, hx'.1.le, hx'.2.le⟩ ω := by
      rw [hFω x hx]; simp [avgProc, hH10]
    rw [this]
    exact mul_le_mul_of_nonneg_left hle hξ.le
  -- moment bound by Hölder
  set Y : Ω → ℝ≥0∞ := fun ω => Blueprint.internalDiam (Dm (addFun (h ω) (F ω))) A A with hY
  set X : Ω → ℝ≥0∞ := fun ω => Blueprint.internalDiam (Dm (h ω)) A A with hXdef
  set E : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * avgSup H a ω)) with hE
  have hη : 0 < η₂ / 2 := by positivity
  have hSm : AEMeasurable (avgSup H a) P :=
    (avgSup_integrable hh.1 hH ha0 ha1.le).1.aemeasurable
  have hEm : AEMeasurable E P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hSm.const_mul ξ))
  have hf : AEMeasurable (fun ω => E ω ^ (η₂ / 2)) P := hEm.pow_const _
  have hg : AEMeasurable (fun ω => X ω ^ (η₂ / 2)) P := hXm.pow_const _
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  calc ∫⁻ ω, Y ω ^ (η₂ / 2) ∂P
      ≤ ∫⁻ ω, (E ω ^ (η₂ / 2)) * (X ω ^ (η₂ / 2)) ∂P := by
        refine lintegral_mono_ae (hbound.mono fun ω hω => ?_)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hη.le]
        exact ENNReal.rpow_le_rpow hω hη.le
    _ ≤ (∫⁻ ω, (E ω ^ (η₂ / 2)) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, (X ω ^ (η₂ / 2)) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq P hconj hf hg
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
        · have h1 := avgSup_exp_lintegral_lt_top hh.1 hH ha0 ha1.le (c := ξ * η₂) (by positivity)
          refine (lt_of_le_of_lt (le_of_eq ?_) h1).ne
          refine lintegral_congr fun ω => ?_
          simp only [hE]
          rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
          congr 2; ring
        · refine (lt_of_le_of_lt (le_of_eq ?_) hXfin).ne
          refine lintegral_congr fun ω => ?_
          simp only [hXdef]
          rw [← ENNReal.rpow_mul]; congr 1; ring

end LQGBallBdyDim
