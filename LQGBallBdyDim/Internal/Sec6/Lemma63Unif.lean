import LQGBallBdyDim.Internal.Sec6.Lemma63Unit

/-!
# Lemma 6.3, unit case with uniform constants and a deterministic shift

`lemma_6_3_unit_unif`: `η = η(γ)` and, for each `a`, a constant `M = M(a, γ) < ∞` independent of the
probability space, the field, the version `H` and `F` such that
`E[(e^{-ξκ} · sup_{u,v ∈ A_{a,1}} D_{h+F}(u,v;A_{a,1}))^η] ≤ M`
whenever `F = κ - H_{|·|}(0)` a.s. on `A_{a,1}`.  (`κ = Q log r` is what the coordinate change of the
general case produces.)  The proof is that of `lemma_6_3_unit` with explicit constants
(`lemma_6_2_unif`, `avgSupConst`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.DFGPS
open scoped ENNReal

namespace LQGBallBdyDim

theorem lemma_6_3_unit_unif {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ, 0 < a → a < 1 → ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsNormalizedWPGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}, IsCircleAvgVersion h P H →
      ∀ (κ : ℝ) (F : Ω → C(ℂ, ℝ)),
      (∀ᵐ ω ∂P, ∀ w ∈ (Blueprint.annulus 0 a 1 : Set ℂ), F ω w = κ - H ‖w‖ 0 ω) →
      ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(xiGamma γ * κ))) *
        Blueprint.internalDiam (Dm (addFun (h ω) (F ω)))
          (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)) ^ η ∂P ≤ M := by
  obtain ⟨η₂, hη₂, hL⟩ := lemma_6_2_unif hγ0 hγ2 hD
  refine ⟨η₂ / 2, by positivity, fun a ha0 ha1 => ?_⟩
  obtain ⟨M₂, hM₂, hL'⟩ := hL a ha0 ha1
  set ξ : ℝ := xiGamma γ with hξdef
  have hξ : 0 < ξ := Params.xi_pos hγ0
  refine ⟨(avgSupConst a (ξ * η₂)) ^ (1 / (2 : ℝ)) * M₂ ^ (1 / (2 : ℝ)),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (avgSupConst_lt_top _ ha0 (by positivity)).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hM₂.ne), ?_⟩
  intro Ω _ P _ h hh H hH κ F hF
  obtain ⟨hXm, hXfin⟩ := hL' P hh
  set A : Set ℂ := (Blueprint.annulus 0 a 1 : Set ℂ) with hA
  have hgp := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  have hbound : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-(ξ * κ))) *
      Blueprint.internalDiam (Dm (addFun (h ω) (F ω))) A A ≤
      ENNReal.ofReal (Real.exp (ξ * avgSup H a ω)) * Blueprint.internalDiam (Dm (h ω)) A A := by
    filter_upwards [hD.weyl P h hgp, hF, hh.2, hH.ae_eq 1 one_pos 0] with ω hw hFω h0 h1
    have h2 : Blueprint.internalDiam (Dm (addFun (h ω) (F ω))) A A ≤
        ENNReal.ofReal (Real.exp (ξ * κ + ξ * avgSup H a ω)) * Blueprint.internalDiam (Dm (h ω)) A A := by
      refine internalDiam_addFun_le (Blueprint.annulus 0 a 1).isOpen
        (fun x y => (hw (F ω) x y).symm) (fun x hx => ?_)
      have hx' : x ∈ annSet a := by rw [← annulus_coe_eq]; exact hx
      have hH10 : H 1 0 ω = 0 := by rw [h1]; exact h0
      have hle : avgProc H a ⟨‖x‖, hx'.1.le, hx'.2.le⟩ ω ≤ avgSup H a ω :=
        le_ciSup (isCompact_range (continuous_avgProc hH ha0 ω)).bddAbove _
      have : F ω x = κ + avgProc H a ⟨‖x‖, hx'.1.le, hx'.2.le⟩ ω := by
        rw [hFω x hx]; simp [avgProc, hH10]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hle hξ.le]
    calc _ ≤ ENNReal.ofReal (Real.exp (-(ξ * κ))) *
          (ENNReal.ofReal (Real.exp (ξ * κ + ξ * avgSup H a ω)) *
            Blueprint.internalDiam (Dm (h ω)) A A) := mul_le_mul' le_rfl h2
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3; ring
  set Y : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(ξ * κ))) *
    Blueprint.internalDiam (Dm (addFun (h ω) (F ω))) A A with hY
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
    _ ≤ _ := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num))
          (ENNReal.rpow_le_rpow ?_ (by norm_num))
        · have h1 := avgSup_exp_lintegral_le hh.1 hH ha0 ha1.le (c := ξ * η₂) (by positivity)
          refine le_trans (le_of_eq ?_) h1
          refine lintegral_congr fun ω => ?_
          simp only [hE]
          rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
          congr 2; ring
        · refine le_trans (le_of_eq ?_) hXfin
          refine lintegral_congr fun ω => ?_
          simp only [hXdef]
          rw [← ENNReal.rpow_mul]; congr 1; ring

end LQGBallBdyDim
