import LQGBallBdyDim.Internal.Sec6.Lemma63
import LQGBallBdyDim.Internal.Sec6.Lemma63Unif

/-!
# Lemma 6.3 with a measurable majorant

Variants of `lemma_6_3_unit_unif` and `lemma_6_3` whose conclusion is the existence of an a.e.-measurable
majorant `G ≥ r^{-ξQ} sup_{u,v ∈ A_{ar,r}(z)} D_{h+F}(u,v;A_{ar,r}(z))` with `E[G^η] ≤ M` (the same
constants as `lemma_6_3_unit_unif`).  The majorant is what Chebyshev's inequality needs (Lemma 6.12): the
integrand of `lemma_6_3` itself is not known to be a.e.-measurable.  The proofs are those of
`lemma_6_3_unit_unif` and `lemma_6_3` with the last Hölder step kept at the level of the majorant `E · X`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.DFGPS
open scoped ENNReal

namespace LQGBallBdyDim

theorem lemma_6_3_unit_major {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ, 0 < a → a < 1 → ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsNormalizedWPGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}, IsCircleAvgVersion h P H →
      ∀ (κ : ℝ) (F : Ω → C(ℂ, ℝ)),
      (∀ᵐ ω ∂P, ∀ w ∈ (Blueprint.annulus 0 a 1 : Set ℂ), F ω w = κ - H ‖w‖ 0 ω) →
      ∃ G : Ω → ℝ≥0∞, AEMeasurable G P ∧
        (∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-(xiGamma γ * κ))) *
          Blueprint.internalDiam (Dm (addFun (h ω) (F ω)))
            (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ) ≤ G ω) ∧
        ∫⁻ ω, G ω ^ η ∂P ≤ M := by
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
  refine ⟨fun ω => E ω * X ω, hEm.mul hXm, hbound, ?_⟩
  calc ∫⁻ ω, (E ω * X ω) ^ (η₂ / 2) ∂P
      = ∫⁻ ω, (E ω ^ (η₂ / 2)) * (X ω ^ (η₂ / 2)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hη.le]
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


theorem lemma_6_3_major {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ, 0 < a → a < 1 → ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}, DFGPS.IsCircleAvgVersion h P H →
      ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ F : Ω → C(ℂ, ℝ),
      (∀ᵐ ω ∂P, ∀ w ∈ (Blueprint.annulus z (a * r) r : Set ℂ), F ω w = -H ‖w - z‖ z ω) →
      ∃ G : Ω → ℝ≥0∞, AEMeasurable G P ∧
        (∀ᵐ ω ∂P, ENNReal.ofReal (r ^ (-(xiGamma γ * Q γ))) *
          Blueprint.internalDiam (Dm (addFun (h ω) (F ω)))
            (Blueprint.annulus z (a * r) r : Set ℂ) (Blueprint.annulus z (a * r) r : Set ℂ) ≤ G ω) ∧
        ∫⁻ ω, G ω ^ η ∂P ≤ M := by
  obtain ⟨η, hη, H0⟩ := lemma_6_3_unit_major hγ0 hγ2 hD
  refine ⟨η, hη, fun a ha0 ha1 => ?_⟩
  obtain ⟨M, hM, HM⟩ := H0 a ha0 ha1
  refine ⟨M, hM, ?_⟩
  intro Ω _ P _ h hh H hH z r hr F hF
  set ξ : ℝ := xiGamma γ with hξ
  set κ : ℝ := Q γ * Real.log r with hκ
  -- the affine map
  let ψe : ℂ ≃ ℂ :=
    { toFun := fun x => (r : ℂ) * x + z
      invFun := fun x => (x - z) / r
      left_inv := fun x => by
        have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        simp only; field_simp; ring
      right_inv := fun x => by
        have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        simp only; field_simp; ring }
  let ψ : C(ℂ, ℂ) := ⟨ψe, by show Continuous fun x : ℂ => (r : ℂ) * x + z; fun_prop⟩
  let ψ' : C(ℂ, ℂ) := ⟨ψe.symm, by show Continuous fun x : ℂ => (x - z) / r; fun_prop⟩
  have hψl : ∀ x, ψ' (ψ x) = x := fun x => ψe.symm_apply_apply x
  have hψr : ∀ x, ψ (ψ' x) = x := fun x => ψe.apply_symm_apply x
  have hψapp : ∀ x, ψ x = (r : ℂ) * x + z := fun x => rfl
  -- the unit-case input
  have hnorm := isNormalizedWPGFF_rescaledField hh hr z
  have hHt := isCircleAvgVersion_rescaled hh hH hr z
  set Ft : Ω → C(ℂ, ℝ) := fun ω => ContinuousMap.const ℂ (κ + circleAvg (h ω) r z) +
    (F ω).comp ψ with hFt
  have hFt' : ∀ᵐ ω ∂P, ∀ w ∈ (Blueprint.annulus 0 a 1 : Set ℂ),
      Ft ω w = κ - (fun s w ω => H (r * s) (r * w + z) ω - H r z ω) ‖w‖ 0 ω := by
    filter_upwards [hF, hH.ae_eq r hr z] with ω hFω hc w hw
    have hw' : a < ‖w‖ ∧ ‖w‖ < 1 := by
      have : a < ‖w - 0‖ ∧ ‖w - 0‖ < 1 := hw
      simpa using this
    have hn : ‖ψ w - z‖ = r * ‖w‖ := by
      rw [hψapp, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
    have hmem : ψ w ∈ (Blueprint.annulus z (a * r) r : Set ℂ) := by
      show a * r < ‖ψ w - z‖ ∧ ‖ψ w - z‖ < r
      rw [hn]
      exact ⟨by nlinarith [hw'.1], by nlinarith [hw'.2]⟩
    have := hFω (ψ w) hmem
    rw [hn] at this
    simp only [hFt, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.comp_apply]
    rw [this, hc]
    simp only [mul_zero, zero_add]
    ring
  obtain ⟨G, hGm, hGb, hGint⟩ := HM P hnorm hHt κ Ft hFt'
  -- the metrics
  have hgp := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh
  have hhat : IsWholePlaneGFF (fun ω => addConst (affineComp r z (h ω)) κ) P :=
    (hh.affineComp hr z).addConst (c := fun _ => κ) measurable_const
  have hgp' := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hhat
  have hset : (Blueprint.annulus z (a * r) r : Set ℂ) = ψe '' (Blueprint.annulus 0 a 1 : Set ℂ) := by
    ext x
    constructor
    · intro hx
      refine ⟨ψe.symm x, ?_, ψe.apply_symm_apply x⟩
      have hx' : a * r < ‖x - z‖ ∧ ‖x - z‖ < r := hx
      show a < ‖ψe.symm x - 0‖ ∧ ‖ψe.symm x - 0‖ < 1
      have : ‖ψe.symm x‖ = ‖x - z‖ / r := by
        show ‖(x - z) / (r : ℂ)‖ = _
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      rw [sub_zero, this, lt_div_iff₀ hr, div_lt_iff₀ hr]
      exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · rintro ⟨u, hu, rfl⟩
      have hu' : a < ‖u‖ ∧ ‖u‖ < 1 := by
        have : a < ‖u - 0‖ ∧ ‖u - 0‖ < 1 := hu
        simpa using this
      have hn : ‖ψe u - z‖ = r * ‖u‖ := by
        show ‖(r : ℂ) * u + z - z‖ = _
        rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      show a * r < ‖ψe u - z‖ ∧ ‖ψe u - z‖ < r
      rw [hn]
      exact ⟨by nlinarith [hu'.1], by nlinarith [hu'.2]⟩
  have hae : ∀ᵐ ω ∂P, ENNReal.ofReal (r ^ (-(ξ * Q γ))) *
      Blueprint.internalDiam (Dm (addFun (h ω) (F ω)))
        (Blueprint.annulus z (a * r) r : Set ℂ) (Blueprint.annulus z (a * r) r : Set ℂ) =
      ENNReal.ofReal (Real.exp (-(ξ * κ))) *
        Blueprint.internalDiam (Dm (addFun (rescaledField r z (h ω)) (Ft ω)))
          (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ) := by
    filter_upwards [hD.coord P h hgp r hr z, hD.weyl P h hgp,
      hD.weyl P _ hgp'] with ω hco hw1 hw2
    have hcoe : ∀ u v : ℂ, (Dm (h ω)).1 (ψ u, ψ v) =
        (Dm (addConst (affineComp r z (h ω)) κ)).1 (u, v) := fun u v => hco u v
    have hψ' : ∀ x y : ℂ, (Dm (addConst (affineComp r z (h ω)) κ)).1 (ψ' x, ψ' y) =
        (Dm (h ω)).1 (x, y) := fun x y => by
      rw [← hcoe, hψr, hψr]
    have hglob : ∀ x y : ℂ, (Dm (addFun (h ω) (F ω))).1 (ψ x, ψ y) =
        (Dm (addFun (addConst (affineComp r z (h ω)) κ) ((F ω).comp ψ))).1 (x, y) := by
      intro x y
      have e := weylScale_pullback_eq (ξ := ξ) (F ω) (D := Dm (h ω))
        (Dh := Dm (addConst (affineComp r z (h ω)) κ)) ψ ψ' hcoe hψ' hψl hψr x y
      rw [hw1 (F ω) (ψ x) (ψ y), hw2 ((F ω).comp ψ) x y] at e
      exact (ENNReal.ofReal_eq_ofReal_iff (dist_nonneg (x := (Dm _).pt _) (y := (Dm _).pt _)) (dist_nonneg (x := (Dm _).pt _) (y := (Dm _).pt _))).1 e
    have hid : addFun (addConst (affineComp r z (h ω)) κ) ((F ω).comp ψ) =
        addFun (rescaledField r z (h ω)) (Ft ω) := by
      rw [addFun_addConst_shift (affineComp r z (h ω)) κ (circleAvg (h ω) r z)]
      rfl
    rw [← hid]
    have hexp : Real.exp (-(ξ * κ)) = r ^ (-(ξ * Q γ)) := by
      rw [Real.rpow_def_of_pos hr, hκ]
      congr 1; ring
    rw [hexp]
    congr 1
    unfold Blueprint.internalDiam
    rw [hset]
    simp only [iSup_image]
    refine iSup_congr fun u => iSup_congr fun hu => iSup_congr fun v => iSup_congr fun hv => ?_
    exact internal_image_eq ψe hglob _ u v
  refine ⟨G, hGm, ?_, hGint⟩
  filter_upwards [hae, hGb] with ω h1 h2
  rw [h1]; exact h2

end LQGBallBdyDim
