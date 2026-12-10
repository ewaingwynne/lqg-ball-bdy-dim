import LQGBallBdyDim.Internal.Sec6.Lemma63Unif
import LQGBallBdyDim.Internal.Sec6.Lemma63Transport
import LQGBallBdyDim.Internal.Sec6.Lemma63Version

/-!
# Lemma 6.3 (general `z`, `r`; constants depending only on `(a, γ)`)

Gwynne, arXiv:1909.08588, Lemma 6.3 (`source/paper.txt` L3207-L3243).  `D_{h-h_{|·-z|}(z)}(·,·;A_{ar,r}(z))`
is defined on the open annulus through Axiom III with a random continuous `F` equal to `-H_{|·-z|}(z)` there
(`H` a jointly continuous version of the circle averages).  For `η = η(γ)` and `M = M(a, γ)`,
`E[(r^{-ξQ} sup_{u,v ∈ A_{ar,r}(z)} D_{h+F}(u,v;A_{ar,r}(z)))^η] ≤ M`.

Proof: reduce to the unit case.  With `ψ(u) = r u + z`, `h̃ = h(r·+z) - h_r(z)` (normalized, `Lemma63Version`):
Axiom IV for `h` and Axiom III for `h` and for `ĥ = h(r·+z) + Q log r` give
`D_{h+F}(ψ x, ψ y) = D_{ĥ + F∘ψ}(x, y)` (`weylScale_pullback_eq`), hence equality of internal metrics on
`ψ(A_{a,1}) = A_{ar,r}(z)` (`internal_image_eq`), and `ĥ + F∘ψ = h̃ + F̃` with
`F̃ = Q log r - H̃_{|·|}(0)` on `A_{a,1}`, where `e^{ξ Q log r} = r^{ξQ}`; apply `lemma_6_3_unit_unif`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

theorem addFun_addConst_shift (g : DistC) (q c : ℝ) (G : C(ℂ, ℝ)) :
    addFun (addConst g q) G =
      addFun (addConst g (-c)) (ContinuousMap.const ℂ (q + c) + G) := by
  simp only [addConst]
  rw [DFGPS.T12.addFun_addFun', DFGPS.T12.addFun_addFun']
  congr 1
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  ring

theorem lemma_6_3 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ, 0 < a → a < 1 → ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}, DFGPS.IsCircleAvgVersion h P H →
      ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ F : Ω → C(ℂ, ℝ),
      (∀ᵐ ω ∂P, ∀ w ∈ (Blueprint.annulus z (a * r) r : Set ℂ), F ω w = -H ‖w - z‖ z ω) →
      ∫⁻ ω, (ENNReal.ofReal (r ^ (-(xiGamma γ * Q γ))) *
        Blueprint.internalDiam (Dm (addFun (h ω) (F ω)))
          (Blueprint.annulus z (a * r) r : Set ℂ) (Blueprint.annulus z (a * r) r : Set ℂ)) ^ η ∂P ≤ M := by
  obtain ⟨η, hη, H0⟩ := lemma_6_3_unit_unif hγ0 hγ2 hD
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
  have hunit := HM P hnorm hHt κ Ft hFt'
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
  calc ∫⁻ ω, (ENNReal.ofReal (r ^ (-(ξ * Q γ))) *
        Blueprint.internalDiam (Dm (addFun (h ω) (F ω)))
          (Blueprint.annulus z (a * r) r : Set ℂ) (Blueprint.annulus z (a * r) r : Set ℂ)) ^ η ∂P
      = ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * κ))) *
        Blueprint.internalDiam (Dm (addFun (rescaledField r z (h ω)) (Ft ω)))
          (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)) ^ η ∂P :=
        lintegral_congr_ae (hae.mono fun ω hω => congrArg (fun t => t ^ η) hω)
    _ ≤ M := hunit

end LQGBallBdyDim
