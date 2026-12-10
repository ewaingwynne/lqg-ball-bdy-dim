import LQGBallBdyDim.Internal.Sec2.Thm29.Invariance

/-!
# Lemma 2.6 with an auxiliary event `F^ε(z)` (Proposition 2.10, "short-range" step)

Gwynne, arXiv:1909.08588, proof of Proposition 2.10 (paper.txt:L1073-L1099): the proof of Lemma 2.6 for
`h + Xφ` goes through with the short-range event replaced by `G ∩ {h ∈ F^ε(z)}`, once `F^ε(z)` is invariant
under the shift `h ↦ h + xφ` (a.e. for `P ⊗ Leb|_{[0,1]}`).

* `lemma_2_6_F`: `(P ⊗ Leb)[h + Xφ ∈ E^α_ε(z) ∩ F^ε(z)] ≤ ε^{ξ(Q-α) - ζ + X - θ}` for small `ε`, given
  `P[h ∈ F^ε(z), S_ε(z) ∈ [e^{-ξ} ε^{e+ζ}, ε^{e-ζ}]] ≤ ε^X`;
* `transfer_bound`: the reverse Hölder step `P[h ∈ A] ≲ (P ⊗ Leb[h + Xφ ∈ A])^{1-t}`, in η-form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem lemma_2_6_F {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {K : Set ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (φ : C(ℂ, ℝ)) (hφ0 : ∀ w, 0 ≤ φ w) (hφ1 : ∀ w, φ w ≤ 1)
    (hφA : ∀ w, ‖w‖ ≤ ρ → φ w = 1) (hKρ : ∀ z ∈ K, ρ < ‖z‖) (s : ℝ) {α ζ : ℝ}
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) {X ε₂ ε₃ : ℝ} (hε₂ : 0 < ε₂)
    (hε₃ : 0 < ε₃)
    (hinv : ∀ ε : ℝ, 0 < ε → ε < ε₂ → ∀ z ∈ K,
      ∀ᵐ p ∂(P.prod (volume.restrict (Icc (0 : ℝ) 1))), addFun (h p.1) (p.2 • φ) ∈ F ε z → h p.1 ∈ F ε z)
    (hG : ∀ ε : ℝ, 0 < ε → ε < ε₃ → ∀ z ∈ K,
      P {ω | h ω ∈ F ε z ∧ (Real.exp (-xiGamma γ) * ε ^ (xiGamma γ * (Q γ - α) + ζ) ≤
          supDistBall (Dm (h ω)) z ε ∧ supDistBall (Dm (h ω)) z ε ≤ ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
        ENNReal.ofReal (ε ^ X))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
      (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
        {p : Ω × ℝ | addFun (h p.1) (p.2 • φ) ∈ onePointEvent γ Dm s ζ α z ε ∩ F ε z} ≤
      ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - α) - ζ + X - θ)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  set B := |X| + 1 with hB
  have hB0 : 0 < B := by rw [hB]; have := abs_nonneg X; linarith
  set t := θ / (4 * B) with ht
  have ht0 : 0 < t := by positivity
  set q := 1 + t with hq
  have hq1 : 1 < q := by rw [hq]; linarith
  set q' := Real.conjExponent q with hq'
  have hqq : q'.HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  have hq'0 : 0 < q' := hqq.pos
  obtain ⟨C, hC0, hCm⟩ := originGap_inv_moment hγ0 hγ2 hD hρ hq'0
  set C₂ : ℝ := 2 / ξ * C ^ (1 / q') with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨min (min ε₂ ε₃) (min ((C₂ + 1) ^ (-(2 / θ))) (1 / 2)),
    lt_min (lt_min hε₂ hε₃) (lt_min (by positivity) (by norm_num)), ?_⟩
  intro ε hε hεlt z hz
  have hε2 : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hε3 : ε < ε₃ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hεsmall : ε ≤ (C₂ + 1) ^ (-(2 / θ)) :=
    (lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))).le
  have hε1 : ε < 1 := by
    have := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hgp : IsGFFPlusCont h P := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  set δ := ε ^ (ξ * (Q γ - α) - ζ) with hδ
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  obtain ⟨hEm, -, hint⟩ := lemma_2_4_ae_prod hD hgp hγ0 φ hρ hφ0 hφ1 hφA z (hKρ z hz) s δ
  set G : Set Ω := {ω | h ω ∈ F ε z ∧ (Real.exp (-ξ) * ε ^ (ξ * (Q γ - α) + ζ) ≤
      supDistBall (Dm (h ω)) z ε ∧ supDistBall (Dm (h ω)) z ε ≤ ε ^ (ξ * (Q γ - α) - ζ))} with hGdef
  have hSm : Measurable fun ω => supDistBall (Dm (h ω)) z ε :=
    ((measurable_supDistBall z hε).comp hD.measurable).comp hh.1.measurable
  have hGm : MeasurableSet G :=
    (hh.1.measurable (hFm ε z)).inter
      ((measurableSet_le measurable_const hSm).inter (measurableSet_le hSm measurable_const))
  have hgood : ∀ᵐ ω ∂P, (Dm (h ω)).IsLength ∧ ∀ f : C(ℂ, ℝ), ∀ z w : ℂ,
      weylScale (xiGamma γ) f (Dm (h ω)) z w = ENNReal.ofReal ((Dm (addFun (h ω) f)).1 (z, w)) := by
    filter_upwards [hD.length P h hgp, hD.weyl P h hgp] with ω h1 h2
    exact ⟨h1, h2⟩
  have hq1' : ∀ᵐ p ∂(P.prod ν), (Dm (h p.1)).IsLength ∧ ∀ f : C(ℂ, ℝ), ∀ z w : ℂ,
      weylScale (xiGamma γ) f (Dm (h p.1)) z w = ENNReal.ofReal ((Dm (addFun (h p.1) f)).1 (z, w)) :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hgood
  have hq2 : ∀ᵐ p ∂(P.prod ν), p.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)).ae (ae_restrict_mem measurableSet_Icc)
  have hq3 := hinv ε hε hε2 z hz
  have hincl : {p : Ω × ℝ | addFun (h p.1) (p.2 • φ) ∈ onePointEvent γ Dm s ζ α z ε ∩ F ε z} ≤ᵐ[P.prod ν]
      ({p : Ω × ℝ | (Dm (addFun (h p.1) (p.2 • φ))).1 (0, z) ∈ Icc (s - δ) (s + δ)} ∩
        G ×ˢ univ) := by
    filter_upwards [hq1', hq2, hq3] with p ⟨hl, hw⟩ hx hinvp hp
    obtain ⟨⟨h1, h2, h3⟩, hF⟩ := hp
    have hc := fun u v => weyl_cmp (γ := γ) (Dm := Dm) hl hw hξ.le φ hφ0 hφ1 hx u v
    have hcmp := supDistBall_cmp (z := z) hε (b := ξ) (fun u v => (hc u v).1) (fun u v => (hc u v).2)
    refine ⟨?_, ⟨hinvp hF, ?_, ?_⟩, mem_univ _⟩
    · show _ ∈ Icc (s - δ) (s + δ)
      rw [mem_Icc]; have := abs_le.1 h1; constructor <;> linarith [this.1, this.2]
    · have h4 : Real.exp (-ξ) * supDistBall (Dm (addFun (h p.1) (p.2 • φ))) z ε ≤
          supDistBall (Dm (h p.1)) z ε := by
        have := mul_le_mul_of_nonneg_left hcmp.2 (Real.exp_pos (-ξ)).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
      exact le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h4
    · exact hcmp.1.trans h3
  have hstep1 : (P.prod ν) {p : Ω × ℝ | addFun (h p.1) (p.2 • φ) ∈ onePointEvent γ Dm s ζ α z ε ∩ F ε z} ≤
      ∫⁻ ω in G, ENNReal.ofReal (2 / ξ * δ / originGap (Dm (h ω)) ρ) ∂P :=
    (measure_mono_ae hincl).trans (hint G hGm)
  have hgm : Measurable fun ω => originGap (Dm (h ω)) ρ := by
    unfold originGap
    exact ENNReal.measurable_toReal.comp ((GM.measurable_setDist _ _).comp (hD.measurable.comp hh.1.measurable))
  have hstep2 := lintegral_inv_on_le (P := P) hgm hGm (c₀ := 2 / ξ * δ) (q := q) (q' := q') (C := C)
    (by positivity) hqq (hCm P h hh)
  have hPG := hG ε hε hε3 z hz
  have hq0 : 0 < q := by linarith
  have hXq : X - θ / 4 ≤ X / q := by
    have e : X / q = X - X * t / q := by rw [hq]; field_simp; ring
    rw [e]
    have h1 : X * t / q ≤ B * t := by
      rw [div_le_iff₀ hq0]
      have : X * t ≤ B * t := mul_le_mul_of_nonneg_right
        (le_trans (le_abs_self X) (by rw [hB]; linarith)) ht0.le
      nlinarith [mul_nonneg hB0.le ht0.le, show 0 ≤ t by exact ht0.le]
    have h2 : B * t = θ / 4 := by rw [ht]; field_simp
    linarith
  have hexp : ξ * (Q γ - α) - ζ + X - θ + θ / 2 ≤ ξ * (Q γ - α) - ζ + X / q := by linarith
  have hεθ : C₂ * ε ^ (θ / 2) ≤ 1 := by
    have h1 : ε ^ (θ / 2) ≤ ((C₂ + 1) ^ (-(2 / θ))) ^ (θ / 2) :=
      Real.rpow_le_rpow hε.le hεsmall (by positivity)
    have h2 : ((C₂ + 1) ^ (-(2 / θ))) ^ (θ / 2) = (C₂ + 1)⁻¹ := by
      rw [← Real.rpow_mul (by linarith)]
      have : -(2 / θ) * (θ / 2) = -1 := by field_simp
      rw [this, Real.rpow_neg_one]
    rw [h2] at h1
    calc C₂ * ε ^ (θ / 2) ≤ C₂ * (C₂ + 1)⁻¹ := mul_le_mul_of_nonneg_left h1 hC₂0
      _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  have hreal : 2 / ξ * δ * C ^ (1 / q') * (ε ^ X) ^ (1 / q) ≤
      ε ^ (ξ * (Q γ - α) - ζ + X - θ) := by
    have e1 : 2 / ξ * δ * C ^ (1 / q') * (ε ^ X) ^ (1 / q) =
        C₂ * ε ^ (ξ * (Q γ - α) - ζ + X / q) := by
      rw [hδ, hC₂, Real.rpow_add hε, ← Real.rpow_mul hε.le]
      have : X * (1 / q) = X / q := by ring
      rw [this]; ring
    rw [e1]
    set T := ξ * (Q γ - α) - ζ + X - θ with hT
    have e2 : ε ^ (ξ * (Q γ - α) - ζ + X / q) ≤ ε ^ (T + θ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1.le hexp
    calc C₂ * ε ^ (ξ * (Q γ - α) - ζ + X / q) ≤ C₂ * ε ^ (T + θ / 2) :=
          mul_le_mul_of_nonneg_left e2 hC₂0
      _ = (C₂ * ε ^ (θ / 2)) * ε ^ T := by rw [Real.rpow_add hε]; ring
      _ ≤ 1 * ε ^ T := mul_le_mul_of_nonneg_right hεθ (Real.rpow_nonneg hε.le _)
      _ = ε ^ T := one_mul _
  refine hstep1.trans (hstep2.trans ?_)
  calc ENNReal.ofReal (2 / ξ * δ) * ENNReal.ofReal C ^ (1 / q') * P G ^ (1 / q)
      ≤ ENNReal.ofReal (2 / ξ * δ) * ENNReal.ofReal C ^ (1 / q') *
          (ENNReal.ofReal (ε ^ X)) ^ (1 / q) := by
        gcongr
    _ = ENNReal.ofReal (2 / ξ * δ * C ^ (1 / q') * (ε ^ X) ^ (1 / q)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.2 hq0).le,
          ENNReal.ofReal_rpow_of_nonneg hC0 (one_div_pos.2 hq'0).le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end LQGBallBdyDim

end
