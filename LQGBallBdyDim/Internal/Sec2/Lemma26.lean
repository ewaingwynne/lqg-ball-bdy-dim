import LQGBallBdyDim.Internal.Sec2.OnePointEvent
import LQGBallBdyDim.Internal.Sec2.Lemma23Upper
import LQGBallBdyDim.Internal.Sec2.Lemma23Lower
import LQGBallBdyDim.Internal.Sec2.OriginGapMoment
import LQGMetric.Metric.WeylLQG
import LQGBallBdyDim.Internal.Sec2.Lemma24
/-!
# Lemma 2.6: the one-point estimate for `h + Xφ`

Gwynne, arXiv:1909.08588, Lemma 2.6 (paper.txt:L715-L762), with `rateZeta`, the Weyl comparison lemmas, the
event bound `lemma_2_6_G`, the Hölder step `lintegral_inv_on_le`, and the final `lemma_2_6`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal
namespace LQGBallBdyDim


/-- The explicit rate `r_ζ(ζ) = ζ + 2ζ/ξ + ζ²/(2ξ²)` of Lemma 2.6 (depends only on `γ`). -/
def rateZeta (γ ζ : ℝ) : ℝ := ζ + 2 * ζ / xiGamma γ + ζ ^ 2 / (2 * xiGamma γ ^ 2)

/-- The short-range event `G = {S_ε(z) ∈ [e^{-ξ} ε^{ξ(Q-α)+ζ}, ε^{ξ(Q-α)-ζ}]}` of Lemma 2.6 has
`P[G] ≤ ε^{α²/2 - (r_ζ - ζ) - η}`.  Case split: `α ≥ ζ/ξ` uses the upper tail of Lemma 2.3 at `α - ζ/ξ`;
`α ≤ -ζ/ξ` uses the lower tail at `α + ζ/ξ`; `|α| < ζ/ξ` is trivial. -/
theorem lemma_2_6_G {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {K : Set ℂ} (hK : IsCompact K) {α : ℝ} (hα2 : α ≤ 2) (hα2' : -2 ≤ α)
    {ζ : ℝ} (hζ : 0 < ζ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 4 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ z ∈ K,
        P {ω | Real.exp (-xiGamma γ) * ε ^ (xiGamma γ * (Q γ - α) + ζ) ≤ supDistBall (Dm (h ω)) z ε ∧
            supDistBall (Dm (h ω)) z ε ≤ ε ^ (xiGamma γ * (Q γ - α) - ζ)} ≤
          ENNReal.ofReal (ε ^ (α ^ 2 / 2 - (rateZeta γ ζ - ζ) - η)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  have hg : rateZeta γ ζ - ζ = 2 * ζ / ξ + ζ ^ 2 / (2 * ξ ^ 2) := by unfold rateZeta; ring
  have hzx : 0 < ζ / ξ := by positivity
  rw [hg]
  have hmono : ∀ ε x y : ℝ, 0 < ε → ε < 1 → y ≤ x → ε ^ x ≤ ε ^ y := fun ε x y hε hε1 hxy =>
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le hxy
  rcases lt_or_ge (ζ / ξ) α with h1 | h1
  · -- case 1: upper tail at α' = α - ζ/ξ
    have hα' : 0 ≤ α - ζ / ξ := by linarith
    obtain ⟨ε₀, hε₀, hε₀4, hε₀'⟩ := lemma_2_3_upper hγ0 hγ2 hD hK (α := α - ζ / ξ) hα' (by linarith)
      (c := Real.exp (-ξ)) (Real.exp_pos _) hη
    refine ⟨ε₀, hε₀, hε₀4, fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
    refine (measure_mono ?_).trans ((hε₀' P h hh ε hε hεlt z hz).trans ?_)
    · intro ω hω
      refine le_trans (le_of_eq ?_) hω.1
      congr 2
      field_simp
      ring
    · apply ENNReal.ofReal_le_ofReal
      refine hmono ε _ _ hε (by linarith) ?_
      have : 0 ≤ ζ / ξ := by positivity
      have e : (α - ζ / ξ) ^ 2 / 2 - (α ^ 2 / 2 - (2 * ζ / ξ + ζ ^ 2 / (2 * ξ ^ 2))) =
          (2 - α) * (ζ / ξ) + (ζ / ξ) ^ 2 := by
        field_simp; ring
      nlinarith [mul_nonneg (sub_nonneg.2 hα2) this, sq_nonneg (ζ / ξ)]
  have htriv : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω)
      (ε x : ℝ), 0 < ε → ε < 1 → x ≤ 0 → P S ≤ ENNReal.ofReal (ε ^ x) := by
    intro Ω _ P _ S ε x hε hε1 hx
    refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le hx
  rcases le_or_gt α (-(ζ / ξ)) with h2 | h2
  · -- case 2: lower tail at α'' = α + ζ/ξ ≤ 0
    rcases lt_or_eq_of_le (show α + ζ / ξ ≤ 0 by linarith) with h3 | h3
    · obtain ⟨ε₀, hε₀, hε₀4, hε₀'⟩ := lemma_2_3_lower hγ0 hγ2 hD hK (α := α + ζ / ξ) h3
        (c := 1) one_pos hη
      refine ⟨ε₀, hε₀, hε₀4, fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
      have hε1 : ε < 1 := by linarith
      refine (measure_mono ?_).trans ((hε₀' P h hh ε hε hεlt z hz).trans ?_)
      · intro ω hω
        refine le_trans hω.2 (le_of_eq ?_)
        rw [one_mul]; congr 1; field_simp; ring
      · apply ENNReal.ofReal_le_ofReal
        refine hmono ε _ _ hε hε1 ?_
        have e : (α + ζ / ξ) ^ 2 / 2 - (α ^ 2 / 2 - (2 * ζ / ξ + ζ ^ 2 / (2 * ξ ^ 2))) =
            (α + 2) * (ζ / ξ) + (ζ / ξ) ^ 2 := by
          field_simp; ring
        nlinarith [mul_nonneg (show 0 ≤ α + 2 by linarith) hzx.le, sq_nonneg (ζ / ξ)]
    · refine ⟨1 / 4, by norm_num, le_rfl, fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
      refine htriv P _ ε _ hε (by linarith) ?_
      have : α = -(ζ / ξ) := by linarith
      subst this
      have e : (-(ζ / ξ)) ^ 2 / 2 - (2 * ζ / ξ + ζ ^ 2 / (2 * ξ ^ 2)) - η = -(2 * ζ / ξ) - η := by
        field_simp; ring
      rw [e]
      have : 0 ≤ 2 * ζ / ξ := by positivity
      linarith
  · -- case 3
    refine ⟨1 / 4, by norm_num, le_rfl, fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
    refine htriv P _ ε _ hε (by linarith) ?_
    have h4 : α ^ 2 ≤ (ζ / ξ) ^ 2 := by nlinarith
    have e : (ζ / ξ) ^ 2 = ζ ^ 2 / ξ ^ 2 := by ring
    have h5 : ζ ^ 2 / (2 * ξ ^ 2) ≤ 2 * ζ / ξ + ζ ^ 2 / (2 * ξ ^ 2) := by
      have : 0 ≤ 2 * ζ / ξ := by positivity
      linarith
    have h6 : α ^ 2 / 2 ≤ ζ ^ 2 / (2 * ξ ^ 2) := by
      rw [e] at h4
      have : ζ ^ 2 / (2 * ξ ^ 2) = ζ ^ 2 / ξ ^ 2 / 2 := by field_simp
      linarith
    linarith



theorem supDistBall_cmp {D D' : ContMetric} {b : ℝ} {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ u v, D.1 (u, v) ≤ D'.1 (u, v)) (h2 : ∀ u v, D'.1 (u, v) ≤ Real.exp b * D.1 (u, v)) :
    supDistBall D z ε ≤ supDistBall D' z ε ∧
      supDistBall D' z ε ≤ Real.exp b * supDistBall D z ε := by
  constructor
  · refine supDistBall_le_of_forall D hε fun u hu v hv => ?_
    exact (h1 u v).trans (le_supDistBall D' hu hv)
  · refine supDistBall_le_of_forall D' hε fun u hu v hv => ?_
    exact (h2 u v).trans (mul_le_mul_of_nonneg_left (le_supDistBall D hu hv) (Real.exp_pos _).le)

/-- Weyl comparison for `h + xφ`, `x ∈ [0,1]`, `φ ∈ [0,1]`: `D_h ≤ D_{h+xφ} ≤ e^ξ D_h`. -/
theorem weyl_cmp {γ : ℝ} {Dm : DistC → ContMetric} {g : DistC}
    (hlen : (Dm g).IsLength)
    (hweyl : ∀ (f : C(ℂ, ℝ)) (z w : ℂ), weylScale (xiGamma γ) f (Dm g) z w =
      ENNReal.ofReal ((Dm (addFun g f)).1 (z, w)))
    (hξ : 0 ≤ xiGamma γ) (φ : C(ℂ, ℝ)) (hφ0 : ∀ w, 0 ≤ φ w) (hφ1 : ∀ w, φ w ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (u v : ℂ) :
    (Dm g).1 (u, v) ≤ (Dm (addFun g (x • φ))).1 (u, v) ∧
      (Dm (addFun g (x • φ))).1 (u, v) ≤ Real.exp (xiGamma γ) * (Dm g).1 (u, v) := by
  have := dist_addFun_mem_Icc_of_weyl (ξ := xiGamma γ) (Dm := Dm) (h := g) hlen hweyl
    (f := x • φ) (a := 0) (b := xiGamma γ)
    (fun w => by
      have : (x • φ) w = x * φ w := rfl
      rw [this]; exact mul_nonneg hξ (mul_nonneg hx.1 (hφ0 w)))
    (fun w => by
      have : (x • φ) w = x * φ w := rfl
      rw [this]
      have : x * φ w ≤ 1 := by nlinarith [hx.1, hx.2, hφ0 w, hφ1 w]
      nlinarith) u v
  simpa using this



/-- Hölder step of Lemma 2.6: `∫_G c₀ g⁻¹ ≤ c₀ (∫ g^{-q'})^{1/q'} P(G)^{1/q}`. -/
theorem lintegral_inv_on_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ}
    (hg : Measurable g) {G : Set Ω} (hG : MeasurableSet G) {c₀ q q' C : ℝ} (hc₀ : 0 ≤ c₀)
    (hqq : q'.HolderConjugate q)
    (hmom : ∫⁻ ω, ENNReal.ofReal ((g ω)⁻¹) ^ q' ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω in G, ENNReal.ofReal (c₀ / g ω) ∂P ≤
      ENNReal.ofReal c₀ * (ENNReal.ofReal C) ^ (1 / q') * P G ^ (1 / q) := by
  have hf : Measurable fun ω => ENNReal.ofReal ((g ω)⁻¹) :=
    ENNReal.measurable_ofReal.comp hg.inv
  have e1 : ∀ ω, ENNReal.ofReal (c₀ / g ω) =
      ENNReal.ofReal c₀ * ENNReal.ofReal ((g ω)⁻¹) := by
    intro ω
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hc₀]
  simp_rw [e1]
  rw [lintegral_const_mul _ hf, ← lintegral_indicator hG]
  have e2 : G.indicator (fun ω => ENNReal.ofReal ((g ω)⁻¹)) =
      fun ω => ENNReal.ofReal ((g ω)⁻¹) * G.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    ext ω
    by_cases hω : ω ∈ G <;> simp [hω]
  rw [e2, mul_assoc]
  gcongr
  calc ∫⁻ ω, ENNReal.ofReal ((g ω)⁻¹) * G.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal ((g ω)⁻¹) ^ q' ∂P) ^ (1 / q') *
          (∫⁻ ω, (G.indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ q ∂P) ^ (1 / q) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq P hqq hf.aemeasurable
          ((measurable_const.indicator hG).aemeasurable)
    _ ≤ (ENNReal.ofReal C) ^ (1 / q') * P G ^ (1 / q) := by
        have e3 : ∀ ω, (G.indicator (fun _ => (1 : ℝ≥0∞)) ω) ^ q = G.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
          intro ω
          by_cases hω : ω ∈ G
          · simp [hω]
          · simp [hω, ENNReal.zero_rpow_of_pos hqq.symm.pos]
        simp_rw [e3]
        rw [lintegral_indicator_const hG, one_mul]
        gcongr
        exact (one_div_pos.2 hqq.pos).le


/-- **Lemma 2.6** (paper.txt:L715-L762, (2.15)).  On `Ω × ℝ` with `P ⊗ Leb|_{[0,1]}`, for `ε < ε₀` and `z ∈ K`,
`P[E^α_ε(z; h + Xφ)] ≤ ε^{ξ(Q-α) + α²/2 - r_ζ - θ}` with explicit rate `rateZeta`.  Note: this uses the sharper
Weyl comparison `D_h ≤ D_{h+xφ} ≤ e^ξ D_h`, so `G` has no `e^ξ` on its upper end.  Proof: Lemma 2.4 given `h`
on `G`, Hölder with negative moments of `originGap`, and `lemma_2_6_G`. -/
theorem lemma_2_6 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {K : Set ℂ} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (φ : C(ℂ, ℝ)) (hφ0 : ∀ w, 0 ≤ φ w) (hφ1 : ∀ w, φ w ≤ 1) (hφA : ∀ w, ‖w‖ ≤ ρ → φ w = 1)
    (hKρ : ∀ z ∈ K, ρ < ‖z‖) (s : ℝ) {α : ℝ} (hα2 : α ≤ 2) (hα2' : -2 ≤ α) {ζ : ℝ} (hζ : 0 < ζ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
        (P.prod (volume.restrict (Icc (0 : ℝ) 1)))
          {p : Ω × ℝ | addFun (h p.1) (p.2 • φ) ∈ onePointEvent γ Dm s ζ α z ε} ≤
        ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ - θ)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  set g := rateZeta γ ζ - ζ with hgdef
  have hg0 : 0 ≤ g := by
    rw [hgdef]; unfold rateZeta; rw [← hξdef]; have : 0 ≤ 2 * ζ / ξ := by positivity
    have : 0 ≤ ζ ^ 2 / (2 * ξ ^ 2) := by positivity
    linarith
  set η := θ / 4 with hη
  set B := 2 + g + η with hB
  have hB0 : 0 < B := by rw [hB]; have : 0 < η := by positivity
                         linarith
  set t := θ / (4 * B) with ht
  have ht0 : 0 < t := by positivity
  set q := 1 + t with hq
  have hq1 : 1 < q := by rw [hq]; linarith
  set q' := Real.conjExponent q with hq'
  have hqq : q'.HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  have hq'0 : 0 < q' := hqq.pos
  obtain ⟨ε₁, hε₁0, hε₁4, hG⟩ := lemma_2_6_G hγ0 hγ2 hD hK hα2 hα2' hζ (η := η) (by positivity)
  obtain ⟨C, hC0, hCm⟩ := originGap_inv_moment hγ0 hγ2 hD hρ hq'0
  set C₂ : ℝ := 2 / ξ * C ^ (1 / q') with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨min ε₁ ((C₂ + 1) ^ (-(2 / θ))), lt_min hε₁0 (by positivity),
    fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
  have hε1 : ε < 1 := by
    have := lt_of_lt_of_le hεlt (min_le_left _ _); linarith
  have hεε₁ : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεsmall : ε ≤ (C₂ + 1) ^ (-(2 / θ)) := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
  have hgp : IsGFFPlusCont h P := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  set δ := ε ^ (ξ * (Q γ - α) - ζ) with hδ
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  obtain ⟨hEm, -, hint⟩ := lemma_2_4_ae_prod hD hgp hγ0 φ hρ hφ0 hφ1 hφA z (hKρ z hz) s δ
  set G : Set Ω := {ω | Real.exp (-ξ) * ε ^ (ξ * (Q γ - α) + ζ) ≤ supDistBall (Dm (h ω)) z ε ∧
      supDistBall (Dm (h ω)) z ε ≤ ε ^ (ξ * (Q γ - α) - ζ)} with hGdef
  have hSm : Measurable fun ω => supDistBall (Dm (h ω)) z ε :=
    ((measurable_supDistBall z hε).comp hD.measurable).comp hh.1.measurable
  have hGm : MeasurableSet G :=
    (measurableSet_le measurable_const hSm).inter (measurableSet_le hSm measurable_const)
  -- almost-everywhere inclusion
  have hgood : ∀ᵐ ω ∂P, (Dm (h ω)).IsLength ∧ ∀ f : C(ℂ, ℝ), ∀ z w : ℂ,
      weylScale (xiGamma γ) f (Dm (h ω)) z w = ENNReal.ofReal ((Dm (addFun (h ω) f)).1 (z, w)) := by
    filter_upwards [hD.length P h hgp, hD.weyl P h hgp] with ω h1 h2
    exact ⟨h1, h2⟩
  have hq1' : ∀ᵐ p ∂(P.prod ν), (Dm (h p.1)).IsLength ∧ ∀ f : C(ℂ, ℝ), ∀ z w : ℂ,
      weylScale (xiGamma γ) f (Dm (h p.1)) z w = ENNReal.ofReal ((Dm (addFun (h p.1) f)).1 (z, w)) :=
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hgood
  have hq2 : ∀ᵐ p ∂(P.prod ν), p.2 ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := ν)).ae (ae_restrict_mem measurableSet_Icc)
  have hincl : {p : Ω × ℝ | addFun (h p.1) (p.2 • φ) ∈ onePointEvent γ Dm s ζ α z ε} ≤ᵐ[P.prod ν]
      ({p : Ω × ℝ | (Dm (addFun (h p.1) (p.2 • φ))).1 (0, z) ∈ Icc (s - δ) (s + δ)} ∩
        G ×ˢ univ) := by
    filter_upwards [hq1', hq2] with p ⟨hl, hw⟩ hx hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hc := fun u v => weyl_cmp (γ := γ) (Dm := Dm) hl hw hξ.le φ hφ0 hφ1 hx u v
    have hcmp := supDistBall_cmp (z := z) hε (b := ξ) (fun u v => (hc u v).1) (fun u v => (hc u v).2)
    refine ⟨?_, ⟨?_, ?_⟩, mem_univ _⟩
    · show _ ∈ Icc (s - δ) (s + δ)
      rw [mem_Icc]; have := abs_le.1 h1; constructor <;> linarith [this.1, this.2]
    · have := hcmp.2
      have h4 : Real.exp (-ξ) * supDistBall (Dm (addFun (h p.1) (p.2 • φ))) z ε ≤
          supDistBall (Dm (h p.1)) z ε := by
        have := mul_le_mul_of_nonneg_left hcmp.2 (Real.exp_pos (-ξ)).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
      exact le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h4
    · exact hcmp.1.trans h3
  have hstep1 : (P.prod ν) {p : Ω × ℝ | addFun (h p.1) (p.2 • φ) ∈ onePointEvent γ Dm s ζ α z ε} ≤
      ∫⁻ ω in G, ENNReal.ofReal (2 / ξ * δ / originGap (Dm (h ω)) ρ) ∂P :=
    (measure_mono_ae hincl).trans (hint G hGm)
  have hgm : Measurable fun ω => originGap (Dm (h ω)) ρ := by
    unfold originGap
    exact ENNReal.measurable_toReal.comp ((GM.measurable_setDist _ _).comp (hD.measurable.comp hh.1.measurable))
  have hstep2 := lintegral_inv_on_le (P := P) hgm hGm (c₀ := 2 / ξ * δ) (q := q) (q' := q') (C := C)
    (by positivity) hqq (hCm P h hh)
  have hPG := hG P h hh ε hε hεε₁ z hz
  set X := α ^ 2 / 2 - (rateZeta γ ζ - ζ) - η with hX
  have hq0 : 0 < q := by linarith
  -- real inequality
  have hXB : |X| ≤ B := by
    rw [abs_le]
    have : α ^ 2 ≤ 4 := by nlinarith
    constructor <;> nlinarith [sq_nonneg α]
  have hXq : X - θ / 4 ≤ X / q := by
    have e : X / q = X - X * t / q := by rw [hq]; field_simp; ring
    rw [e]
    have h1 : X * t / q ≤ B * t := by
      rw [div_le_iff₀ hq0]
      have : X * t ≤ B * t := mul_le_mul_of_nonneg_right (le_trans (le_abs_self X) hXB) ht0.le
      nlinarith [mul_nonneg hB0.le ht0.le, show 0 ≤ t by exact ht0.le]
    have h2 : B * t = θ / 4 := by rw [ht]; field_simp
    linarith
  have hexp : ξ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ - θ + θ / 2 ≤ ξ * (Q γ - α) - ζ + X / q := by
    have : X - θ / 4 = α ^ 2 / 2 - (rateZeta γ ζ - ζ) - θ / 2 := by rw [hX, hη]; ring
    linarith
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
  have hreal : 2 / ξ * δ * C ^ (1 / q') * (ε ^ ((α ^ 2 / 2 - (rateZeta γ ζ - ζ) - η)) ) ^ (1 / q) ≤
      ε ^ (ξ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ - θ) := by
    have e1 : 2 / ξ * δ * C ^ (1 / q') * (ε ^ X) ^ (1 / q) =
        C₂ * ε ^ (ξ * (Q γ - α) - ζ + X / q) := by
      rw [hδ, hC₂, Real.rpow_add hε, ← Real.rpow_mul hε.le]
      have : X * (1 / q) = X / q := by ring
      rw [this]; ring
    rw [e1]
    set T := ξ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ - θ with hT
    have e2 : ε ^ (ξ * (Q γ - α) - ζ + X / q) ≤ ε ^ (T + θ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hε hε1.le hexp
    calc C₂ * ε ^ (ξ * (Q γ - α) - ζ + X / q) ≤ C₂ * ε ^ (T + θ / 2) :=
          mul_le_mul_of_nonneg_left e2 hC₂0
      _ = (C₂ * ε ^ (θ / 2)) * ε ^ T := by rw [Real.rpow_add hε]; ring
      _ ≤ 1 * ε ^ T := mul_le_mul_of_nonneg_right hεθ (Real.rpow_nonneg hε.le _)
      _ = ε ^ T := one_mul _
  have hfin : (P.prod ν) {p : Ω × ℝ | addFun (h p.1) (p.2 • φ) ∈ onePointEvent γ Dm s ζ α z ε} ≤
      ENNReal.ofReal (ε ^ (ξ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ - θ)) := by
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
  exact hfin

end LQGBallBdyDim

end
