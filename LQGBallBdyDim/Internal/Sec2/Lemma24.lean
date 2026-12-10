import LQGBallBdyDim.Internal.Sec2.Lemma25Prob

/-!
# Lemma 2.4: density bound for `D_{h + x φ}(0, z)`

Gwynne, arXiv:1909.08588, Lemma 2.4 (S1-19, S1-21, S1-22).  With `O = B_ρ(0)` the disc of the S1-19
repair (`ρ < min {1, dist(0, closure V)}`), `φ` a continuous bump `ℂ → [0, 1]` with `φ = 1` on the
closed disc `{|·| ≤ ρ}`, and `z` with `|z| > ρ` (every `z ∈ V` qualifies), almost surely
(one event, simultaneously for all `φ`, `z`, `s`, `δ`):

`Leb {x ∈ [0, 1] : D_{h + x φ}(0, z) ∈ [s - δ, s + δ]} ≤ (2 / ξ) · δ / D_h(0, ∂O)`

(`lemma_2_4_ae`).  With `X` uniform on `[0, 1]` independent of `h`, the left side is
`P[D_{h+Xφ}(0,z) ∈ [s-δ, s+δ] | h]` (Fubini, S1-22; see `lemma_2_4_ae_prod` for the product-space
form).  The proof follows the paper: apply the derivative-free form of Lemma 2.5
(`volume_sublevel_le`) to the round annuli `{r ≤ |·| ≤ ρ}` with `r → 0` (S1-21: `r = 1/n`), using
`D_h(∂B_r, ∂B_ρ) ≥ D_h(0, ∂B_ρ) - sup_{|u| = r} D_h(0, u)` and continuity of `D_h` at `0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem setDist_singleton_eq (D : ContMetric) (a b : ℂ) :
    Blueprint.setDist D {a} {b} = ENNReal.ofReal (D.1 (a, b)) := by
  rw [setDist_eq_iInf_ofReal]; simp

/-- `D_h(0, ∂B_ρ(0))` as a real number. -/
def originGap (D : ContMetric) (ρ : ℝ) : ℝ :=
  (Blueprint.setDist D {0} (Metric.sphere (0 : ℂ) ρ)).toReal

theorem originGap_le_dist (D : ContMetric) {ρ : ℝ} {v : ℂ} (hv : ‖v‖ = ρ) :
    originGap D ρ ≤ D.1 (0, v) := by
  have := annulusGap_le_dist D (c := 0) (r := 0) (ρ := ρ) (u := 0) (v := v) (by simp) (by simpa)
  have h0 : annulusGap D 0 0 ρ = originGap D ρ := by
    unfold annulusGap originGap
    simp
  linarith

theorem originGap_pos (D : ContMetric) {ρ : ℝ} (hρ : 0 < ρ) : 0 < originGap D ρ := by
  have := annulusGap_pos D (c := 0) (r := 0) (ρ := ρ) le_rfl hρ
  simpa [annulusGap, originGap] using this

/-- Near `0`, the boundary gap of a thin annulus is almost the gap of the origin. -/
theorem exists_thin_annulus_gap (D : ContMetric) {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧ ∀ u v : ℂ, ‖u - 0‖ = r → ‖v - 0‖ = ρ →
      originGap D ρ - ε ≤ D.1 (u, v) := by
  have hcont : ContinuousAt (fun u : ℂ => D.1 (0, u)) 0 :=
    (D.1.continuous.comp (Continuous.prodMk continuous_const continuous_id)).continuousAt
  have h0 : D.1 (0, 0) = 0 := D.2.self_eq_zero 0
  obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨min (ρ / 2) (η / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), fun u v hu hv => ?_⟩
  have hu' : ‖u‖ < η := by
    rw [sub_zero] at hu; rw [hu]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h1 : D.1 (0, u) < ε := by
    have := hηε (x := u) (by simpa [dist_zero_right] using hu')
    rw [Real.dist_eq, h0, sub_zero] at this
    exact lt_of_abs_lt this
  have h2 : D.1 (0, v) ≤ D.1 (0, u) + D.1 (u, v) := D.2.triangle 0 u v
  have h3 := originGap_le_dist D (v := v) (by simpa using hv)
  linarith

/-- **Lemma 2.4** (Lebesgue form).  See the module docstring. -/
theorem lemma_2_4_ae {γ : ℝ} {Dm : DistC → ContMetric} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hD : IsStrongLQGMetric γ Dm) (hh : IsGFFPlusCont h P) (hγ : 0 < γ) :
    ∀ᵐ ω ∂P, ∀ (ρ : ℝ) (φ : C(ℂ, ℝ)), 0 < ρ → (∀ w, 0 ≤ φ w) → (∀ w, φ w ≤ 1) →
      (∀ w, ‖w‖ ≤ ρ → φ w = 1) → ∀ z : ℂ, ρ < ‖z‖ → ∀ s δ : ℝ,
      volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
          (Dm (addFun (h ω) (x • φ))).1 (0, z) ∈ Icc (s - δ) (s + δ)} ≤
        ENNReal.ofReal (2 / xiGamma γ * δ / originGap (Dm (h ω)) ρ) := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ
  filter_upwards [hD.weyl P h hh] with ω hw
  intro ρ φ hρ hφ0 hφ1 hφA z hz s δ
  set D := Dm (h ω) with hDdef
  set ξ := xiGamma γ with hξdef
  set c0 := originGap D ρ with hc0
  have hc0pos : 0 < c0 := originGap_pos D hρ
  -- the slab bound for every thin annulus
  have hslab : ∀ κ : ℝ, 0 < κ → κ < c0 →
      volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
          (Dm (addFun (h ω) (x • φ))).1 (0, z) ∈ Icc (s - δ) (s + δ)} ≤
        ENNReal.ofReal (2 * δ / (ξ * κ)) := by
    intro κ hκ0 hκc
    obtain ⟨r, hr0, hrρ, hr⟩ := exists_thin_annulus_gap D hρ (ε := c0 - κ) (by linarith)
    have hbound := volume_sublevel_le (D' := fun f => Dm (addFun (h ω) f)) (D := D) (ξ := ξ)
      (c := 0) (r := r) (ρ := ρ) (φ := φ) (K₁ := {0}) (K₂ := {z}) hw hξ hrρ hφ0
      (fun w h1 h2 => hφA w (by simpa using h2)) (by simpa using hr0.le)
      (by intro w hw'; rw [mem_singleton_iff] at hw'; subst hw'; simpa using hz.le)
      (singleton_nonempty _) (singleton_nonempty _) (κ := κ) hκ0
      (fun u v hu hv => by have := hr u v hu hv; linarith) s δ
    refine le_trans (measure_mono ?_) hbound
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    have : weylThetaR (fun f => Dm (addFun (h ω) f)) φ {0} {z} x =
        (Dm (addFun (h ω) (x • φ))).1 (0, z) := by
      unfold weylThetaR weylTheta
      rw [setDist_singleton_eq, ENNReal.toReal_ofReal (contMetric_nonneg _ _ _)]
    rw [this]; exact hx.2
  -- let κ → c0
  have hlim : Tendsto (fun κ : ℝ => ENNReal.ofReal (2 * δ / (ξ * κ))) (𝓝[<] c0)
      (𝓝 (ENNReal.ofReal (2 * δ / (ξ * c0)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero hξ.ne' hc0pos.ne')).tendsto)
  have key : volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
          (Dm (addFun (h ω) (x • φ))).1 (0, z) ∈ Icc (s - δ) (s + δ)} ≤
        ENNReal.ofReal (2 * δ / (ξ * c0)) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hc0pos] with κ hκ
    exact hslab κ hκ.1 hκ.2
  have heq : 2 / ξ * δ / c0 = 2 * δ / (ξ * c0) := by field_simp
  rw [heq]; exact key


/-! ### The product-space (conditional probability) form, S1-22 -/

theorem ofCont_smul (x : ℝ) (φ : C(ℂ, ℝ)) : ofCont (x • φ) = x • ofCont φ := by
  unfold ofCont
  rw [← Distribution.ofFun_smul]
  rfl

theorem measurable_dist_eval (a b : ℂ) : Measurable (fun d : ContMetric => d.1 (a, b)) := by
  have : Continuous (fun f : C(ℂ × ℂ, ℝ) => f (a, b)) := continuous_eval_const (a, b)
  exact this.measurable.comp measurable_subtype_coe

/-- Joint measurability of `(ω, x) ↦ h(ω) + x φ` (the pairing with a test function `ψ` is
`⟨h ω, ψ⟩ + x ⟨φ, ψ⟩`). -/
theorem measurable_addFun_smul {Ω : Type} [MeasurableSpace Ω] {h : Ω → DistC} (hh : Measurable h)
    (φ : C(ℂ, ℝ)) : Measurable (fun p : Ω × ℝ => addFun (h p.1) (p.2 • φ)) := by
  refine measurable_comap_iff.2 ?_
  refine measurable_pi_iff.2 fun ψ => ?_
  have hev : ∀ ψ' : TestC, Measurable (fun d : DistC => d ψ') := fun ψ' =>
    (measurable_pi_apply ψ').comp (comap_measurable _)
  have h1 : Measurable (fun p : Ω × ℝ => h p.1 ψ) := (hev ψ).comp (hh.comp measurable_fst)
  have h2 : Measurable (fun p : Ω × ℝ => p.2 * (ofCont φ ψ)) :=
    measurable_snd.mul_const _
  convert h1.add h2 using 1
  ext p
  simp [addFun, ofCont_smul]

/-- `X` uniform on `[0, 1]`. -/
instance isProbabilityMeasure_unifIcc : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-- **Lemma 2.4, conditional-probability form** (S1-22).  On `Ω × [0, 1]` with `P ⊗ Leb` (so `X`
is the second coordinate, uniform and independent of `h`), the event
`E = {D_{h + X φ}(0, z) ∈ [s - δ, s + δ]}` is measurable; its conditional probability given `h`
(the `X`-section measure) is a.s. at most `(2/ξ) δ / D_h(0, ∂O)`; consequently
`P⊗Leb(E ∩ {h ∈ B}) ≤ ∫_B (2/ξ) δ / D_h(0, ∂O) dP` for all measurable `B`. -/
theorem lemma_2_4_ae_prod {γ : ℝ} {Dm : DistC → ContMetric} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hD : IsStrongLQGMetric γ Dm) (hh : IsGFFPlusCont h P) (hγ : 0 < γ)
    {ρ : ℝ} (φ : C(ℂ, ℝ)) (hρ : 0 < ρ) (hφ0 : ∀ w, 0 ≤ φ w) (hφ1 : ∀ w, φ w ≤ 1)
    (hφA : ∀ w, ‖w‖ ≤ ρ → φ w = 1) (z : ℂ) (hz : ρ < ‖z‖) (s δ : ℝ) :
    let E : Set (Ω × ℝ) :=
      {p | (Dm (addFun (h p.1) (p.2 • φ))).1 (0, z) ∈ Icc (s - δ) (s + δ)}
    let bound : Ω → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal (2 / xiGamma γ * δ / originGap (Dm (h ω)) ρ)
    MeasurableSet E ∧
      (∀ᵐ ω ∂P, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk ω ⁻¹' E) ≤ bound ω) ∧
      ∀ B : Set Ω, MeasurableSet B →
        (P.prod (volume.restrict (Icc (0 : ℝ) 1))) (E ∩ B ×ˢ univ) ≤ ∫⁻ ω in B, bound ω ∂P := by
  intro E bound
  have hF : Measurable (fun p : Ω × ℝ => (Dm (addFun (h p.1) (p.2 • φ))).1 (0, z)) :=
    (measurable_dist_eval 0 z).comp (hD.measurable.comp (measurable_addFun_smul hh.1 φ))
  have hE : MeasurableSet E := hF measurableSet_Icc
  have hae : ∀ᵐ ω ∂P, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk ω ⁻¹' E) ≤ bound ω := by
    filter_upwards [lemma_2_4_ae hD hh hγ] with ω hω
    have := hω ρ φ hρ hφ0 hφ1 hφA z hz s δ
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine le_trans (le_of_eq ?_) this
    congr 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, E, and_comm]
  refine ⟨hE, hae, fun B hB => ?_⟩
  rw [Measure.prod_apply (hE.inter (hB.prod MeasurableSet.univ))]
  have hsec : ∀ ω, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk ω ⁻¹' (E ∩ B ×ˢ univ)) =
      B.indicator (fun ω => (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk ω ⁻¹' E)) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · simp [hω, Set.preimage_inter, mk_preimage_prod_right]
    · simp [hω]
  simp_rw [hsec]
  rw [lintegral_indicator hB]
  exact lintegral_mono_ae (ae_restrict_of_ae hae)

end LQGBallBdyDim
