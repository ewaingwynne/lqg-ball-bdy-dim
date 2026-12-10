import LQGBallBdyDim.Internal.Sec6.Sec64.Cond89Prob
import LQGBallBdyDim.Internal.Sec6.Sec64.Transport
import LQGBallBdyDim.Internal.Sec4.Lemma43Metric
import LQGBallBdyDim.Internal.Sec4.Lemma43Circle
import LQGMetric.Papers.GM.S5.Prop43bL53
import LQGMetric.Papers.GM.S5.Prop43bTrans
import LQGMetric.Papers.GM.S5.Prop43bInv

/-!
# §6.4: uniform lower bounds for conditions 4, 5 and the circle-average conditions of `E^{in}`, `E^{out}`

Gwynne, arXiv:1909.08588, proofs of Lemmas 6.10, 6.11.

* `ae_cond4_iff`: a.s. `h ∈ cond4 p z j` iff `h(ε_j·+z) - h_{ε_j}(z) ∈ cond4Unit` (Axioms III, IV).
  `prob_cond4_compl_le`: `P[cond4ᶜ] ≤ δ` for `A ≥ A₀(δ)` uniformly (the unit distance `D_g(∂B_2, ∂B_3)` is positive).
* `cond5_iff_unit`: `(f, φ_{z,j})_∇ = (f(ε_j·+z) - f_{ε_j}(z), φ)_∇` exactly (Dirichlet energy is conformally
  invariant); `prob_cond5_compl_le`.
* `prob_EinB_compl_le`, `prob_EoutB_compl_le`: the circle-average increments (through `psiRad`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-! ### Condition 4 -/

/-- the unit event of condition 4: `D_g(∂B_2, ∂B_3) ≥ A⁻¹` -/
def cond4Unit (Dm : DistC → ContMetric) (A : ℝ) : Set DistC :=
  {g | ENNReal.ofReal A⁻¹ ≤ Blueprint.setDist (Dm g) (sphere (0 : ℂ) 2) (sphere 0 3)}

theorem ae_cond4_iff {γ : ℝ} (p : EvPar) (hD : IsStrongLQGMetric γ p.D) (hpγ : p.γ = γ) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    ∀ᵐ ω ∂P, (h ω ∈ cond4 p z j ↔ rescaledField (epsJ j) z (h ω) ∈ cond4Unit p.D p.A) := by
  have hε := epsJ_pos j
  filter_upwards [ae_dist_affine hD hh hε z] with ω ⟨hco, hsc⟩
  set ε := epsJ j with hεdef
  set e := Real.exp (xiGamma γ * (Q γ * Real.log ε + circleAvg (h ω) ε z)) with he
  have hepos : 0 < e := Real.exp_pos _
  set ψ := affEquiv ε hε z with hψ
  have h3 : sphere z (2 * ε) = ψ '' sphere (0 : ℂ) 2 := by
    rw [hψ, affEquiv_image_sphere]; congr 1; ring
  have h4 : sphere z (3 * ε) = ψ '' sphere (0 : ℂ) 3 := by
    rw [hψ, affEquiv_image_sphere]; congr 1; ring
  have key := ofReal_le_setDist_iff_of_scale (Dh := p.D (rescaledField ε z (h ω)))
    (Dg := p.D (addConst (affineComp ε z (h ω)) (Q γ * Real.log ε))) hepos hsc
    (sphere (0 : ℂ) 2) (sphere (0 : ℂ) 3) p.A⁻¹
  have hval : p.A⁻¹ * ε ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg (h ω) ε z) = e * p.A⁻¹ := by
    rw [hpγ, Real.rpow_def_of_pos hε, he]
    have : Real.exp (xiGamma γ * (Q γ * Real.log ε + circleAvg (h ω) ε z)) =
        Real.exp (Real.log ε * (xiGamma γ * Q γ)) * Real.exp (xiGamma γ * circleAvg (h ω) ε z) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  show ENNReal.ofReal (p.A⁻¹ * ε ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg (h ω) ε z)) ≤
      Blueprint.setDist (p.D (h ω)) (sphere z (2 * ε)) (sphere z (3 * ε)) ↔ _
  rw [hval, h3, h4, setDist_image_eq ψ hco]
  exact key

theorem prob_cond4_compl_le {γ : ℝ} {Dm : DistC → ContMetric} (hD : IsStrongLQGMetric γ Dm)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (p : EvPar), p.D = Dm → p.γ = γ → A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' cond4 p z j)ᶜ ≤ δ := by
  set X : DistC → ℝ≥0∞ := fun g => (Blueprint.setDist (Dm g) (sphere (0 : ℂ) 2) (sphere 0 3))⁻¹ with hX
  have hXm : Measurable X :=
    ((GM.measurable_setDist _ _).comp hD.measurable).inv
  have hXfin : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC},
      IsWholePlaneGFF h P → ∀ᵐ ω ∂P, X (h ω) < ∞ := fun P _ _ _ =>
    Filter.Eventually.of_forall fun ω => ENNReal.inv_lt_top.2 (GM.setDist_spheres_pos _ 0 (by norm_num) (by norm_num))
  obtain ⟨t, ht⟩ := exists_rescaled_tail_le hXm (fun {Ω} _ P _ {h} hh => hXfin P hh) hδ
  refine ⟨max t 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun p hpD hpγ hA Ω _ P _ h hh z j => ?_⟩
  have hDp : IsStrongLQGMetric p.γ p.D := by rw [hpD, hpγ]; exact hD
  have hε := epsJ_pos j
  have hApos : 0 < p.A := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hA
  refine le_trans (measure_mono_ae ?_) (ht P hh z hε)
  filter_upwards [ae_cond4_iff p hDp rfl hh z j] with ω hω hω'
  show ENNReal.ofReal t < X (rescaledField (epsJ j) z (h ω))
  have hn : rescaledField (epsJ j) z (h ω) ∉ cond4Unit p.D p.A := fun hm => hω'  (hω.2 hm)
  have hlt : Blueprint.setDist (p.D (rescaledField (epsJ j) z (h ω))) (sphere (0 : ℂ) 2) (sphere 0 3) <
      ENNReal.ofReal p.A⁻¹ := not_le.1 hn
  have hpos := GM.setDist_spheres_pos (p.D (rescaledField (epsJ j) z (h ω))) 0 (ρ := 2) (R := 3)
    (by norm_num) (by norm_num)
  show ENNReal.ofReal t < (Blueprint.setDist (Dm (rescaledField (epsJ j) z (h ω))) (sphere (0 : ℂ) 2) (sphere 0 3))⁻¹
  rw [← hpD]
  calc ENNReal.ofReal t ≤ ENNReal.ofReal p.A := ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hA)
    _ = (ENNReal.ofReal p.A⁻¹)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos hApos, inv_inv]
    _ < _ := ENNReal.inv_lt_inv.2 hlt

/-! ### Condition 5: exact conformal invariance of the Dirichlet pairing -/

theorem testAffinePull_eq_trans {a : ℝ} (ha : a ≠ 0) (z : ℂ) (φ : TestC) :
    testAffinePull a z φ = GM.transTest z (testAffinePull a 0 φ) := by
  ext y
  rw [GM.transTest_apply, testAffinePull_apply a z ha, testAffinePull_apply a 0 ha, sub_zero]

theorem testAffinePull_cmTest_at {a : ℝ} (ha : a ≠ 0) (z : ℂ) (φ : TestC) :
    testAffinePull a z (cmTest φ) = (a ^ 2) • cmTest (testAffinePull a z φ) := by
  rw [testAffinePull_eq_trans ha z (cmTest φ), testAffinePull_eq_trans ha z φ, GM.cmTest_transTest,
    LM.testAffinePull_cmTest ha]
  ext y
  simp [GM.transTest_apply]

/-- `(f, φ_{z,j})_∇ = (f(ε_j·+z) - f_{ε_j}(z), φ)_∇` -/
theorem dirInner_phiZJ (f : DistC) (z : ℂ) (j : ℕ) :
    GM.dirInner f (phiZJ z j) = GM.dirInner (rescaledField (epsJ j) z f) bumpPhi42 := by
  have hε := epsJ_pos j
  unfold rescaledField
  rw [GM.dirInner_addConst]
  show f (cmTest (phiZJ z j)) = affineComp (epsJ j) z f (cmTest bumpPhi42)
  rw [GFFInv.affineComp_apply, testAffinePull_cmTest_at hε.ne', map_smul, smul_eq_mul]
  unfold phiZJ
  field_simp

theorem prob_cond5_compl_le {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' cond5 p.withK z j)ᶜ ≤ δ := by
  set X : DistC → ℝ≥0∞ := fun g => ENNReal.ofReal |GM.dirInner g bumpPhi42| with hX
  have hXm : Measurable X :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_evalDist _))
  obtain ⟨t, ht⟩ := exists_rescaled_tail_le hXm
    (fun {Ω} _ P _ {h} hh => Filter.Eventually.of_forall fun ω => ENNReal.ofReal_lt_top) hδ
  refine ⟨max t 0, le_max_right _ _, fun p hp Ω _ P _ h hh z j => ?_⟩
  have hε := epsJ_pos j
  refine le_trans (measure_mono ?_) (ht P hh z hε)
  intro ω hω
  show ENNReal.ofReal t < X (rescaledField (epsJ j) z (h ω))
  have hn : ¬ |GM.dirInner (h ω) (phiZJ z j)| ≤ p.withK.kA j := hω
  rw [EvPar.withK_kA, not_le] at hn
  rw [dirInner_phiZJ] at hn
  have hA0 : 0 ≤ p.A := (le_max_right _ _).trans hp
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hp))
    ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hA0 hn)).2 hn)

/-! ### Circle-average increments (items `b` of `E^{in}`, `E^{out}`) -/

theorem prob_EinB_compl_le {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' EinB p z j)ᶜ ≤ δ := by
  obtain ⟨t, ht⟩ := exists_psi_tail hδ
  refine ⟨max t 0, le_max_right _ _, fun p hp Ω _ P _ h hh z j => ?_⟩
  have hε := epsJ_pos j
  refine le_trans (measure_mono_ae ?_) (ht P hh z hε)
  filter_upwards [ae_abs_circleAvg_sub_le_psiRad hh z hε (countable_ratRadii (epsJ j) (6 * epsJ j))] with ω hω hω'
  by_contra hnot
  apply hω'
  intro r hr
  have h1 := hω r hr (by linarith [hr.1]) hr.2.1
  rw [not_lt] at hnot
  exact ofReal_le_of_le_ofReal ((le_max_right _ _).trans hp)
    ((h1.trans hnot).trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hp)))

theorem prob_EoutB_compl_le {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (p : EvPar), A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' EoutB p z j)ᶜ ≤ δ := by
  obtain ⟨t, ht⟩ := exists_psi_tail hδ
  refine ⟨max t 0, le_max_right _ _, fun p hp Ω _ P _ h hh z j => ?_⟩
  have hε := epsJ_pos (j - 1)
  refine le_trans (measure_mono_ae ?_) (ht P hh z hε)
  filter_upwards [abs_circleAvg_third_le hh z hε] with ω hω hω'
  by_contra hnot
  apply hω'
  rw [not_lt] at hnot
  exact ofReal_le_of_le_ofReal ((le_max_right _ _).trans hp)
    ((hω.trans hnot).trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans hp)))

end LQGBallBdyDim
