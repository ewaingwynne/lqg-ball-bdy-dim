import LQGBallBdyDim.Internal.Sec5.Basic

/-!
# Lemma 5.8: the function `θ(x) = D_{h + xφ_{z,m}}(0, B_{ε_n}(z))`

Gwynne, arXiv:1909.08588, Lemma 5.8 (`source/paper.txt` L2342-L2358), audit S3-05.

Deterministic form (at a field `f` satisfying Weyl scaling, `WeylScalingAt p f`): for `z` with `|z| > 1/4`
and `1 ≤ m ≤ n`, the function `θ(x) = distOB p (f + x φ_{z,m}) z n` is strictly increasing and locally
Lipschitz, satisfies `θ(y) ≤ e^{ξ (y - x)} θ(x)`, `θ(y) - θ(x) ≥ (e^{ξ y} - e^{ξ x}) D_f(∂B_{2ε_m}(z), ∂B_{3ε_m}(z))`
and `θ'(x) ≥ ξ e^{ξ x} D_f(∂B_{2ε_m}(z), ∂B_{3ε_m}(z))` for a.e. `x` (the paper's (5.13), from Lemma 2.5).
On `E^m(z)` (condition 4 of `E_{z,m}`) the annulus distance is `≥ A⁻¹ ε_m^{ξQ} e^{ξ h_{ε_m}(z)}`: (5.12).
An a.s. version (`lemma_5_8_ae`) follows from `ae_weylAt`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar} {μ : Measure DistC} {c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))}

/-- `θ_{z,m}^{n}(x) = D_{f + xφ_{z,m}}(0, B_{ε_n}(z))` (5.11) -/
def thetaZ (p : EvPar) (f : DistC) (z : ℂ) (m n : ℕ) (x : ℝ) : ℝ :=
  distOB p (shiftBy f (phiZJ z m) x) z n

theorem thetaZ_eq_weylThetaR (p : EvPar) (f : DistC) (z : ℂ) (m n : ℕ) :
    thetaZ p f z m n = weylThetaR (fun g => p.D (addFun f g)) (testCont (phiZJ z m))
      (Metric.ball z (epsJ n)) {0} := by
  funext x
  unfold thetaZ distOB weylThetaR weylTheta shiftBy
  rw [setDist_comm_pair]

theorem thetaZ_zero (p : EvPar) (f : DistC) (z : ℂ) (m n : ℕ) : thetaZ p f z m n 0 = distOB p f z n := by
  simp [thetaZ, shiftBy_zero]

theorem phiZJ_nonneg (z : ℂ) (j : ℕ) (u : ℂ) : 0 ≤ phiZJ z j u := by
  rw [phiZJ_apply]; exact bumpPhi42_nonneg _

theorem phiZJ_le_one (z : ℂ) (j : ℕ) (u : ℂ) : phiZJ z j u ≤ 1 := by
  rw [phiZJ_apply]; exact bumpPhi42_le_one _

theorem epsJ_le_eps1 {m : ℕ} (hm : 1 ≤ m) : epsJ m ≤ epsJ 1 := epsJ_strictAnti.antitone hm

theorem three_epsJ_lt_quarter {m : ℕ} (hm : 1 ≤ m) : 3 * epsJ m < 1 / 4 := by
  have h1 := epsJ_le_eps1 hm
  have h2 := epsJ_succ_mul_le 0
  rw [epsJ_zero] at h2
  have := epsJ_pos 1
  linarith

/-- **Lemma 5.8, deterministic form** (Lemma 2.5 applied to `K₁ = B_{ε_n}(z)`, `K₂ = {0}`, `A = A_{2ε_m,3ε_m}(z)`). -/
theorem lemma_5_8_det {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    let θ := thetaZ p f z m n
    let gap := annulusGap (p.D f) z (2 * epsJ m) (3 * epsJ m)
    0 < gap ∧ StrictMono θ ∧ LocallyLipschitz θ ∧
      (∀ x y : ℝ, x ≤ y → θ y ≤ Real.exp (xiGamma p.γ * (y - x)) * θ x) ∧
      (∀ x y : ℝ, x ≤ y → (Real.exp (xiGamma p.γ * y) - Real.exp (xiGamma p.γ * x)) * gap ≤ θ y - θ x) ∧
      ∀ᵐ x : ℝ, DifferentiableAt ℝ θ x ∧ xiGamma p.γ * Real.exp (xiGamma p.γ * x) * gap ≤ deriv θ x := by
  intro θ gap
  have hεm := epsJ_pos m
  have hεn := epsJ_pos n
  have hnm : epsJ n ≤ epsJ m := epsJ_strictAnti.antitone hmn
  have hrρ : 2 * epsJ m < 3 * epsJ m := by linarith
  have hφ0 : ∀ w, 0 ≤ (testCont (phiZJ z m)) w := fun w => phiZJ_nonneg z m w
  have hφ1 : ∀ w, (testCont (phiZJ z m)) w ≤ 1 := fun w => phiZJ_le_one z m w
  have hφA : ∀ w, 2 * epsJ m ≤ ‖w - z‖ → ‖w - z‖ ≤ 3 * epsJ m → (testCont (phiZJ z m)) w = 1 :=
    fun w h1 h2 => phiZJ_eq_one h1 h2
  have hK₁ : ∀ u ∈ Metric.ball z (epsJ n), ‖u - z‖ ≤ 2 * epsJ m := fun u hu => by
    have := mem_ball_iff_norm.1 hu; linarith
  have hK₂ : ∀ w ∈ ({0} : Set ℂ), 3 * epsJ m ≤ ‖w - z‖ := fun w hw => by
    rw [mem_singleton_iff.1 hw, zero_sub, norm_neg]; linarith [three_epsJ_lt_quarter hm]
  have h₁ : (Metric.ball z (epsJ n)).Nonempty := ⟨z, mem_ball_self hεn⟩
  have h₂ : ({0} : Set ℂ).Nonempty := singleton_nonempty 0
  have hθ : θ = weylThetaR (fun g => p.D (addFun f g)) (testCont (phiZJ z m)) (Metric.ball z (epsJ n)) {0} :=
    thetaZ_eq_weylThetaR p f z m n
  have hr : 0 ≤ 2 * epsJ m := by linarith
  refine ⟨annulusGap_pos _ hr hrρ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ]; exact weylThetaR_strictMono hW hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂
  · rw [hθ]; exact weylThetaR_locallyLipschitz hW hξ.le hrρ hφ0 hφ1 hφA hK₁ hK₂ h₁ h₂
  · intro x y hxy
    rw [hθ]; exact weylThetaR_le_mul hW hξ.le hφ1 h₁ h₂ hxy
  · intro x y hxy
    rw [hθ]; exact weylThetaR_sub_ge hW hξ.le hrρ hφ0 hφA hK₁ hK₂ h₁ h₂ hxy
  · rw [hθ]; exact weylThetaR_ae_deriv_ge hW hξ.le hrρ hφ0 hφA hK₁ hK₂ h₁ h₂

/-- condition 4 gives a lower bound on the annulus gap -/
theorem le_annulusGap_of_cond4 {f : DistC} {z : ℂ} {m : ℕ} (hf : f ∈ cond4 p z m) :
    p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg f (epsJ m) z) ≤
      annulusGap (p.D f) z (2 * epsJ m) (3 * epsJ m) := by
  have hfin : Blueprint.setDist (p.D f) (sphere z (2 * epsJ m)) (sphere z (3 * epsJ m)) ≠ ⊤ := by
    have hε := epsJ_pos m
    obtain ⟨u, hu⟩ : (sphere z (2 * epsJ m)).Nonempty := NormedSpace.sphere_nonempty.2 (by linarith)
    obtain ⟨v, hv⟩ : (sphere z (3 * epsJ m)).Nonempty := NormedSpace.sphere_nonempty.2 (by linarith)
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((p.D f).1 (u, v))) ENNReal.ofReal_ne_top ?_
    rw [setDist_eq_iInf_ofReal]
    exact (iInf₂_le u hu).trans (iInf₂_le v hv)
  have h := hf
  simp only [cond4, mem_ofPred_eq] at h
  unfold annulusGap
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h

/-- **Lemma 5.8, (5.12), deterministic form on `E^m(z)`**: `θ'(x) ≥ ξ A⁻¹ ε_m^{ξQ} e^{ξ x} e^{ξ h_{ε_m}(z)}`
for a.e. `x` (the implicit constant is `ξ / A`, independent of `K`). -/
theorem lemma_5_8_deriv {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h4 : f ∈ cond4 p z m) :
    StrictMono (thetaZ p f z m n) ∧ LocallyLipschitz (thetaZ p f z m n) ∧
    ∀ᵐ x : ℝ, DifferentiableAt ℝ (thetaZ p f z m n) x ∧
      xiGamma p.γ * Real.exp (xiGamma p.γ * x) *
        (p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg f (epsJ m) z)) ≤
        deriv (thetaZ p f z m n) x := by
  obtain ⟨_, h1, h2, _, _, h3⟩ := lemma_5_8_det hW hξ hz hm hmn
  refine ⟨h1, h2, ?_⟩
  filter_upwards [h3] with x ⟨hd, hx⟩
  refine ⟨hd, le_trans ?_ hx⟩
  gcongr
  exact le_annulusGap_of_cond4 h4

/-- **Lemma 5.8 (a.s. form)**: for a strong LQG metric and a whole-plane GFF, almost surely, for every
`n ≥ m ≥ 1` the function `θ` is strictly increasing and locally Lipschitz, and the (5.12) bound holds
on `E^m(z)` (with condition 4 of `E_{z,m}`). -/
theorem lemma_5_8_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hD : IsStrongLQGMetric p.γ p.D) (hh : IsGFFPlusCont h P) (hγ : 0 < p.γ) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) :
    ∀ᵐ ω ∂P, ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      StrictMono (thetaZ p (h ω) z m n) ∧ LocallyLipschitz (thetaZ p (h ω) z m n) ∧
      (h ω ∈ cond4 p z m → ∀ᵐ x : ℝ, DifferentiableAt ℝ (thetaZ p (h ω) z m n) x ∧
        xiGamma p.γ * Real.exp (xiGamma p.γ * x) *
          (p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg (h ω) (epsJ m) z)) ≤
          deriv (thetaZ p (h ω) z m n) x) := by
  have hξ : 0 < xiGamma p.γ := DG.xiGamma_pos hγ
  filter_upwards [ae_weylAt hD P hh p rfl rfl] with ω hW m n hm hmn
  obtain ⟨_, h1, h2, _, _, h3⟩ := lemma_5_8_det hW hξ hz hm hmn
  refine ⟨h1, h2, fun h4 => ?_⟩
  exact (lemma_5_8_deriv hW hξ hz hm hmn h4).2.2

end LQGBallBdyDim
