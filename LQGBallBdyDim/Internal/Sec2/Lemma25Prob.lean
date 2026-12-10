import LQGBallBdyDim.Internal.Sec2.Lemma25Det
import LQGMetric.Papers.DG.XiQBound

/-!
# Lemma 2.5 (probabilistic form)

Gwynne, arXiv:1909.08588, Lemma 2.5.  For a strong `γ`-LQG metric `D` and `h` a whole-plane GFF plus
a continuous function (`IsGFFPlusCont`, which contains the normalized whole-plane GFF), almost surely,
**simultaneously for every** round annulus `A = {r ≤ |· - c| ≤ ρ}` (`r < ρ`), every continuous
`φ : ℂ → [0, 1]` with `φ = 1` on `A` and all nonempty sets `K₁ ⊆ {|· - c| ≤ r}`,
`K₂ ⊆ {|· - c| ≥ ρ}` (in particular `K₁` in the bounded and `K₂` in the unbounded component of
`ℂ ∖ A`; compactness is not used), the function
`θ_ω(x) = D_{h + x φ}(K₁, K₂)` (`weylThetaR`, with `D_{h+f} := D (addFun (h ω) f)`) is strictly
increasing, locally Lipschitz, satisfies `θ(y) ≤ e^{ξ(y-x)} θ(x)`, and
`θ'(x) ≥ ξ e^{ξ x} D_h(∂_in A, ∂_out A)` for Lebesgue-a.e. `x` (also for `x < 0`).

The a.s. event is the Weyl-scaling event of Axiom III (`IsStrongLQGMetric.weyl`), which is
simultaneous in `f` (S1-17, S1-20).  The proof is the deterministic `Lemma25Det` at `ω`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {γ : ℝ} {Dm : DistC → ContMetric} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

/-- **Lemma 2.5** (probabilistic form), see the module docstring.  The conclusion is the conjunction
of: strict monotonicity, local Lipschitz continuity, `θ(y) ≤ e^{ξ(y-x)} θ(x)`, the difference
inequality (2.12) in terms of `D_h(∂_in A, ∂_out A)` (`annulusGap`), the positivity of this gap,
and the a.e. derivative bound (2.10). -/
theorem lemma_2_5_ae (hD : IsStrongLQGMetric γ Dm) (hh : IsGFFPlusCont h P) (hγ : 0 < γ) :
    ∀ᵐ ω ∂P, ∀ (c : ℂ) (r ρ : ℝ) (φ : C(ℂ, ℝ)) (K₁ K₂ : Set ℂ), r < ρ → (∀ w, 0 ≤ φ w) →
      (∀ w, φ w ≤ 1) → (∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1) →
      (∀ z ∈ K₁, ‖z - c‖ ≤ r) → (∀ w ∈ K₂, ρ ≤ ‖w - c‖) → K₁.Nonempty → K₂.Nonempty →
      let θ := weylThetaR (fun f => Dm (addFun (h ω) f)) φ K₁ K₂
      0 < annulusGap (Dm (h ω)) c r ρ ∧
      StrictMono θ ∧ LocallyLipschitz θ ∧
      (∀ x y : ℝ, x ≤ y → θ y ≤ Real.exp (xiGamma γ * (y - x)) * θ x) ∧
      (∀ x y : ℝ, x ≤ y → (Real.exp (xiGamma γ * y) - Real.exp (xiGamma γ * x)) *
          annulusGap (Dm (h ω)) c r ρ ≤ θ y - θ x) ∧
      ∀ᵐ x : ℝ, DifferentiableAt ℝ θ x ∧
        xiGamma γ * Real.exp (xiGamma γ * x) * annulusGap (Dm (h ω)) c r ρ ≤ deriv θ x := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ
  filter_upwards [hD.weyl P h hh] with ω hw
  intro c r ρ φ K₁ K₂ hrρ hφ0 hφ1 hφA hK₁ hK₂ h₁ h₂
  have hr : 0 ≤ r := by
    obtain ⟨z, hz⟩ := h₁; exact (norm_nonneg _).trans (hK₁ z hz)
  refine ⟨annulusGap_pos _ hr hrρ, weylThetaR_strictMono hw hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂,
    weylThetaR_locallyLipschitz hw hξ.le hrρ hφ0 hφ1 hφA hK₁ hK₂ h₁ h₂,
    fun x y hxy => weylThetaR_le_mul hw hξ.le hφ1 h₁ h₂ hxy,
    fun x y hxy => weylThetaR_sub_ge hw hξ.le hrρ hφ0 hφA hK₁ hK₂ h₁ h₂ hxy,
    weylThetaR_ae_deriv_ge hw hξ.le hrρ hφ0 hφA hK₁ hK₂ h₁ h₂⟩

end LQGBallBdyDim
