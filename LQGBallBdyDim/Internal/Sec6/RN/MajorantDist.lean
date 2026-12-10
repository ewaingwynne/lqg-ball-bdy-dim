import LQGBallBdyDim.Internal.Sec6.RN.Lemma65

/-!
# Continuity of a distribution on `𝓓_K`, `K = closedBall 0 (2/5)`

A distribution `x ∈ 𝒟'(𝔻)` restricted to the test functions supported in `K ⊆ 𝔻` is a continuous
linear functional on the Fréchet space `𝓓_K`, hence bounded by finitely many `C^i` seminorms
(`exists_distribution_bound`).  This is the only place where continuity of `x` is used in the
construction of the Gaussian majorant (`GM1`).
-/

noncomputable section
open Metric Set Filter Topology TopologicalSpace Distributions
open LQGMetric LQGMetric.Blueprint

namespace LQGBallBdyDim

/-- compact `K = closedBall 0 (2/5)` -/
def psiCompact : Compacts ℂ := ⟨closedBall 0 (2 / 5), isCompact_closedBall _ _⟩

theorem psiCompact_sub : (psiCompact : Set ℂ) ⊆ ((ballO 0 1 : Opens ℂ) : Set ℂ) := fun z hz => by
  have : z ∈ closedBall (0 : ℂ) (2 / 5) := hz
  exact closedBall_subset_ball (by norm_num) this

theorem exists_distribution_bound (x : DistOn (ballO 0 1)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (T : TestOn (ballO 0 1)), tsupport (T : ℂ → ℝ) ⊆ closedBall 0 (2 / 5) →
      ∀ B : ℝ, 0 ≤ B → (∀ i ≤ N, ∀ u : ℂ, ‖iteratedFDeriv ℝ i (T : ℂ → ℝ) u‖ ≤ B) → |x T| ≤ C * B := by
  let ι : 𝓓_{psiCompact}(ℂ, ℝ) →L[ℝ] TestOn (ballO 0 1) := TestFunction.ofSupportedInCLM ℝ psiCompact_sub
  let xι : 𝓓_{psiCompact}(ℂ, ℝ) →L[ℝ] ℝ := x.comp ι
  let q : Seminorm ℝ 𝓓_{psiCompact}(ℂ, ℝ) := (normSeminorm ℝ ℝ).comp xι.toLinearMap
  have hq : Continuous q := continuous_norm.comp xι.continuous
  obtain ⟨s, C, hC, hqC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ psiCompact) q hq
  refine ⟨s.sup id, (C : ℝ), C.2, fun T hT B hB hTB => ?_⟩
  let φ : 𝓓_{psiCompact}(ℂ, ℝ) := ⟨T, T.contDiff, fun u hu => by
    have : u ∉ tsupport (T : ℂ → ℝ) := fun h => hu (hT h)
    exact image_eq_zero_of_notMem_tsupport this⟩
  have hφ : ι φ = T := rfl
  have h1 : |x T| = q φ := by
    show |x T| = ‖xι φ‖
    rw [Real.norm_eq_abs]; rfl
  rw [h1]
  refine (hqC φ).trans ?_
  show (C : ℝ) * (s.sup (ContDiffMapSupportedIn.seminorm ℝ ℂ ℝ ⊤ psiCompact)) φ ≤ _
  refine mul_le_mul_of_nonneg_left ?_ C.2
  refine Seminorm.finset_sup_apply_le hB fun i hi => ?_
  rw [ContDiffMapSupportedIn.seminorm_le_iff ℝ hB]
  intro _ u _
  exact hTB i (Finset.le_sup (f := id) hi) u

end LQGBallBdyDim
