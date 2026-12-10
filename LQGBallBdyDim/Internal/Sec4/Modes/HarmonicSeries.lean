import LQGBallBdyDim.Internal.Sec4.HarmPart
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Harmonicity of locally uniformly convergent mode series

If `T k` are holomorphic on an open set `U` and `Σ_k T k` converges normally locally uniformly on `U`, then
`Re Σ_k T k` is harmonic on `U` (`harmonicOnNhd_re_tsum`): a complex-analytic function has harmonic real part
(`AnalyticAt.harmonicAt_re`) and the sum is analytic (Weierstrass).  `harmonicOnNhd_modeSum` transfers this to
`modeSum` (the real series of the `harmBall`, `harmOut`, `harmIn` of `HarmPart.lean`) whenever the real
terms are the real parts of the `T k`.  The Laurent-type terms `laurentTerm` have real part
`(α_k ρ^k + γ_k ρ^{-k}) (C_k cos kφ + S_k sin kφ)` (`re_laurentTerm`), which covers all three harmonic parts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric Set Complex
open InnerProductSpace (HarmonicOnNhd HarmonicAt)

namespace LQGBallBdyDim

theorem harmonicOnNhd_re_tsum {U : Set ℂ} (T : ℕ → ℂ → ℂ) (hT : ∀ k, DifferentiableOn ℂ (T k) U)
    (hloc : ∀ x ∈ U, ∃ ε > 0, ball x ε ⊆ U ∧ ∃ M : ℕ → ℝ, Summable M ∧
      ∀ k, ∀ y ∈ ball x ε, ‖T k y‖ ≤ M k) :
    HarmonicOnNhd (fun u => (∑' k, T k u).re) U := by
  intro x hx
  obtain ⟨ε, hε, hsub, M, hM, hb⟩ := hloc x hx
  have hd : DifferentiableOn ℂ (fun w => ∑' k, T k w) (ball x ε) :=
    Complex.differentiableOn_tsum_of_summable_norm hM (fun k => (hT k).mono hsub) isOpen_ball
      (fun k w hw => hb k w hw)
  have han : AnalyticAt ℂ (fun w => ∑' k, T k w) x :=
    hd.analyticAt (ball_mem_nhds x hε)
  exact han.harmonicAt_re

theorem harmonicOnNhd_modeSum {U : Set ℂ} (hU : IsOpen U) (z : ℂ) (T : ℕ → ℂ → ℂ)
    (hT : ∀ k, DifferentiableOn ℂ (T k) U)
    (hloc : ∀ x ∈ U, ∃ ε > 0, ball x ε ⊆ U ∧ ∃ M : ℕ → ℝ, Summable M ∧
      ∀ k, ∀ y ∈ ball x ε, ‖T k y‖ ≤ M k)
    (w : ℂ → ℕ → ℝ) (C S : ℕ → ℝ)
    (hre : ∀ u ∈ U, ∀ k, (T k u).re =
      w u k * (C k * Real.cos (k * Complex.arg (u - z)) + S k * Real.sin (k * Complex.arg (u - z)))) :
    HarmonicOnNhd (fun u => modeSum (w u) (Complex.arg (u - z)) C S) U := by
  intro x hx
  have h0 := harmonicOnNhd_re_tsum T hT hloc x hx
  have heq : (fun u => modeSum (w u) (Complex.arg (u - z)) C S) =ᶠ[𝓝 x] fun u => (∑' k, T k u).re := by
    filter_upwards [hU.mem_nhds hx] with u hu
    obtain ⟨ε, hε, -, M, hM, hb⟩ := hloc u hu
    have hs : Summable fun k => T k u := Summable.of_norm_bounded hM (fun k => hb k u (mem_ball_self hε))
    have hsre := Complex.hasSum_re hs.hasSum
    unfold modeSum
    have := hsre.tendsto_sum_nat
    simp only [hre u hu] at this
    exact this.limUnder_eq
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).2 h0

end LQGBallBdyDim
