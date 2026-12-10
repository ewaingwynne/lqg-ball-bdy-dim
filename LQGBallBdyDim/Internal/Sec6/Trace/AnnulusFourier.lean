import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusLaurent
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Uniqueness of the circle modes of a continuous function

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1272-L1290).  Deterministic input for the identification
of the Markov harmonic part on an annulus: two continuous functions on a circle `‖u‖ = r` with the same
circle modes `circInt · r i` (all `i`) agree on the circle (`eq_on_circle_of_circInt_eq`).  Proof: Parseval
(`hasSum_sq_fourierCoeffOn`) for the difference.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology Complex
open scoped Real

noncomputable section
namespace LQGBallBdyDim
namespace Trace

theorem integral_real_exp_neg {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) :
    ∫ θ in (0:ℝ)..2 * π, (φ θ : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      ((∫ θ in (0:ℝ)..2 * π, Real.cos (k * θ) * φ θ : ℝ) : ℂ) -
        I * ((∫ θ in (0:ℝ)..2 * π, Real.sin (k * θ) * φ θ : ℝ) : ℂ) := by
  have e : ∀ θ : ℝ, (φ θ : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      ((Real.cos (k * θ) * φ θ : ℝ) : ℂ) - I * ((Real.sin (k * θ) * φ θ : ℝ) : ℂ) := by
    intro θ
    have h1 : -(((k * θ : ℝ) : ℂ) * I) = (((-(k * θ) : ℝ)) : ℂ) * I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc1 : Continuous fun θ : ℝ => Real.cos (k * θ) * φ θ :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos (k * θ)).mul hφ
  have hc2 : Continuous fun θ : ℝ => Real.sin (k * θ) * φ θ :=
    (by fun_prop : Continuous fun θ : ℝ => Real.sin (k * θ)).mul hφ
  have i1 : IntervalIntegrable (fun θ : ℝ => ((Real.cos (k * θ) * φ θ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => I * ((Real.sin (k * θ) * φ θ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

theorem integral_real_exp_pos {φ : ℝ → ℝ} (hφ : Continuous φ) (k : ℕ) :
    ∫ θ in (0:ℝ)..2 * π, (φ θ : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * I) =
      ((∫ θ in (0:ℝ)..2 * π, Real.cos (k * θ) * φ θ : ℝ) : ℂ) +
        I * ((∫ θ in (0:ℝ)..2 * π, Real.sin (k * θ) * φ θ : ℝ) : ℂ) := by
  have e : ∀ θ : ℝ, (φ θ : ℂ) * Complex.exp (((k * θ : ℝ) : ℂ) * I) =
      ((Real.cos (k * θ) * φ θ : ℝ) : ℂ) + I * ((Real.sin (k * θ) * φ θ : ℝ) : ℂ) := by
    intro θ
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hc1 : Continuous fun θ : ℝ => Real.cos (k * θ) * φ θ :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos (k * θ)).mul hφ
  have hc2 : Continuous fun θ : ℝ => Real.sin (k * θ) * φ θ :=
    (by fun_prop : Continuous fun θ : ℝ => Real.sin (k * θ)).mul hφ
  have i1 : IntervalIntegrable (fun θ : ℝ => ((Real.cos (k * θ) * φ θ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => I * ((Real.sin (k * θ) * φ θ : ℝ) : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

/-- a continuous function on `[0, 2π]` all of whose real Fourier coefficients vanish is zero on `(0, 2π]` -/
theorem eq_zero_of_integral_trW {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h0 : ∀ i : ℕ × Bool, ∫ θ in (0:ℝ)..2 * π, trW i θ * φ θ = 0) {θ : ℝ} (hθ : θ ∈ Ioc 0 (2 * π)) :
    φ θ = 0 := by
  have hab : (0:ℝ) < 2 * π := by positivity
  have hcos : ∀ k : ℕ, ∫ θ in (0:ℝ)..2 * π, Real.cos (k * θ) * φ θ = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simpa [trW] using h0 (0, true)
    · simpa [trW, hk, modeW] using h0 (k, true)
  have hsin : ∀ k : ℕ, ∫ θ in (0:ℝ)..2 * π, Real.sin (k * θ) * φ θ = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · simpa [trW, hk, modeW] using h0 (k, false)
  set ψ : ℝ → ℂ := fun θ => (φ θ : ℂ) with hψ
  have hψc : Continuous ψ := Complex.continuous_ofReal.comp hφ
  have hcoef : ∀ n : ℤ, fourierCoeffOn hab ψ n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have e : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * π - 0)) • ψ x =
        (φ x : ℂ) * Complex.exp (-(((n * x : ℝ) : ℂ) * I)) := by
      intro x
      rw [fourier_coe_apply, smul_eq_mul, mul_comm]
      simp only [hψ]
      congr 2
      push_cast
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring
    simp_rw [e]
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have := integral_real_exp_neg hφ k
      simp only [Int.cast_natCast] at *
      rw [this, hcos k, hsin k]; simp
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨n.natAbs, by omega⟩
      have := integral_real_exp_pos hφ k
      have e2 : ∀ x : ℝ, (φ x : ℂ) * Complex.exp (-(((n * x : ℝ) : ℂ) * I)) =
          (φ x : ℂ) * Complex.exp (((k * x : ℝ) : ℂ) * I) := by
        intro x; rw [hk]; push_cast; ring_nf
      simp_rw [e2]
      rw [this, hcos k, hsin k]; simp
  have hL2 : MemLp ψ 2 (volume.restrict (Ioc 0 (2 * π))) := by
    rw [memLp_two_iff_integrable_sq_norm hψc.aestronglyMeasurable]
    exact (hψc.norm.pow 2).integrableOn_Ioc
  have hs := hasSum_sq_fourierCoeffOn hab hL2
  simp only [hcoef, norm_zero] at hs
  have h2 : ∫ x in (0:ℝ)..2 * π, ‖ψ x‖ ^ 2 = 0 := by
    have hz : HasSum (fun _ : ℤ => ((0:ℝ) ^ 2)) 0 := by simp
    have := hs.unique hz
    simp only [sub_zero, smul_eq_mul, mul_eq_zero, inv_eq_zero] at this
    rcases this with h | h
    · exact absurd h (by simp [Real.pi_ne_zero])
    · exact h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * π))] fun x => ‖ψ x‖ ^ 2 :=
    Filter.Eventually.of_forall fun x => by positivity
  have hint : IntervalIntegrable (fun x => ‖ψ x‖ ^ 2) volume 0 (2 * π) :=
    (hψc.norm.pow 2).intervalIntegrable _ _
  have h3 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hnn hint).1 h2
  have h4 := Measure.eqOn_Ioc_of_ae_eq (μ := volume) h3 (hψc.norm.pow 2).continuousOn continuousOn_const hθ
  simp only [hψ, Pi.zero_apply, Complex.norm_real] at h4
  have : ‖φ θ‖ ^ 2 = 0 := by simpa using h4
  simpa using this

/-- two continuous functions on the circle `‖u‖ = r` with the same circle modes agree on it -/
theorem eq_on_circle_of_circInt_eq {f1 f2 : ℂ → ℝ} {r : ℝ}
    (hc1 : Continuous fun θ : ℝ => f1 (circleMap 0 r θ)) (hc2 : Continuous fun θ : ℝ => f2 (circleMap 0 r θ))
    (h : ∀ i : ℕ × Bool, circInt f1 r i = circInt f2 r i) {u : ℂ} (hu : ‖u‖ = r) : f1 u = f2 u := by
  set φ : ℝ → ℝ := fun θ => f1 (circleMap 0 r θ) - f2 (circleMap 0 r θ) with hφ
  have hφc : Continuous φ := hc1.sub hc2
  have h0 : ∀ i : ℕ × Bool, ∫ θ in (0:ℝ)..2 * π, trW i θ * φ θ = 0 := by
    intro i
    have := h i
    unfold circInt at this
    have hpi : (2 * π)⁻¹ ≠ 0 := by positivity
    have h' := mul_left_cancel₀ hpi this
    have i1 : IntervalIntegrable (fun θ : ℝ => trW i θ * f1 (circleMap 0 r θ)) volume 0 (2 * π) :=
      ((continuous_trW i).mul hc1).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => trW i θ * f2 (circleMap 0 r θ)) volume 0 (2 * π) :=
      ((continuous_trW i).mul hc2).intervalIntegrable _ _
    simp only [hφ, mul_sub]
    rw [intervalIntegral.integral_sub i1 i2, h', sub_self]
  have hper : Function.Periodic φ (2 * π) := fun θ => by
    simp only [hφ, periodic_circleMap 0 r θ]
  have hz : ∀ θ : ℝ, φ θ = 0 := by
    intro θ
    obtain ⟨y, hy, hθy⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
    rw [hθy]
    rcases hy.1.eq_or_lt with h0' | h0'
    · subst h0'
      have := hper 0
      rw [zero_add] at this
      rw [← this]
      exact eq_zero_of_integral_trW hφc h0 ⟨Real.two_pi_pos, le_rfl⟩
    · exact eq_zero_of_integral_trW hφc h0 ⟨h0', hy.2.le⟩
  have hcm : u = circleMap 0 r (Complex.arg u) := by
    rw [circleMap_zero, ← hu]
    exact (Complex.norm_mul_exp_arg_mul_I u).symm
  have := hz (Complex.arg u)
  simp only [hφ] at this
  rw [← hcm] at this
  linarith

end Trace
end LQGBallBdyDim

