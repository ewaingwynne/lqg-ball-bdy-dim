import GaussianLQG.Probability.Kolmogorov

/-!
# Kolmogorov continuity on all of `ℝ` for Gaussian increments

If the increments `X y - X y'` of a one-parameter process are centred Gaussians with variance at most
`C_R |y - y'|` for `y, y' ∈ [-R, R]` (each `R : ℕ`), then `X` has a modification all of whose paths are
continuous on `ℝ` (the `d = 1` case of `QuantumZipper.KolmN.exists_continuous_modification_N`, exponent
`p = 4`, `a = 2 > 1`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem exists_continuous_modification_real_of_hasLaw {X : ℝ → Ω → ℝ}
    (hX : ∀ y, AEMeasurable (X y) P)
    (hinc : ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc (-(R : ℝ)) R, ∀ y' ∈ Icc (-(R : ℝ)) R, ∃ v : ℝ≥0,
      (v : ℝ) ≤ C * |y - y'| ∧ HasLaw (fun ω => X y ω - X y' ω) (gaussianReal 0 v) P) :
    ∃ Y : ℝ → Ω → ℝ, (∀ ω, Continuous fun y => Y y ω) ∧ ∀ y, Y y =ᵐ[P] X y := by
  set M : ℝ := ∫ x, |x| ^ ((4 : ℕ) : ℝ) ∂gaussianReal 0 1 with hM
  have hM0 : 0 ≤ M := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) _
  set Z : (Fin 1 → ℝ) → Ω → ℝ := fun q => X (q 0) with hZ
  have hmom : ∀ R : ℕ, ∃ K, 0 ≤ K ∧ QuantumZipper.KolmG.MomentBoundG Z P 4 2 K R := by
    intro R
    obtain ⟨C, hC, hC'⟩ := hinc R
    refine ⟨C ^ 2 * M, by positivity, fun q hq q' hq' => ?_⟩
    have hq0 : q 0 ∈ Icc (-(R : ℝ)) R := abs_le.1 (hq 0)
    have hq0' : q' 0 ∈ Icc (-(R : ℝ)) R := abs_le.1 (hq' 0)
    obtain ⟨v, hv, hlaw⟩ := hC' _ hq0 _ hq0'
    simp only [hZ]
    rw [GaussianLQG.lintegral_abs_pow_of_hasLaw_gaussianReal hlaw]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : ‖q - q'‖ = |q 0 - q' 0| := by
      rw [Pi.norm_def]; simp [Pi.sub_apply, Real.norm_eq_abs]
    have h1 : (v : ℝ) ^ (((4 : ℕ) : ℝ) / 2) ≤ (C * |q 0 - q' 0|) ^ (2 : ℕ) := by
      rw [show (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ v.coe_nonneg hv 2
    rw [hn, Real.rpow_two]
    calc _ ≤ (C * |q 0 - q' 0|) ^ 2 * M := mul_le_mul_of_nonneg_right h1 hM0
      _ = _ := by ring
  obtain ⟨Y, hYc, hYZ, -⟩ := QuantumZipper.KolmN.exists_continuous_modification_N
    (Z := Z) (fun q => hX _) (p := 4) (by norm_num) (a := 2) (by norm_num) hmom
  exact ⟨fun y ω => Y (fun _ => y) ω, fun ω => (hYc ω).comp (continuous_pi fun _ => continuous_id),
    fun y => hYZ (fun _ => y)⟩

end LQGBallBdyDim
