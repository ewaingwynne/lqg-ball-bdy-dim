import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic

/-!
# Probabilistic lemmas for the annulus identification

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1272-L1290).  Two general facts used to identify the
Markov harmonic part on an annulus with the interpolation of the circle modes at its two boundary circles.

* `var_sub_le_of_indep`: if `M = A + B` with `A` measurable w.r.t. `𝒢` and `B` independent of `𝒢`, then
  `Var(c A - N) ≤ Var(c M - N)` for `𝒢`-measurable `N`.
* `ae_eq_zero_of_tendsto_sq`: a.s. every limit of a sequence of random variables whose second moments
  tend to `0` is `0` (Fatou).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace LQGBallBdyDim

namespace Trace

theorem var_sub_le_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : MeasurableSpace Ω} {A N B M : Ω → ℝ} (c : ℝ)
    (hA : Measurable[𝒢] A) (hN : Measurable[𝒢] N) (hA2 : MemLp A 2 P) (hN2 : MemLp N 2 P)
    (hB2 : MemLp B 2 P) (hind : Indep 𝒢 (MeasurableSpace.comap B inferInstance) P)
    (hM : M =ᵐ[P] fun ω => A ω + B ω) :
    Var[fun ω => c * A ω - N ω; P] ≤ Var[fun ω => c * M ω - N ω; P] := by
  set Z : Ω → ℝ := fun ω => c * A ω - N ω with hZ
  have hZm : Measurable[𝒢] Z := (hA.const_mul c).sub hN
  have hZ2 : MemLp Z 2 P := (hA2.const_mul c).sub hN2
  have hcB : MemLp (fun ω => c * B ω) 2 P := hB2.const_mul c
  have hi : IndepFun Z (fun ω => c * B ω) P := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) hZm.comap_le
    have : (fun ω => c * B ω) = (fun x : ℝ => c * x) ∘ B := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_const_mul c).comap_le
  have e : (fun ω => c * M ω - N ω) =ᵐ[P] Z + fun ω => c * B ω := by
    filter_upwards [hM] with ω hω
    simp only [Pi.add_apply, hZ, hω]
    ring
  rw [variance_congr e, hi.variance_add hZ2 hcB]
  linarith [variance_nonneg (fun ω => c * B ω) P]

theorem lintegral_ofReal_sq_eq_var {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (h0 : ∫ ω, X ω ∂P = 0) :
    ∫⁻ ω, ENNReal.ofReal ((X ω) ^ 2) ∂P = ENNReal.ofReal (Var[X; P]) := by
  have hv : Var[X; P] = ∫ ω, (X ω) ^ 2 ∂P := by
    rw [variance_eq_sub hX, h0]
    simp
  rw [hv, ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)]

theorem ae_eq_zero_of_tendsto_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ m, Measurable (X m))
    (hint : Tendsto (fun m => ∫⁻ ω, ENNReal.ofReal ((X m ω) ^ 2) ∂P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, Tendsto (fun m => X m ω) atTop (𝓝 y) → y = 0 := by
  have hm : ∀ m, Measurable fun ω => ENNReal.ofReal ((X m ω) ^ 2) := fun m =>
    ENNReal.measurable_ofReal.comp ((hX m).pow_const 2)
  have hF : Measurable fun ω => liminf (fun m => ENNReal.ofReal ((X m ω) ^ 2)) atTop :=
    Measurable.liminf hm
  have h1 := lintegral_liminf_le hm (μ := P) (u := atTop)
  rw [hint.liminf_eq] at h1
  have h2 : ∫⁻ ω, liminf (fun m => ENNReal.ofReal ((X m ω) ^ 2)) atTop ∂P = 0 :=
    le_antisymm h1 (zero_le)
  have h3 := (lintegral_eq_zero_iff hF).1 h2
  filter_upwards [h3] with ω h3 y h4
  have h5 : Tendsto (fun m => ENNReal.ofReal ((X m ω) ^ 2)) atTop (𝓝 (ENNReal.ofReal (y ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((h4.pow 2))
  rw [h5.liminf_eq] at h3
  have : y ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h3
  nlinarith [sq_nonneg y]

end Trace

end LQGBallBdyDim
