import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic

/-!
# Identification of a `𝒢`-measurable variable by an independent decomposition

Gwynne, arXiv:1909.08588, §4.1.1 (the harmonic part of the field on a ball is the harmonic extension of
its boundary values; `source/paper.txt` L1272-L1290) and Lemma A.1.  Probabilistic core of the
identification of the Markov harmonic part with the circle modes on the boundary circle:

if `D`, `N` are `𝒢`-measurable, and for every `m` there is a decomposition `D = c_m (M_m - B_m)` with
`B_m` centred, square integrable and independent of `𝒢`, and `Var(c_m M_m - N) → 0`, then `D = N` a.s.
(`Var(c_m M_m - N) = Var(D - N) + c_m² Var(B_m)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace LQGBallBdyDim

namespace Trace

theorem ae_eq_of_indep_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒢 : MeasurableSpace Ω} {D N : Ω → ℝ}
    (hD : Measurable[𝒢] D) (hN : Measurable[𝒢] N) (hN2 : MemLp N 2 P) (hN0 : ∫ ω, N ω ∂P = 0)
    {M B : ℕ → Ω → ℝ} {c : ℕ → ℝ} (hM : ∀ m, MemLp (M m) 2 P) (hM0 : ∀ m, ∫ ω, M m ω ∂P = 0)
    (hB : ∀ m, MemLp (B m) 2 P) (hB0 : ∀ m, ∫ ω, B m ω ∂P = 0)
    (hind : ∀ m, Indep 𝒢 (MeasurableSpace.comap (B m) inferInstance) P)
    (hdec : ∀ m, D =ᵐ[P] fun ω => c m * (M m ω - B m ω))
    (hvar : Tendsto (fun m => Var[fun ω => c m * M m ω - N ω; P]) atTop (𝓝 0)) :
    D =ᵐ[P] N := by
  set Z : Ω → ℝ := fun ω => D ω - N ω with hZ
  have hZm : Measurable[𝒢] Z := hD.sub hN
  have hZ2 : MemLp Z 2 P := by
    have : MemLp (fun ω => c 0 * (M 0 ω - B 0 ω) - N ω) 2 P :=
      (((hM 0).sub (hB 0)).const_mul (c 0)).sub hN2
    refine this.ae_eq ?_
    filter_upwards [hdec 0] with ω hω
    simp only [hZ, hω]
  have hZ0 : ∫ ω, Z ω ∂P = 0 := by
    have e : Z =ᵐ[P] fun ω => c 0 * (M 0 ω - B 0 ω) - N ω := by
      filter_upwards [hdec 0] with ω hω
      simp only [hZ, hω]
    have i1 : Integrable (M 0) P := (hM 0).integrable one_le_two
    have i2 : Integrable (B 0) P := (hB 0).integrable one_le_two
    have i3 : Integrable N P := hN2.integrable one_le_two
    have i4 : Integrable (fun ω => M 0 ω - B 0 ω) P := i1.sub i2
    rw [integral_congr_ae e, integral_sub (i4.const_mul _) i3, integral_const_mul,
      integral_sub i1 i2, hM0, hB0, hN0]
    simp
  have hle : ∀ m, Var[Z; P] ≤ Var[fun ω => c m * M m ω - N ω; P] := by
    intro m
    have hcB : MemLp (fun ω => c m * B m ω) 2 P := (hB m).const_mul (c m)
    have hi : IndepFun Z (fun ω => c m * B m ω) P := by
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_left (indep_of_indep_of_le_right (hind m) ?_) hZm.comap_le
      have : (fun ω => c m * B m ω) = (fun x : ℝ => c m * x) ∘ B m := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_const_mul (c m)).comap_le
    have e : (fun ω => c m * M m ω - N ω) =ᵐ[P] Z + fun ω => c m * B m ω := by
      filter_upwards [hdec m] with ω hω
      simp only [Pi.add_apply, hZ, hω]
      ring
    rw [variance_congr e, hi.variance_add hZ2 hcB]
    linarith [variance_nonneg (fun ω => c m * B m ω) P]
  have hv0 : Var[Z; P] = 0 :=
    le_antisymm (ge_of_tendsto' hvar hle) (variance_nonneg _ _)
  have hev : evariance Z P = 0 := by
    have := hZ2.ofReal_variance_eq
    rw [hv0, ENNReal.ofReal_zero] at this
    exact this.symm
  have hae := (evariance_eq_zero_iff hZ2.aestronglyMeasurable.aemeasurable).1 hev
  filter_upwards [hae] with ω hω
  rw [hZ0] at hω
  simp only [hZ] at hω
  linarith

end Trace

end LQGBallBdyDim
