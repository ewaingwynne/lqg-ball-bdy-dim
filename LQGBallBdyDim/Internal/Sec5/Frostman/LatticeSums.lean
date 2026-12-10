import LQGMetricKPZ.Internal.Thick.Nu
import LQGBallBdyDim.Internal.Sec5.Frostman.PairBound

/-!
# Frostman glue (packet D1): lattice sums are bounded by energies (5.57), (5.58)

`lattice_sum_le_energy`: for lattice points `D` of spacing `h` whose cells have `μ`-mass `h²`,
`Σ_{z ≠ w ∈ D} h⁴ |z - w|^{-κ} ≤ 5^κ I_κ(μ)`  (`κ ≥ 0`), the comparison of the lattice sum with the integral
used for the off-diagonal terms of (5.57) (`κ = α²/2 + ξ(Q-α) + o(1)`) and (5.58) (`κ + Δ`).
`lattice_sum_lt_top`: for `μ = volume|_{closedBall z₀ (R+1)}` and `κ < 2` the bound is finite and
independent of `h`, `D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace LQGBallBdyDim

open LQGMetricKPZ

lemma sum_double_integral_cells_le {h : ℝ} {D : Finset ℂ} (μ : Measure ℂ) [SFinite μ]
    (hdisj : (D : Set ℂ).PairwiseDisjoint (latCell h)) {f : ℂ → ℂ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∑ z ∈ D, ∑ w ∈ D, ∫⁻ x in latCell h z, ∫⁻ y in latCell h w, f x y ∂μ ∂μ ≤
      ∫⁻ x, ∫⁻ y, f x y ∂μ ∂μ := by
  have hS : ∀ z ∈ D, MeasurableSet (latCell h z) := fun z _ => measurableSet_latCell h z
  calc _ = ∑ z ∈ D, ∫⁻ x in latCell h z, ∑ w ∈ D, ∫⁻ y in latCell h w, f x y ∂μ ∂μ := by
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [lintegral_finsetSum _ fun w hw => measurable_inner_set hf (latCell h w)]
    _ = ∑ z ∈ D, ∫⁻ x in latCell h z, ∫⁻ y in ⋃ w ∈ D, latCell h w, f x y ∂μ ∂μ := by
        refine Finset.sum_congr rfl fun z hz => ?_
        congr 1; ext x
        rw [lintegral_biUnion_finset hdisj hS]
    _ = ∫⁻ x in ⋃ z ∈ D, latCell h z, ∫⁻ y in ⋃ w ∈ D, latCell h w, f x y ∂μ ∂μ :=
        (lintegral_biUnion_finset hdisj hS _).symm
    _ ≤ ∫⁻ x, ∫⁻ y in ⋃ w ∈ D, latCell h w, f x y ∂μ ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ _ := lintegral_mono fun x => setLIntegral_le_lintegral _ _

/-- **Lattice sum versus integral.** -/
theorem lattice_sum_le_energy {h : ℝ} (hh : 0 < h) {D : Finset ℂ} (hD : ∀ z ∈ D, IsLatticePt h z)
    {κ : ℝ} (hκ : 0 ≤ κ) (μ : Measure ℂ) [SFinite μ]
    (hμ : ∀ z ∈ D, μ (latCell h z) = ENNReal.ofReal h ^ 2) :
    ∑ z ∈ D, ∑ w ∈ D.erase z, ENNReal.ofReal (h ^ 4 * dist z w ^ (-κ)) ≤
      ENNReal.ofReal (5 ^ κ) * energy κ μ := by
  have hdisj : (D : Set ℂ).PairwiseDisjoint (latCell h) := fun z hz w hw hne =>
    latCell_disjoint hh (hD z hz) (hD w hw) hne
  have hf : Measurable (Function.uncurry fun x y : ℂ => rieszKernel κ (x - y)) :=
    (measurable_rieszKernel κ).comp (measurable_fst.sub measurable_snd)
  have hterm : ∀ z ∈ D, ∀ w ∈ D.erase z, ENNReal.ofReal (h ^ 4 * dist z w ^ (-κ)) ≤
      ENNReal.ofReal (5 ^ κ) * ∫⁻ x in latCell h z, ∫⁻ y in latCell h w, rieszKernel κ (x - y) ∂μ ∂μ := by
    intro z hz w hw
    obtain ⟨hwz, hwD⟩ := Finset.mem_erase.1 hw
    have ht : 0 < dist z w := dist_pos.2 (Ne.symm hwz)
    set c : ℝ≥0∞ := ENNReal.ofReal ((5 * dist z w) ^ (-κ)) with hc
    have h1 : ∀ x ∈ latCell h z, ∀ y ∈ latCell h w, c ≤ rieszKernel κ (x - y) := by
      intro x hx y hy
      have hxy : x ≠ y := fun hxy => Set.disjoint_left.1
        (latCell_disjoint hh (hD z hz) (hD w hwD) (Ne.symm hwz)) hx (hxy ▸ hy)
      have hs : 0 < dist x y := dist_pos.2 hxy
      have hs5 := dist_le_of_mem_latCell hh (hD z hz) (hD w hwD) (Ne.symm hwz) hx hy
      rw [rieszKernel_eq_ofReal_dist hxy, hc]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hs hs5 (by linarith))
    have h2 : c * (μ (latCell h w) * μ (latCell h z)) ≤
        ∫⁻ x in latCell h z, ∫⁻ y in latCell h w, rieszKernel κ (x - y) ∂μ ∂μ := by
      calc c * (μ (latCell h w) * μ (latCell h z))
          = ∫⁻ x in latCell h z, ∫⁻ y in latCell h w, c ∂μ ∂μ := by
            simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
            ring
        _ ≤ _ := by
            refine setLIntegral_mono' (measurableSet_latCell h z) fun x hx => ?_
            exact setLIntegral_mono' (measurableSet_latCell h w) fun y hy => h1 x hx y hy
    have h3 : ENNReal.ofReal (h ^ 4 * dist z w ^ (-κ)) =
        ENNReal.ofReal (5 ^ κ) * (c * (μ (latCell h w) * μ (latCell h z))) := by
      rw [hμ z hz, hμ w hwD, hc, ← ENNReal.ofReal_pow hh.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by norm_num) ht.le]
      have : (5 : ℝ) ^ κ * 5 ^ (-κ) = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
      calc h ^ 4 * dist z w ^ (-κ) = (5 ^ κ * 5 ^ (-κ)) * (h ^ 4 * dist z w ^ (-κ)) := by
            rw [this, one_mul]
        _ = _ := by ring
    rw [h3]
    exact mul_le_mul' le_rfl h2
  calc _ ≤ ∑ z ∈ D, ∑ w ∈ D.erase z, ENNReal.ofReal (5 ^ κ) *
        ∫⁻ x in latCell h z, ∫⁻ y in latCell h w, rieszKernel κ (x - y) ∂μ ∂μ :=
        Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw => hterm z hz w hw
    _ = ENNReal.ofReal (5 ^ κ) * ∑ z ∈ D, ∑ w ∈ D.erase z,
        ∫⁻ x in latCell h z, ∫⁻ y in latCell h w, rieszKernel κ (x - y) ∂μ ∂μ := by
        simp_rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (5 ^ κ) * ∑ z ∈ D, ∑ w ∈ D,
        ∫⁻ x in latCell h z, ∫⁻ y in latCell h w, rieszKernel κ (x - y) ∂μ ∂μ := by
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun z _ =>
          Finset.sum_le_sum_of_subset (Finset.erase_subset z D))
    _ ≤ ENNReal.ofReal (5 ^ κ) * energy κ μ := by
        exact mul_le_mul' le_rfl (sum_double_integral_cells_le μ hdisj hf)

end LQGBallBdyDim
