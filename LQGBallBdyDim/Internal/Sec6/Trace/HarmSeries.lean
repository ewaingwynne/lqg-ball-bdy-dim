import LQGBallBdyDim.Infrastructure.GFF.CircleModes.ModeLimit
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Circle modes of a harmonic function on a disc

Gwynne, arXiv:1909.08588, Lemma 4.4 and condition 7/8 (`source/paper.txt` L1365-L1372, L1458-L1470): the
harmonic part of the field on a disc is determined by its boundary trace.  Deterministic input: for `g`
harmonic on `B_ρ(0)` the circle modes at radius `r < ρ`

`circInt g r (k, b) = (2π)⁻¹ ∫ w_{k,b}(θ) g(r e^{iθ}) dθ`  (`w_{0,·} = 1`, `w_{k,true} = cos kθ`, `w_{k,false} = sin kθ`)

scale like `(r/ρ)^k` (`exists_harm_coeffs`), and `g` is the sum of its Fourier series with the limiting
coefficients `y = lim_{r ↑ ρ} circInt g r`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open InnerProductSpace

namespace LQGBallBdyDim

namespace Trace

/-- the weight of index `(k, b)`: `1` if `k = 0`, else `cos kθ` (`b = true`) or `sin kθ` (`b = false`) -/
def trW (i : ℕ × Bool) : ℝ → ℝ := if i.1 = 0 then fun _ => 1 else modeW i.2 i.1

theorem continuous_trW (i : ℕ × Bool) : Continuous (trW i) := by
  unfold trW
  split_ifs
  · exact continuous_const
  · exact continuous_modeW _ _

theorem abs_trW_le (i : ℕ × Bool) (θ : ℝ) : |trW i θ| ≤ 1 := by
  unfold trW
  split_ifs
  · simp
  · exact abs_modeW_le _ _ _

/-- the circle mode `(2π)⁻¹ ∫ w_i(θ) g(r e^{iθ}) dθ` of a function -/
def circInt (g : ℂ → ℝ) (r : ℝ) (i : ℕ × Bool) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * g (circleMap 0 r θ)

theorem re_mul_circleMap_pow (c : ℂ) (r θ : ℝ) (n : ℕ) :
    (c * circleMap 0 r θ ^ n).re =
      r ^ n * (c.re * Real.cos (n * θ) - c.im * Real.sin (n * θ)) := by
  have h : circleMap 0 r θ ^ n =
      ((r ^ n : ℝ) : ℂ) * ((Real.cos (n * θ) : ℂ) + (Real.sin (n * θ) : ℂ) * Complex.I) := by
    rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul,
      show (n : ℂ) * ((θ : ℂ) * Complex.I) = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [h]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem integral_trW_mul_cos (i : ℕ × Bool) (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * Real.cos (n * θ) =
      if i.1 = 0 then (if n = 0 then 2 * Real.pi else 0)
      else (if i.2 = true ∧ i.1 = n then Real.pi else 0) := by
  by_cases hi : i.1 = 0
  · simp only [trW, hi, ite_true, one_mul]
    have := integral_cos_int_mul (n : ℤ)
    simpa using this
  · simp only [trW, hi, ite_false]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have h0 : ¬ (i.2 = true ∧ i.1 = 0) := fun h => hi h.2
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, h0, ite_false]
      exact integral_modeW _ (Nat.one_le_iff_ne_zero.2 hi)
    · have := integral_modeW_mul_modeW i.2 true (Nat.one_le_iff_ne_zero.2 hi) hn
      simpa using this

theorem integral_trW_mul_sin (i : ℕ × Bool) (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * Real.sin (n * θ) =
      if i.1 = 0 then 0 else (if i.2 = false ∧ i.1 = n then Real.pi else 0) := by
  by_cases hi : i.1 = 0
  · simp only [trW, hi, ite_true, one_mul]
    have := integral_sin_int_mul (n : ℤ)
    simpa using this
  · simp only [trW, hi, ite_false]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have h0 : ¬ (i.2 = false ∧ i.1 = 0) := fun h => hi h.2
      simp [h0]
    · have := integral_modeW_mul_modeW i.2 false (Nat.one_le_iff_ne_zero.2 hi) hn
      simpa using this

/-- the coefficient of `Re (c uⁿ)` seen by the weight `i` -/
def trCoef (i : ℕ × Bool) (c : ℂ) : ℝ :=
  if i.1 = 0 then c.re else if i.2 then c.re / 2 else -c.im / 2

theorem circInt_monomial (i : ℕ × Bool) (c : ℂ) (r : ℝ) (n : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * (c * circleMap 0 r θ ^ n).re =
      if n = i.1 then r ^ n * trCoef i c else 0 := by
  have e : ∀ θ : ℝ, trW i θ * (c * circleMap 0 r θ ^ n).re =
      r ^ n * c.re * (trW i θ * Real.cos (n * θ)) - r ^ n * c.im * (trW i θ * Real.sin (n * θ)) := by
    intro θ; rw [re_mul_circleMap_pow]; ring
  simp_rw [e]
  have i1 : IntervalIntegrable (fun θ : ℝ => r ^ n * c.re * (trW i θ * Real.cos (n * θ))) volume 0
      (2 * Real.pi) :=
    (continuous_const.mul ((continuous_trW i).mul (by fun_prop))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => r ^ n * c.im * (trW i θ * Real.sin (n * θ))) volume 0
      (2 * Real.pi) :=
    (continuous_const.mul ((continuous_trW i).mul (by fun_prop))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_trW_mul_cos, integral_trW_mul_sin]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  unfold trCoef
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true]
    by_cases hn : n = 0
    · subst hn; simp; field_simp
    · simp [hn]
  · simp only [hi, ite_false]
    by_cases hn : n = i.1
    · subst hn
      cases hb : i.2
      · simp; field_simp
      · simp; field_simp
    · have hn' : ¬ i.1 = n := fun h => hn h.symm
      simp [hn, hn']

/-- **Fourier coefficients of a harmonic function on a disc.**  There are limiting coefficients `y`
with `circInt g r i = (r/ρ)^k y i` for all `0 < r < ρ` (`i = (k, b)`), and `g` is the sum of its
Fourier series on the disc. -/
theorem exists_harm_coeffs {ρ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ball 0 ρ)) :
    ∃ y : ℕ × Bool → ℝ,
      (∀ r : ℝ, 0 < r → r < ρ → ∀ i : ℕ × Bool, circInt g r i = (r / ρ) ^ i.1 * y i) ∧
      ∀ u ∈ ball (0 : ℂ) ρ, HasSum (fun k : ℕ => 2 * (ρ ^ (k + 1))⁻¹ *
        (y (k + 1, true) * (u ^ (k + 1)).re + y (k + 1, false) * (u ^ (k + 1)).im))
        (g u - y (0, true)) := by
  obtain ⟨F, hFa, hFre⟩ := hg.exists_analyticOnNhd_ball_re_eq
  have hFd : DifferentiableOn ℂ F (ball 0 ρ) := fun z hz =>
    (hFa z hz).differentiableAt.differentiableWithinAt
  set c : ℕ → ℂ := fun n => ((n.factorial : ℂ)⁻¹) * iteratedDeriv n F 0 with hc
  have hsum : ∀ u ∈ ball (0 : ℂ) ρ, HasSum (fun n => c n * u ^ n) (F u) := by
    intro u hu
    have h := Complex.hasSum_taylorSeries_on_ball (f := F) (c := 0) (r := ρ) hFd hu
    refine h.congr_fun fun n => ?_
    simp only [hc, sub_zero, smul_eq_mul]
    ring
  have hsumre : ∀ u ∈ ball (0 : ℂ) ρ, HasSum (fun n => (c n * u ^ n).re) (g u) := by
    intro u hu
    have := Complex.reCLM.hasSum (hsum u hu)
    rw [← hFre hu]
    exact this
  refine ⟨fun i => ρ ^ i.1 * trCoef i (c i.1), ?_, ?_⟩
  · intro r hr hrρ i
    have hrmem : (r : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; exact hrρ
    have hsn : Summable fun n => ‖c n‖ * r ^ n := by
      have := (hsum _ hrmem).summable.norm
      refine this.congr fun n => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hcm : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) ρ := fun θ => by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hrρ
    have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := 0) (b := 2 * Real.pi)
      (F := fun (n : ℕ) (θ : ℝ) => trW i θ * (c n * circleMap 0 r θ ^ n).re)
      (f := fun θ => trW i θ * g (circleMap 0 r θ)) (fun n _ => ‖c n‖ * r ^ n)
      (fun n => ((continuous_trW i).mul (Complex.continuous_re.comp (continuous_const.mul
        ((continuous_circleMap 0 r).pow n)))).aestronglyMeasurable)
      (fun n => ae_of_all _ fun θ _ => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |trW i θ| * |(c n * circleMap 0 r θ ^ n).re|
            ≤ 1 * ‖c n * circleMap 0 r θ ^ n‖ :=
              mul_le_mul (abs_trW_le i θ) (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
          _ = ‖c n‖ * r ^ n := by
              rw [one_mul, norm_mul, norm_pow, norm_circleMap_zero, abs_of_pos hr])
      (ae_of_all _ fun θ _ => hsn) intervalIntegrable_const
      (ae_of_all _ fun θ _ => (hsumre _ (hcm θ)).mul_left _)
    have key2 := key.mul_left (2 * Real.pi)⁻¹
    simp_rw [circInt_monomial] at key2
    have key3 : HasSum (fun n : ℕ => if n = i.1 then r ^ i.1 * trCoef i (c i.1) else 0)
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * g (circleMap 0 r θ)) := by
      refine key2.congr_fun fun n => ?_
      by_cases hn : n = i.1
      · subst hn; simp
      · simp [hn]
    have huniq := key3.unique (hasSum_ite_eq i.1 (r ^ i.1 * trCoef i (c i.1)))
    show (2 * Real.pi)⁻¹ * _ = _
    rw [huniq, div_pow]
    field_simp
  · intro u hu
    have h := hsumre u hu
    have h1 := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at h1
    have h0 : (ρ ^ (0, true).1 * trCoef (0, true) (c (0, true).1) : ℝ) = (c 0).re := by
      simp [trCoef]
    show HasSum _ (g u - ρ ^ (0, true).1 * trCoef (0, true) (c (0, true).1))
    rw [h0]
    refine h1.congr_fun fun k => ?_
    show 2 * (ρ ^ (k + 1))⁻¹ * (ρ ^ (k + 1) * trCoef (k + 1, true) (c (k + 1)) * (u ^ (k + 1)).re +
      ρ ^ (k + 1) * trCoef (k + 1, false) (c (k + 1)) * (u ^ (k + 1)).im) = _
    have hρk : ρ ^ (k + 1) ≠ 0 := by positivity
    simp only [trCoef, Nat.succ_ne_zero, ite_false, ite_true, Complex.mul_re, Bool.false_eq_true]
    field_simp
    ring

end Trace

end LQGBallBdyDim
