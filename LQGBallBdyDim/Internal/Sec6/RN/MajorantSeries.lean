import LQGBallBdyDim.Internal.Sec6.RN.Lemma65
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Taylor coefficients of a class-`harmClass A` function (Borel–Carathéodory + Cauchy)

For `f ∈ harmClass A` (harmonic on `𝔻`, `f 0 = 0`, `|f| ≤ A` on `B_{1/2}`) there are complex
coefficients `c n` with `‖c n‖ ≤ 18 (A+1) (20/9)^n` such that `f z = ∑ n, Re (c n zⁿ)` on `B_{9/20}`
(`exists_taylor_coeffs`).  Proof: `f = Re F` with `F` analytic on `𝔻`; Borel–Carathéodory for
`F - F 0` on `B_{1/2}` bounds it by `18 (A+1)` on `∂B_{9/20}`; Cauchy's formula bounds the coefficients.
-/

noncomputable section
open Metric Set Filter Topology InnerProductSpace
open scoped NNReal

namespace LQGBallBdyDim

theorem exists_taylor_coeffs {A : ℝ} {f : ℂ → ℝ} (hf : f ∈ harmClass A) (hA : 0 ≤ A) :
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 18 * (A + 1) * (20 / 9) ^ n) ∧
      ∀ z ∈ ball (0 : ℂ) (9 / 20), HasSum (fun n => (c n * z ^ n).re) (f z) := by
  obtain ⟨F, hFa, hFre⟩ := hf.1.exists_analyticOnNhd_ball_re_eq
  set G : ℂ → ℂ := fun z => F z - F 0 with hG
  have hG0 : G 0 = 0 := by simp [hG]
  have hGre : ∀ z ∈ ball (0 : ℂ) 1, (G z).re = f z := by
    intro z hz
    have h0 : (F 0).re = f 0 := hFre (mem_ball_self one_pos)
    have h1 : (F z).re = f z := hFre hz
    simp only [hG, Complex.sub_re]
    rw [h0, h1, hf.2.1]; ring
  have hGd : DifferentiableOn ℂ G (ball 0 1) := fun z hz =>
    ((hFa z hz).differentiableAt.sub_const (F 0)).differentiableWithinAt
  have hM : (0 : ℝ) < A + 1 := by linarith
  have hBC : ∀ z : ℂ, ‖z‖ = 9 / 20 → ‖G z‖ ≤ 18 * (A + 1) := by
    intro z hz
    have hz' : z ∈ ball (0 : ℂ) (1 / 2) := by rw [mem_ball_zero_iff, hz]; norm_num
    have := Complex.borelCaratheodory_zero (f := G) (M := A + 1) (R := 1 / 2) (z := z) hM
      (hGd.mono (ball_subset_ball (by norm_num))) (fun w hw => by
        show (G w).re ≤ A + 1
        rw [hGre w (ball_subset_ball (by norm_num) hw)]
        have := hf.2.2 w hw
        linarith [le_abs_self (f w)]) (by norm_num) hz' hG0
    rw [hz] at this
    refine this.trans (le_of_eq ?_)
    norm_num; ring
  set R : ℝ≥0 := ⟨9 / 20, by norm_num⟩ with hR
  have hRpos : 0 < R := by rw [hR]; exact_mod_cast (by norm_num : (0 : ℝ) < 9 / 20)
  have hd : DifferentiableOn ℂ G (closedBall 0 (R : ℝ)) :=
    hGd.mono (closedBall_subset_ball (by rw [hR]; show (9 / 20 : ℝ) < 1; norm_num))
  have hp := hd.hasFPowerSeriesOnBall hRpos
  have hRv : ((R : ℝ≥0) : ℝ) = 9 / 20 := rfl
  refine ⟨fun n => (cauchyPowerSeries G 0 R).coeff n, fun n => ?_, fun z hz => ?_⟩
  · rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le G 0 R n).trans ?_
    have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 (R : ℝ) θ)‖ ≤ 18 * (A + 1) * (2 * Real.pi) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (f := fun θ => ‖G (circleMap 0 (R : ℝ) θ)‖) (C := 18 * (A + 1)) (fun θ _ => by
          rw [norm_norm]
          exact hBC _ (by rw [norm_circleMap_zero, hRv]; norm_num))
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine h.trans (le_of_eq ?_)
      rw [abs_of_nonneg (by have := Real.pi_pos; linarith)]; ring
    have hR' : |(R : ℝ)|⁻¹ = 20 / 9 := by
      rw [hRv, abs_of_pos (by norm_num)]; norm_num
    rw [hR']
    have h1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 (R : ℝ) θ)‖ ≤ 18 * (A + 1) := by
      calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 (R : ℝ) θ)‖
          ≤ (2 * Real.pi)⁻¹ * (18 * (A + 1) * (2 * Real.pi)) := by gcongr
        _ = 18 * (A + 1) := by field_simp
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · have hz' : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right]
      have : ‖z‖ < 9 / 20 := by simpa using hz
      exact_mod_cast (show ‖z‖₊ < R from by rw [← NNReal.coe_lt_coe]; simpa [hRv] using this)
    have h := hp.hasSum hz'
    simp only [zero_add] at h
    have h2 : HasSum (fun n => ((cauchyPowerSeries G 0 R n) fun _ => z).re) (G z).re :=
      Complex.reCLM.hasSum h
    rw [← hGre z (ball_subset_ball (by norm_num) hz)]
    refine h2.congr_fun ?_
    intro n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp [mul_comm]

end LQGBallBdyDim
