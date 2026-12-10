import LQGBallBdyDim.Internal.Sec4.Modes.CircleLimit
import LQGBallBdyDim.Infrastructure.GFF.CircleModes.KolmReal

/-!
# Continuity in the radius of the circle modes of a whole-plane GFF

Gwynne, arXiv:1909.08588, §4.1 (S2-G1).  The increments `⟨h, w⟩_{z,r} - ⟨h, w⟩_{z,r'}` of the circle
modes (`w = cos kθ`, `sin kθ`, `k ≥ 1`) are centred Gaussian with variance
`(1 - (min r r' / max r r')^k) / (2k) ≤ |r - r'| / (2 m)` for `m ≤ r, r'`
(`circlePair_incr_hasLaw`).  By Kolmogorov (`exists_continuous_modification_real_of_hasLaw`, base
`QuantumZipper.KolmN`) there is a version `Y` of `r ↦ circlePair (h ω) z r w` whose paths are continuous on
`(0, ∞)` and which agrees almost surely, for each fixed `r > 0`, with `circlePair` (`exists_continuous_circlePair`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric LQGMetric LQGMetric.CircleAvg
open scoped NNReal

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- difference of two mean-zero test functions -/
def sub0 (φ ψ : TestC0) : TestC0 :=
  ⟨φ.1 - ψ.1, by
    show ∫ x, (φ.1 x - ψ.1 x) = 0
    rw [integral_sub (integrable_testC φ.1) (integrable_testC ψ.1), φ.2, ψ.2, sub_zero]⟩

theorem logCov_sub0_self (hh : IsWholePlaneGFF h P) (φ ψ : TestC0) :
    logCov (sub0 φ ψ).1 (sub0 φ ψ).1 = logCov φ.1 φ.1 + logCov ψ.1 ψ.1 - 2 * logCov φ.1 ψ.1 := by
  have hm : ∀ φ : TestC0, MemLp (fun ω => h ω φ.1) 2 P := fun φ =>
    (hh.gaussian.hasGaussianLaw_eval φ).memLp_two
  have e : (fun ω => h ω (sub0 φ ψ).1) = (fun ω => h ω φ.1) - (fun ω => h ω ψ.1) := by
    funext ω; simp only [Pi.sub_apply, sub0]; rw [← map_sub]
  have := hh.gaussian.isProbabilityMeasure
  have hc : logCov ψ.1 φ.1 = logCov φ.1 ψ.1 := by
    rw [← hh.covariance_eq, ← hh.covariance_eq, covariance_comm]
  rw [← hh.covariance_eq, e, covariance_sub_sub (hm φ) (hm ψ) (hm φ) (hm ψ), hh.covariance_eq,
    hh.covariance_eq, hh.covariance_eq, hh.covariance_eq, hc]
  ring

theorem one_sub_min_div_max_le {r r' m : ℝ} (hm : 0 < m) (hr : m ≤ r) (hr' : m ≤ r') :
    1 - min r r' / max r r' ≤ |r - r'| / m := by
  have hr0 : 0 < r := hm.trans_le hr
  have hr0' : 0 < r' := hm.trans_le hr'
  rcases le_total r r' with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [show 1 - r / r' = (r' - r) / r' by field_simp]
    exact div_le_div_of_nonneg_left (by linarith) hm hr'
  · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (by linarith)]
    rw [show 1 - r' / r = (r - r') / r by field_simp]
    exact div_le_div_of_nonneg_left (by linarith) hm hr

theorem circlePair_incr_hasLaw (hh : IsWholePlaneGFF h P) (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z : ℂ)
    {m r r' : ℝ} (hm : 0 < m) (hr : m ≤ r) (hr' : m ≤ r') :
    ∃ v : ℝ≥0, (v : ℝ) ≤ |r - r'| / (2 * m) ∧
      HasLaw (fun ω => circlePair (h ω) z r (modeW b k) - circlePair (h ω) z r' (modeW b k))
        (gaussianReal 0 v) P := by
  have hr0 : 0 < r := hm.trans_le hr
  have hr0' : 0 < r' := hm.trans_le hr'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set s : ℝ := min r r' / max r r' with hs
  have hs0 : 0 < s := div_pos (lt_min hr0 hr0') (lt_max_of_lt_left hr0)
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (min_le_max) (by positivity)
  have hsr : min r' r / max r' r = s := by rw [hs, min_comm, max_comm]
  have c1 : ∀ x : ℝ, 0 < x → modeCovConst b k z x b k z x = 1 / (4 * k) := by
    intro x hx
    rw [modeCovConst_same b b hk hk z hx hx]
    simp [div_self hx.ne']
  have c2 : modeCovConst b k z r b k z r' = s ^ k / (4 * k) := by
    rw [modeCovConst_same b b hk hk z hr0 hr0']; simp [hs]
  have c3 : modeCovConst b k z r' b k z r = s ^ k / (4 * k) := by
    rw [modeCovConst_same b b hk hk z hr0' hr0, hsr]; simp
  set α : ℝ := modeCovConst b k z r b k z r + modeCovConst b k z r' b k z r' -
    2 * modeCovConst b k z r b k z r' with hα
  have hαv : α = (1 - s ^ k) / (2 * k) := by
    rw [hα, c1 r hr0, c1 r' hr0', c2]; field_simp; ring
  have hbern : 1 - s ^ k ≤ k * (1 - s) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - s) by linarith) k
    have e : (1 : ℝ) + -(1 - s) = s := by ring
    rw [e] at this; linarith
  have hα0 : 0 ≤ α := by
    rw [hαv]; exact div_nonneg (by linarith [pow_le_one₀ hs0.le hs1 (n := k)]) (by positivity)
  have hαle : α ≤ |r - r'| / (2 * m) := by
    rw [hαv, div_le_div_iff₀ (by positivity) (by positivity)]
    have := one_sub_min_div_max_le hm hr hr'
    rw [← hs] at this
    rw [le_div_iff₀ hm] at this
    nlinarith [mul_le_mul_of_nonneg_left this hk0.le]
  have hmeas := measurable_circlePair_mode hh b k z
  have hAm : Measurable fun ω => circlePair (h ω) z r (modeW b k) - circlePair (h ω) z r' (modeW b k) :=
    (hmeas r).sub (hmeas r')
  set D : ℕ → TestC0 := fun n => sub0 (circWm0 b k n z r) (circWm0 b k n z r') with hD
  have hT : ∀ᵐ ω ∂P, Tendsto (fun n => h ω (D n).1) atTop
      (𝓝 (circlePair (h ω) z r (modeW b k) - circlePair (h ω) z r' (modeW b k))) := by
    filter_upwards [ae_tendsto_circlePairN hh b hk hr0 z, ae_tendsto_circlePairN hh b hk hr0' z] with ω h1 h2
    rw [circlePairN_modeW_fun _ b hk] at h1 h2
    refine (h1.sub h2).congr fun n => ?_
    simp only [hD, sub0]; rw [map_sub]; rfl
  have hL : Tendsto (fun n => logCov (D n).1 (D n).1) atTop (𝓝 α) := by
    have e : ∀ n, logCov (D n).1 (D n).1 = logCov (circWm0 b k n z r).1 (circWm0 b k n z r).1 +
        logCov (circWm0 b k n z r').1 (circWm0 b k n z r').1 -
        2 * logCov (circWm0 b k n z r).1 (circWm0 b k n z r').1 := fun n => logCov_sub0_self hh _ _
    simp_rw [e]
    simp only [coe_circWm0]
    exact ((tendsto_logCov_circWm b hk z b hk z hr0).add (tendsto_logCov_circWm b hk z b hk z hr0')).sub
      ((tendsto_logCov_circWm b hk z b hk z hr0').const_mul 2)
  obtain ⟨hlaw, -⟩ := (cov_of_ae_tendsto hh hAm hAm hT hT hL hL hL)
  refine ⟨α.toNNReal, ?_, ⟨hAm.aemeasurable, hlaw⟩⟩
  rw [Real.coe_toNNReal _ hα0]; exact hαle

theorem abs_exp_sub_exp_le {R y y' : ℝ} (hy : y ≤ R) (hy' : y' ≤ R) :
    |Real.exp y - Real.exp y'| ≤ Real.exp R * |y - y'| := by
  have key : ∀ a b : ℝ, a ≤ b → b ≤ R → Real.exp b - Real.exp a ≤ Real.exp R * (b - a) := by
    intro a b hab hbR
    have h1 := Real.add_one_le_exp (-(b - a))
    have h2 : Real.exp a = Real.exp b * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp b ≤ Real.exp R := Real.exp_le_exp.2 hbR
    have h4 : 0 ≤ b - a := by linarith
    calc Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (-(b - a))) := by rw [h2]; ring
      _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos b).le
      _ ≤ Real.exp R * (b - a) := mul_le_mul_of_nonneg_right h3 h4
  rcases le_total y y' with h | h
  · rw [abs_sub_comm (Real.exp y) (Real.exp y'), abs_sub_comm y y',
      abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key y y' h hy'
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key y' y h hy

/-- **Continuity in the radius.** There is a version `Y` of `r ↦ circlePair (h ω) z r (modeW b k)` with paths
continuous on `(0, ∞)` for every `ω`, equal almost surely, for each fixed `r > 0`, to `circlePair`. -/
theorem exists_continuous_circlePair (hh : IsWholePlaneGFF h P) (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z : ℂ) :
    ∃ Y : ℝ → Ω → ℝ, (∀ ω, ContinuousOn (fun r => Y r ω) (Ioi 0)) ∧
      ∀ r, 0 < r → Y r =ᵐ[P] fun ω => circlePair (h ω) z r (modeW b k) := by
  have hmeas := measurable_circlePair_mode hh b k z
  have hinc : ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc (-(R : ℝ)) R, ∀ y' ∈ Icc (-(R : ℝ)) R, ∃ v : ℝ≥0,
      (v : ℝ) ≤ C * |y - y'| ∧ HasLaw (fun ω => circlePair (h ω) z (Real.exp y) (modeW b k) -
        circlePair (h ω) z (Real.exp y') (modeW b k)) (gaussianReal 0 v) P := fun R =>
    ⟨Real.exp (2 * R) / 2, by positivity, fun y hy y' hy' => by
      obtain ⟨v, hv, hl⟩ := circlePair_incr_hasLaw hh b hk z (m := Real.exp (-(R : ℝ)))
        (Real.exp_pos _) (r := Real.exp y) (r' := Real.exp y')
        (Real.exp_le_exp.2 hy.1) (Real.exp_le_exp.2 hy'.1)
      refine ⟨v, hv.trans ?_, hl⟩
      have h1 := abs_exp_sub_exp_le hy.2 hy'.2
      have h2 : Real.exp (2 * R) = Real.exp R * Real.exp R := by rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp R * Real.exp (-(R : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      rw [div_le_iff₀ (by positivity)]
      calc |Real.exp y - Real.exp y'| ≤ Real.exp R * |y - y'| := h1
        _ = Real.exp (2 * R) / 2 * |y - y'| * (2 * Real.exp (-(R : ℝ))) := by
            rw [h2]; field_simp; linear_combination (-|y - y'|) * h3⟩
  obtain ⟨Y, hYc, hYe⟩ := exists_continuous_modification_real_of_hasLaw
    (X := fun y ω => circlePair (h ω) z (Real.exp y) (modeW b k)) (fun y => (hmeas _).aemeasurable) hinc
  refine ⟨fun r ω => Y (Real.log r) ω, fun ω => (hYc ω).continuousOn.comp
    (Real.continuousOn_log.mono fun r hr => ne_of_gt hr) (fun r _ => mem_univ _), fun r hr => ?_⟩
  have := hYe (Real.log r)
  simpa [Real.exp_log hr] using this

end LQGBallBdyDim
