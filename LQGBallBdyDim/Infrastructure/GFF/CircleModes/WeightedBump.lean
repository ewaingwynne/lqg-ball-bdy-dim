import LQGMetric.Field.CircleAvgProc
import LQGMetric.Field.CircleAvgRate

/-!
# Weighted circle test functions `(2π)⁻¹ ∫ g(θ) ψ_{n, z + r e^{iθ}} dθ`

For a continuous weight `g : ℝ → ℝ`, `circW g n z r : TestC` is the test function
`y ↦ (2π)⁻¹ ∫_0^{2π} g(θ) ψ_{n, z + r e^{iθ}}(y) dθ`, where `ψ_{n,x} = bumpTest n x` is the mollifier of the
base circle-average theory (the case `g = 1` is the base `circBump`).  A distribution `f` commutes with the
integral (`apply_circW`), so `f (circW g n z r)` is the `n`-th mollified weighted circle pairing.

Main results:

* `integral_circW`: `∫ circW g = (2π)⁻¹ ∫ g` (so `circW` is mean zero for mean-zero weights);
* `integral_abs_circW_le`: `∫ |circW g| ≤ sup |g|`;
* `abs_integral_circW_mul_sub_le`: pairing against an `L`-Lipschitz function differs from
  `(2π)⁻¹ ∫ g(θ) F(z + r e^{iθ}) dθ` by at most `sup|g| · L · 2^{-n}`;
* `logPot_circW`: the logarithmic potential of `circW g n z r` at `x` is
  `-∫ ψ_{n,0}(t) W_g(x - t) dt`, where `W_g(u) = wLogPot g z r u = (2π)⁻¹ ∫ g(θ) log |z + r e^{iθ} - u| dθ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped Distributions BoundedContinuousFunction ContDiff
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

/-- the weighted curve `θ ↦ g(θ) ψ_{n, z + r e^{iθ}}` in `𝓓_K` -/
def wBumpCurve (g : ℝ → ℝ) (n : ℕ) (z : ℂ) (r : ℝ) (θ : ℝ) : 𝓓^{⊤}_{ballK z r}(ℂ, ℝ) :=
  g θ • bumpCurve n z r θ

theorem continuous_wBumpCurve {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) :
    Continuous (wBumpCurve g n z r) :=
  hg.smul (continuous_bumpCurve n z r)

theorem exists_circW {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) :
    ∃ I : 𝓓^{⊤}_{ballK z r}(ℂ, ℝ),
      (∀ y, I y = ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * bumpTest n (circleMap z r θ) y) ∧
      ∀ T : 𝓓^{⊤}_{ballK z r}(ℂ, ℝ) →L[ℝ] ℝ,
        T I = ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * T (bumpCurve n z r θ) := by
  obtain ⟨I, hI1, hI2⟩ := TestIntegral.exists_testIntegral 0 (2 * Real.pi) (continuous_wBumpCurve hg n z r)
  refine ⟨I, fun y => ?_, fun T => ?_⟩
  · rw [hI1 y]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [wBumpCurve]
    exact Or.inl rfl
  · rw [hI2 T]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [wBumpCurve]

open scoped Classical in
/-- the test function `(2π)⁻¹ ∫_0^{2π} g(θ) ψ_{n, z + r e^{iθ}} dθ` (junk `0` if `g` is not continuous) -/
def circW (g : ℝ → ℝ) (n : ℕ) (z : ℂ) (r : ℝ) : TestC :=
  if hg : Continuous g then
    (2 * Real.pi)⁻¹ • TestFunction.ofSupportedIn (subset_univ _) (exists_circW hg n z r).choose
  else 0

theorem circW_apply {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) (y : ℂ) :
    circW g n z r y = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * bumpTest n (circleMap z r θ) y := by
  simp only [circW, hg, ↓reduceDIte]
  show (2 * Real.pi)⁻¹ * (exists_circW hg n z r).choose y = _
  rw [(exists_circW hg n z r).choose_spec.1 y]

theorem apply_circW {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) (f : DistC) :
    f (circW g n z r) = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * f (bumpTest n (circleMap z r θ)) := by
  simp only [circW, hg, ↓reduceDIte]
  rw [map_smul]
  have := (exists_circW hg n z r).choose_spec.2 (f.comp (TestFunction.ofSupportedInCLM ℝ (subset_univ _)))
  simp_rw [comp_bumpCurve] at this
  rw [smul_eq_mul]
  congr 1


open scoped Real

/-! ### Basic facts on the mollifiers -/

theorem continuous_bumpTest_pair (n : ℕ) : Continuous fun p : ℂ × ℂ => bumpTest n p.1 p.2 := by
  have : (fun p : ℂ × ℂ => bumpTest n p.1 p.2) = fun p => bumpTest n 0 (p.2 - p.1) := by
    funext p; exact bumpTest_eq_sub n p.1 p.2
  rw [this]
  exact (bumpTest n 0).continuous.comp (continuous_snd.sub continuous_fst)

theorem integrable_bumpTest_mul (n : ℕ) (x : ℂ) {F : ℂ → ℝ} (hF : Continuous F) :
    Integrable fun y => bumpTest n x y * F y :=
  ((bumpTest n x).continuous.mul hF).integrable_of_hasCompactSupport
    ((bumpTest n x).hasCompactSupport.mul_right)

/-- the mollifier `ψ_{n,c}` is an approximate identity against Lipschitz functions -/
theorem abs_integral_bumpTest_mul_sub_le (n : ℕ) (c : ℂ) {F : ℂ → ℝ} (hF : Continuous F) {L : ℝ}
    (hL : ∀ x y, |F x - F y| ≤ L * ‖x - y‖) :
    |(∫ y, bumpTest n c y * F y) - F c| ≤ L * (2 : ℝ)⁻¹ ^ n := by
  have h1 : ∫ y, bumpTest n c y * F c = F c := by
    rw [integral_mul_const, integral_bumpTest', one_mul]
  have h2 : (∫ y, bumpTest n c y * F y) - F c = ∫ y, bumpTest n c y * (F y - F c) := by
    rw [← h1, ← integral_sub (integrable_bumpTest_mul n c hF) (integrable_bumpTest_mul n c continuous_const)]
    simp_rw [mul_sub]
    rw [h1]
  rw [h2]
  have hL0 : 0 ≤ L := by
    have := hL 0 1
    have h3 : 0 ≤ |F 0 - F 1| := abs_nonneg _
    by_contra hneg
    push Not at hneg
    have : L * ‖(0 : ℂ) - 1‖ < 0 := mul_neg_of_neg_of_pos hneg (by simp)
    linarith
  refine (abs_integral_le_integral_abs).trans ?_
  have hbd : ∀ y, |bumpTest n c y * (F y - F c)| ≤ bumpTest n c y * (L * (2 : ℝ)⁻¹ ^ n) := by
    intro y
    by_cases hb0 : bumpTest n c y = 0
    · rw [hb0]; simp
    · rw [abs_mul, abs_of_nonneg (bumpTest_nonneg n c y)]
      refine mul_le_mul_of_nonneg_left ?_ (bumpTest_nonneg n c y)
      have hd : dist y c < (2 : ℝ)⁻¹ ^ n := by
        by_contra hh; exact hb0 (bumpTest_eq_zero_of_le n (not_lt.mp hh))
      calc |F y - F c| ≤ L * ‖y - c‖ := hL y c
        _ ≤ L * (2 : ℝ)⁻¹ ^ n := by gcongr; rw [← dist_eq_norm]; exact hd.le
  calc ∫ y, |bumpTest n c y * (F y - F c)| ≤ ∫ y, bumpTest n c y * (L * (2 : ℝ)⁻¹ ^ n) := by
        refine integral_mono ?_ ?_ hbd
        · exact (integrable_bumpTest_mul n c (hF.sub continuous_const)).abs
        · exact (integrable_bumpTest_mul n c continuous_const)
    _ = L * (2 : ℝ)⁻¹ ^ n := by rw [integral_mul_const, integral_bumpTest', one_mul]

theorem integrable_swap_theta {G : ℝ → ℂ → ℝ} (hG : Continuous fun p : ℝ × ℂ => G p.1 p.2) {K : Set ℂ}
    (hK : IsCompact K) (hsupp : ∀ θ y, y ∉ K → G θ y = 0) {k : ℂ → ℝ}
    (hkm : AEStronglyMeasurable k volume) (hk : IntegrableOn k K) :
    Integrable (fun p : ℝ × ℂ => G p.1 p.2 * k p.2)
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
  set μθ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi)) with hμθ
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ K, |G p.1 p.2| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℂ => G p.1 p.2) hG.continuousOn
    exact ⟨max M 0, le_max_right _ _, fun p hp => by
      have := hM p hp
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)⟩
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hb : Integrable (fun y : ℂ => M * K.indicator (fun y => ‖k y‖) y) volume := by
    refine Integrable.const_mul ?_ M
    rw [integrable_indicator_iff hKm]
    exact hk.norm
  refine Integrable.mono' (hb.comp_snd μθ) ?_ ?_
  · exact (hG.measurable.aestronglyMeasurable.mul (hkm.comp_snd))
  · have hθ : ∀ᵐ p : ℝ × ℂ ∂(μθ.prod volume), p.1 ∈ Ioc 0 (2 * Real.pi) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hθ] with p hp
    by_cases hy : p.2 ∈ K
    · rw [Set.indicator_of_mem hy, norm_mul]
      exact mul_le_mul_of_nonneg_right (by
        rw [Real.norm_eq_abs]; exact hM p ⟨⟨hp.1.le, hp.2⟩, hy⟩) (norm_nonneg _)
    · rw [hsupp p.1 p.2 hy, zero_mul, norm_zero, Set.indicator_of_notMem hy, mul_zero]

/-- Fubini for a jointly continuous family supported in `[0, 2π] × K` against a function integrable on `K`. -/
theorem integral_swap_theta {G : ℝ → ℂ → ℝ} (hG : Continuous fun p : ℝ × ℂ => G p.1 p.2) {K : Set ℂ}
    (hK : IsCompact K) (hsupp : ∀ θ y, y ∉ K → G θ y = 0) {k : ℂ → ℝ}
    (hkm : AEStronglyMeasurable k volume) (hk : IntegrableOn k K) :
    ∫ y, (∫ θ in (0 : ℝ)..2 * Real.pi, G θ y) * k y =
      ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ y, G θ y * k y := by
  have hint := integrable_swap_theta hG hK hsupp hkm hk
  have hs := integral_integral_swap (f := fun θ y => G θ y * k y) hint
  have e1 : ∀ y, (∫ θ in (0 : ℝ)..2 * Real.pi, G θ y) * k y =
      ∫ θ in (0 : ℝ)..2 * Real.pi, G θ y * k y := fun y => by
    rw [intervalIntegral.integral_mul_const]
  simp_rw [e1, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact hs.symm

theorem intervalIntegrable_swap_theta {G : ℝ → ℂ → ℝ} (hG : Continuous fun p : ℝ × ℂ => G p.1 p.2)
    {K : Set ℂ} (hK : IsCompact K) (hsupp : ∀ θ y, y ∉ K → G θ y = 0) {k : ℂ → ℝ}
    (hkm : AEStronglyMeasurable k volume) (hk : IntegrableOn k K) :
    IntervalIntegrable (fun θ => ∫ y, G θ y * k y) volume 0 (2 * Real.pi) := by
  have hint := integrable_swap_theta hG hK hsupp hkm hk
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  exact hint.integral_prod_left

theorem continuous_wBump_pair {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) :
    Continuous fun p : ℝ × ℂ => g p.1 * bumpTest n (circleMap z r p.1) p.2 :=
  (hg.comp continuous_fst).mul ((continuous_bumpTest_pair n).comp
    (((continuous_circleMap z r).comp continuous_fst).prodMk continuous_snd))

theorem bumpTest_circleMap_eq_zero (n : ℕ) (z : ℂ) (r : ℝ) (θ : ℝ) {y : ℂ}
    (hy : y ∉ closedBall z (|r| + 1)) : bumpTest n (circleMap z r θ) y = 0 := by
  by_contra h
  exact hy (support_bumpTest_circle n z r θ (Function.mem_support.mpr h))

theorem integral_circW_mul {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) {F : ℂ → ℝ}
    (hF : Continuous F) :
    ∫ y, circW g n z r y * F y = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      g θ * ∫ y, bumpTest n (circleMap z r θ) y * F y := by
  have h1 : ∀ y, circW g n z r y * F y = (2 * Real.pi)⁻¹ *
      ((∫ θ in (0 : ℝ)..2 * Real.pi, g θ * bumpTest n (circleMap z r θ) y) * F y) := by
    intro y; rw [circW_apply hg]; ring
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  rw [integral_swap_theta (G := fun θ y => g θ * bumpTest n (circleMap z r θ) y)
    (continuous_wBump_pair hg n z r) (isCompact_closedBall z (|r| + 1))
    (fun θ y hy => by simp [bumpTest_circleMap_eq_zero n z r θ hy]) hF.aestronglyMeasurable
    (hF.continuousOn.integrableOn_compact (isCompact_closedBall z (|r| + 1)))]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [← integral_const_mul]
  congr 1; funext y; ring

theorem integral_circW {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) :
    ∫ y, circW g n z r y = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ := by
  have := integral_circW_mul hg n z r (F := fun _ => 1) continuous_const
  simpa [integral_bumpTest'] using this

/-- pointwise bound `|circW g| ≤ circW |g|` -/
theorem abs_circW_le {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) (y : ℂ) :
    |circW g n z r y| ≤ circW (fun θ => |g θ|) n z r y := by
  rw [circW_apply hg, circW_apply hg.abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
  refine le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_)
  rw [abs_mul, abs_of_nonneg (bumpTest_nonneg n _ y)]

theorem integral_abs_circW_le {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ θ, |g θ| ≤ B) (n : ℕ)
    (z : ℂ) (r : ℝ) : ∫ y, |circW g n z r y| ≤ B := by
  have hi : Integrable (circW g n z r) := integrable_testC _
  have hi' : Integrable (circW (fun θ => |g θ|) n z r) := integrable_testC _
  calc ∫ y, |circW g n z r y| ≤ ∫ y, circW (fun θ => |g θ|) n z r y :=
        integral_mono hi.abs hi' (abs_circW_le hg n z r)
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, |g θ| := integral_circW hg.abs n z r
    _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, B := by
        gcongr
        exact intervalIntegral.integral_mono_on (by positivity) (hg.abs.intervalIntegrable _ _)
          intervalIntegrable_const fun θ _ => hB θ
    _ = B := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp; ring

/-- the pairing of `circW` with a Lipschitz function is close to the circle integral -/
theorem abs_integral_circW_mul_sub_le {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ θ, |g θ| ≤ B)
    (n : ℕ) (z : ℂ) (r : ℝ) {F : ℂ → ℝ} (hF : Continuous F) {L : ℝ}
    (hL : ∀ x y, |F x - F y| ≤ L * ‖x - y‖) :
    |(∫ y, circW g n z r y * F y) - (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * F (circleMap z r θ)|
      ≤ B * (L * (2 : ℝ)⁻¹ ^ n) := by
  have hK := isCompact_closedBall z (|r| + 1)
  have i1 : IntervalIntegrable (fun θ => ∫ y, (g θ * bumpTest n (circleMap z r θ) y) * F y) volume 0
      (2 * Real.pi) :=
    intervalIntegrable_swap_theta (G := fun θ y => g θ * bumpTest n (circleMap z r θ) y)
      (continuous_wBump_pair hg n z r) hK
      (fun θ y hy => by simp [bumpTest_circleMap_eq_zero n z r θ hy]) hF.aestronglyMeasurable
      (hF.continuousOn.integrableOn_compact hK)
  have i1' : IntervalIntegrable (fun θ => g θ * ∫ y, bumpTest n (circleMap z r θ) y * F y) volume 0
      (2 * Real.pi) := by
    refine i1.congr fun θ _ => ?_
    rw [← integral_const_mul]
    congr 1; funext y; ring
  have i2 : IntervalIntegrable (fun θ => g θ * F (circleMap z r θ)) volume 0 (2 * Real.pi) :=
    (hg.mul (hF.comp (continuous_circleMap z r))).intervalIntegrable _ _
  rw [integral_circW_mul hg n z r hF, ← mul_sub, ← intervalIntegral.integral_sub i1' i2,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
  have hbd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ‖g θ * (∫ y, bumpTest n (circleMap z r θ) y * F y) - g θ * F (circleMap z r θ)‖ ≤
        B * (L * (2 : ℝ)⁻¹ ^ n) := by
    intro θ _
    rw [show g θ * (∫ y, bumpTest n (circleMap z r θ) y * F y) - g θ * F (circleMap z r θ) =
      g θ * ((∫ y, bumpTest n (circleMap z r θ) y * F y) - F (circleMap z r θ)) by ring,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (hB θ) (abs_integral_bumpTest_mul_sub_le n _ hF hL) (abs_nonneg _) ?_
    exact (abs_nonneg _).trans (hB θ)
  have := intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => hbd θ (Set.uIoc_subset_uIcc hθ)
  rw [Real.norm_eq_abs] at this
  calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..2 * Real.pi, (g θ * (∫ y, bumpTest n (circleMap z r θ) y * F y) -
        g θ * F (circleMap z r θ))| ≤ (2 * Real.pi)⁻¹ * (B * (L * (2 : ℝ)⁻¹ ^ n) * |2 * Real.pi - 0|) := by
        gcongr
    _ = B * (L * (2 : ℝ)⁻¹ ^ n) := by
        rw [sub_zero, abs_of_pos (by positivity)]; field_simp

/-! ### The logarithmic potential of `circW` -/

theorem integrableOn_log_norm_sub (x : ℂ) {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (fun y => Real.log ‖x - y‖) K := by
  refine Integrable.mono' (g := fun y => ‖x - y‖ + logBallFun (x - y)) ?_ ?_
    (Eventually.of_forall fun y => by simpa using abs_log_norm_le (x - y))
  · exact (((continuous_const.sub continuous_id).norm.continuousOn.integrableOn_compact hK).add
      (integrable_logBallFun.comp_sub_left x).integrableOn)
  · exact (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable

/-- `(2π)⁻¹ ∫_0^{2π} g(θ) log |z + r e^{iθ} - u| dθ`, the weighted circle log-potential -/
def wLogPot (g : ℝ → ℝ) (z : ℂ) (r : ℝ) (u : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g θ * Real.log ‖circleMap z r θ - u‖

theorem logPot_circW {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) (r : ℝ) (x : ℂ) :
    logPot (circW g n z r) x = -∫ t, bumpTest n 0 t * wLogPot g z r (x - t) := by
  set μθ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi)) with hμθ
  have hK := isCompact_closedBall z (|r| + 1)
  have hkm : AEStronglyMeasurable (fun y : ℂ => -Real.log ‖x - y‖) volume :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg.aestronglyMeasurable
  have hki : IntegrableOn (fun y : ℂ => -Real.log ‖x - y‖) (closedBall z (|r| + 1)) :=
    (integrableOn_log_norm_sub x hK).neg
  have hGs : ∀ θ y, y ∉ closedBall z (|r| + 1) → g θ * bumpTest n (circleMap z r θ) y = 0 :=
    fun θ y hy => by simp [bumpTest_circleMap_eq_zero n z r θ hy]
  -- step 1
  have e1 : logPot (circW g n z r) x = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      ∫ y, g θ * bumpTest n (circleMap z r θ) y * -Real.log ‖x - y‖ := by
    have h1 : ∀ y, -Real.log ‖x - y‖ * circW g n z r y = (2 * Real.pi)⁻¹ *
        ((∫ θ in (0 : ℝ)..2 * Real.pi, g θ * bumpTest n (circleMap z r θ) y) *
          -Real.log ‖x - y‖) := by
      intro y; rw [circW_apply hg]; ring
    unfold logPot
    simp_rw [h1]
    rw [integral_const_mul]
    congr 1
    exact integral_swap_theta (G := fun θ y => g θ * bumpTest n (circleMap z r θ) y)
      (continuous_wBump_pair hg n z r) hK hGs hkm hki
  -- step 2: translate
  set H : ℝ → ℂ → ℝ := fun θ t =>
    g θ * (bumpTest n 0 t * -Real.log ‖x - (t + circleMap z r θ)‖) with hH
  have e2 : ∀ θ : ℝ, ∫ y, g θ * bumpTest n (circleMap z r θ) y * -Real.log ‖x - y‖ =
      ∫ t, H θ t := by
    intro θ
    rw [← integral_add_right_eq_self _ (circleMap z r θ)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hH]
    rw [bumpTest_eq_sub, add_sub_cancel_right]
    ring
  -- integrability of H
  have hint : Integrable (fun p : ℝ × ℂ => H p.1 p.2) (μθ.prod volume) := by
    have hF' := integrable_swap_theta (G := fun θ y => g θ * bumpTest n (circleMap z r θ) y)
      (continuous_wBump_pair hg n z r) hK hGs hkm hki
    have hmp : MeasurePreserving (fun p : ℝ × ℂ => (p.1, p.2 + circleMap z r p.1))
        (μθ.prod volume) (μθ.prod volume) := by
      refine MeasurePreserving.skew_product (g := fun θ t => t + circleMap z r θ)
        (MeasurePreserving.id μθ) ?_ (Eventually.of_forall fun θ => ?_)
      · exact (measurable_snd.add ((continuous_circleMap z r).measurable.comp measurable_fst))
      · exact map_add_right_eq_self volume _
    have := hmp.integrable_comp_of_integrable hF'
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Function.comp, hH]
    rw [bumpTest_eq_sub, add_sub_cancel_right]
    ring
  have hs := integral_integral_swap (f := fun θ t => H θ t) hint
  rw [e1]
  simp_rw [e2]
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← hμθ, hs]
  have e3 : ∀ t : ℂ, ∫ θ, H θ t ∂μθ = bumpTest n 0 t * -((2 * Real.pi) * wLogPot g z r (x - t)) := by
    intro t
    have : ∀ θ : ℝ, H θ t = bumpTest n 0 t * -(g θ * Real.log ‖circleMap z r θ - (x - t)‖) := by
      intro θ
      simp only [hH]
      have : ‖x - (t + circleMap z r θ)‖ = ‖circleMap z r θ - (x - t)‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [this]; ring
    simp_rw [this]
    rw [integral_const_mul, integral_neg, hμθ, ← intervalIntegral.integral_of_le
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi), wLogPot]
    congr 2
    field_simp
  simp_rw [e3]
  rw [← integral_const_mul]
  have : ∀ t : ℂ, (2 * Real.pi)⁻¹ * (bumpTest n 0 t * -(2 * Real.pi * wLogPot g z r (x - t))) =
      -(bumpTest n 0 t * wLogPot g z r (x - t)) := by
    intro t; field_simp
  simp_rw [this]
  rw [integral_neg]

end LQGBallBdyDim
