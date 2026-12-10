import LQGBallBdyDim.Internal.Sec4.Modes.ModeSeries

/-!
# Boundedness of the continuous extensions `harmOutExt`, `harmInExt`

Gwynne, arXiv:1909.08588, §4.1.2.  Under linear growth of the Fourier modes (`ModeGrowth`, a.s. by
`ae_mode_growth`) the extensions `harmOutExt f z a b m`, `harmInExt f z a b m` of the harmonic parts to `ℂ`
are bounded functions (the extension depends on `u` only through the clamped radius and the direction vector,
and the radial weights decay geometrically).  This is what lets the Weyl-scaled metric `D (h^{out})` inherit
bounded compactness from `D h` (`AeGood.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal Topology

namespace LQGBallBdyDim

theorem abs_outTerm_le {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m < b)
    (hG : ModeGrowth f z b A) (k : ℕ) (u : ℂ) :
    |outTerm f z a b m k u| ≤ (m / b) ^ k / (1 - (a / b) ^ 2) * (2 * A * k) := by
  have hab : a < b := lt_of_le_of_lt ham hmb
  have hc := one_sub_sq_pos ha hab
  have hA := hG.nonneg
  by_cases hk : k = 0
  · subst hk; simp [outTerm, outW]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  obtain ⟨hr1, hr2⟩ := clampR_mem ham ‖u - z‖
  have hw := abs_outW_le ha hab hr1 hr2 hmb k
  obtain ⟨hre, him⟩ := abs_dirVec_pow_le_one z ha u k
  obtain ⟨hC, hS⟩ := hG k hk1
  have hbr : |cmode f z b k * (dirVec z a u ^ k).re + smode f z b k * (dirVec z a u ^ k).im| ≤ 2 * A * k := by
    calc _ ≤ |cmode f z b k * (dirVec z a u ^ k).re| + |smode f z b k * (dirVec z a u ^ k).im| :=
          abs_add_le _ _
      _ ≤ A * k + A * k := by
          rw [abs_mul, abs_mul]
          refine add_le_add ?_ ?_
          · calc _ ≤ |cmode f z b k| * 1 := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
              _ ≤ A * k := by rw [mul_one]; exact hC
          · calc _ ≤ |smode f z b k| * 1 := mul_le_mul_of_nonneg_left him (abs_nonneg _)
              _ ≤ A * k := by rw [mul_one]; exact hS
      _ = 2 * A * k := by ring
  unfold outTerm
  rw [abs_mul]
  exact mul_le_mul hw hbr (abs_nonneg _) (div_nonneg (pow_nonneg (div_nonneg (ha.le.trans ham) (ha.le.trans hab.le)) _) hc.le)

theorem abs_inTerm_le {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a < m) (hmb : m ≤ b)
    (hG : ModeGrowth f z a A) (k : ℕ) (u : ℂ) :
    |inTerm f z a b m k u| ≤ (a / m) ^ k / (1 - (a / b) ^ 2) * (2 * A * k) := by
  have hab : a < b := lt_of_lt_of_le ham hmb
  have hc := one_sub_sq_pos ha hab
  have hA := hG.nonneg
  have hm : 0 < m := ha.trans ham
  by_cases hk : k = 0
  · subst hk; simp [inTerm, inW]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  obtain ⟨hr1, hr2⟩ := clampR_mem hmb ‖u - z‖
  have hw := abs_inW_le ha hab hr1 hr2 ham k
  obtain ⟨hre, him⟩ := abs_dirVec_pow_le_one z hm u k
  obtain ⟨hC, hS⟩ := hG k hk1
  have hbr : |cmode f z a k * (dirVec z m u ^ k).re + smode f z a k * (dirVec z m u ^ k).im| ≤ 2 * A * k := by
    calc _ ≤ |cmode f z a k * (dirVec z m u ^ k).re| + |smode f z a k * (dirVec z m u ^ k).im| :=
          abs_add_le _ _
      _ ≤ A * k + A * k := by
          rw [abs_mul, abs_mul]
          refine add_le_add ?_ ?_
          · calc _ ≤ |cmode f z a k| * 1 := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
              _ ≤ A * k := by rw [mul_one]; exact hC
          · calc _ ≤ |smode f z a k| * 1 := mul_le_mul_of_nonneg_left him (abs_nonneg _)
              _ ≤ A * k := by rw [mul_one]; exact hS
      _ = 2 * A * k := by ring
  unfold inTerm
  rw [abs_mul]
  exact mul_le_mul hw hbr (abs_nonneg _) (div_nonneg (pow_nonneg (div_nonneg ha.le hm.le) _) hc.le)

theorem summable_geomTerm {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (c A : ℝ) :
    Summable fun k : ℕ => q ^ k / c * (2 * A * k) := by
  have := summable_mul_geom h0 h1 (2 * A / c)
  refine this.congr fun k => ?_
  ring

/-- the continuous extension `harmOutExt` is bounded, given linear growth of the modes -/
theorem exists_abs_harmOutExt_le {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a ≤ m)
    (hmb : m < b) (hG : ModeGrowth f z b A) : ∃ B : ℝ, ∀ u, |harmOutExt f z a b m u| ≤ B := by
  have hab : a < b := lt_of_le_of_lt ham hmb
  have hb : 0 < b := ha.trans hab
  have hm : 0 < m := ha.trans_le ham
  have hc := one_sub_sq_pos ha hab
  have hq0 : 0 ≤ m / b := by positivity
  have hq1 : m / b < 1 := (div_lt_one hb).2 hmb
  have hsum := summable_geomTerm hq0 hq1 (1 - (a / b) ^ 2) A
  obtain ⟨g, hg⟩ := exists_tendsto_partOut ha ham hmb hG
  have hE : harmOutExt f z a b m = g := hg.limUnder_eq
  refine ⟨∑' k : ℕ, (m / b) ^ k / (1 - (a / b) ^ 2) * (2 * A * k), fun u => ?_⟩
  rw [hE]
  have hu : Tendsto (fun N => partOut f z a b m N u) atTop (𝓝 (g u)) :=
    ((continuous_eval_const (F := C(ℂ, ℝ)) u).tendsto g).comp hg
  refine le_of_tendsto' ((continuous_abs.tendsto _).comp hu) fun N => ?_
  simp only [Function.comp, partOut, ha, dite_true, ContinuousMap.coe_mk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => abs_outTerm_le ha ham hmb hG k u).trans ?_
  exact hsum.sum_le_tsum _ fun k _ => by
    have hA := hG.nonneg
    exact mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) hc.le) (by positivity)

/-- the continuous extension `harmInExt` is bounded, given linear growth of the modes -/
theorem exists_abs_harmInExt_le {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a < m)
    (hmb : m ≤ b) (hG : ModeGrowth f z a A) : ∃ B : ℝ, ∀ u, |harmInExt f z a b m u| ≤ B := by
  have hab : a < b := lt_of_lt_of_le ham hmb
  have hb : 0 < b := ha.trans hab
  have hm : 0 < m := ha.trans ham
  have hc := one_sub_sq_pos ha hab
  have hq0 : 0 ≤ a / m := by positivity
  have hq1 : a / m < 1 := (div_lt_one hm).2 ham
  have hsum := summable_geomTerm hq0 hq1 (1 - (a / b) ^ 2) A
  obtain ⟨g, hg⟩ := exists_tendsto_partIn ha ham hmb hG
  have hE : harmInExt f z a b m = g := hg.limUnder_eq
  have hlogpos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).2 hab)
  refine ⟨|circleAvg f a z - circleAvg f b z| +
    ∑' k : ℕ, (a / m) ^ k / (1 - (a / b) ^ 2) * (2 * A * k), fun u => ?_⟩
  rw [hE]
  have hu : Tendsto (fun N => partIn f z a b m N u) atTop (𝓝 (g u)) :=
    ((continuous_eval_const (F := C(ℂ, ℝ)) u).tendsto g).comp hg
  refine le_of_tendsto' ((continuous_abs.tendsto _).comp hu) fun N => ?_
  simp only [Function.comp, partIn, hm, dite_true, ContinuousMap.coe_mk]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold inLog
    obtain ⟨hr1, hr2⟩ := clampR_mem hmb ‖u - z‖
    set ρ := clampR m b ‖u - z‖ with hρ
    have hρ0 : 0 < ρ := hm.trans_le hr1
    have h1 : 0 ≤ Real.log (b / ρ) := Real.log_nonneg ((one_le_div hρ0).2 hr2)
    have h2 : Real.log (b / ρ) ≤ Real.log (b / a) :=
      Real.log_le_log (div_pos hb hρ0) (div_le_div_of_nonneg_left hb.le ha (ham.le.trans hr1))
    rw [abs_mul]
    have : |Real.log (b / ρ) / Real.log (b / a)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg h1 hlogpos.le), div_le_one hlogpos]; exact h2
    calc _ ≤ |circleAvg f a z - circleAvg f b z| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := mul_one _
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => abs_inTerm_le ha ham hmb hG k u).trans ?_
    exact hsum.sum_le_tsum _ fun k _ => by
      have hA := hG.nonneg
      exact mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) hc.le) (by positivity)

end LQGBallBdyDim
