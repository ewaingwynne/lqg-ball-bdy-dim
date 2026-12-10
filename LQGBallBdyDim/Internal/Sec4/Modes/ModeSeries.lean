import LQGBallBdyDim.Internal.Sec4.HarmExt
import LQGBallBdyDim.Internal.Sec4.Modes.ModeGrowth

/-!
# Convergence of the Fourier series of the harmonic parts

Gwynne, arXiv:1909.08588, §4.1.2 (S2-G3).  If the modes of `f` on the relevant boundary circle grow at most
linearly, `|cmode_k|, |smode_k| ≤ A k`, then the partial sums `partOut f z a b m N` (for `0 < a ≤ m < b`)
and `partIn f z a b m N` (for `0 < a < m ≤ b`) converge in `C(ℂ, ℝ)` (even uniformly on `ℂ`, by the
Weierstrass M-test with the geometric bound of the radial weights `outW`, `inW`), so that
`harmOutExt_apply_of_tendsto`, `harmInExt_apply_of_tendsto` apply.  Almost surely the growth bound holds
(`ae_mode_growth`), see `ae_harmOutExt_apply`, `ae_harmInExt_apply`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric LQGMetric

namespace LQGBallBdyDim

theorem tendsto_cm_of_mtest (F : ℕ → C(ℂ, ℝ)) (c : C(ℂ, ℝ)) (t : ℕ → ℂ → ℝ)
    (hc : ∀ k, Continuous (t k)) {M : ℕ → ℝ} (hM : Summable M) (hb : ∀ k u, |t k u| ≤ M k)
    (hF : ∀ N u, F N u = c u + ∑ k ∈ Finset.range N, t k u) :
    ∃ g : C(ℂ, ℝ), Tendsto F atTop (𝓝 g) := by
  have hb' : ∀ k u, ‖t k u‖ ≤ M k := fun k u => by simpa using hb k u
  have hcont : Continuous fun u => c u + ∑' k, t k u :=
    c.continuous.add (continuous_tsum hc hM hb')
  refine ⟨⟨_, hcont⟩, ?_⟩
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  refine TendstoUniformly.tendstoLocallyUniformly ?_
  have h0 := Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum_nat hM hb')
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [h0 ε hε] with N hN u
  have := hN u
  simp only [hF, ContinuousMap.coe_mk, dist_add_left]
  exact this

/-- the denominator of the radial weights -/
theorem den_ge {a b : ℝ} (ha : 0 < a) (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    (b / a) ^ k * (1 - (a / b) ^ 2) ≤ (b / a) ^ k - (a / b) ^ k := by
  have hb : 0 < b := ha.trans hab
  have h1 : (a / b) ^ k = (b / a) ^ k * (a / b) ^ (2 * k) := by
    rw [pow_mul, ← mul_pow]
    rw [show b / a * (a / b) ^ 2 = a / b by field_simp]
  have h2 : (a / b) ^ (2 * k) ≤ (a / b) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (div_lt_one hb |>.2 hab).le (by omega)
  have h3 : 0 ≤ (b / a) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

theorem one_sub_sq_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < 1 - (a / b) ^ 2 := by
  have hb : 0 < b := ha.trans hab
  have : a / b < 1 := (div_lt_one hb).2 hab
  have : 0 < a / b := by positivity
  nlinarith

theorem abs_outW_le {a b ρ m : ℝ} (ha : 0 < a) (hab : a < b) (h1 : a ≤ ρ) (h2 : ρ ≤ m) (hm : m < b) (k : ℕ) :
    |outW a b ρ k| ≤ (m / b) ^ k / (1 - (a / b) ^ 2) := by
  have hb : 0 < b := ha.trans hab
  have hc := one_sub_sq_pos ha hab
  have hρ : 0 < ρ := ha.trans_le h1
  by_cases hk : k = 0
  · subst hk; simp only [outW, ↓reduceIte, abs_zero, pow_zero]; exact div_nonneg zero_le_one hc.le
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  have hd := den_ge ha hab hk1
  have hdpos : 0 < (b / a) ^ k * (1 - (a / b) ^ 2) := by positivity
  have hx : 1 ≤ ρ / a := by rw [le_div_iff₀ ha]; linarith
  have hx' : a / ρ ≤ 1 := (div_le_one hρ).2 h1
  have hx1 : (a / ρ) ^ k ≤ 1 := pow_le_one₀ (by positivity) hx'
  have hx2 : 1 ≤ (ρ / a) ^ k := one_le_pow₀ hx
  simp only [outW, hk, ↓reduceIte]
  have hn0 : 0 ≤ (ρ / a) ^ k - (a / ρ) ^ k := by linarith
  have hnle : (ρ / a) ^ k - (a / ρ) ^ k ≤ (ρ / a) ^ k := by
    have : 0 ≤ (a / ρ) ^ k := by positivity
    linarith
  rw [abs_of_nonneg (div_nonneg hn0 (by linarith))]
  calc ((ρ / a) ^ k - (a / ρ) ^ k) / ((b / a) ^ k - (a / b) ^ k)
      ≤ (ρ / a) ^ k / ((b / a) ^ k * (1 - (a / b) ^ 2)) := div_le_div₀ (by positivity) hnle hdpos hd
    _ = (ρ / b) ^ k / (1 - (a / b) ^ 2) := by
        have : (ρ / a) ^ k = (ρ / b) ^ k * (b / a) ^ k := by
          rw [← mul_pow]; congr 1; field_simp
        rw [this]; field_simp
    _ ≤ (m / b) ^ k / (1 - (a / b) ^ 2) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h2 hb.le) k)
          hc.le

theorem abs_inW_le {a b ρ m : ℝ} (ha : 0 < a) (hab : a < b) (h1 : m ≤ ρ) (h2 : ρ ≤ b) (ham : a < m) (k : ℕ) :
    |inW a b ρ k| ≤ (a / m) ^ k / (1 - (a / b) ^ 2) := by
  have hb : 0 < b := ha.trans hab
  have hc := one_sub_sq_pos ha hab
  have hm : 0 < m := ha.trans ham
  have hρ : 0 < ρ := hm.trans_le h1
  by_cases hk : k = 0
  · subst hk; simp only [inW, ↓reduceIte, abs_zero, pow_zero]; exact div_nonneg zero_le_one hc.le
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  have hd := den_ge ha hab hk1
  have hdpos : 0 < (b / a) ^ k * (1 - (a / b) ^ 2) := by positivity
  have hx : 1 ≤ b / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hx' : ρ / b ≤ 1 := (div_le_one hb).2 h2
  have hx1 : (ρ / b) ^ k ≤ 1 := pow_le_one₀ (by positivity) hx'
  have hx2 : 1 ≤ (b / ρ) ^ k := one_le_pow₀ hx
  simp only [inW, hk, ↓reduceIte]
  have hn0 : 0 ≤ (b / ρ) ^ k - (ρ / b) ^ k := by linarith
  have hnle : (b / ρ) ^ k - (ρ / b) ^ k ≤ (b / ρ) ^ k := by
    have : 0 ≤ (ρ / b) ^ k := by positivity
    linarith
  rw [abs_of_nonneg (div_nonneg hn0 (by linarith))]
  calc ((b / ρ) ^ k - (ρ / b) ^ k) / ((b / a) ^ k - (a / b) ^ k)
      ≤ (b / ρ) ^ k / ((b / a) ^ k * (1 - (a / b) ^ 2)) := div_le_div₀ (by positivity) hnle hdpos hd
    _ = (a / ρ) ^ k / (1 - (a / b) ^ 2) := by
        have : (b / ρ) ^ k = (a / ρ) ^ k * (b / a) ^ k := by
          rw [← mul_pow]; congr 1; field_simp
        rw [this]; field_simp
    _ ≤ (a / m) ^ k / (1 - (a / b) ^ 2) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left ha.le hm h1) k) hc.le

theorem norm_dirVec_le_one (z : ℂ) {a : ℝ} (ha : 0 < a) (u : ℂ) : ‖dirVec z a u‖ ≤ 1 := by
  unfold dirVec
  have hpos : 0 < max ‖u - z‖ a := lt_max_of_lt_right ha
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos]
  exact le_max_left _ _

theorem abs_dirVec_pow_le_one (z : ℂ) {a : ℝ} (ha : 0 < a) (u : ℂ) (k : ℕ) :
    |(dirVec z a u ^ k).re| ≤ 1 ∧ |(dirVec z a u ^ k).im| ≤ 1 := by
  have h : ‖dirVec z a u ^ k‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_dirVec_le_one z ha u)
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

theorem clampR_mem {lo hi : ℝ} (h : lo ≤ hi) (ρ : ℝ) : lo ≤ clampR lo hi ρ ∧ clampR lo hi ρ ≤ hi := by
  unfold clampR
  exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- linear growth of the modes at radius `r` -/
def ModeGrowth (f : DistC) (z : ℂ) (r A : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → |cmode f z r k| ≤ A * k ∧ |smode f z r k| ≤ A * k

theorem ModeGrowth.nonneg {f : DistC} {z : ℂ} {r A : ℝ} (h : ModeGrowth f z r A) : 0 ≤ A := by
  have := (abs_nonneg _).trans (h 1 le_rfl).1
  simpa using this

theorem summable_mul_geom {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (K : ℝ) :
    Summable fun k : ℕ => K * (k * q ^ k) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := q) (by rwa [Real.norm_of_nonneg h0])
  exact (this.mul_left K).congr fun k => by simp

theorem exists_tendsto_partOut {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m < b)
    (hG : ModeGrowth f z b A) : ∃ g : C(ℂ, ℝ), Tendsto (partOut f z a b m) atTop (𝓝 g) := by
  have hab : a < b := lt_of_le_of_lt ham hmb
  have hb : 0 < b := ha.trans hab
  have hm : 0 < m := ha.trans_le ham
  have hc := one_sub_sq_pos ha hab
  have hA := hG.nonneg
  refine tendsto_cm_of_mtest (partOut f z a b m) 0 (fun k u => outTerm f z a b m k u)
    (fun k => continuous_outTerm f z ha b m k)
    (M := fun k => (2 * A / (1 - (a / b) ^ 2)) * (k * (m / b) ^ k))
    (summable_mul_geom (by positivity) ((div_lt_one hb).2 hmb) _) ?_ ?_
  · intro k u
    have hρ := clampR_mem ham ‖u - z‖
    have hw := abs_outW_le ha hab hρ.1 hρ.2 hmb k
    unfold outTerm
    rw [abs_mul]
    by_cases hk : k = 0
    · subst hk; simp [outW]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    obtain ⟨g1, g2⟩ := hG k hk1
    obtain ⟨d1, d2⟩ := abs_dirVec_pow_le_one z ha u k
    have : |cmode f z b k * (dirVec z a u ^ k).re + smode f z b k * (dirVec z a u ^ k).im| ≤ 2 * A * k := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (cmode f z b k), abs_nonneg (smode f z b k), abs_nonneg (dirVec z a u ^ k).re,
        abs_nonneg (dirVec z a u ^ k).im]
    calc |outW a b (clampR a m ‖u - z‖) k| * |cmode f z b k * (dirVec z a u ^ k).re +
          smode f z b k * (dirVec z a u ^ k).im|
        ≤ ((m / b) ^ k / (1 - (a / b) ^ 2)) * (2 * A * k) :=
          mul_le_mul hw this (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · intro N u
    simp only [partOut, ha, dite_true, ContinuousMap.coe_mk, ContinuousMap.zero_apply, zero_add]

theorem exists_tendsto_partIn {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a < m) (hmb : m ≤ b)
    (hG : ModeGrowth f z a A) : ∃ g : C(ℂ, ℝ), Tendsto (partIn f z a b m) atTop (𝓝 g) := by
  have hab : a < b := lt_of_lt_of_le ham hmb
  have hb : 0 < b := ha.trans hab
  have hm : 0 < m := ha.trans ham
  have hc := one_sub_sq_pos ha hab
  have hA := hG.nonneg
  refine tendsto_cm_of_mtest (partIn f z a b m) ⟨inLog f z a b m, continuous_inLog f z a b hm⟩
    (fun k u => inTerm f z a b m k u) (fun k => continuous_inTerm f z a b hm k)
    (M := fun k => (2 * A / (1 - (a / b) ^ 2)) * (k * (a / m) ^ k))
    (summable_mul_geom (by positivity) ((div_lt_one hm).2 ham) _) ?_ ?_
  · intro k u
    have hρ := clampR_mem hmb ‖u - z‖
    have hw := abs_inW_le ha hab hρ.1 hρ.2 ham k
    unfold inTerm
    rw [abs_mul]
    by_cases hk : k = 0
    · subst hk; simp [inW]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    obtain ⟨g1, g2⟩ := hG k hk1
    obtain ⟨d1, d2⟩ := abs_dirVec_pow_le_one z hm u k
    have : |cmode f z a k * (dirVec z m u ^ k).re + smode f z a k * (dirVec z m u ^ k).im| ≤ 2 * A * k := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (cmode f z a k), abs_nonneg (smode f z a k), abs_nonneg (dirVec z m u ^ k).re,
        abs_nonneg (dirVec z m u ^ k).im]
    calc |inW a b (clampR m b ‖u - z‖) k| * |cmode f z a k * (dirVec z m u ^ k).re +
          smode f z a k * (dirVec z m u ^ k).im|
        ≤ ((a / m) ^ k / (1 - (a / b) ^ 2)) * (2 * A * k) :=
          mul_le_mul hw this (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · intro N u
    simp only [partIn, hm, dite_true, ContinuousMap.coe_mk]

/-- the continuous extension of `𝔥^{out}` agrees with `harmOut` on `a ≤ ‖u - z‖ ≤ m`, given mode growth -/
theorem harmOutExt_apply_of_growth {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a ≤ m) (hmb : m < b)
    (hG : ModeGrowth f z b A) {u : ℂ} (h1 : a ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ m) :
    harmOutExt f z a b m u = harmOut f z a b u := by
  obtain ⟨g, hg⟩ := exists_tendsto_partOut ha ham hmb hG
  exact harmOutExt_apply_of_tendsto ha hg h1 h2

theorem harmInExt_apply_of_growth {f : DistC} {z : ℂ} {a b m A : ℝ} (ha : 0 < a) (ham : a < m) (hmb : m ≤ b)
    (hG : ModeGrowth f z a A) {u : ℂ} (h1 : m ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ b) :
    harmInExt f z a b m u = harmIn f z a b u := by
  obtain ⟨g, hg⟩ := exists_tendsto_partIn ha ham hmb hG
  exact harmInExt_apply_of_tendsto (ha.trans ham) hg h1 h2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem ae_harmOutExt_apply (hh : IsWholePlaneGFF h P) (z : ℂ) {a b m : ℝ} (ha : 0 < a) (ham : a ≤ m)
    (hmb : m < b) :
    ∀ᵐ ω ∂P, ∀ u : ℂ, a ≤ ‖u - z‖ → ‖u - z‖ ≤ m → harmOutExt (h ω) z a b m u = harmOut (h ω) z a b u := by
  filter_upwards [ae_mode_growth hh z (lt_of_lt_of_le ha (ham.trans hmb.le))] with ω ⟨A, hA⟩ u h1 h2
  exact harmOutExt_apply_of_growth ha ham hmb hA h1 h2

theorem ae_harmInExt_apply (hh : IsWholePlaneGFF h P) (z : ℂ) {a b m : ℝ} (ha : 0 < a) (ham : a < m)
    (hmb : m ≤ b) :
    ∀ᵐ ω ∂P, ∀ u : ℂ, m ≤ ‖u - z‖ → ‖u - z‖ ≤ b → harmInExt (h ω) z a b m u = harmIn (h ω) z a b u := by
  filter_upwards [ae_mode_growth hh z ha] with ω ⟨A, hA⟩ u h1 h2
  exact harmInExt_apply_of_growth ha ham hmb hA h1 h2

end LQGBallBdyDim
