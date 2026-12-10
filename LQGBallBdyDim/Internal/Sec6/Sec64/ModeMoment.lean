import LQGBallBdyDim.Internal.Sec4.Modes.ModeSeries
import LQGBallBdyDim.Internal.Sec4.Modes.ModeHarmonic
import LQGBallBdyDim.Internal.Sec6.Sec64.Unif

/-!
# §6.4: uniform first-moment bounds for the harmonic parts `𝔥`, `𝔥^{out}`, `𝔥^{in}`

Gwynne, arXiv:1909.08588, proofs of Lemmas 6.10, 6.11 ("each of conditions 8, 9 simply requires an a.s. finite random
variable to be bounded by `A`").  Instead of transporting the circle modes through `u ↦ r u + z` (the modes are `limUnder`s
of mollified pairings, and the mollifier family is not scale invariant), we bound the harmonic parts by the dominating
series `modeAbsSum C q f z r = Σ_{k≥1} C q^k (|cmode_k| + |smode_k|)` whose first moment is bounded uniformly in
`(z, r)` because the modes `cmode, smode` (`k ≥ 1`) of any whole-plane GFF are centred Gaussian with variance `≤ 1`.

* `lintegral_ofReal_abs_cmode_le`, `lintegral_ofReal_abs_smode_le`: `E |cmode_k| ≤ 2`.
* `lintegral_modeAbsSum_le`, `exists_modeAbsSum_tail`: `P[modeAbsSum > t] ≤ δ` for `t = t(δ, C, q)`, uniformly.
* `ofReal_abs_modeSum_le`: `|modeSum w φ C S| ≤ Σ W_k (|C_k| + |S_k|)` when `|w_k| ≤ W_k`.
* `ofReal_abs_harmBall_le`, `ofReal_abs_harmOut_le`, `ofReal_abs_harmIn_le`: the sup bounds of the harmonic parts.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

theorem exists_pos_div_le {K δ : ℝ≥0∞} (hK : K ≠ ∞) (hδ : δ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ K / ENNReal.ofReal t ≤ δ := by
  by_cases hδt : δ = ∞
  · exact ⟨1, one_pos, by simp [hδt]⟩
  have hd : 0 < δ.toReal := ENNReal.toReal_pos hδ hδt
  refine ⟨K.toReal / δ.toReal + 1, by positivity, ENNReal.div_le_of_le_mul ?_⟩
  calc K = ENNReal.ofReal K.toReal := (ENNReal.ofReal_toReal hK).symm
    _ ≤ ENNReal.ofReal (δ.toReal * (K.toReal / δ.toReal + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_add, mul_div_cancel₀ _ hd.ne']
        linarith
    _ = δ * ENNReal.ofReal (K.toReal / δ.toReal + 1) := by
        rw [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_toReal hδt]

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem lint_abs_circlePair_le [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (c : Bool) {k : ℕ}
    (hk : 1 ≤ k) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal |circlePair (h ω) z r (modeW c k)| ∂P ≤ 1 := by
  have hmeas := measurable_circlePair_mode hh c k z r
  obtain ⟨hlaw, -, hmem, -, hvar, -⟩ := modes_gaussian_cov hh hmeas hmeas c hk z hr c hk z hr
    (by simpa only [circlePairN_modeW_fun _ c hk] using ae_tendsto_circlePairN hh c hk hr z)
    (by simpa only [circlePairN_modeW_fun _ c hk] using ae_tendsto_circlePairN hh c hk hr z)
  have hmean : ∫ ω, circlePair (h ω) z r (modeW c k) ∂P = 0 := by
    have := integral_map (μ := P) hmeas.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [hlaw, integral_id_gaussianReal] at this
    exact this.symm
  have hcov := modeCovConst_same c c hk hk z hr hr
  simp only [and_self, ite_true, min_self, max_self, div_self hr.ne', one_pow] at hcov
  have hv := variance_eq_sub hmem
  rw [hvar, hcov, hmean] at hv
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hint : Integrable (fun ω => (circlePair (h ω) z r (modeW c k)) ^ 2) P := hmem.integrable_sq
  have h2 : ∫ ω, (circlePair (h ω) z r (modeW c k)) ^ 2 ∂P ≤ 1 := by
    simp only [Pi.pow_apply] at hv
    have : (1 : ℝ) / (4 * k) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  calc ∫⁻ ω, ENNReal.ofReal |circlePair (h ω) z r (modeW c k)| ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((1 + (circlePair (h ω) z r (modeW c k)) ^ 2) / 2) ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        nlinarith [sq_nonneg (|circlePair (h ω) z r (modeW c k)| - 1), sq_abs (circlePair (h ω) z r (modeW c k))]
    _ = ENNReal.ofReal (∫ ω, (1 + (circlePair (h ω) z r (modeW c k)) ^ 2) / 2 ∂P) := by
        have hi : Integrable (fun ω => (1 + (circlePair (h ω) z r (modeW c k)) ^ 2) / 2) P :=
          ((integrable_const (1 : ℝ)).add hint).div_const 2
        exact (ofReal_integral_eq_lintegral_ofReal hi
          (Filter.Eventually.of_forall fun ω => by positivity)).symm
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one, integral_div, integral_add (integrable_const _) hint]
        simp
        linarith

theorem lintegral_ofReal_abs_cmode_le [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) {k : ℕ}
    (hk : 1 ≤ k) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal |cmode (h ω) z r k| ∂P ≤ 2 := by
  have e : ∀ ω, ENNReal.ofReal |cmode (h ω) z r k| =
      2 * ENNReal.ofReal |circlePair (h ω) z r (modeW true k)| := fun ω => by
    rw [circlePair_cos_eq, abs_mul, abs_two, ENNReal.ofReal_mul (by norm_num)]; simp
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (by simp)]
  calc 2 * ∫⁻ ω, ENNReal.ofReal |circlePair (h ω) z r (modeW true k)| ∂P ≤ 2 * 1 :=
        mul_le_mul' le_rfl (lint_abs_circlePair_le hh true hk z hr)
    _ = 2 := mul_one 2

theorem lintegral_ofReal_abs_smode_le [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) {k : ℕ}
    (hk : 1 ≤ k) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal |smode (h ω) z r k| ∂P ≤ 2 := by
  have e : ∀ ω, ENNReal.ofReal |smode (h ω) z r k| =
      2 * ENNReal.ofReal |circlePair (h ω) z r (modeW false k)| := fun ω => by
    rw [circlePair_sin_eq, abs_mul, abs_two, ENNReal.ofReal_mul (by norm_num)]; simp
  simp_rw [e]
  rw [lintegral_const_mul' _ _ (by simp)]
  calc 2 * ∫⁻ ω, ENNReal.ofReal |circlePair (h ω) z r (modeW false k)| ∂P ≤ 2 * 1 :=
        mul_le_mul' le_rfl (lint_abs_circlePair_le hh false hk z hr)
    _ = 2 := mul_one 2

end Moments

/-! ### The dominating series -/

/-- weights `C q^k` for `k ≥ 1`, `0` at `k = 0` -/
def modeWt (C q : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else C * q ^ k

theorem modeWt_nonneg {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (k : ℕ) : 0 ≤ modeWt C q k := by
  unfold modeWt; split_ifs <;> positivity

theorem modeWt_le {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (k : ℕ) : modeWt C q k ≤ C * q ^ k := by
  unfold modeWt; split_ifs with h
  · positivity
  · exact le_rfl

/-- `Σ_k W_k (|cmode_k| + |smode_k|)` (`k = 0` omitted through `modeWt`) -/
def modeAbsSum (C q : ℝ) (f : DistC) (z : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (modeWt C q k) *
    (ENNReal.ofReal |cmode f z r k| + ENNReal.ofReal |smode f z r k|)

theorem measurable_modeAbsSum (C q : ℝ) (z : ℂ) (r : ℝ) : Measurable fun f : DistC => modeAbsSum C q f z r :=
  Measurable.ennreal_tsum fun k => measurable_const.mul
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_cmode z r k))).add
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_smode z r k))))

/-- the constant bounding the first moment of `modeAbsSum` -/
def modeK (C q : ℝ) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (modeWt C q k) * 4

theorem modeK_ne_top {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) : modeK C q ≠ ∞ := by
  have hs : Summable fun k : ℕ => modeWt C q k :=
    Summable.of_nonneg_of_le (modeWt_nonneg hC hq0) (modeWt_le hC hq0)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
  have : modeK C q = ENNReal.ofReal ((∑' k : ℕ, modeWt C q k) * 4) := by
    unfold modeK
    simp_rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (modeWt_nonneg hC hq0 _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (modeWt_nonneg hC hq0 k) (by norm_num))
      (hs.mul_right 4), tsum_mul_right]
  rw [this]; exact ENNReal.ofReal_ne_top

theorem lintegral_modeAbsSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (C q : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, modeAbsSum C q (h ω) z r ∂P ≤ modeK C q := by
  have hm : ∀ k, Measurable fun ω => ENNReal.ofReal |cmode (h ω) z r k| := fun k =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_cmode z r k).comp hh.measurable))
  have hs : ∀ k, Measurable fun ω => ENNReal.ofReal |smode (h ω) z r k| := fun k =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_smode z r k).comp hh.measurable))
  unfold modeAbsSum
  have hmk : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (modeWt C q k) *
      (ENNReal.ofReal |cmode (h ω) z r k| + ENNReal.ofReal |smode (h ω) z r k|)) P := fun k =>
    (measurable_const.mul ((hm k).add (hs k))).aemeasurable
  rw [lintegral_tsum hmk]
  refine ENNReal.tsum_le_tsum fun k => ?_
  have e1 : ∫⁻ ω, ENNReal.ofReal (modeWt C q k) *
      (ENNReal.ofReal |cmode (h ω) z r k| + ENNReal.ofReal |smode (h ω) z r k|) ∂P =
      ENNReal.ofReal (modeWt C q k) * ((∫⁻ ω, ENNReal.ofReal |cmode (h ω) z r k| ∂P) +
        ∫⁻ ω, ENNReal.ofReal |smode (h ω) z r k| ∂P) := by
    have hadd : Measurable fun ω => ENNReal.ofReal |cmode (h ω) z r k| + ENNReal.ofReal |smode (h ω) z r k| :=
      (hm k).add (hs k)
    rw [lintegral_const_mul _ hadd]
    congr 1
    exact lintegral_add_left (hm k) _
  rw [e1]
  by_cases hk : k = 0
  · simp [modeWt, hk]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ (2 : ℝ≥0∞) + 2 := add_le_add (lintegral_ofReal_abs_cmode_le hh hk1 z hr)
          (lintegral_ofReal_abs_smode_le hh hk1 z hr)
      _ = 4 := by norm_num

theorem prob_modeAbsSum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (C q : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    P {ω | ENNReal.ofReal t < modeAbsSum C q (h ω) z r} ≤ modeK C q / ENNReal.ofReal t := by
  have hmeas : Measurable fun ω => modeAbsSum C q (h ω) z r := (measurable_modeAbsSum C q z r).comp hh.measurable
  have hsub : {ω | ENNReal.ofReal t < modeAbsSum C q (h ω) z r} ⊆
      {ω | ENNReal.ofReal t ≤ modeAbsSum C q (h ω) z r} := fun ω hω => le_of_lt (show ENNReal.ofReal t < modeAbsSum C q (h ω) z r from hω)
  refine (measure_mono hsub).trans ?_
  refine (meas_ge_le_lintegral_div hmeas.aemeasurable (by simpa using ht) ENNReal.ofReal_ne_top).trans ?_
  exact ENNReal.div_le_div_right (lintegral_modeAbsSum_le hh C q z hr) _

/-- **Uniform tail of `modeAbsSum`.** -/
theorem exists_modeAbsSum_tail {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (z : ℂ) {r : ℝ}, 0 < r →
      P {ω | ENNReal.ofReal t < modeAbsSum C q (h ω) z r} ≤ δ := by
  obtain ⟨t, ht, hK⟩ := exists_pos_div_le (modeK_ne_top hC hq0 hq1) hδ
  exact ⟨t, ht, fun {Ω} _ P _ {h} hh z r hr => (prob_modeAbsSum_le hh C q z hr ht).trans hK⟩

/-! ### Sup bounds of the harmonic parts by `modeAbsSum` -/

theorem ofReal_abs_modeSum_le (w C S W : ℕ → ℝ) (φ : ℝ) (hW : ∀ k, |w k| ≤ W k) :
    ENNReal.ofReal |modeSum w φ C S| ≤
      ∑' k : ℕ, ENNReal.ofReal (W k) * (ENNReal.ofReal |C k| + ENNReal.ofReal |S k|) := by
  set R := ∑' k : ℕ, ENNReal.ofReal (W k) * (ENNReal.ofReal |C k| + ENNReal.ofReal |S k|) with hRdef
  by_cases hR : R = ∞
  · rw [hR]; exact le_top
  set t : ℕ → ℝ := fun k => |w k| * (|C k| + |S k|) with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k => by positivity
  have hle : ∀ k, ENNReal.ofReal (t k) ≤
      ENNReal.ofReal (W k) * (ENNReal.ofReal |C k| + ENNReal.ofReal |S k|) := fun k => by
    simp only [ht]
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hW k)) le_rfl
  have hsumT : ∑' k, ENNReal.ofReal (t k) ≤ R := ENNReal.tsum_le_tsum hle
  have hfin : ∑' k, ENNReal.ofReal (t k) ≠ ∞ := ne_top_of_le_ne_top hR hsumT
  have hsum_t : Summable t := by
    have := ENNReal.summable_toReal hfin
    simpa [ENNReal.toReal_ofReal (ht0 _)] using this
  set a : ℕ → ℝ := fun k => w k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ)) with ha
  have hab : ∀ k, ‖a k‖ ≤ t k := fun k => by
    simp only [ha, ht, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (C k), abs_nonneg (S k), abs_nonneg (Real.cos (k * φ)),
      abs_nonneg (Real.sin (k * φ)), Real.abs_cos_le_one (k * φ), Real.abs_sin_le_one (k * φ)]
  have hsa : Summable a := Summable.of_norm_bounded hsum_t hab
  have hms : modeSum w φ C S = ∑' k, a k := by
    unfold modeSum
    exact hsa.hasSum.tendsto_sum_nat.limUnder_eq
  rw [hms]
  calc ENNReal.ofReal |∑' k, a k| ≤ ENNReal.ofReal (∑' k, t k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := norm_tsum_le_tsum_norm hsa.norm
        rw [Real.norm_eq_abs] at this
        exact this.trans (Summable.tsum_le_tsum hab hsa.norm hsum_t)
    _ = ∑' k, ENNReal.ofReal (t k) := ENNReal.ofReal_tsum_of_nonneg ht0 hsum_t
    _ ≤ R := hsumT

theorem ofReal_abs_harmBall_le (f : DistC) (z : ℂ) {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : ‖u - z‖ ≤ r / 2) :
    ENNReal.ofReal |harmBall f z r u| ≤ modeAbsSum 1 (1 / 2) f z r := by
  unfold harmBall modeAbsSum
  refine ofReal_abs_modeSum_le _ _ _ (modeWt 1 (1 / 2)) _ fun k => ?_
  by_cases hk : k = 0
  · simp [hk, modeWt]
  · simp only [hk, modeWt, ↓reduceIte, abs_pow, one_mul]
    have h0 : 0 ≤ ‖u - z‖ / r := by positivity
    rw [abs_of_nonneg h0]
    exact pow_le_pow_left₀ h0 (by rw [div_le_iff₀ hr]; linarith) k

theorem ofReal_abs_harmOut_le (f : DistC) (z : ℂ) {a b m : ℝ} (ha : 0 < a) (hab : a < b) (hmb : m < b) {u : ℂ}
    (h1 : a ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ m) :
    ENNReal.ofReal |harmOut f z a b u| ≤ modeAbsSum (1 / (1 - (a / b) ^ 2)) (m / b) f z b := by
  unfold harmOut modeAbsSum
  refine ofReal_abs_modeSum_le _ _ _ (modeWt (1 / (1 - (a / b) ^ 2)) (m / b)) _ fun k => ?_
  by_cases hk : k = 0
  · simp [hk, modeWt, outW]
  · simp only [hk, modeWt, ↓reduceIte]
    have := abs_outW_le ha hab h1 h2 hmb k
    rw [one_div, inv_mul_eq_div]
    exact this

theorem ofReal_abs_harmIn_le (f : DistC) (z : ℂ) {a b m : ℝ} (ha : 0 < a) (hab : a < b) (ham : a < m) {u : ℂ}
    (h1 : m ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ b) :
    ENNReal.ofReal |harmIn f z a b u| ≤ ENNReal.ofReal |circleAvg f a z - circleAvg f b z| +
      modeAbsSum (1 / (1 - (a / b) ^ 2)) (a / m) f z a := by
  have hb : 0 < b := ha.trans hab
  have hm : 0 < m := ha.trans ham
  have hρ : 0 < ‖u - z‖ := hm.trans_le h1
  have hlog : |Real.log (b / ‖u - z‖) / Real.log (b / a)| ≤ 1 := by
    have hba : 1 < b / a := (one_lt_div ha).2 hab
    have hl0 : 0 < Real.log (b / a) := Real.log_pos hba
    have hn : 0 ≤ Real.log (b / ‖u - z‖) :=
      Real.log_nonneg ((one_le_div hρ).2 h2)
    have hle : Real.log (b / ‖u - z‖) ≤ Real.log (b / a) :=
      Real.log_le_log (div_pos hb hρ) (div_le_div_of_nonneg_left hb.le ha (ham.le.trans h1))
    rw [abs_of_nonneg (div_nonneg hn hl0.le), div_le_one hl0]
    exact hle
  have hmode := ofReal_abs_modeSum_le (inW a b ‖u - z‖) (fun k => cmode f z a k) (fun k => smode f z a k)
    (modeWt (1 / (1 - (a / b) ^ 2)) (a / m)) (Complex.arg (u - z)) (fun k => by
      by_cases hk : k = 0
      · simp [hk, modeWt, inW]
      · simp only [hk, modeWt, ↓reduceIte]
        have := abs_inW_le ha hab h1 h2 ham k
        rw [one_div, inv_mul_eq_div]
        exact this)
  unfold harmIn modeAbsSum
  set X := (circleAvg f a z - circleAvg f b z) * (Real.log (b / ‖u - z‖) / Real.log (b / a)) with hX
  set Y := modeSum (inW a b ‖u - z‖) (Complex.arg (u - z)) (fun k => cmode f z a k) (fun k => smode f z a k)
    with hY
  have hXle : |X| ≤ |circleAvg f a z - circleAvg f b z| := by
    rw [hX, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hlog
  calc ENNReal.ofReal |X + Y| ≤ ENNReal.ofReal (|X| + |Y|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal |X| + ENNReal.ofReal |Y| := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal hXle) hmode

end LQGBallBdyDim
