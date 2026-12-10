import LQGBallBdyDim.Internal.Sec6.Trace.TraceMap
import LQGMetric.Field.Measurable

/-!
# Reconstruction of a harmonic function from its trace

Gwynne, arXiv:1909.08588, Lemma 4.4 (`source/paper.txt` L1458-L1470): "the harmonic extension of the
field values on `∂U`".  `traceHarm ρ y ∈ 𝒟'(B_ρ(0))` is the distribution of the Fourier series

`recFun ρ y u = y(0,true) + Σ_{k ≥ 1} 2 ρ^{-k} (y(k,true) Re u^k + y(k,false) Im u^k)`

for traces `y` of at most geometric growth of every rate (`growthSet`, a measurable set), and `0`
otherwise.  It is a measurable map (`measurable_traceHarm`), and it inverts the trace on distributions of
harmonic functions (`traceHarm_of_harmonic`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

namespace Trace

/-- the `k`-th term of the Fourier series (mode `k + 1`) -/
def recTerm (ρ : ℝ) (y : ℕ × Bool → ℝ) (u : ℂ) (k : ℕ) : ℝ :=
  2 * (ρ ^ (k + 1))⁻¹ * (y (k + 1, true) * (u ^ (k + 1)).re + y (k + 1, false) * (u ^ (k + 1)).im)

/-- the Fourier series with coefficients `y` (limit of partial sums; junk if divergent) -/
def recFun (ρ : ℝ) (y : ℕ × Bool → ℝ) (u : ℂ) : ℝ :=
  y (0, true) + limUnder atTop fun N : ℕ => ∑ k ∈ Finset.range N, recTerm ρ y u k

/-- growth rates `1 + 1/(j+1) ↓ 1` -/
def grA (j : ℕ) : ℝ := 1 + 1 / ((j : ℝ) + 1)

theorem one_lt_grA (j : ℕ) : 1 < grA j := by
  unfold grA
  have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  linarith

/-- traces with `|y(k, ·)| = O(a^k)` for every `a > 1` -/
def growthSet : Set (ℕ × Bool → ℝ) :=
  {y | ∀ j : ℕ, ∃ M : ℕ, ∀ i : ℕ × Bool, |y i| ≤ M * grA j ^ i.1}

theorem measurableSet_growthSet : MeasurableSet growthSet := by
  have : growthSet = ⋂ j : ℕ, ⋃ M : ℕ, ⋂ i : ℕ × Bool,
      {y : ℕ × Bool → ℝ | |y i| ≤ M * grA j ^ i.1} := by
    ext y; simp [growthSet]
  rw [this]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun M => MeasurableSet.iInter fun i => ?_
  exact measurableSet_le (measurable_pi_apply i).abs measurable_const

theorem recFun_eq_of_summable {ρ : ℝ} {y : ℕ × Bool → ℝ} {u : ℂ} (h : Summable (recTerm ρ y u)) :
    recFun ρ y u = y (0, true) + ∑' k, recTerm ρ y u k := by
  unfold recFun
  rw [h.hasSum.tendsto_sum_nat.limUnder_eq]

theorem recFun_eq_of_hasSum {ρ : ℝ} {y : ℕ × Bool → ℝ} {u : ℂ} {s : ℝ}
    (h : HasSum (recTerm ρ y u) s) : recFun ρ y u = y (0, true) + s := by
  unfold recFun
  rw [h.tendsto_sum_nat.limUnder_eq]

theorem measurable_recFun (ρ : ℝ) :
    Measurable fun p : (ℕ × Bool → ℝ) × ℂ => recFun ρ p.1 p.2 := by
  have hterm : ∀ k : ℕ, Measurable fun p : (ℕ × Bool → ℝ) × ℂ => recTerm ρ p.1 p.2 k := by
    intro k
    unfold recTerm
    have h1 : Measurable fun p : (ℕ × Bool → ℝ) × ℂ => (p.2 ^ (k + 1)).re :=
      (Complex.continuous_re.comp (continuous_snd.pow _)).measurable
    have h2 : Measurable fun p : (ℕ × Bool → ℝ) × ℂ => (p.2 ^ (k + 1)).im :=
      (Complex.continuous_im.comp (continuous_snd.pow _)).measurable
    exact measurable_const.mul ((((measurable_pi_apply _).comp measurable_fst).mul h1).add
      (((measurable_pi_apply _).comp measurable_fst).mul h2))
  have hn : ∀ N : ℕ, StronglyMeasurable fun p : (ℕ × Bool → ℝ) × ℂ =>
      ∑ k ∈ Finset.range N, recTerm ρ p.1 p.2 k := fun N =>
    (Finset.measurable_sum _ fun k _ => hterm k).stronglyMeasurable
  exact ((measurable_pi_apply _).comp measurable_fst).add
    (StronglyMeasurable.limUnder (l := atTop) hn).measurable

theorem abs_recTerm_le {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ × Bool → ℝ} {a M R : ℝ} (hM : 0 ≤ M)
    (hy : ∀ i : ℕ × Bool, |y i| ≤ M * a ^ i.1) (ha : 0 < a) {u : ℂ} (hu : ‖u‖ ≤ R) (k : ℕ) :
    |recTerm ρ y u k| ≤ 4 * M * (a * R / ρ) ^ (k + 1) := by
  have hR : 0 ≤ R := (norm_nonneg u).trans hu
  have h1 : |(u ^ (k + 1)).re| ≤ R ^ (k + 1) :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu _)
  have h2 : |(u ^ (k + 1)).im| ≤ R ^ (k + 1) :=
    (Complex.abs_im_le_norm _).trans (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu _)
  have h3 := hy (k + 1, true)
  have h4 := hy (k + 1, false)
  have hpos : (0 : ℝ) < ρ ^ (k + 1) := by positivity
  unfold recTerm
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (inv_pos.2 hpos)]
  have h5 : |y (k + 1, true) * (u ^ (k + 1)).re + y (k + 1, false) * (u ^ (k + 1)).im| ≤
      2 * (M * a ^ (k + 1) * R ^ (k + 1)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have ha' : 0 ≤ M * a ^ (k + 1) := by positivity
    have e1 := mul_le_mul h3 h1 (abs_nonneg _) ha'
    have e2 := mul_le_mul h4 h2 (abs_nonneg _) ha'
    linarith
  calc 2 * (ρ ^ (k + 1))⁻¹ * |y (k + 1, true) * (u ^ (k + 1)).re + y (k + 1, false) * (u ^ (k + 1)).im|
      ≤ 2 * (ρ ^ (k + 1))⁻¹ * (2 * (M * a ^ (k + 1) * R ^ (k + 1))) := by gcongr
    _ = 4 * M * (a * R / ρ) ^ (k + 1) := by
        rw [div_pow, mul_pow]; field_simp; ring

theorem continuousOn_recFun {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ × Bool → ℝ} (hy : y ∈ growthSet) :
    ContinuousOn (recFun ρ y) (ball 0 ρ) := by
  intro u0 hu0
  rw [mem_ball_zero_iff] at hu0
  obtain ⟨R, hR1, hR2⟩ := exists_between hu0
  have hRpos : 0 < R := (norm_nonneg u0).trans_lt hR1
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ρ / R - 1 by
    rw [sub_pos, lt_div_iff₀ hRpos]; linarith)
  obtain ⟨M, hM⟩ := hy j
  set θ : ℝ := grA j * R / ρ with hθ
  have ha : 0 < grA j := lt_trans one_pos (one_lt_grA j)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hρ]
    have : grA j < ρ / R := by unfold grA; linarith
    calc grA j * R < ρ / R * R := by gcongr
      _ = ρ := by field_simp
  have hsum : Summable fun k : ℕ => 4 * (M : ℝ) * θ ^ (k + 1) :=
    ((summable_geometric_of_lt_one hθ0 hθ1).mul_left (4 * (M : ℝ) * θ)).congr fun k => by
      rw [pow_succ]; ring
  have hbd : ∀ k : ℕ, ∀ u ∈ ball (0 : ℂ) R, ‖recTerm ρ y u k‖ ≤ 4 * (M : ℝ) * θ ^ (k + 1) :=
    fun k u hu => abs_recTerm_le hρ (Nat.cast_nonneg M) hM ha (mem_ball_zero_iff.1 hu).le k
  have hc : ContinuousOn (fun u => y (0, true) + ∑' k, recTerm ρ y u k) (ball 0 R) := by
    refine continuousOn_const.add (continuousOn_tsum (fun k => ?_) hsum hbd)
    unfold recTerm
    fun_prop
  have heq : EqOn (recFun ρ y) (fun u => y (0, true) + ∑' k, recTerm ρ y u k) (ball 0 R) :=
    fun u hu => recFun_eq_of_summable
      (Summable.of_norm_bounded hsum fun k => hbd k u hu)
  exact ((hc.congr heq).continuousAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hR1))).continuousWithinAt

open scoped Classical in
/-- **Reconstruction**: the distribution on `B_ρ(0)` of the Fourier series with coefficients `y`. -/
def traceHarm (ρ : ℝ) (y : ℕ × Bool → ℝ) : DistOn (ballO 0 ρ) :=
  if y ∈ growthSet then Distribution.ofFun (ballO 0 ρ) (recFun ρ y) volume ⊤ else 0

theorem traceHarm_apply {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ × Bool → ℝ} (hy : y ∈ growthSet)
    (φ : TestOn (ballO 0 ρ)) : traceHarm ρ y φ = ∫ u, φ u * recFun ρ y u := by
  have hl : LocallyIntegrableOn (recFun ρ y) ((ballO 0 ρ : Opens ℂ) : Set ℂ) volume :=
    (continuousOn_recFun hρ hy).locallyIntegrableOn isOpen_ball.measurableSet
  simp only [traceHarm, hy, ite_true]
  rw [Distribution.ofFun_apply hl]
  rfl

theorem measurable_traceHarm {ρ : ℝ} (hρ : 0 < ρ) : Measurable (traceHarm ρ) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have hint : Measurable fun y : ℕ × Bool → ℝ => ∫ u, φ u * recFun ρ y u := by
    have hm : Measurable fun p : (ℕ × Bool → ℝ) × ℂ => φ p.2 * recFun ρ p.1 p.2 :=
      (φ.continuous.measurable.comp measurable_snd).mul (measurable_recFun ρ)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have : (fun y => traceHarm ρ y φ) =
      growthSet.indicator fun y : ℕ × Bool → ℝ => ∫ u, φ u * recFun ρ y u := by
    funext y
    by_cases hy : y ∈ growthSet
    · rw [indicator_of_mem hy, traceHarm_apply hρ hy]
    · rw [indicator_of_notMem hy]
      simp [traceHarm, hy]
  rw [this]
  exact hint.indicator measurableSet_growthSet

/-- bound of a circle mode by the supremum on the circle -/
theorem exists_abs_circInt_le {ρ : ℝ} {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ball 0 ρ)) {r : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) : ∃ B : ℝ, ∀ i : ℕ × Bool, |circInt g r i| ≤ B := by
  have hcont : Continuous fun θ : ℝ => g (circleMap 0 r θ) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hrρ
    exact ((hg _ hmem).1.continuousAt).comp (continuous_circleMap 0 r).continuousAt
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := uIcc 0 (2 * Real.pi)))
  refine ⟨C, fun i => ?_⟩
  have h1 : ‖∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * g (circleMap 0 r θ)‖ ≤
      C * |2 * Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => by
      rw [norm_mul]
      calc ‖trW i θ‖ * ‖g (circleMap 0 r θ)‖ ≤ 1 * C :=
            mul_le_mul (abs_trW_le i θ) (hC θ (uIoc_subset_uIcc hθ)) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold circInt
  rw [abs_mul, abs_of_pos (inv_pos.2 hpi)]
  rw [sub_zero, abs_of_pos hpi, Real.norm_eq_abs] at h1
  calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * g (circleMap 0 r θ)|
      ≤ (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) := by gcongr
    _ = C := by field_simp

/-- **Reconstruction inverts the trace on harmonic functions.** -/
theorem traceHarm_of_harmonic {ρ : ℝ} (hρ : 0 < ρ) {x : DistOn (ballO 0 ρ)} {g : ℂ → ℝ}
    (hx : IsFunOn (ballO 0 ρ) x g) (hg : HarmonicOnNhd g (ball 0 ρ)) {y : ℕ × Bool → ℝ}
    (hy : ∀ r : ℝ, 0 < r → r < ρ → ∀ i : ℕ × Bool, circInt g r i = (r / ρ) ^ i.1 * y i)
    (hsum : ∀ u ∈ ball (0 : ℂ) ρ, HasSum (recTerm ρ y u) (g u - y (0, true))) :
    traceHarm ρ y = x := by
  have hmem : y ∈ growthSet := by
    intro j
    have ha : 0 < grA j := lt_trans one_pos (one_lt_grA j)
    have hr : 0 < ρ / grA j := by positivity
    have hrρ : ρ / grA j < ρ := div_lt_self hρ (one_lt_grA j)
    obtain ⟨B, hB⟩ := exists_abs_circInt_le hg hr hrρ
    obtain ⟨M, hM⟩ := exists_nat_ge B
    refine ⟨M, fun i => ?_⟩
    have h1 := hy _ hr hrρ i
    have h2 : ρ / grA j / ρ = (grA j)⁻¹ := by field_simp
    rw [h2, inv_pow] at h1
    have h3 : y i = grA j ^ i.1 * circInt g (ρ / grA j) i := by
      rw [h1]; field_simp
    rw [h3, abs_mul, abs_of_pos (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB i).trans hM) (by positivity)
  ext φ
  rw [traceHarm_apply hρ hmem, hx]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : φ u = 0
  · simp [hu]
  · have humem : u ∈ ball (0 : ℂ) ρ := φ.tsupport_subset (subset_tsupport _ hu)
    simp only
    rw [recFun_eq_of_hasSum (hsum u humem)]
    ring

end Trace

end LQGBallBdyDim
