import LQGBallBdyDim.Internal.Sec5.WeylCompare
import LQGBallBdyDim.Internal.Sec4.Modes.CircleLimit
import LQGBallBdyDim.Internal.Sec4.Lemma43Trace

/-!
# Lemma 5.6 (tools): traces of a shifted field `f + g`

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359), audit S3-04.

If the defining limits of the circle average and of the circle modes of `f` at radius `r` exist
(`TraceReg f z r`, true a.s. for a whole-plane GFF, `ae_traceReg`) and the continuous function `g` vanishes on
the circle `∂B_r(z)`, then `f + g` has the same trace there: `circTrace z r (addFun f g) = circTrace z r f`
(`circTrace_addFun_of_zero`).  More generally the circle average moves by the classical circle average of `g`
(`circleAvg_addFun`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- the defining limits of the circle average and of every circle mode of `f` on `∂B_r(z)` exist -/
def TraceReg (f : DistC) (z : ℂ) (r : ℝ) : Prop :=
  CircReg f z r ∧ ∀ (b : Bool) (k : ℕ), 1 ≤ k →
    ∃ a : ℝ, Tendsto (fun n => circlePairN f z r (modeW b k) n) atTop (𝓝 a)

theorem ae_traceReg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, TraceReg (h ω) z r := by
  have h1 := ae_circReg hh z hr
  have h2 : ∀ᵐ ω ∂P, ∀ (b : Bool) (k : ℕ), 1 ≤ k → ∃ a : ℝ,
      Tendsto (fun n => circlePairN (h ω) z r (modeW b k) n) atTop (𝓝 a) := by
    rw [ae_all_iff]; intro b
    rw [ae_all_iff]; intro k
    by_cases hk : 1 ≤ k
    · filter_upwards [ae_tendsto_circlePairN hh b hk hr z] with ω hω _ using ⟨_, hω⟩
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  filter_upwards [h1, h2] with ω a b using ⟨a, b⟩

/-- regularity at every radius of a set -/
def TraceRegOn (f : DistC) (z : ℂ) (S : Set ℝ) : Prop := ∀ r ∈ S, 0 < r → TraceReg f z r

theorem ae_traceRegOn {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ ω ∂P, TraceRegOn (h ω) z S := by
  have : ∀ᵐ ω ∂P, ∀ r ∈ S, 0 < r → TraceReg (h ω) z r := by
    rw [ae_ball_iff hS]
    intro r _
    by_cases hr : 0 < r
    · filter_upwards [ae_traceReg hh z hr] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun _ h => absurd h hr
  exact this

/-! ### Mollified pairings of a continuous function -/

theorem circlePairN_ofCont_tendsto (g : C(ℂ, ℝ)) {w : ℝ → ℝ} (hw : Continuous w) (z : ℂ) (r : ℝ) :
    Tendsto (fun n => circlePairN (ofCont g) z r w n) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * g (circleMap z r θ))) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall z (|r| + 1)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hw.continuousOn
  have hM' : ∀ θ, ∀ y ∈ closedBall (circleMap z r θ) 1, |g y| ≤ M := by
    intro θ y hy
    have := hM y ?_
    · simpa [Real.norm_eq_abs] using this
    rw [mem_closedBall] at hy ⊢
    have h2 : dist (circleMap z r θ) z = |r| := by simp [dist_eq_norm, circleMap_sub_center]
    linarith [dist_triangle y (circleMap z r θ) z]
  unfold circlePairN
  refine Tendsto.const_mul _ ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => W * M) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n => ?_
    have h1 := (CircleAvg.circleIntegrable_pairing (ofCont g) n z r)
    exact hw.aestronglyMeasurable.mul h1.def'.aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun θ hθ => ?_
    have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ; exact ⟨hθ.1.le, hθ.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hw1 : |w θ| ≤ W := by simpa [Real.norm_eq_abs] using hW θ hθ'
    have hg1 := CircleAvg.abs_ofCont_bumpTest_le g n (hM' θ)
    exact mul_le_mul hw1 hg1 (abs_nonneg _) ((abs_nonneg _).trans hw1)
  · exact Eventually.of_forall fun θ _ =>
      (CircleAvg.tendsto_ofCont_bumpTest g _).const_mul (w θ)

theorem circlePairN_add (f F : DistC) {w : ℝ → ℝ} (hw : Continuous w) (z : ℂ) (r : ℝ) (n : ℕ) :
    circlePairN (f + F) z r w n = circlePairN f z r w n + circlePairN F z r w n := by
  unfold circlePairN
  rw [← mul_add]
  congr 1
  have h1 : IntervalIntegrable (fun θ => w θ * f (bumpTest n (circleMap z r θ))) volume 0 (2 * Real.pi) :=
    IntervalIntegrable.continuousOn_mul
      (CircleAvg.circleIntegrable_pairing f n z r : IntervalIntegrable _ volume 0 (2 * Real.pi)) hw.continuousOn
  have h2 : IntervalIntegrable (fun θ => w θ * F (bumpTest n (circleMap z r θ))) volume 0 (2 * Real.pi) :=
    IntervalIntegrable.continuousOn_mul
      (CircleAvg.circleIntegrable_pairing F n z r : IntervalIntegrable _ volume 0 (2 * Real.pi)) hw.continuousOn
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [mul_add]

/-- the pairing of `f + g` with a continuous weight on a circle -/
theorem circlePair_addFun {f : DistC} {z : ℂ} {r : ℝ} {w : ℝ → ℝ} (hw : Continuous w) {a : ℝ}
    (ha : Tendsto (fun n => circlePairN f z r w n) atTop (𝓝 a)) (g : C(ℂ, ℝ)) :
    circlePair (addFun f g) z r w =
      circlePair f z r w + (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * g (circleMap z r θ) := by
  have h1 : Tendsto (fun n => circlePairN (addFun f g) z r w n) atTop
      (𝓝 (a + (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * g (circleMap z r θ))) := by
    have e : (fun n => circlePairN (addFun f g) z r w n) =
        fun n => circlePairN f z r w n + circlePairN (ofCont g) z r w n := by
      funext n; exact circlePairN_add f (ofCont g) hw z r n
    rw [e]
    exact ha.add (circlePairN_ofCont_tendsto g hw z r)
  unfold circlePair
  rw [h1.limUnder_eq, ha.limUnder_eq]

/-- regularity is preserved by adding a continuous function -/
theorem TraceReg.addFun {f : DistC} {z : ℂ} {r : ℝ} (hf : TraceReg f z r) (g : C(ℂ, ℝ)) :
    TraceReg (addFun f g) z r := by
  refine ⟨(circReg_addFun hf.1 g).1, fun b k hk => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 b k hk
  refine ⟨a + (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), modeW b k θ * g (circleMap z r θ), ?_⟩
  have e : (fun n => circlePairN (LQGMetric.addFun f g) z r (modeW b k) n) =
      fun n => circlePairN f z r (modeW b k) n + circlePairN (ofCont g) z r (modeW b k) n := by
    funext n; exact circlePairN_add f (ofCont g) (continuous_modeW b k) z r n
  rw [e]
  exact ha.add (circlePairN_ofCont_tendsto g (continuous_modeW b k) z r)

theorem circlePair_eq_zero_of_vanish (g : C(ℂ, ℝ)) {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (w : ℝ → ℝ)
    (hg : ∀ u ∈ sphere z r, g u = 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), w θ * g (circleMap z r θ) = 0 := by
  have : ∀ θ : ℝ, g (circleMap z r θ) = 0 := fun θ => hg _ (circleMap_mem_sphere z hr θ)
  simp [this]

theorem circleAverage_eq_zero_of_vanish (g : C(ℂ, ℝ)) {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ u ∈ sphere z r, g u = 0) : Real.circleAverage g z r = 0 := by
  have : ∀ θ : ℝ, g (circleMap z r θ) = 0 := fun θ => hg _ (circleMap_mem_sphere z hr θ)
  simp [Real.circleAverage_def, this]

theorem cmode_zero (f : DistC) (z : ℂ) (r : ℝ) : cmode f z r 0 = 2 * circleAvg f r z := by
  unfold cmode
  have : (fun θ : ℝ => Real.cos (((0 : ℕ) : ℝ) * θ)) = fun _ => 1 := by funext θ; simp
  rw [this, circlePair_one]

theorem smode_zero (f : DistC) (z : ℂ) (r : ℝ) : smode f z r 0 = 0 := by
  unfold smode circlePair
  have : (fun θ : ℝ => Real.sin (((0 : ℕ) : ℝ) * θ)) = fun _ => 0 := by funext θ; simp
  have h0 : circlePairN f z r (fun _ => 0) = fun _ => 0 := by funext n; simp [circlePairN]
  rw [this, h0, (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq]
  simp

theorem circleAvg_addFun {f : DistC} {z : ℂ} {r : ℝ} (hf : CircReg f z r) (g : C(ℂ, ℝ)) :
    circleAvg (addFun f g) r z = circleAvg f r z + Real.circleAverage g z r :=
  (circReg_addFun hf g).2

/-- **the trace of `f + g` on `∂B_r(z)` is that of `f` if `g` vanishes on the circle** -/
theorem circTrace_addFun_of_zero {f : DistC} {z : ℂ} {r : ℝ} (hr : 0 < r) (hf : TraceReg f z r)
    {g : C(ℂ, ℝ)} (hg : ∀ u ∈ sphere z r, g u = 0) :
    circTrace z r (addFun f g) = circTrace z r f := by
  have hav := circleAvg_addFun hf.1 g
  rw [circleAverage_eq_zero_of_vanish g hr.le hg, add_zero] at hav
  have hc : ∀ (b : Bool) (k : ℕ), 1 ≤ k →
      circlePair (addFun f g) z r (modeW b k) = circlePair f z r (modeW b k) := by
    intro b k hk
    obtain ⟨a, ha⟩ := hf.2 b k hk
    rw [circlePair_addFun (continuous_modeW b k) ha g,
      circlePair_eq_zero_of_vanish g hr.le _ hg]
    simp
  unfold circTrace
  have hcm : ∀ k, cmode (addFun f g) z r k = cmode f z r k := fun k => by
    by_cases hk : 1 ≤ k
    · unfold cmode
      rw [show (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) = modeW true k from rfl, hc true k hk]
    · obtain rfl : k = 0 := by omega
      rw [cmode_zero, cmode_zero, hav]
  have hsm : ∀ k, smode (addFun f g) z r k = smode f z r k := fun k => by
    by_cases hk : 1 ≤ k
    · unfold smode
      rw [show (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) = modeW false k from rfl, hc false k hk]
    · obtain rfl : k = 0 := by omega
      rw [smode_zero, smode_zero]
  simp only [hav, hcm, hsm]

end LQGBallBdyDim
