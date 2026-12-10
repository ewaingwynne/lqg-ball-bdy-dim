import LQGBallBdyDim.Internal.Sec6.Trace.TraceMap
import LQGBallBdyDim.Internal.Sec4.Modes.CircleCont
import LQGMetric.Papers.DFGPS.L2_3Tail

/-!
# Circle modes of the whole-plane GFF on and inside the circle `∂B_ρ(0)`

Gwynne, arXiv:1909.08588, §4.1.1 and Lemma 4.4 (`source/paper.txt` L1272-L1290, L1458-L1470).
For a normalized whole-plane GFF `h`:

* `bdyTrace ρ f` : the modes of `f` on the circle `∂B_ρ(0)` (index `(0,·)`: circle average);
* `ae_traceConv_field` : a.s. the inner trace of `h|_{B_ρ(0)}` exists and equals `bdyTrace ρ h`
  (a.s. convergence of the mollified modes, and continuity of the modes in the radius);
* `memLp_mode`, `integral_mode`, `tendsto_variance_mode` : the modes are centred, square integrable and
  `Var((ρ/r)^k mode_k(r) - mode_k(ρ)) → 0` along `r = trR ρ m ↑ ρ`.

Base theorems used (hard rule 13): `CircleAvg.ae_tendsto_mollAvg`, `CircleAvg.map_cInc`,
`CircleAvg.circCov_center`, `DFGPS.exists_isCircleAvgVersion` (all unconditional).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- the modes of a field on the circle `∂B_ρ(0)` -/
def bdyTrace (ρ : ℝ) (f : DistC) : ℕ × Bool → ℝ := fun i => circlePair f 0 ρ (trW i)

theorem measurable_bdyTrace (ρ : ℝ) : Measurable (bdyTrace ρ) :=
  measurable_pi_iff.2 fun i => measurable_circlePair 0 ρ (continuous_trW i)

theorem trW_of_zero {i : ℕ × Bool} (hi : i.1 = 0) : trW i = fun _ => 1 := by simp [trW, hi]

theorem trW_of_pos {i : ℕ × Bool} (hi : i.1 ≠ 0) : trW i = modeW i.2 i.1 := by simp [trW, hi]

theorem circlePair_trW_zero {i : ℕ × Bool} (hi : i.1 = 0) (f : DistC) (r : ℝ) :
    circlePair f 0 r (trW i) = circleAvg f r 0 := by
  rw [trW_of_zero hi, circlePair_one]

/-- a.s. convergence of the mollified modes -/
theorem ae_tendsto_circlePairN_trW (hh : IsWholePlaneGFF h P) (i : ℕ × Bool) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Tendsto (fun n => circlePairN (h ω) 0 r (trW i) n) atTop
      (𝓝 (circlePair (h ω) 0 r (trW i))) := by
  by_cases hi : i.1 = 0
  · rw [trW_of_zero hi]
    filter_upwards [ae_tendsto_mollAvg hh 0 hr] with ω hω
    obtain ⟨a, ha⟩ := hω
    have e : (fun n => circlePairN (h ω) 0 r (fun _ => 1) n) = fun n => mollAvg (h ω) n 0 r := by
      funext n
      simp [circlePairN, mollAvg, Real.circleAverage_def]
    have ha' : Tendsto (circlePairN (h ω) 0 r (fun _ => 1)) atTop (𝓝 a) := by
      rw [show circlePairN (h ω) 0 r (fun _ => 1) = fun n => mollAvg (h ω) n 0 r from e]
      exact ha
    have : circlePair (h ω) 0 r (fun _ => 1) = a := ha'.limUnder_eq
    rw [this]
    exact ha'
  · rw [trW_of_pos hi]
    exact ae_tendsto_circlePairN hh i.2 (Nat.one_le_iff_ne_zero.2 hi) hr 0

/-- for large `n` the trace test functions are the mollified modes -/
theorem eventually_restrictTo_trTest {ρ : ℝ} (hρ : 0 < ρ) (f : DistC) (i : ℕ × Bool) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, restrictTo (ballO 0 ρ) f (trTest ρ i m n) =
      circlePairN f 0 (trR ρ m) (trW i) n := by
  have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < ρ - trR ρ m :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (by linarith [trR_lt hρ m]))
  filter_upwards [hev] with n hn
  have hsub : tsupport (circW (trW i) n 0 (trR ρ m) : ℂ → ℝ) ⊆ ((ballO 0 ρ : Opens ℂ) : Set ℂ) :=
    (tsupport_circW_subset (continuous_trW i) n 0 (trR_pos hρ m).le).trans
      (closedBall_subset_ball (by linarith))
  unfold trTest
  rw [restrictTo_cutTest hsub, apply_circW (continuous_trW i)]
  rfl

/-- continuity of the modes in the radius, along `trR ρ m ↑ ρ` -/
theorem ae_tendsto_circlePair_trR (hh : IsWholePlaneGFF h P) {ρ : ℝ} (hρ : 0 < ρ) (i : ℕ × Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun m => circlePair (h ω) 0 (trR ρ m) (trW i)) atTop
      (𝓝 (circlePair (h ω) 0 ρ (trW i))) := by
  by_cases hi : i.1 = 0
  · obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hh
    have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, H (trR ρ m) 0 ω = circleAvg (h ω) (trR ρ m) 0 := by
      rw [ae_all_iff]; intro m
      exact hH.ae_eq _ (trR_pos hρ m) 0
    filter_upwards [hall, hH.ae_eq ρ hρ 0] with ω h1 h2
    simp only [circlePair_trW_zero hi]
    have hc : ContinuousAt (fun p : ℝ × ℂ => H p.1 p.2 ω) (ρ, 0) :=
      (hH.cont ω).continuousAt (prod_mem_nhds (Ioi_mem_nhds hρ) univ_mem)
    have hl : Tendsto (fun m : ℕ => ((trR ρ m, (0 : ℂ)) : ℝ × ℂ)) atTop (𝓝 (ρ, 0)) :=
      (tendsto_trR ρ).prodMk_nhds tendsto_const_nhds
    have := hc.tendsto.comp hl
    simp only [Function.comp_def, h1] at this
    rw [← h2]
    exact this
  · rw [trW_of_pos hi]
    obtain ⟨Y, hYc, hYe⟩ := exists_continuous_circlePair hh i.2 (Nat.one_le_iff_ne_zero.2 hi) 0
    have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, Y (trR ρ m) ω = circlePair (h ω) 0 (trR ρ m) (modeW i.2 i.1) := by
      rw [ae_all_iff]; intro m
      exact hYe _ (trR_pos hρ m)
    filter_upwards [hall, hYe ρ hρ] with ω h1 h2
    have hc : ContinuousAt (fun s => Y s ω) ρ := (hYc ω).continuousAt (Ioi_mem_nhds hρ)
    have := hc.tendsto.comp (tendsto_trR ρ)
    simp only [Function.comp_def, h1] at this
    rw [← h2]
    exact this

/-- **The inner trace of the field is its trace on the circle**, almost surely. -/
theorem ae_traceConv_field (hh : IsWholePlaneGFF h P) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, TraceConv ρ (restrictTo (ballO 0 ρ) (h ω)) (bdyTrace ρ (h ω)) := by
  have h1 : ∀ᵐ ω ∂P, ∀ (i : ℕ × Bool) (m : ℕ),
      Tendsto (fun n => circlePairN (h ω) 0 (trR ρ m) (trW i) n) atTop
        (𝓝 (circlePair (h ω) 0 (trR ρ m) (trW i))) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro m
    exact ae_tendsto_circlePairN_trW hh i (trR_pos hρ m)
  have h2 : ∀ᵐ ω ∂P, ∀ i : ℕ × Bool,
      Tendsto (fun m => circlePair (h ω) 0 (trR ρ m) (trW i)) atTop
        (𝓝 (circlePair (h ω) 0 ρ (trW i))) := by
    rw [ae_all_iff]; intro i
    exact ae_tendsto_circlePair_trR hh hρ i
  filter_upwards [h1, h2] with ω hω1 hω2 i
  refine ⟨fun m => circlePair (h ω) 0 (trR ρ m) (trW i), fun m => ?_, hω2 i⟩
  exact (hω1 i m).congr' ((eventually_restrictTo_trTest hρ (h ω) i m).mono fun n hn => hn.symm)

/-! ### Second moments -/

theorem measurable_mode (hh : IsWholePlaneGFF h P) (i : ℕ × Bool) (r : ℝ) :
    Measurable fun ω => circlePair (h ω) 0 r (trW i) :=
  (measurable_circlePair 0 r (continuous_trW i)).comp hh.measurable

theorem integral_eq_zero_of_map_gaussian [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    {v : NNReal} (hl : P.map Z = gaussianReal 0 v) : ∫ ω, Z ω ∂P = 0 := by
  have := integral_map hZ (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [← this, hl]
  exact integral_id_gaussianReal

/-- the modes are square integrable and centred -/
theorem memLp_mode [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (i : ℕ × Bool) {r : ℝ}
    (hr : 0 < r) :
    MemLp (fun ω => circlePair (h ω) 0 r (trW i)) 2 P ∧
      ∫ ω, circlePair (h ω) 0 r (trW i) ∂P = 0 := by
  have hm := (measurable_mode hh.1 i r).aemeasurable (μ := P)
  by_cases hi : i.1 = 0
  · have he : (fun ω => circlePair (h ω) 0 r (trW i)) =ᵐ[P] cInc h r 0 1 0 := by
      filter_upwards [hh.2] with ω hω
      rw [circlePair_trW_zero hi]
      simp [cInc, hω]
    have hmap := (map_cInc hh.1 hr one_pos 0 0).1
    rw [← Measure.map_congr he] at hmap
    exact ⟨(gaussianReal_facts hm hmap).2, integral_eq_zero_of_map_gaussian hm hmap⟩
  · have hmap := (cov_circlePair_modes hh.1 i.2 (Nat.one_le_iff_ne_zero.2 hi) 0 hr i.2
      (Nat.one_le_iff_ne_zero.2 hi) 0 hr).2.2
    rw [← trW_of_pos hi] at hmap
    exact ⟨(gaussianReal_facts hm hmap).2, integral_eq_zero_of_map_gaussian hm hmap⟩

/-- `Var((ρ/r)^k mode_k(r) - mode_k(ρ))` for `r < ρ` -/
theorem variance_mode_sub [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (i : ℕ × Bool)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    Var[fun ω => (ρ / r) ^ i.1 * circlePair (h ω) 0 r (trW i) - circlePair (h ω) 0 ρ (trW i); P] =
      if i.1 = 0 then Real.log (ρ / r) else (((ρ / r) ^ i.1) ^ 2 - 1) / (4 * i.1) := by
  have hρ : 0 < ρ := hr.trans hrρ
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true, pow_zero, one_mul]
    have e : (fun ω => circlePair (h ω) 0 r (trW i) - circlePair (h ω) 0 ρ (trW i)) =
        cInc h r 0 ρ 0 := by
      funext ω
      rw [circlePair_trW_zero hi, circlePair_trW_zero hi]; rfl
    rw [e, (map_cInc hh.1 hr hρ 0 0).2, incCov, circCov_center 0 hr r hr, circCov_center 0 hr ρ hρ,
      circCov_center 0 hρ r hr, circCov_center 0 hρ ρ hρ, inv_mul_cancel₀ hr.ne',
      inv_mul_cancel₀ hρ.ne']
    have h1 : Real.posLog 1 = 0 := by simp [Real.posLog_def]
    have h2 : Real.posLog (ρ⁻¹ * r) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_pos (by positivity)]
      rw [inv_mul_le_iff₀ hρ]; linarith
    have h3 : Real.posLog (r⁻¹ * ρ) = Real.log (ρ / r) := by
      have : r⁻¹ * ρ = ρ / r := by field_simp
      rw [this]
      show max 0 (Real.log (ρ / r)) = Real.log (ρ / r)
      exact max_eq_right (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))
    rw [h1, h2, h3]
    ring
  · simp only [hi, ite_false]
    have hk : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.2 hi
    have hX := (memLp_mode hh i hr).1
    have hY := (memLp_mode hh i hρ).1
    have hcX : MemLp (fun ω => (ρ / r) ^ i.1 * circlePair (h ω) 0 r (trW i)) 2 P :=
      hX.const_mul _
    rw [variance_fun_sub hcX hY, variance_const_mul, covariance_const_mul_left]
    have hc := cov_circlePair_modes_same hh.1 i.2 i.2 hk hk 0 hr hρ
    have hvr := cov_circlePair_modes_same hh.1 i.2 i.2 hk hk 0 hr hr
    have hvρ := cov_circlePair_modes_same hh.1 i.2 i.2 hk hk 0 hρ hρ
    rw [covariance_self (measurable_circlePair_mode hh.1 i.2 i.1 0 r).aemeasurable] at hvr
    rw [covariance_self (measurable_circlePair_mode hh.1 i.2 i.1 0 ρ).aemeasurable] at hvρ
    simp only [and_self, ite_true, min_self, max_self] at hc hvr hvρ
    rw [min_eq_left hrρ.le, max_eq_right hrρ.le] at hc
    rw [div_self hr.ne', one_pow] at hvr
    rw [div_self hρ.ne', one_pow] at hvρ
    rw [trW_of_pos hi, hc, hvr, hvρ]
    have hk0 : (i.1 : ℝ) ≠ 0 := by exact_mod_cast hi
    have hprod : (ρ / r) ^ i.1 * (r / ρ) ^ i.1 = 1 := by
      rw [← mul_pow]
      have : ρ / r * (r / ρ) = 1 := by field_simp
      rw [this, one_pow]
    field_simp
    nlinarith [hprod]

theorem tendsto_variance_mode [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (i : ℕ × Bool)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun m => Var[fun ω => (ρ / trR ρ m) ^ i.1 * circlePair (h ω) 0 (trR ρ m) (trW i) -
      circlePair (h ω) 0 ρ (trW i); P]) atTop (𝓝 0) := by
  have hq : Tendsto (fun m => ρ / trR ρ m) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := ρ)).div (tendsto_trR ρ) hρ.ne'
    rwa [div_self hρ.ne'] at this
  simp_rw [variance_mode_sub hh i (trR_pos hρ _) (trR_lt hρ _)]
  by_cases hi : i.1 = 0
  · simp only [hi, ite_true]
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    simpa [Function.comp_def] using this
  · simp only [hi, ite_false]
    have h1 : Tendsto (fun m => (((ρ / trR ρ m) ^ i.1) ^ 2 - 1) / (4 * (i.1 : ℝ))) atTop
        (𝓝 ((((1 : ℝ) ^ i.1) ^ 2 - 1) / (4 * (i.1 : ℝ)))) :=
      ((((hq.pow i.1).pow 2).sub_const 1).div_const _)
    simpa using h1

end Trace

end LQGBallBdyDim
