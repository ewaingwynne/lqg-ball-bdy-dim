import LQGBallBdyDim.Internal.Sec6.Trace.HarmSeries
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import LQGMetric.Blueprint.M2Defs

/-!
# The inner trace of a field on a disc

Gwynne, arXiv:1909.08588, Lemma 4.4 (`source/paper.txt` L1458-L1470): the field values on `∂U`.

For `x ∈ 𝒟'(B_ρ(0))` the **inner trace** `traceIn ρ x : ℕ × Bool → ℝ` is the family of circle modes
(index `(0, ·)`: circle average; `(k, true)`, `(k, false)`: cosine and sine modes, with the `circlePair`
normalisation `(2π)⁻¹ ∫ w(θ) x(r e^{iθ}) dθ`) taken along radii `trR ρ m ↑ ρ`:

`traceIn ρ x i = lim_m lim_n x (trTest ρ i m n)`,

where `trTest ρ i m n` is the mollified weighted circle test function `circW (trW i) n 0 (trR ρ m)` cut to
`𝓓(B_ρ(0))`.  It is a measurable function of `x`, hence of the field on the disc, and by construction it
only depends on the field in any inner collar of `∂B_ρ(0)`.

* `TraceConv ρ x y`: both limits exist, with value `y`; then `traceIn ρ x = y`.
* `traceConv_of_harmonic`: if `x` is the distribution of a harmonic function `g` on the disc then the trace
  exists and equals the limiting Fourier coefficients of `g`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

namespace Trace

/-! ### Cutting a test function to an open set -/

open scoped Classical in
/-- a test function on `ℂ` supported in `V`, as a test function on `V` (junk `0` otherwise) -/
def cutTest (V : Opens ℂ) (φ : TestC) : TestOn V :=
  if h : tsupport (φ : ℂ → ℝ) ⊆ (V : Set ℂ) then ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩ else 0

theorem coe_cutTest {V : Opens ℂ} {φ : TestC} (h : tsupport (φ : ℂ → ℝ) ⊆ (V : Set ℂ)) (u : ℂ) :
    cutTest V φ u = φ u := by
  simp only [cutTest, h, dite_true]
  rfl

theorem restrictTo_cutTest {V : Opens ℂ} {φ : TestC} (h : tsupport (φ : ℂ → ℝ) ⊆ (V : Set ℂ))
    (f : DistC) : restrictTo V f (cutTest V φ) = f φ := by
  have : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := ⊤) (cutTest V φ) = φ := by
    ext u
    simp [TestFunction.monoCLM_apply, coe_cutTest h]
  show f (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := ⊤) (cutTest V φ)) = f φ
  rw [this]

/-- support of the weighted circle test function -/
theorem tsupport_circW_subset {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    tsupport (circW g n z r : ℂ → ℝ) ⊆ closedBall z (r + (2 : ℝ)⁻¹ ^ n) := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  by_contra hne
  apply hy
  rw [circW_apply hg]
  have h0 : ∀ θ : ℝ, bumpTest n (circleMap z r θ) y = 0 := by
    intro θ
    apply bumpTest_eq_zero_of_le
    have h1 : r + (2 : ℝ)⁻¹ ^ n < dist y z := by
      rw [mem_closedBall, not_le] at hne; exact hne
    have h2 : dist (circleMap z r θ) z = r := by
      rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hr]
    have h3 := dist_triangle y (circleMap z r θ) z
    linarith
  simp [h0]

/-! ### The inner trace -/

/-- radii `ρ (m+1)/(m+2) ↑ ρ` -/
def trR (ρ : ℝ) (m : ℕ) : ℝ := ρ * ((m + 1 : ℝ) / (m + 2))

theorem trR_pos {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) : 0 < trR ρ m := by unfold trR; positivity

theorem trR_lt {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) : trR ρ m < ρ := by
  unfold trR
  have : ((m + 1 : ℝ) / (m + 2)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

theorem tendsto_trR (ρ : ℝ) : Tendsto (trR ρ) atTop (𝓝 ρ) := by
  have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun m : ℕ => ρ * (1 - (1 : ℝ) / ((m : ℝ) + 2))) atTop (𝓝 (ρ * (1 - 0))) :=
    (tendsto_const_nhds.sub h1).const_mul ρ
  rw [sub_zero, mul_one] at h2
  refine h2.congr fun m => ?_
  unfold trR
  have : ((m : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

/-- the test functions defining the inner trace -/
def trTest (ρ : ℝ) (i : ℕ × Bool) (m n : ℕ) : TestOn (ballO 0 ρ) :=
  cutTest (ballO 0 ρ) (circW (trW i) n 0 (trR ρ m))

/-- **The inner trace** of a field on `B_ρ(0)`. -/
def traceIn (ρ : ℝ) (x : DistOn (ballO 0 ρ)) : ℕ × Bool → ℝ :=
  fun i => limUnder atTop fun m : ℕ => limUnder atTop fun n : ℕ => x (trTest ρ i m n)

theorem measurable_traceIn (ρ : ℝ) : Measurable (traceIn ρ) := by
  rw [measurable_pi_iff]
  intro i
  have h1 : ∀ m : ℕ, StronglyMeasurable fun x : DistOn (ballO 0 ρ) =>
      limUnder atTop fun n : ℕ => x (trTest ρ i m n) := fun m =>
    StronglyMeasurable.limUnder (l := atTop) fun n =>
      (measurable_distOn_apply (trTest ρ i m n)).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) h1).measurable

/-- both limits defining the trace of `x` exist, with value `y` -/
def TraceConv (ρ : ℝ) (x : DistOn (ballO 0 ρ)) (y : ℕ × Bool → ℝ) : Prop :=
  ∀ i, ∃ a : ℕ → ℝ, (∀ m, Tendsto (fun n => x (trTest ρ i m n)) atTop (𝓝 (a m))) ∧
    Tendsto a atTop (𝓝 (y i))

theorem TraceConv.traceIn_eq {ρ : ℝ} {x : DistOn (ballO 0 ρ)} {y : ℕ × Bool → ℝ}
    (h : TraceConv ρ x y) : traceIn ρ x = y := by
  funext i
  obtain ⟨a, ha, hy⟩ := h i
  have : (fun m : ℕ => limUnder atTop fun n : ℕ => x (trTest ρ i m n)) = a :=
    funext fun m => (ha m).limUnder_eq
  show limUnder atTop (fun m : ℕ => limUnder atTop fun n : ℕ => x (trTest ρ i m n)) = y i
  rw [this]
  exact hy.limUnder_eq

theorem TraceConv.add {ρ : ℝ} {x x' : DistOn (ballO 0 ρ)} {y y' : ℕ × Bool → ℝ}
    (h : TraceConv ρ x y) (h' : TraceConv ρ x' y') : TraceConv ρ (x + x') (y + y') := by
  intro i
  obtain ⟨a, ha, hy⟩ := h i
  obtain ⟨a', ha', hy'⟩ := h' i
  exact ⟨fun m => a m + a' m, fun m => (ha m).add (ha' m), hy.add hy'⟩

theorem TraceConv.sub {ρ : ℝ} {x x' : DistOn (ballO 0 ρ)} {y y' : ℕ × Bool → ℝ}
    (h : TraceConv ρ x y) (h' : TraceConv ρ x' y') : TraceConv ρ (x - x') (y - y') := by
  intro i
  obtain ⟨a, ha, hy⟩ := h i
  obtain ⟨a', ha', hy'⟩ := h' i
  exact ⟨fun m => a m - a' m, fun m => (ha m).sub (ha' m), hy.sub hy'⟩

theorem TraceConv.unique {ρ : ℝ} {x : DistOn (ballO 0 ρ)} {y y' : ℕ × Bool → ℝ}
    (h : TraceConv ρ x y) (h' : TraceConv ρ x y') : y = y' := by
  rw [← h.traceIn_eq, ← h'.traceIn_eq]

/-! ### Distributions given by harmonic functions -/

/-- `x` is the distribution `φ ↦ ∫ g φ` on `V` -/
def IsFunOn (V : Opens ℂ) (x : DistOn V) (g : ℂ → ℝ) : Prop :=
  ∀ φ : TestOn V, x φ = ∫ u, g u * φ u

/-- a `C²` compactly supported cut-off of a function harmonic on `B_ρ(0)` -/
theorem contDiff_bump_mul_harm (ψ : ContDiffBump (0 : ℂ)) {ρ : ℝ} (hr : ψ.rOut < ρ) {g : ℂ → ℝ}
    (hg : HarmonicOnNhd g (ball 0 ρ)) : ContDiff ℝ 2 (fun u => ψ u * g u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ ball (0 : ℂ) ρ
  · exact ψ.contDiffAt.mul (hg u hu).1
  · have : u ∉ closedBall (0 : ℂ) ψ.rOut := fun h => hu (closedBall_subset_ball hr h)
    have hz : (fun u => ψ u * g u) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(isClosed_closedBall).isOpen_compl.mem_nhds this] with y hy
      have : ψ y = 0 := by
        by_contra h
        exact hy (by rw [← ψ.tsupport_eq]; exact subset_tsupport _ h)
      simp [this]
    exact contDiffAt_const.congr_of_eventuallyEq hz

/-- **Mollified circle modes of a harmonic function converge to its circle modes.** -/
theorem tendsto_apply_cutTest_circW {ρ : ℝ} {x : DistOn (ballO 0 ρ)} {g : ℂ → ℝ}
    (hx : IsFunOn (ballO 0 ρ) x g) (hg : HarmonicOnNhd g (ball 0 ρ)) {r : ℝ} (hr : 0 < r)
    (hrρ : r < ρ) (i : ℕ × Bool) :
    Tendsto (fun n : ℕ => x (cutTest (ballO 0 ρ) (circW (trW i) n 0 r))) atTop
      (𝓝 (circInt g r i)) := by
  set r1 : ℝ := (r + ρ) / 2 with hr1
  set r2 : ℝ := (r + 3 * ρ) / 4 with hr2
  have h1 : r < r1 := by rw [hr1]; linarith
  have h12 : r1 < r2 := by rw [hr1, hr2]; linarith
  have h2 : r2 < ρ := by rw [hr2]; linarith
  let ψ : ContDiffBump (0 : ℂ) := ⟨r1, r2, by linarith, h12⟩
  set F : ℂ → ℝ := fun u => ψ u * g u with hF
  have hFc : ContDiff ℝ 2 F := contDiff_bump_mul_harm ψ h2 hg
  have hFs : HasCompactSupport F := ψ.hasCompactSupport.mul_right
  obtain ⟨C, hC⟩ := hFc.lipschitzWith_of_hasCompactSupport hFs (by norm_num)
  have hL : ∀ a b, |F a - F b| ≤ (C : ℝ) * ‖a - b‖ := fun a b => by
    have := hC.dist_le_mul a b
    rwa [Real.dist_eq, dist_eq_norm] at this
  have hw := continuous_trW i
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) * ((C : ℝ) * (2 : ℝ)⁻¹ ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul ((1 : ℝ) * (C : ℝ))
    simpa [mul_assoc] using this
  have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < r1 - r :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (by linarith))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hev] with n hn
  have hsub : tsupport (circW (trW i) n 0 r : ℂ → ℝ) ⊆ closedBall (0 : ℂ) r1 :=
    (tsupport_circW_subset hw n 0 hr.le).trans (closedBall_subset_closedBall (by linarith))
  have hsubV : tsupport (circW (trW i) n 0 r : ℂ → ℝ) ⊆ ((ballO 0 ρ : Opens ℂ) : Set ℂ) :=
    hsub.trans (closedBall_subset_ball (by linarith))
  have e1 : x (cutTest (ballO 0 ρ) (circW (trW i) n 0 r)) = ∫ y, circW (trW i) n 0 r y * F y := by
    rw [hx]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [coe_cutTest hsubV]
    by_cases hu : circW (trW i) n 0 r u = 0
    · simp [hu]
    · have : ψ u = 1 := ψ.one_of_mem_closedBall (hsub (subset_tsupport _ hu))
      simp only [hF, this, one_mul]; ring
  have e2 : circInt g r i =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * F (circleMap 0 r θ) := by
    unfold circInt
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have : ψ (circleMap 0 r θ) = 1 := ψ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]; exact h1.le)
    simp only [hF, this, one_mul]
  rw [Real.dist_eq, e1, e2]
  exact abs_integral_circW_mul_sub_le hw (abs_trW_le i) n 0 r hFc.continuous hL

/-- **The trace of a harmonic function** exists and is given by its limiting Fourier coefficients. -/
theorem traceConv_of_harmonic {ρ : ℝ} (hρ : 0 < ρ) {x : DistOn (ballO 0 ρ)} {g : ℂ → ℝ}
    (hx : IsFunOn (ballO 0 ρ) x g) (hg : HarmonicOnNhd g (ball 0 ρ)) {y : ℕ × Bool → ℝ}
    (hy : ∀ r : ℝ, 0 < r → r < ρ → ∀ i : ℕ × Bool, circInt g r i = (r / ρ) ^ i.1 * y i) :
    TraceConv ρ x y := by
  intro i
  refine ⟨fun m => circInt g (trR ρ m) i, fun m =>
    tendsto_apply_cutTest_circW hx hg (trR_pos hρ m) (trR_lt hρ m) i, ?_⟩
  have h1 : Tendsto (fun m => (trR ρ m / ρ) ^ i.1 * y i) atTop (𝓝 ((ρ / ρ) ^ i.1 * y i)) :=
    (((tendsto_trR ρ).div_const ρ).pow i.1).mul_const _
  rw [div_self hρ.ne', one_pow, one_mul] at h1
  refine h1.congr fun m => ?_
  rw [hy _ (trR_pos hρ m) (trR_lt hρ m)]

end Trace

end LQGBallBdyDim
