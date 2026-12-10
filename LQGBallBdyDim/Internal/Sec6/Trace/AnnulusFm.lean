import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusCentered
import LQGBallBdyDim.Internal.Sec4.Events

/-!
# The mode-series kernels of `𝔥^{out}` and `𝔥^{in}` as functions of the trace

`FmOut a b z τ u` is the value at `u` of the harmonic function on `A_{a,b}(z)` with the Fourier data `τ` on
`∂B_b(z)` and `0` on `∂B_a(z)` (a function of the sequence of modes of index `≥ 1`), and `FmIn a b z τ u` that
with data `τ = (c, C, S)` on `∂B_a(z)` (`c` the circle average) and `0` on `∂B_b(z)`.  They are jointly
measurable in `(τ, u)` (`measurable_FmOut`, `measurable_FmIn`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

namespace Trace

/-- the modes of index `≥ 1` on `∂B_r(z)` (index `0` replaced by `0`) -/
def nzModes (z : ℂ) (r : ℝ) (f : DistC) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun k => if k = 0 then 0 else cmode f z r k, fun k => if k = 0 then 0 else smode f z r k)

/-- `𝔥^{out}` as a function of the modes on `∂B_b` -/
def FmOut (a b : ℝ) (z : ℂ) (τ : (ℕ → ℝ) × (ℕ → ℝ)) (u : ℂ) : ℝ :=
  modeSum (outW a b ‖u - z‖) (Complex.arg (u - z)) τ.1 τ.2

/-- `𝔥^{in}` as a function of the trace `(c, C, S)` on `∂B_a` (with `c` the circle average) -/
def FmIn (a b : ℝ) (z : ℂ) (τ : (ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) (u : ℂ) : ℝ :=
  τ.1.1 * (Real.log (b / ‖u - z‖) / Real.log (b / a)) +
    modeSum (inW a b ‖u - z‖) (Complex.arg (u - z)) τ.1.2 τ.2

theorem modeSum_congr_zero {w : ℕ → ℝ} {φ : ℝ} {C S C' S' : ℕ → ℝ} (h0 : w 0 = 0)
    (h : ∀ k, 1 ≤ k → C k = C' k ∧ S k = S' k) : modeSum w φ C S = modeSum w φ C' S' := by
  unfold modeSum
  congr 1
  funext N
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; simp [h0]
  · rw [(h k (Nat.one_le_iff_ne_zero.2 hk)).1, (h k (Nat.one_le_iff_ne_zero.2 hk)).2]

theorem outW_zero (a b ρ : ℝ) : outW a b ρ 0 = 0 := by simp [outW]
theorem inW_zero (a b ρ : ℝ) : inW a b ρ 0 = 0 := by simp [inW]

theorem measurable_outW (a b : ℝ) (k : ℕ) : Measurable fun ρ : ℝ => outW a b ρ k := by
  unfold outW
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    exact (((measurable_id.div_const a).pow_const k).sub ((measurable_const.div measurable_id).pow_const k)).div_const _

theorem measurable_inW (a b : ℝ) (k : ℕ) : Measurable fun ρ : ℝ => inW a b ρ k := by
  unfold inW
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    exact (((measurable_const.div measurable_id).pow_const k).sub ((measurable_id.div_const b).pow_const k)).div_const _

theorem measurable_FmOut (a b : ℝ) (z : ℂ) :
    Measurable fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℂ => FmOut a b z p.1 p.2 := by
  have hn : ∀ N : ℕ, StronglyMeasurable fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℂ => ∑ k ∈ Finset.range N,
      outW a b ‖p.2 - z‖ k * (p.1.1 k * Real.cos (k * Complex.arg (p.2 - z)) +
        p.1.2 k * Real.sin (k * Complex.arg (p.2 - z))) := by
    intro N
    refine (Finset.measurable_sum _ fun k _ => ?_).stronglyMeasurable
    have hu : Measurable fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℂ => p.2 - z := measurable_snd.sub_const _
    have harg : Measurable fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℂ => Complex.arg (p.2 - z) :=
      Complex.measurable_arg.comp hu
    have hw : Measurable fun p : ((ℕ → ℝ) × (ℕ → ℝ)) × ℂ => outW a b ‖p.2 - z‖ k :=
      (measurable_outW a b k).comp hu.norm
    exact hw.mul ((((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).mul
      (Real.measurable_cos.comp (harg.const_mul _))).add
      (((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).mul
      (Real.measurable_sin.comp (harg.const_mul _))))
  exact (StronglyMeasurable.limUnder (l := atTop) hn).measurable

theorem measurable_FmIn (a b : ℝ) (z : ℂ) :
    Measurable fun p : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ℂ => FmIn a b z p.1 p.2 := by
  have hu : Measurable fun p : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ℂ => p.2 - z := measurable_snd.sub_const _
  have harg : Measurable fun p : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ℂ => Complex.arg (p.2 - z) :=
    Complex.measurable_arg.comp hu
  have hn : ∀ N : ℕ, StronglyMeasurable fun p : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ℂ => ∑ k ∈ Finset.range N,
      inW a b ‖p.2 - z‖ k * (p.1.1.2 k * Real.cos (k * Complex.arg (p.2 - z)) +
        p.1.2 k * Real.sin (k * Complex.arg (p.2 - z))) := by
    intro N
    refine (Finset.measurable_sum _ fun k _ => ?_).stronglyMeasurable
    have hw : Measurable fun p : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ℂ => inW a b ‖p.2 - z‖ k :=
      (measurable_inW a b k).comp hu.norm
    exact hw.mul ((((measurable_pi_apply k).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
      (Real.measurable_cos.comp (harg.const_mul _))).add
      (((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).mul
      (Real.measurable_sin.comp (harg.const_mul _))))
  have h1 : Measurable fun p : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ℂ =>
      modeSum (inW a b ‖p.2 - z‖) (Complex.arg (p.2 - z)) p.1.1.2 p.1.2 :=
    (StronglyMeasurable.limUnder (l := atTop) hn).measurable
  have h2 : Measurable fun p : ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ℂ =>
      p.1.1.1 * (Real.log (b / ‖p.2 - z‖) / Real.log (b / a)) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).mul
      (((Real.measurable_log.comp (measurable_const.div hu.norm))).div_const _)
  exact h2.add h1

end Trace

end LQGBallBdyDim
