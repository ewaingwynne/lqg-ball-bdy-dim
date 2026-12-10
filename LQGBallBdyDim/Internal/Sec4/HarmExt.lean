import LQGBallBdyDim.Internal.Sec4.HarmPart

/-!
# §4.1: continuous extensions of the harmonic parts, as measurable maps `DistC → C(ℂ, ℝ)`

Gwynne, arXiv:1909.08588, §4.1.2 (`source/paper.txt` L1520-L1545); S2-G3.

`D_{h^{out}}` is `D` applied to `h - h_ε(z) - 𝔥^{out}` where `𝔥^{out}` has to be a continuous function on `ℂ`
(the metric is defined by Weyl scaling with a continuous function).  The harmonic function `𝔥^{out}` lives
on the annulus `A_{a,b}(z)`; we extend it to `ℂ` by the limit in `C(ℂ, ℝ)` of the continuous extensions of
the partial sums of its Fourier series (`partOut`, `partIn`).  The extension of a partial sum is built from

* `clampR lo hi ρ`: radius clamped to `[lo, hi]` (the radial weights are evaluated at the clamped radius);
* `dirVec z a u = (u - z) / max ‖u - z‖ a`, which is continuous on `ℂ` and equals `e^{i arg (u - z)}` as soon
  as `‖u - z‖ ≥ a`; `Re/Im (dirVec ^ k)` are the `cos/sin (k arg)` of the angular part.

`measurable_harmOutExt`, `measurable_harmInExt`: measurable in `f` for the Borel `σ`-algebra of
`C(ℂ, ℝ)`.  `partOut_apply_of_mem`, `harmOutExt_apply_of_tendsto` identify the extension with `harmOut` on
the annulus whenever the Fourier series converges in `C(ℂ, ℝ)` (a.s.).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal Topology

namespace LQGBallBdyDim

/-- radius clamped to `[lo, hi]` -/
def clampR (lo hi ρ : ℝ) : ℝ := max lo (min hi ρ)

theorem continuous_clampR_norm (z : ℂ) (lo hi : ℝ) : Continuous fun u : ℂ => clampR lo hi ‖u - z‖ := by
  unfold clampR; fun_prop

/-- `(u - z) / max ‖u - z‖ a` -/
def dirVec (z : ℂ) (a : ℝ) (u : ℂ) : ℂ := (u - z) / ((max ‖u - z‖ a : ℝ) : ℂ)

theorem continuous_dirVec (z : ℂ) {a : ℝ} (ha : 0 < a) : Continuous (dirVec z a) := by
  unfold dirVec
  refine (continuous_id.sub continuous_const).div (Complex.continuous_ofReal.comp
    (by fun_prop)) fun u => ?_
  have : 0 < max ‖u - z‖ a := lt_max_of_lt_right ha
  exact_mod_cast this.ne'

theorem continuous_outW {a b : ℝ} (k : ℕ) : ContinuousOn (fun ρ => outW a b ρ k) {ρ | ρ ≠ 0} := by
  unfold outW
  split_ifs
  · exact continuousOn_const
  · refine ContinuousOn.div_const ?_ _
    exact (((continuousOn_id.div_const _).pow k)).sub
      ((continuousOn_const.div continuousOn_id fun x hx => hx).pow k)

theorem continuous_inW {a b : ℝ} (k : ℕ) : ContinuousOn (fun ρ => inW a b ρ k) {ρ | ρ ≠ 0} := by
  unfold inW
  split_ifs
  · exact continuousOn_const
  · refine ContinuousOn.div_const ?_ _
    exact (((continuousOn_const.div continuousOn_id fun x hx => hx).pow k)).sub
      ((continuousOn_id.div_const _).pow k)

theorem clampR_pos {lo hi : ℝ} (h : 0 < lo) (ρ : ℝ) : clampR lo hi ρ ≠ 0 :=
  (lt_max_of_lt_left h).ne'

/-- the `k`-th term of the continuous extension of the Fourier series of `𝔥^{out}` -/
def outTerm (f : DistC) (z : ℂ) (a b m : ℝ) (k : ℕ) (u : ℂ) : ℝ :=
  outW a b (clampR a m ‖u - z‖) k *
    (cmode f z b k * (dirVec z a u ^ k).re + smode f z b k * (dirVec z a u ^ k).im)

theorem continuous_outTerm (f : DistC) (z : ℂ) {a : ℝ} (ha : 0 < a) (b m : ℝ) (k : ℕ) :
    Continuous (outTerm f z a b m k) := by
  have h1 : Continuous fun u : ℂ => outW a b (clampR a m ‖u - z‖) k :=
    (continuous_outW k).comp_continuous (continuous_clampR_norm z a m) fun u => clampR_pos ha _
  have h2 := continuous_dirVec z ha
  unfold outTerm
  exact h1.mul ((continuous_const.mul ((Complex.continuous_re.comp (h2.pow k)))).add
    (continuous_const.mul ((Complex.continuous_im.comp (h2.pow k)))))

/-- the `N`-th partial sum (extended to `ℂ`) of `𝔥^{out}` (continuous if `a > 0`, junk `0` otherwise) -/
def partOut (f : DistC) (z : ℂ) (a b m : ℝ) (N : ℕ) : C(ℂ, ℝ) :=
  if ha : 0 < a then
    ⟨fun u => ∑ k ∈ Finset.range N, outTerm f z a b m k u,
      continuous_finsetSum _ fun k _ => continuous_outTerm f z ha b m k⟩
  else 0

/-- the continuous extension of `𝔥^{out}` -/
def harmOutExt (f : DistC) (z : ℂ) (a b m : ℝ) : C(ℂ, ℝ) :=
  limUnder atTop (partOut f z a b m)

/-- the `k`-th term for `𝔥^{in}`; the extension uses radii clamped to `[m, b]` -/
def inTerm (f : DistC) (z : ℂ) (a b m : ℝ) (k : ℕ) (u : ℂ) : ℝ :=
  inW a b (clampR m b ‖u - z‖) k *
    (cmode f z a k * (dirVec z m u ^ k).re + smode f z a k * (dirVec z m u ^ k).im)

theorem continuous_inTerm (f : DistC) (z : ℂ) (a b : ℝ) {m : ℝ} (hm : 0 < m) (k : ℕ) :
    Continuous (inTerm f z a b m k) := by
  have h1 : Continuous fun u : ℂ => inW a b (clampR m b ‖u - z‖) k :=
    (continuous_inW k).comp_continuous (continuous_clampR_norm z m b) fun u => clampR_pos hm _
  have h2 := continuous_dirVec z hm
  unfold inTerm
  exact h1.mul ((continuous_const.mul ((Complex.continuous_re.comp (h2.pow k)))).add
    (continuous_const.mul ((Complex.continuous_im.comp (h2.pow k)))))

/-- the logarithmic (`k = 0`) part of `𝔥^{in}`, at the clamped radius -/
def inLog (f : DistC) (z : ℂ) (a b m : ℝ) (u : ℂ) : ℝ :=
  (circleAvg f a z - circleAvg f b z) * (Real.log (b / clampR m b ‖u - z‖) / Real.log (b / a))

theorem continuous_inLog (f : DistC) (z : ℂ) (a b : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous (inLog f z a b m) := by
  have h : Continuous fun u : ℂ => Real.log (b / clampR m b ‖u - z‖) := by
    by_cases hb : b = 0
    · simp [hb]; exact continuous_const
    · refine Continuous.log ?_ fun u => div_ne_zero hb (clampR_pos hm _)
      exact continuous_const.div (continuous_clampR_norm z m b) fun u => clampR_pos hm _
  unfold inLog
  exact (continuous_const.mul (h.div_const _))

/-- the `N`-th partial sum (extended to `ℂ`) of `𝔥^{in}` (continuous if `m > 0`, junk `0` otherwise) -/
def partIn (f : DistC) (z : ℂ) (a b m : ℝ) (N : ℕ) : C(ℂ, ℝ) :=
  if hm : 0 < m then
    ⟨fun u => inLog f z a b m u + ∑ k ∈ Finset.range N, inTerm f z a b m k u,
      (continuous_inLog f z a b hm).add (continuous_finsetSum _ fun k _ => continuous_inTerm f z a b hm k)⟩
  else 0

/-- the continuous extension of `𝔥^{in}` -/
def harmInExt (f : DistC) (z : ℂ) (a b m : ℝ) : C(ℂ, ℝ) :=
  limUnder atTop (partIn f z a b m)

/-! ### Measurability -/

theorem measurable_partOut (z : ℂ) (a b m : ℝ) (N : ℕ) :
    Measurable fun f : DistC => partOut f z a b m N := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  by_cases ha : 0 < a
  · simp only [partOut, ha, dite_true, ContinuousMap.coe_mk]
    refine Finset.measurable_sum _ fun k _ => ?_
    unfold outTerm
    exact measurable_const.mul (((measurable_cmode z b k).mul_const _).add
      ((measurable_smode z b k).mul_const _))
  · simp only [partOut, ha, dite_false]
    exact measurable_const

theorem measurable_partIn (z : ℂ) (a b m : ℝ) (N : ℕ) :
    Measurable fun f : DistC => partIn f z a b m N := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  by_cases hm : 0 < m
  · simp only [partIn, hm, dite_true, ContinuousMap.coe_mk]
    refine Measurable.add ?_ (Finset.measurable_sum _ fun k _ => ?_)
    · unfold inLog
      exact (((measurable_circleAvg_left a z).sub (measurable_circleAvg_left b z))).mul_const _
    · unfold inTerm
      exact measurable_const.mul (((measurable_cmode z a k).mul_const _).add
        ((measurable_smode z a k).mul_const _))
  · simp only [partIn, hm, dite_false]
    exact measurable_const

theorem measurable_harmOutExt (z : ℂ) (a b m : ℝ) : Measurable fun f : DistC => harmOutExt f z a b m :=
  (StronglyMeasurable.limUnder (l := atTop) fun N => (measurable_partOut z a b m N).stronglyMeasurable).measurable

theorem measurable_harmInExt (z : ℂ) (a b m : ℝ) : Measurable fun f : DistC => harmInExt f z a b m :=
  (StronglyMeasurable.limUnder (l := atTop) fun N => (measurable_partIn z a b m N).stronglyMeasurable).measurable

/-! ### Agreement with `harmOut`, `harmIn` on the annulus -/

theorem dirVec_pow_re_im {z u : ℂ} {a : ℝ} (ha : 0 < a) (hu : a ≤ ‖u - z‖) (k : ℕ) :
    (dirVec z a u ^ k).re = Real.cos (k * Complex.arg (u - z)) ∧
    (dirVec z a u ^ k).im = Real.sin (k * Complex.arg (u - z)) := by
  have hn : 0 < ‖u - z‖ := lt_of_lt_of_le ha hu
  have hd : dirVec z a u = Complex.exp ((Complex.arg (u - z) : ℝ) * Complex.I) := by
    unfold dirVec
    rw [max_eq_left hu]
    have := Complex.norm_mul_exp_arg_mul_I (u - z)
    rw [div_eq_iff (by exact_mod_cast hn.ne')]
    conv_lhs => rw [← this]
    ring
  have hp : dirVec z a u ^ k = Complex.exp (((k * Complex.arg (u - z) : ℝ) : ℂ) * Complex.I) := by
    rw [hd, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  rw [hp]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

theorem outTerm_eq {f : DistC} {z u : ℂ} {a b m : ℝ} (ha : 0 < a) (h1 : a ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ m)
    (k : ℕ) :
    outTerm f z a b m k u = outW a b ‖u - z‖ k *
      (cmode f z b k * Real.cos (k * Complex.arg (u - z)) +
        smode f z b k * Real.sin (k * Complex.arg (u - z))) := by
  have : clampR a m ‖u - z‖ = ‖u - z‖ := by
    unfold clampR; rw [min_eq_right h2, max_eq_right h1]
  rw [outTerm, this, (dirVec_pow_re_im ha h1 k).1, (dirVec_pow_re_im ha h1 k).2]

theorem inTerm_eq {f : DistC} {z u : ℂ} {a b m : ℝ} (hm : 0 < m) (h1 : m ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ b)
    (k : ℕ) :
    inTerm f z a b m k u = inW a b ‖u - z‖ k *
      (cmode f z a k * Real.cos (k * Complex.arg (u - z)) +
        smode f z a k * Real.sin (k * Complex.arg (u - z))) := by
  have : clampR m b ‖u - z‖ = ‖u - z‖ := by
    unfold clampR; rw [min_eq_right h2, max_eq_right h1]
  rw [inTerm, this, (dirVec_pow_re_im hm h1 k).1, (dirVec_pow_re_im hm h1 k).2]

theorem inLog_eq {f : DistC} {z u : ℂ} {a b m : ℝ} (h1 : m ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ b) :
    inLog f z a b m u = (circleAvg f a z - circleAvg f b z) * (Real.log (b / ‖u - z‖) / Real.log (b / a)) := by
  have : clampR m b ‖u - z‖ = ‖u - z‖ := by
    unfold clampR; rw [min_eq_right h2, max_eq_right h1]
  rw [inLog, this]

/-- If the Fourier series of `𝔥^{out}` converges in `C(ℂ, ℝ)`, the extension is its limit and agrees with
`harmOut` on `A`-radii `a ≤ ‖u - z‖ ≤ m`. -/
theorem harmOutExt_apply_of_tendsto {f : DistC} {z : ℂ} {a b m : ℝ} (ha : 0 < a) {g : C(ℂ, ℝ)}
    (hg : Tendsto (partOut f z a b m) atTop (𝓝 g)) {u : ℂ} (h1 : a ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ m) :
    harmOutExt f z a b m u = harmOut f z a b u := by
  have hE : harmOutExt f z a b m = g := hg.limUnder_eq
  have hu : Tendsto (fun N => partOut f z a b m N u) atTop (𝓝 (g u)) :=
    ((continuous_eval_const (F := C(ℂ, ℝ)) u).tendsto g).comp hg
  have e : (fun N => partOut f z a b m N u) = fun N : ℕ => ∑ k ∈ Finset.range N,
      outW a b ‖u - z‖ k * (cmode f z b k * Real.cos (k * Complex.arg (u - z)) +
        smode f z b k * Real.sin (k * Complex.arg (u - z))) := by
    funext N
    simp only [partOut, ha, dite_true, ContinuousMap.coe_mk]
    exact Finset.sum_congr rfl fun k _ => outTerm_eq ha h1 h2 k
  rw [e] at hu
  rw [hE, harmOut, modeSum]
  exact (hu.limUnder_eq).symm

/-- the same for `𝔥^{in}`, on `m ≤ ‖u - z‖ ≤ b`. -/
theorem harmInExt_apply_of_tendsto {f : DistC} {z : ℂ} {a b m : ℝ} (hm : 0 < m) {g : C(ℂ, ℝ)}
    (hg : Tendsto (partIn f z a b m) atTop (𝓝 g)) {u : ℂ} (h1 : m ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ b) :
    harmInExt f z a b m u = harmIn f z a b u := by
  have hE : harmInExt f z a b m = g := hg.limUnder_eq
  have hu : Tendsto (fun N => partIn f z a b m N u) atTop (𝓝 (g u)) :=
    ((continuous_eval_const (F := C(ℂ, ℝ)) u).tendsto g).comp hg
  set c := (circleAvg f a z - circleAvg f b z) * (Real.log (b / ‖u - z‖) / Real.log (b / a)) with hc
  have e : (fun N => partIn f z a b m N u - c) = fun N : ℕ => ∑ k ∈ Finset.range N,
      inW a b ‖u - z‖ k * (cmode f z a k * Real.cos (k * Complex.arg (u - z)) +
        smode f z a k * Real.sin (k * Complex.arg (u - z))) := by
    funext N
    simp only [partIn, hm, dite_true, ContinuousMap.coe_mk]
    rw [inLog_eq h1 h2, ← hc, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun k _ => inTerm_eq hm h1 h2 k
  have hu' := hu.sub_const c
  rw [funext_iff.mp e |> fun _ => e] at hu'
  rw [hE, harmIn, modeSum, hu'.limUnder_eq]
  simp [hc]

end LQGBallBdyDim
