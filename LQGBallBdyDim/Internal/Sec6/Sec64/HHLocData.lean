import LQGBallBdyDim.Internal.Sec4.HarmExt

/-!
# Lemma 4.6: the continuous extensions of the harmonic parts as functions of the mode data

Gwynne, arXiv:1909.08588, §4.1.2.  `harmOutExt f z a b m` depends on `f` only through the sequences
`(cmode f z b k)_k`, `(smode f z b k)_k` (and `harmInExt f z a b m` through `circleAvg f a z - circleAvg f b z`
and `(cmode f z a k)_k`, `(smode f z a k)_k`).  This file isolates these dependencies: `harmOutExtD`,
`harmInExtD` are the same limits with the data as arguments; they are measurable in the data, and only the
modes `k ≥ 1` matter (`harmOutExtD_congr`, `harmInExtD_congr`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal Topology

namespace LQGBallBdyDim

/-! ### `𝔥^{out}` -/

/-- the `k`-th term of `harmOutExt`, with the mode sequences `c`, `s` as arguments -/
def outTermD (c s : ℕ → ℝ) (z : ℂ) (a b m : ℝ) (k : ℕ) (u : ℂ) : ℝ :=
  outW a b (clampR a m ‖u - z‖) k * (c k * (dirVec z a u ^ k).re + s k * (dirVec z a u ^ k).im)

theorem continuous_outTermD (c s : ℕ → ℝ) (z : ℂ) {a : ℝ} (ha : 0 < a) (b m : ℝ) (k : ℕ) :
    Continuous (outTermD c s z a b m k) := by
  have h1 : Continuous fun u : ℂ => outW a b (clampR a m ‖u - z‖) k :=
    (continuous_outW k).comp_continuous (continuous_clampR_norm z a m) fun u => clampR_pos ha _
  have h2 := continuous_dirVec z ha
  unfold outTermD
  exact h1.mul ((continuous_const.mul ((Complex.continuous_re.comp (h2.pow k)))).add
    (continuous_const.mul ((Complex.continuous_im.comp (h2.pow k)))))

/-- partial sums of `harmOutExt`, data version -/
def partOutD (c s : ℕ → ℝ) (z : ℂ) (a b m : ℝ) (N : ℕ) : C(ℂ, ℝ) :=
  if ha : 0 < a then
    ⟨fun u => ∑ k ∈ Finset.range N, outTermD c s z a b m k u,
      continuous_finsetSum _ fun k _ => continuous_outTermD c s z ha b m k⟩
  else 0

/-- `harmOutExt`, data version -/
def harmOutExtD (c s : ℕ → ℝ) (z : ℂ) (a b m : ℝ) : C(ℂ, ℝ) :=
  limUnder atTop (partOutD c s z a b m)

theorem harmOutExt_eq_D (f : DistC) (z : ℂ) (a b m : ℝ) :
    harmOutExt f z a b m = harmOutExtD (fun k => cmode f z b k) (fun k => smode f z b k) z a b m := rfl

theorem outTermD_congr {c s c' s' : ℕ → ℝ} (hc : ∀ k, 1 ≤ k → c k = c' k) (hs : ∀ k, 1 ≤ k → s k = s' k)
    (z : ℂ) (a b m : ℝ) (k : ℕ) (u : ℂ) : outTermD c s z a b m k u = outTermD c' s' z a b m k u := by
  by_cases hk : k = 0
  · subst hk; simp [outTermD, outW]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    simp only [outTermD, hc k hk1, hs k hk1]

theorem harmOutExtD_congr {c s c' s' : ℕ → ℝ} (hc : ∀ k, 1 ≤ k → c k = c' k) (hs : ∀ k, 1 ≤ k → s k = s' k)
    (z : ℂ) (a b m : ℝ) : harmOutExtD c s z a b m = harmOutExtD c' s' z a b m := by
  have : partOutD c s z a b m = partOutD c' s' z a b m := by
    funext N
    unfold partOutD
    split_ifs with ha
    · ext u
      simp only [ContinuousMap.coe_mk]
      exact Finset.sum_congr rfl fun k _ => outTermD_congr hc hs z a b m k u
    · rfl
  unfold harmOutExtD
  rw [this]

theorem measurable_partOutD (z : ℂ) (a b m : ℝ) (N : ℕ) :
    Measurable fun cs : (ℕ → ℝ) × (ℕ → ℝ) => partOutD cs.1 cs.2 z a b m N := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  by_cases ha : 0 < a
  · simp only [partOutD, ha, dite_true, ContinuousMap.coe_mk]
    refine Finset.measurable_sum _ fun k _ => ?_
    unfold outTermD
    exact measurable_const.mul ((((measurable_pi_apply k).comp measurable_fst).mul_const _).add
      (((measurable_pi_apply k).comp measurable_snd).mul_const _))
  · simp only [partOutD, ha, dite_false]
    exact measurable_const

theorem measurable_harmOutExtD (z : ℂ) (a b m : ℝ) :
    Measurable fun cs : (ℕ → ℝ) × (ℕ → ℝ) => harmOutExtD cs.1 cs.2 z a b m :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (N : ℕ) (cs : (ℕ → ℝ) × (ℕ → ℝ)) => partOutD cs.1 cs.2 z a b m N)
    fun N => (measurable_partOutD z a b m N).stronglyMeasurable).measurable

/-- measurability of `ω ↦ harmOutExtD (C ω) (S ω)` for any σ-algebra on the source -/
theorem measurable_harmOutExtD_comp {X : Type*} [MeasurableSpace X] {C S : X → ℕ → ℝ}
    (hC : ∀ k, Measurable fun x => C x k) (hS : ∀ k, Measurable fun x => S x k) (z : ℂ) (a b m : ℝ) :
    Measurable fun x => harmOutExtD (C x) (S x) z a b m :=
  Measurable.comp (g := fun cs : (ℕ → ℝ) × (ℕ → ℝ) => harmOutExtD cs.1 cs.2 z a b m)
    (f := fun x => (C x, S x)) (measurable_harmOutExtD z a b m)
    ((measurable_pi_iff.2 hC).prodMk (measurable_pi_iff.2 hS))

/-! ### `𝔥^{in}` -/

/-- the `k`-th term of `harmInExt`, with the mode sequences `c`, `s` as arguments -/
def inTermD (c s : ℕ → ℝ) (z : ℂ) (a b m : ℝ) (k : ℕ) (u : ℂ) : ℝ :=
  inW a b (clampR m b ‖u - z‖) k * (c k * (dirVec z m u ^ k).re + s k * (dirVec z m u ^ k).im)

theorem continuous_inTermD (c s : ℕ → ℝ) (z : ℂ) (a b : ℝ) {m : ℝ} (hm : 0 < m) (k : ℕ) :
    Continuous (inTermD c s z a b m k) := by
  have h1 : Continuous fun u : ℂ => inW a b (clampR m b ‖u - z‖) k :=
    (continuous_inW k).comp_continuous (continuous_clampR_norm z m b) fun u => clampR_pos hm _
  have h2 := continuous_dirVec z hm
  unfold inTermD
  exact h1.mul ((continuous_const.mul ((Complex.continuous_re.comp (h2.pow k)))).add
    (continuous_const.mul ((Complex.continuous_im.comp (h2.pow k)))))

/-- the logarithmic part of `harmInExt`, with `d = circleAvg f a z - circleAvg f b z` as argument -/
def inLogD (d : ℝ) (z : ℂ) (a b m : ℝ) (u : ℂ) : ℝ :=
  d * (Real.log (b / clampR m b ‖u - z‖) / Real.log (b / a))

theorem continuous_inLogD (d : ℝ) (z : ℂ) (a b : ℝ) {m : ℝ} (hm : 0 < m) :
    Continuous (inLogD d z a b m) := by
  have h : Continuous fun u : ℂ => Real.log (b / clampR m b ‖u - z‖) := by
    by_cases hb : b = 0
    · simp [hb]; exact continuous_const
    · refine Continuous.log ?_ fun u => div_ne_zero hb (clampR_pos hm _)
      exact continuous_const.div (continuous_clampR_norm z m b) fun u => clampR_pos hm _
  unfold inLogD
  exact (continuous_const.mul (h.div_const _))

/-- partial sums of `harmInExt`, data version -/
def partInD (d : ℝ) (c s : ℕ → ℝ) (z : ℂ) (a b m : ℝ) (N : ℕ) : C(ℂ, ℝ) :=
  if hm : 0 < m then
    ⟨fun u => inLogD d z a b m u + ∑ k ∈ Finset.range N, inTermD c s z a b m k u,
      (continuous_inLogD d z a b hm).add
        (continuous_finsetSum _ fun k _ => continuous_inTermD c s z a b hm k)⟩
  else 0

/-- `harmInExt`, data version -/
def harmInExtD (d : ℝ) (c s : ℕ → ℝ) (z : ℂ) (a b m : ℝ) : C(ℂ, ℝ) :=
  limUnder atTop (partInD d c s z a b m)

theorem harmInExt_eq_D (f : DistC) (z : ℂ) (a b m : ℝ) :
    harmInExt f z a b m = harmInExtD (circleAvg f a z - circleAvg f b z) (fun k => cmode f z a k)
      (fun k => smode f z a k) z a b m := rfl

theorem inTermD_congr {c s c' s' : ℕ → ℝ} (hc : ∀ k, 1 ≤ k → c k = c' k) (hs : ∀ k, 1 ≤ k → s k = s' k)
    (z : ℂ) (a b m : ℝ) (k : ℕ) (u : ℂ) : inTermD c s z a b m k u = inTermD c' s' z a b m k u := by
  by_cases hk : k = 0
  · subst hk; simp [inTermD, inW]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
    simp only [inTermD, hc k hk1, hs k hk1]

theorem harmInExtD_congr {d d' : ℝ} (hd : d = d') {c s c' s' : ℕ → ℝ} (hc : ∀ k, 1 ≤ k → c k = c' k)
    (hs : ∀ k, 1 ≤ k → s k = s' k) (z : ℂ) (a b m : ℝ) :
    harmInExtD d c s z a b m = harmInExtD d' c' s' z a b m := by
  subst hd
  have : partInD d c s z a b m = partInD d c' s' z a b m := by
    funext N
    unfold partInD
    split_ifs with hm
    · ext u
      simp only [ContinuousMap.coe_mk]
      congr 1
      exact Finset.sum_congr rfl fun k _ => inTermD_congr hc hs z a b m k u
    · rfl
  unfold harmInExtD
  rw [this]

theorem measurable_partInD (z : ℂ) (a b m : ℝ) (N : ℕ) :
    Measurable fun dcs : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => partInD dcs.1 dcs.2.1 dcs.2.2 z a b m N := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  by_cases hm : 0 < m
  · simp only [partInD, hm, dite_true, ContinuousMap.coe_mk]
    refine Measurable.add ?_ (Finset.measurable_sum _ fun k _ => ?_)
    · unfold inLogD
      exact measurable_fst.mul_const _
    · unfold inTermD
      exact measurable_const.mul ((((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).mul_const _).add
        (((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).mul_const _))
  · simp only [partInD, hm, dite_false]
    exact measurable_const

theorem measurable_harmInExtD (z : ℂ) (a b m : ℝ) :
    Measurable fun dcs : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => harmInExtD dcs.1 dcs.2.1 dcs.2.2 z a b m :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (N : ℕ) (dcs : ℝ × ((ℕ → ℝ) × (ℕ → ℝ))) => partInD dcs.1 dcs.2.1 dcs.2.2 z a b m N)
    fun N => (measurable_partInD z a b m N).stronglyMeasurable).measurable

theorem measurable_harmInExtD_comp {X : Type*} [MeasurableSpace X] {d : X → ℝ} {C S : X → ℕ → ℝ}
    (hd : Measurable d) (hC : ∀ k, Measurable fun x => C x k) (hS : ∀ k, Measurable fun x => S x k)
    (z : ℂ) (a b m : ℝ) : Measurable fun x => harmInExtD (d x) (C x) (S x) z a b m :=
  Measurable.comp (g := fun dcs : ℝ × ((ℕ → ℝ) × (ℕ → ℝ)) => harmInExtD dcs.1 dcs.2.1 dcs.2.2 z a b m)
    (f := fun x => (d x, (C x, S x))) (measurable_harmInExtD z a b m)
    (hd.prodMk ((measurable_pi_iff.2 hC).prodMk (measurable_pi_iff.2 hS)))

end LQGBallBdyDim
