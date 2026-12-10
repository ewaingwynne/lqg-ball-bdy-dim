import LQGBallBdyDim.Internal.Sec4.Modes.CircleCont
import LQGMetric.Papers.GM.S2.SpatialIndepCirc

/-!
# Locality of the circle modes

Gwynne, arXiv:1909.08588, §4.1 (S2-G2, S2-G4).  For `a < r < b` the circle mode
`circlePair (g ω) z r w` is `σ(g|_{A_{a,b}(z)})`-measurable (`measurable_circlePair_fieldSigma`): all
pairings with the mollifiers `bumpTest n (z + r e^{iθ})`, `n` large, are supported in the annulus.  For the
closed range `r ∈ [a, b]` (endpoints included) it is a.s. equal to a `σ(g|_{A_{a,b}(z)})`-measurable function
(`exists_measurable_circlePair_closed`), by continuity of the version of `exists_continuous_circlePair`
from the inside of the annulus.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open LQGMetric.Blueprint (annulus fieldSigma nbhdO)

namespace LQGBallBdyDim

/-- `circlePair` is measurable as soon as the pairings with the mollifiers centred on the circle are, from some
index on -/
theorem measurable_circlePair_of {Ω : Type} [MeasurableSpace Ω] {h : Ω → DistC} (z : ℂ) (r : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) (N : ℕ) (hpair : ∀ n, N ≤ n → ∀ θ : ℝ,
      Measurable fun ω => h ω (bumpTest n (circleMap z r θ))) :
    Measurable fun ω => circlePair (h ω) z r w := by
  have hn : ∀ n : ℕ, StronglyMeasurable fun ω => circlePairN (h ω) z r w (n + N) := by
    intro n
    have hm : Measurable fun q : Ω × ℝ => w q.2 * h q.1 (bumpTest (n + N) (circleMap z r q.2)) := by
      have := measurable_uncurry_of_continuous_of_measurable
        (u := fun (θ : ℝ) (ω : Ω) => h ω (bumpTest (n + N) (circleMap z r θ)))
        (fun ω => (map_continuous (h ω)).comp
          ((continuous_bumpTest (n + N)).comp (continuous_circleMap z r)))
        (fun θ => hpair (n + N) (Nat.le_add_left N n) θ)
      exact (hw.measurable.comp measurable_snd).mul (this.comp measurable_swap)
    have := (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).const_smul (2 * Real.pi)⁻¹
    convert this using 1
    funext ω
    simp only [circlePairN, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rfl
  have hlim := (StronglyMeasurable.limUnder (l := atTop) hn).measurable
  convert hlim using 1
  funext ω
  rw [circlePair]
  unfold limUnder
  congr 1
  set F : ℕ → ℝ := fun n => circlePairN (h ω) z r w n
  show map F atTop = map (F ∘ fun n => n + N) atTop
  rw [← Filter.map_map, Filter.map_add_atTop_eq_nat]

/-- **`circlePair` is `σ(h|_{B_ε(∂B_r(z))})`-measurable** -/
theorem measurable_circlePair_fieldSigma {Ω : Type} (h : Ω → DistC) (z : ℂ) (r : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    Measurable[fieldSigma h (nbhdO ε (sphere z |r|))] fun ω => circlePair (h ω) z r w := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine @measurable_circlePair_of Ω (fieldSigma h (nbhdO ε (sphere z |r|))) h z r w hw N
    fun n hn θ => GM.measurable_pair_fieldSigma h _ ?_
  rw [GM.tsupport_bumpTest]
  intro y hy
  show y ∈ thickening ε (sphere z |r|)
  refine mem_thickening_iff.2 ⟨circleMap z r θ, circleMap_mem_sphere' z r θ, ?_⟩
  rw [mem_closedBall] at hy
  calc dist y (circleMap z r θ) ≤ (2 : ℝ)⁻¹ ^ n := hy
    _ ≤ (2 : ℝ)⁻¹ ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ < ε := hN

theorem measurable_circlePair_annulus {Ω : Type} (h : Ω → DistC) (z : ℂ) {a b r : ℝ} {w : ℝ → ℝ}
    (hw : Continuous w) (ha : 0 ≤ a) (hr : r ∈ Ioo a b) :
    Measurable[fieldSigma h (annulus z a b)] fun ω => circlePair (h ω) z r w := by
  have hr0 : 0 < r := ha.trans_lt hr.1
  have hε : 0 < min (r - a) (b - r) := lt_min (by linarith [hr.1]) (by linarith [hr.2])
  intro s hs
  refine GM.fieldSigma_mono h ?_ _ (measurable_circlePair_fieldSigma h z r hw hε hs)
  intro x hx
  obtain ⟨q, hq, hxq⟩ := mem_thickening_iff.1 hx
  rw [mem_sphere_iff_norm, abs_of_pos hr0] at hq
  rw [dist_eq_norm] at hxq
  have h1 : ‖x - z‖ - ‖q - z‖ ≤ ‖x - q‖ := by
    have := norm_sub_norm_le (x - z) (q - z); simpa using this
  have h2 : ‖q - z‖ - ‖x - z‖ ≤ ‖x - q‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub q x z; rw [norm_sub_rev q x] at this; linarith
  have e1 := min_le_left (r - a) (b - r)
  have e2 := min_le_right (r - a) (b - r)
  show a < ‖x - z‖ ∧ ‖x - z‖ < b
  constructor <;> linarith

/-- **Locality.** For `0 < a < b` and `r ∈ [a, b]` (endpoints included), `circlePair (g ω) z r (modeW c k)` is
almost surely equal to a `σ(g|_{A_{a,b}(z)})`-measurable function. -/
theorem exists_measurable_circlePair_closed {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → DistC}
    (hg : IsWholePlaneGFF g P) (z : ℂ) {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : r ∈ Icc a b)
    (c : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[fieldSigma g (annulus z a b)] F ∧
      (fun ω => circlePair (g ω) z r (modeW c k)) =ᵐ[P] F := by
  set m : ℝ := (a + b) / 2 with hm
  set rn : ℕ → ℝ := fun n => r + (m - r) / (n + 2) with hrn
  have hrn_mem : ∀ n, rn n ∈ Ioo a b := by
    intro n
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : rn n = (1 - 1 / (n + 2)) * r + (1 / (n + 2)) * m := by
      simp only [hrn]; field_simp; ring
    have ht : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have ht1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [h1]
    constructor <;> nlinarith [hr.1, hr.2]
  have hrn_lim : Tendsto rn atTop (𝓝 r) := by
    have : Tendsto (fun n : ℕ => (m - r) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hrn] using (tendsto_const_nhds (x := r)).add this
  obtain ⟨Y, hYc, hYe⟩ := exists_continuous_circlePair hg c hk z
  refine ⟨fun ω => limUnder atTop (fun n => circlePair (g ω) z (rn n) (modeW c k)), ?_, ?_⟩
  · let : MeasurableSpace Ω := fieldSigma g (annulus z a b)
    have hn : ∀ n, StronglyMeasurable fun ω => circlePair (g ω) z (rn n) (modeW c k) := fun n =>
      (measurable_circlePair_annulus g z (continuous_modeW c k) ha.le (hrn_mem n)).stronglyMeasurable
    exact (StronglyMeasurable.limUnder (l := atTop) hn).measurable
  · have hall : ∀ᵐ ω ∂P, ∀ n, Y (rn n) ω = circlePair (g ω) z (rn n) (modeW c k) := by
      rw [ae_all_iff]; intro n
      exact hYe (rn n) (by linarith [(hrn_mem n).1])
    filter_upwards [hall, hYe r (by linarith [hr.1])] with ω h1 h2
    have hcont : ContinuousAt (fun s => Y s ω) r :=
      (hYc ω).continuousAt (Ioi_mem_nhds (by linarith [hr.1]))
    have hlim : Tendsto (fun n => Y (rn n) ω) atTop (𝓝 (Y r ω)) := hcont.tendsto.comp hrn_lim
    simp only [← h1]
    rw [hlim.limUnder_eq, h2]

end LQGBallBdyDim
