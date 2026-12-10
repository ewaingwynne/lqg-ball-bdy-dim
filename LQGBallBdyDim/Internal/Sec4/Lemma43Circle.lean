import LQGBallBdyDim.Internal.Sec4.Events
import LQGMetric.Papers.GM.S2.SpatialIndepCirc
import LQGMetric.Papers.GM.S5.Event3Loc

/-!
# Lemma 4.3 (locality), circle-average and Dirichlet part

Gwynne, arXiv:1909.08588, Lemma 4.3 (`source/paper.txt` L1441-L1457): `E_{z,j}` is measurable w.r.t.
`σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`.  In Lean, for a whole-plane GFF `h` on `(Ω, P)`:
`AEEventIn P (comap h (annSigma z j)) (h ⁻¹' E)` ("a.s. equal to an event of the pull-back of the annulus
σ-algebra").  This file proves it for conditions 1, 2, 5, 10 (`aeEventIn_circle_part`); the circle averages on
the boundary circles of the annulus use the a.s. continuity of the circle average process
(`exists_measurable_circleAvg_closed`).  Conditions 3, 4, 6 (metric), 7, 8, 9 are *not* covered here; see the
report of the packet.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open LQGMetric.Blueprint (annulus fieldSigma nbhdO AEEventIn)
open LQGMetric.GM (fieldSigma_mono)

namespace LQGBallBdyDim

theorem exists_measurable_circleAvg_closed {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → DistC} (hg : IsWholePlaneGFF g P) (z : ℂ) {a b r : ℝ} (ha : 0 < a) (hab : a < b)
    (hr : r ∈ Icc a b) :
    ∃ F : Ω → ℝ, Measurable[fieldSigma g (annulus z a b)] F ∧
      (fun ω => circleAvg (g ω) r z) =ᵐ[P] F := by
  set c : ℝ := (a + b) / 2 with hc
  set rn : ℕ → ℝ := fun n => r + (c - r) / (n + 2) with hrn
  have hrn_mem : ∀ n, rn n ∈ Ioo a b := by
    intro n
    have hn : (0 : ℝ) < n + 2 := by positivity
    have h1 : rn n = (1 - 1 / (n + 2)) * r + (1 / (n + 2)) * c := by
      simp only [hrn]; field_simp; ring
    have ht : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have ht1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [h1]
    constructor <;> nlinarith [hr.1, hr.2]
  have hrn_lim : Tendsto rn atTop (𝓝 r) := by
    have : Tendsto (fun n : ℕ => (c - r) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [hrn] using (tendsto_const_nhds (x := r)).add this
  refine ⟨fun ω => limUnder atTop (fun n => circleAvg (g ω) (rn n) z), ?_, ?_⟩
  · letI : MeasurableSpace Ω := fieldSigma g (annulus z a b)
    have hn : ∀ n, StronglyMeasurable fun ω => circleAvg (g ω) (rn n) z := by
      intro n
      refine Measurable.stronglyMeasurable ?_
      have hε : 0 < min (rn n - a) (b - rn n) := lt_min (by linarith [(hrn_mem n).1]) (by linarith [(hrn_mem n).2])
      have := GM.measurable_circleAvg_fieldSigma g (rn n) z hε
      intro s hs
      refine fieldSigma_mono g ?_ _ (this hs)
      intro w hw
      obtain ⟨q, hq, hwq⟩ := mem_thickening_iff.1 hw
      rw [mem_sphere_iff_norm, abs_of_pos (by linarith [(hrn_mem n).1])] at hq
      rw [dist_eq_norm] at hwq
      have h1 : ‖w - z‖ - ‖q - z‖ ≤ ‖w - q‖ := by
        have := norm_sub_norm_le (w - z) (q - z); simpa using this
      have h2 : ‖q - z‖ - ‖w - z‖ ≤ ‖w - q‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub q w z; rw [norm_sub_rev q w] at this; linarith
      have e1 := min_le_left (rn n - a) (b - rn n)
      have e2 := min_le_right (rn n - a) (b - rn n)
      show a < ‖w - z‖ ∧ ‖w - z‖ < b
      constructor <;> linarith
    exact (StronglyMeasurable.limUnder (l := atTop) hn).measurable
  · obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hg
    have hall : ∀ᵐ ω ∂P, ∀ n, circleAvg (g ω) (rn n) z = H (rn n) z ω := by
      rw [ae_all_iff]; intro n
      filter_upwards [hH.ae_eq (rn n) (by linarith [(hrn_mem n).1]) z] with ω h1 using h1.symm
    filter_upwards [hall, hH.ae_eq r (by linarith [hr.1]) z] with ω h1 h2
    have hcont : ContinuousAt (fun p : ℝ × ℂ => H p.1 p.2 ω) (r, z) :=
      (hH.cont ω).continuousAt (prod_mem_nhds (Ioi_mem_nhds (by linarith [hr.1])) univ_mem)
    have hlim : Tendsto (fun n => H (rn n) z ω) atTop (𝓝 (H r z ω)) :=
      hcont.tendsto.comp (hrn_lim.prodMk_nhds tendsto_const_nhds)
    simp only [h1]
    rw [hlim.limUnder_eq, h2]

variable (p : EvPar)

theorem aeEventIn_inter {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {z : ℂ}
    {j : ℕ} {E F : Set Ω} (hE : AEEventIn P (MeasurableSpace.comap h (annSigma z j)) E)
    (hF : AEEventIn P (MeasurableSpace.comap h (annSigma z j)) F) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (E ∩ F) := by
  obtain ⟨E', hE', e⟩ := hE
  obtain ⟨F', hF', f⟩ := hF
  exact ⟨E' ∩ F', hE'.inter hF', e.inter f⟩

/-- a.s. `(f - f_{ε'}(z))_r(z) = f_r(z) - f_{ε'}(z)` -/
theorem ae_circleAvg_centerAt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) (ε' : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, circleAvg (centerAt ε' z (h ω)) r z = circleAvg (h ω) r z - circleAvg (h ω) ε' z := by
  filter_upwards [CircleAvg.ae_circleAvg_addConst hh z hr] with ω hω
  rw [centerAt, hω]; ring

theorem isWholePlaneGFF_centerAt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) (ε' : ℝ) :
    IsWholePlaneGFF (fun ω => centerAt ε' z (h ω)) P :=
  hh.addConst (c := fun ω => -circleAvg (h ω) ε' z) ((measurable_circleAvg_left ε' z).comp hh.measurable).neg

theorem comap_annSigma_eq {Ω : Type} (h : Ω → DistC) (z : ℂ) (j : ℕ) :
    MeasurableSpace.comap h (annSigma z j) =
      fieldSigma (fun ω => centerAt (epsJ (j - 1)) z (h ω))
        (annulus z (epsJ j) (epsJ (j - 1) / 3)) := by
  unfold annSigma fieldSigma
  rw [MeasurableSpace.comap_comp]; rfl

theorem measurable_centered_circleAvg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (epsJ (j - 1) / 3)) :
    ∃ F : Ω → ℝ, Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z) =ᵐ[P] F := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hab : epsJ (i + 1) < epsJ (i + 1 - 1) / 3 := by
    have := epsJ_succ_mul_le i; have := epsJ_pos (i + 1)
    simp only [Nat.add_sub_cancel]; linarith
  obtain ⟨F, hF, hae⟩ := exists_measurable_circleAvg_closed
    (isWholePlaneGFF_centerAt hh z (epsJ (i + 1 - 1))) z (epsJ_pos _) hab hr
  refine ⟨F, ?_, ?_⟩
  · rw [comap_annSigma_eq]; exact hF
  · have hr0 : 0 < r := lt_of_lt_of_le (epsJ_pos _) hr.1
    filter_upwards [hae, ae_circleAvg_centerAt hh z (epsJ (i + 1 - 1)) hr0] with ω h1 h2
    rw [← h1, h2]

/-! ### Conditions 1, 2 -/

theorem aeEventIn_cond1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond1 p z j) := by
  have hr : epsJ j ∈ Icc (epsJ j) (epsJ (j - 1) / 3) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := epsJ_succ_mul_le i; have := epsJ_pos (i + 1)
    simp only [Nat.add_sub_cancel]; exact ⟨le_rfl, by linarith⟩
  obtain ⟨F, hF, hae⟩ := measurable_centered_circleAvg hh z hj hr
  refine ⟨{ω | |F ω - p.α * logGap j| ≤ p.A * logGap j ^ ((3 : ℝ) / 4)}, ?_, ?_⟩
  · exact measurableSet_le (continuous_abs.measurable.comp (hF.sub_const _)) measurable_const
  · filter_upwards [hae] with ω hω
    show (|circleAvg (h ω) (epsJ j) z - circleAvg (h ω) (epsJ (j - 1)) z - p.α * logGap j| ≤ _) =
      (|F ω - p.α * logGap j| ≤ _)
    rw [← hω]

theorem aeEventIn_cond2 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond2 p z j) := by
  have hex : ∀ r : ratRadii (epsJ j) (epsJ (j - 1) / 3), ∃ F : Ω → ℝ,
      Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z) =ᵐ[P] F := fun r =>
    measurable_centered_circleAvg hh z hj ⟨r.2.1, r.2.2.1⟩
  choose F hF hae using hex
  have hc : Countable (ratRadii (epsJ j) (epsJ (j - 1) / 3)) := (countable_ratRadii _ _).to_subtype
  refine ⟨{ω | ∀ r : ratRadii (epsJ j) (epsJ (j - 1) / 3),
    |F r ω - p.α * Real.log (epsJ (j - 1) / r)| ≤ p.kA j * logGap j ^ ((3 : ℝ) / 4)}, ?_, ?_⟩
  · have : {ω | ∀ r : ratRadii (epsJ j) (epsJ (j - 1) / 3),
        |F r ω - p.α * Real.log (epsJ (j - 1) / r)| ≤ p.kA j * logGap j ^ ((3 : ℝ) / 4)} =
        ⋂ r : ratRadii (epsJ j) (epsJ (j - 1) / 3),
        {ω | |F r ω - p.α * Real.log (epsJ (j - 1) / r)| ≤ p.kA j * logGap j ^ ((3 : ℝ) / 4)} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun r =>
      measurableSet_le (continuous_abs.measurable.comp ((hF r).sub_const _)) measurable_const
  · have hall : ∀ᵐ ω ∂P, ∀ r : ratRadii (epsJ j) (epsJ (j - 1) / 3),
        circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z = F r ω :=
      ae_all_iff.2 fun r => hae r
    filter_upwards [hall] with ω hω
    show (∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3),
        |circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z - p.α * Real.log (epsJ (j - 1) / r)| ≤ _) =
      (∀ r : ratRadii (epsJ j) (epsJ (j - 1) / 3), |F r ω - p.α * Real.log (epsJ (j - 1) / r)| ≤ _)
    refine propext ⟨fun H r => ?_, fun H r hr => ?_⟩
    · rw [← hω r]; exact H r r.2
    · have := H ⟨r, hr⟩
      rw [← hω ⟨r, hr⟩] at this; exact this

/-! ### Condition 5 -/

theorem tsupport_phiZJ_subset (z : ℂ) (j : ℕ) :
    tsupport (phiZJ z j : ℂ → ℝ) ⊆ {u : ℂ | 3 * epsJ j / 2 ≤ ‖u - z‖ ∧ ‖u - z‖ ≤ 7 * epsJ j / 2} := by
  have hc : IsClosed {u : ℂ | 3 * epsJ j / 2 ≤ ‖u - z‖ ∧ ‖u - z‖ ≤ 7 * epsJ j / 2} :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  refine closure_minimal (fun u hu => ?_) hc
  by_contra hnot
  apply hu
  simp only [mem_ofPred_eq, not_and_or, not_le] at hnot
  rcases hnot with h | h
  · exact phiZJ_eq_zero_of_le (by linarith : ‖u - z‖ ≤ 3 * epsJ j / 2)
  · exact phiZJ_eq_zero_of_ge (by linarith)

theorem tsupport_cmTest_phiZJ_subset {z : ℂ} {j : ℕ} (hj : 1 ≤ j) :
    tsupport (cmTest (phiZJ z j) : ℂ → ℝ) ⊆
      (annulus z (epsJ j) (epsJ (j - 1) / 3) : Set ℂ) := by
  intro u hu
  have h1 := (GM.tsupport_cmTest_subset_m2m4 _ hu)
  obtain ⟨h2, h3⟩ := tsupport_phiZJ_subset z j h1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have := epsJ_succ_mul_le i; have := epsJ_pos (i + 1)
  show epsJ (i + 1) < ‖u - z‖ ∧ ‖u - z‖ < epsJ (i + 1 - 1) / 3
  simp only [Nat.add_sub_cancel]
  constructor <;> linarith

theorem dirInner_centerAt (r : ℝ) (z : ℂ) (f : DistC) (φ : TestC) :
    GM.dirInner (centerAt r z f) φ = GM.dirInner f φ := by
  unfold GM.dirInner
  rw [centerAt_apply, integral_cmTest]; ring

theorem measurableSet_cond5_annSigma (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    MeasurableSet[annSigma z j] (cond5 p z j) := by
  set V := annulus z (epsJ j) (epsJ (j - 1) / 3) with hV
  let φV : TestOn V := ⟨cmTest (phiZJ z j), (cmTest (phiZJ z j)).contDiff,
    (cmTest (phiZJ z j)).hasCompactSupport, tsupport_cmTest_phiZJ_subset hj⟩
  have e : cond5 p z j = {f | |(restrictTo V (centerAt (epsJ (j - 1)) z f)) φV| ≤ p.kA j} := by
    ext f
    have : (restrictTo V (centerAt (epsJ (j - 1)) z f)) φV =
        GM.dirInner (centerAt (epsJ (j - 1)) z f) (phiZJ z j) := by
      show (centerAt (epsJ (j - 1)) z f) (TestFunction.monoCLM ℝ φV) = _
      unfold GM.dirInner; congr 1
      ext x; simp [TestFunction.monoCLM_apply, φV]
    simp only [cond5, mem_ofPred_eq, this, dirInner_centerAt]
  rw [e]
  have hm : Measurable[annSigma z j] fun f : DistC => (restrictTo V (centerAt (epsJ (j - 1)) z f)) φV :=
    (measurable_distOn_apply φV).comp (comap_measurable _)
  exact measurableSet_le (continuous_abs.measurable.comp hm) measurable_const

theorem aeEventIn_cond5 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} (z : ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond5 p z j) :=
  have hm : MeasurableSet[MeasurableSpace.comap h (annSigma z j)] (h ⁻¹' cond5 p z j) :=
    ⟨_, measurableSet_cond5_annSigma p z hj, rfl⟩
  ⟨h ⁻¹' cond5 p z j, hm, Filter.EventuallyEq.rfl⟩

/-! ### Condition 10 -/

theorem measurableSet_cond10_annSigma (μ : Measure DistC) (z : ℂ) (j : ℕ) :
    MeasurableSet[annSigma z j] (cond10 p μ z j) :=
  measurableSet_le measurable_const ((stronglyMeasurable_condExp (m := annSigma z j)).measurable)

theorem aeEventIn_cond10 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (μ : Measure DistC) (z : ℂ) (j : ℕ) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond10 p μ z j) :=
  have hm : MeasurableSet[MeasurableSpace.comap h (annSigma z j)] (h ⁻¹' cond10 p μ z j) :=
    ⟨_, measurableSet_cond10_annSigma p μ z j, rfl⟩
  ⟨h ⁻¹' cond10 p μ z j, hm, Filter.EventuallyEq.rfl⟩

/-- **Lemma 4.3, circle-average / Dirichlet / conditional-probability part**: conditions 1, 2, 5, 10 of
`E_{z,j}` are, almost surely, events of `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`. -/
theorem aeEventIn_circle_part {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j))
      (h ⁻¹' (cond1 p z j ∩ cond2 p z j ∩ cond5 p z j ∩ cond10 p μ z j)) :=
  aeEventIn_inter (aeEventIn_inter (aeEventIn_inter (aeEventIn_cond1 p hh z hj)
    (aeEventIn_cond2 p hh z hj)) (aeEventIn_cond5 p z hj)) (aeEventIn_cond10 p μ z j)

end LQGBallBdyDim
