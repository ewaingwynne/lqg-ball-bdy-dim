import LQGBallBdyDim.Internal.Sec6.Trace.Lemma44

/-!
# Trace-determined condition 7, Lemma 6.4 at the level of traces, and the comparison (4.17)

Gwynne, arXiv:1909.08588, condition 7 of `E_{z,j}` (`source/paper.txt` L1365-L1372), Lemma 4.4
(L1458-L1470), Lemma 6.4 (L3246-L3262), (4.17) and (6.25).  Unit scale, `U = B_{1/3}(0)`, class
`F = harmClass A` (as in `RN/Lemma64.lean`).

* `lemma_4_4` : for `f` harmonic on `𝔻`, the Radon–Nikodym derivative of the law of `(h̊ + f)|_U` w.r.t. the
  law of `h|_U` has a version `m ∘ traceIn (1/3)`, `m` measurable on the trace space.
* `lemma_6_4_trace` : simultaneous versions `mv f ∘ traceIn (1/3)` (`f ∈ F`) with pointwise bounds
  `lo ≤ mv f ≤ hi` on the trace space and `P[L⁻¹ ≤ lo, hi ≤ L at the trace of h|_U] ≥ 1 - ε` for `L` large.
  This is G3's sandwich (`RN.lemma_6_5_abstract`) pushed forward to the trace space, pulled back by
  `lemma_4_4_trace`.
* `cond7T lo hi L := traceIn (1/3) ⁻¹' RN.goodSet lo hi L`, a measurable set of fields on `U`;
  `cond7T lo hi L = cond7 (lo ∘ traceIn) (hi ∘ traceIn) L`, so `comparison_4_17` applies verbatim:
  `comparison_4_17_trace`.
* Locality: `ae_preimage_cond7T` (a.s. the event is `{bdyTrace (1/3) h ∈ goodSet}`, a function of the
  circle modes of `h` on `∂U`), `aeEventIn_trace_annulus` (a.s. equal to an event of
  `σ(h|_{A_{a,b}(0)})` for every `0 < a < b` with `a ≤ 1/3 ≤ b`: outer collars `a = 1/3` and inner collars
  `b = 1/3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
open InnerProductSpace
open LQGMetric LQGMetric.Blueprint LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC}

/-- the trace statistic on `𝒟'(𝔻)`: inner trace of the restriction to `B_{1/3}(0)` -/
theorem measurable_traceIn_distRes :
    Measurable fun x : DistOn (ballO 0 1) =>
      traceIn (1 / 3) (GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) x) :=
  (measurable_traceIn (1 / 3)).comp (GM.measurable_distRes _ _)

/-- mutual absolute continuity of the trace laws of `h|_U` and `h̊|_U` -/
theorem trace_mutually_ac [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P)
    (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) :
    (P.map fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω))) ≪
        (P.map fun ω => traceIn (1 / 3)
          (GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (restrictTo (ballO 0 1) (hz ω)))) ∧
      (P.map fun ω => traceIn (1 / 3)
          (GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (restrictTo (ballO 0 1) (hz ω)))) ≪
        (P.map fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω))) := by
  have hBD : ballO 0 (1 / 3) ≤ ballO 0 1 := fun x hx => ball_subset_ball (by norm_num) hx
  obtain ⟨hac1, hac2⟩ := plane_mutually_ac hh H (s := 1 / 3) (by norm_num) (by norm_num)
  have hX : (fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (restrictTo (ballO 0 1) (h ω))) =
      fun ω => restrictTo (ballO 0 (1 / 3)) (h ω) := funext fun ω => GM.distRes_restrictTo hBD _
  rw [hX] at hac1 hac2
  have hτ := measurable_traceIn (1 / 3)
  have hXm : Measurable fun ω => restrictTo (ballO 0 (1 / 3)) (h ω) :=
    (measurable_restrictTo _).comp hh.1.measurable
  have hZm : Measurable fun ω =>
      GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (restrictTo (ballO 0 1) (hz ω)) :=
    (GM.measurable_distRes _ _).comp H.zeroBoundary.measurable
  have e1 := hac1.map hτ
  have e2 := hac2.map hτ
  rw [Measure.map_map hτ hXm, Measure.map_map hτ hZm] at e1
  rw [Measure.map_map hτ hXm, Measure.map_map hτ hZm] at e2
  exact ⟨e1, e2⟩

/-- **Lemma 4.4** (`U = B_{1/3}(0)`): the Radon–Nikodym derivative of the law of `(h̊ + f)|_U` with
respect to the law of `h|_U` has a version which is a measurable function of the trace. -/
theorem lemma_4_4 [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P)
    (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball 0 1)) :
    ∃ m : (ℕ × Bool → ℝ) → ℝ≥0∞, Measurable m ∧
      (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity
          (fun x => m (traceIn (1 / 3) x)) =
        P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
          (restrictTo (ballO 0 1) (hz ω) + shiftDist f hf) := by
  have hadm : ZBAdmissible (ballO 0 1) := zbAdmissible_of_isBounded isBounded_ball
  have hne : ((ballO 0 1 : Opens ℂ) : Set ℂ).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hac := map_restrict_add_absolutelyContinuous_zb hadm hne H.zeroBoundary (shiftSub f hf)
    (shiftDist f hf) (shiftDist_apply f hf) measurable_traceIn_distRes
  have hac' := hac.trans (trace_mutually_ac hh H).2
  refine ⟨_, Measure.measurable_rnDeriv _ _, lemma_4_4_trace hh H hf (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _ hac')⟩

/-- **Lemma 6.4 at the level of traces** (unit scale, `s = 1/3`, `r = 1/2`). -/
theorem lemma_6_4_trace [IsProbabilityMeasure P] (A : ℝ) (hh : IsNormalizedWPGFF h P)
    (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) :
    ∃ (lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞) (mv : harmClass A → (ℕ × Bool → ℝ) → ℝ≥0∞),
      Measurable lo ∧ Measurable hi ∧ (∀ f, Measurable (mv f)) ∧
      (∀ f : harmClass A,
        (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity
            (fun x => mv f (traceIn (1 / 3) x)) =
          P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (restrictTo (ballO 0 1) (hz ω) + shiftDist f.1 f.2.1)) ∧
      (∀ f y, lo y ≤ mv f y ∧ mv f y ≤ hi y) ∧
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
        P ((fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω))) ⁻¹'
          (RN.goodSet lo hi L)ᶜ) ≤ ε := by
  obtain ⟨M⟩ := gaussMajorant_nonempty A
  have hadm : ZBAdmissible (ballO 0 1) := zbAdmissible_of_isBounded isBounded_ball
  have hne : ((ballO 0 1 : Opens ℂ) : Set ℂ).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hg : IsZeroBoundaryGFF (ballO 0 1) (fun ω => restrictTo (ballO 0 1) (hz ω)) P :=
    H.zeroBoundary
  obtain ⟨hac1, hac2⟩ := trace_mutually_ac hh H
  have hint : ∫⁻ x, M.Uf x ∂(P.map fun ω => restrictTo (ballO 0 1) (hz ω)) < ∞ := by
    rw [lintegral_map M.measurable_Uf hg.measurable]
    exact M.integrable P _ hg
  have hτm : Measurable fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω)) :=
    (measurable_traceIn (1 / 3)).comp ((measurable_restrictTo _).comp hh.1.measurable)
  have : IsFiniteMeasure (P.map fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω))) :=
    inferInstance
  obtain ⟨h1, h2, h3, h4, h5⟩ := RN.lemma_6_5_abstract (W := ℕ × Bool → ℝ) hadm hne hg
    measurable_traceIn_distRes
    (fun f : harmClass A => shiftSub f.1 f.2.1) (fun f => shiftDist f.1 f.2.1)
    (fun f φ => shiftDist_apply f.1 f.2.1 φ) M.measurable_Vf M.measurable_Uf M.Vf_pos hint
    M.Vf_le_Uf (fun f x => M.Vf_le f.1 f.2 x) (fun f x => M.le_Uf f.1 f.2 x)
    (P.map fun ω => traceIn (1 / 3) (restrictTo (ballO 0 (1 / 3)) (h ω))) hac1 hac2
  refine ⟨_, _, fun f => RN.sandVersion _ _ _ _, h3, h4, fun f => RN.measurable_sandVersion _ _ _ _,
    fun f => ?_, h2, fun ε hε => ?_⟩
  · exact lemma_4_4_trace hh H f.2.1 (RN.measurable_sandVersion _ _ _ _) (h1 f)
  · obtain ⟨L, hL, hLε⟩ := h5 ε hε
    refine ⟨L, hL, ?_⟩
    rw [← Measure.map_apply hτm (RN.measurableSet_goodSet h3 h4 L).compl]
    exact hLε

/-- **Trace-determined condition 7** (unit scale): the fields on `B_{1/3}(0)` whose inner trace lies
in the good set of the simultaneous versions of `lemma_6_4_trace`. -/
def cond7T (lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞) (L : ℝ) : Set (DistOn (ballO 0 (1 / 3))) :=
  traceIn (1 / 3) ⁻¹' RN.goodSet lo hi L

theorem measurableSet_cond7T {lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞} (hlo : Measurable lo)
    (hhi : Measurable hi) (L : ℝ) : MeasurableSet (cond7T lo hi L) :=
  measurable_traceIn (1 / 3) (RN.measurableSet_goodSet hlo hhi L)

theorem cond7T_eq_cond7 (lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞) (L : ℝ) :
    cond7T lo hi L = cond7 (fun x => lo (traceIn (1 / 3) x)) (fun x => hi (traceIn (1 / 3) x)) L :=
  rfl

/-- **Lemma 6.4 for `cond7T` together with the comparison (4.17)** (the trace form of
`comparison_4_17_final`). -/
theorem comparison_4_17_trace [IsProbabilityMeasure P] (A : ℝ) (hh : IsNormalizedWPGFF h P)
    (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) :
    ∃ (lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞), Measurable lo ∧ Measurable hi ∧
      (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
        P ((fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' (cond7T lo hi L)ᶜ) ≤ ε) ∧
      (∀ (f : harmClass A), ∃ Mf : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞, Measurable Mf ∧
        (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity Mf =
          P.map (fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (restrictTo (ballO 0 1) (hz ω) + shiftDist f.1 f.2.1)) ∧
        ∀ (L : ℝ), ∀ x ∈ cond7T lo hi L, ENNReal.ofReal L⁻¹ ≤ Mf x ∧ Mf x ≤ ENNReal.ofReal L) ∧
      ∀ {L : ℝ} {G' : Set (DistOn (ballO 0 (1 / 3)))}, MeasurableSet G' → G' ⊆ cond7T lo hi L →
        ∃ a' : Ω → DistOn (ballO 0 1),
          Measurable[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] a' ∧
          (fun ω => restrictTo (ballO 0 1) (hhar ω)) =ᵐ[P] a' ∧
          (∀ S : Set Ω, MeasurableSet[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] S →
            P (S ∩ (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' G') =
              ∫⁻ ω in S, shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∂P) ∧
          ∀ᵐ ω ∂P, harmPartMem A hhar ω →
            ENNReal.ofReal L⁻¹ * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' ≤
                shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∧
              shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ≤
                ENNReal.ofReal L * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' := by
  obtain ⟨lo, hi, mv, h1, h2, h3, h4, h5, h6⟩ := lemma_6_4_trace A hh H
  refine ⟨lo, hi, h1, h2, h6, fun f => ?_, fun {L G'} hG' hsub => ?_⟩
  · refine ⟨fun x => mv f (traceIn (1 / 3) x), (h3 f).comp (measurable_traceIn _), h4 f,
      fun L x hx => ?_⟩
    exact ⟨hx.1.trans (h5 f _).1, (h5 f _).2.trans hx.2⟩
  · exact comparison_4_17 (Mv := fun f x => mv f (traceIn (1 / 3) x))
      (lo := fun x => lo (traceIn (1 / 3) x)) (hi := fun x => hi (traceIn (1 / 3) x)) hh H h4
      (fun f w => h5 f _) hG' hsub

/-! ### Locality -/

/-- a.s. the inner trace of the field on `B_ρ(0)` is the family of its circle modes on `∂B_ρ(0)` -/
theorem ae_traceIn_eq_bdy (hh : IsWholePlaneGFF h P) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, traceIn ρ (restrictTo (ballO 0 ρ) (h ω)) = bdyTrace ρ (h ω) :=
  (ae_traceConv_field hh hρ).mono fun _ hω => hω.traceIn_eq

/-- **Condition 7 is determined by the circle modes of the field on `∂B_{1/3}(0)`**, a.s. (for any set
`S` of traces). -/
theorem ae_preimage_trace (hh : IsWholePlaneGFF h P) {ρ : ℝ} (hρ : 0 < ρ) (S : Set (ℕ × Bool → ℝ)) :
    (fun ω => restrictTo (ballO 0 ρ) (h ω)) ⁻¹' (traceIn ρ ⁻¹' S) =ᵐ[P]
      (fun ω => bdyTrace ρ (h ω)) ⁻¹' S := by
  refine Filter.eventuallyEq_set.2 ?_
  filter_upwards [ae_traceIn_eq_bdy hh hρ] with ω hω
  show traceIn ρ (restrictTo (ballO 0 ρ) (h ω)) ∈ S ↔ bdyTrace ρ (h ω) ∈ S
  rw [hω]

theorem ae_preimage_cond7T (hh : IsWholePlaneGFF h P) (lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞) (L : ℝ) :
    (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' cond7T lo hi L =ᵐ[P]
      (fun ω => bdyTrace (1 / 3) (h ω)) ⁻¹' RN.goodSet lo hi L :=
  ae_preimage_trace hh (by norm_num) _

/-- the circle modes on `∂B_ρ(0)` are a.s. determined by the field on any annulus `A_{a,b}(0)` with
`a ≤ ρ ≤ b` (one-sided collars included) -/
theorem exists_measurable_bdyTrace_annulus (hh : IsWholePlaneGFF h P) {a b ρ : ℝ} (ha : 0 < a)
    (hab : a < b) (hρ : ρ ∈ Icc a b) :
    ∃ F : Ω → ℕ × Bool → ℝ, Measurable[fieldSigma h (annulus 0 a b)] F ∧
      (fun ω => bdyTrace ρ (h ω)) =ᵐ[P] F := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le ha hρ.1
  have key : ∀ i : ℕ × Bool, ∃ F : Ω → ℝ, Measurable[fieldSigma h (annulus 0 a b)] F ∧
      (fun ω => circlePair (h ω) 0 ρ (trW i)) =ᵐ[P] F := by
    intro i
    by_cases hi : i.1 = 0
    · set m : ℝ := (a + b) / 2 with hm
      set rn : ℕ → ℝ := fun n => ρ + (m - ρ) / (n + 2) with hrn
      have hrn_mem : ∀ n, rn n ∈ Ioo a b := by
        intro n
        have hn : (0 : ℝ) < n + 2 := by positivity
        have h1 : rn n = (1 - 1 / (n + 2)) * ρ + (1 / (n + 2)) * m := by
          simp only [hrn]; field_simp; ring
        have ht : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have ht1 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hma : a < m := by rw [hm]; linarith
        have hmb : m < b := by rw [hm]; linarith
        rw [h1]
        constructor <;> nlinarith [hρ.1, hρ.2]
      have hrn_lim : Tendsto rn atTop (𝓝 ρ) := by
        have : Tendsto (fun n : ℕ => (m - ρ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa [hrn] using (tendsto_const_nhds (x := ρ)).add this
      obtain ⟨Hc, hHc⟩ := DFGPS.exists_isCircleAvgVersion hh
      refine ⟨fun ω => limUnder atTop (fun n => circlePair (h ω) 0 (rn n) (trW i)), ?_, ?_⟩
      · let : MeasurableSpace Ω := fieldSigma h (annulus 0 a b)
        have hn : ∀ n, StronglyMeasurable fun ω => circlePair (h ω) 0 (rn n) (trW i) := fun n =>
          (measurable_circlePair_annulus h 0 (continuous_trW i) ha.le (hrn_mem n)).stronglyMeasurable
        exact (StronglyMeasurable.limUnder (l := atTop) hn).measurable
      · have hall : ∀ᵐ ω ∂P, ∀ n, Hc (rn n) 0 ω = circlePair (h ω) 0 (rn n) (trW i) := by
          rw [ae_all_iff]; intro n
          filter_upwards [hHc.ae_eq (rn n) (by linarith [(hrn_mem n).1]) 0] with ω hω
          rw [hω, circlePair_trW_zero hi]
        filter_upwards [hall, hHc.ae_eq ρ hρ0 0] with ω h1 h2
        have hc : ContinuousAt (fun p : ℝ × ℂ => Hc p.1 p.2 ω) (ρ, 0) :=
          (hHc.cont ω).continuousAt (prod_mem_nhds (Ioi_mem_nhds hρ0) univ_mem)
        have hl : Tendsto (fun n : ℕ => ((rn n, (0 : ℂ)) : ℝ × ℂ)) atTop (𝓝 (ρ, 0)) :=
          hrn_lim.prodMk_nhds tendsto_const_nhds
        have hlim := hc.tendsto.comp hl
        simp only [Function.comp_def, h1] at hlim
        rw [hlim.limUnder_eq, h2, circlePair_trW_zero hi]
    · rw [trW_of_pos hi]
      exact exists_measurable_circlePair_closed hh 0 ha hab hρ i.2 (Nat.one_le_iff_ne_zero.2 hi)
  choose F hFm hFe using key
  refine ⟨fun ω i => F i ω, ?_, ?_⟩
  · exact (@measurable_pi_iff Ω (ℕ × Bool) (fun _ => ℝ) (fieldSigma h (annulus 0 a b)) _ _).2 hFm
  · filter_upwards [ae_all_iff.2 hFe] with ω hω
    funext i
    exact hω i

/-- **Locality of trace events**: for a measurable set `S` of traces and `0 < a < b`, `a ≤ ρ ≤ b`, the
event `{traceIn ρ (h|_{B_ρ}) ∈ S}` is a.s. equal to an event of `σ(h|_{A_{a,b}(0)})`. -/
theorem aeEventIn_trace_annulus (hh : IsWholePlaneGFF h P) {a b ρ : ℝ} (ha : 0 < a)
    (hab : a < b) (hρ : ρ ∈ Icc a b) {S : Set (ℕ × Bool → ℝ)} (hS : MeasurableSet S) :
    AEEventIn P (fieldSigma h (annulus 0 a b))
      ((fun ω => restrictTo (ballO 0 ρ) (h ω)) ⁻¹' (traceIn ρ ⁻¹' S)) := by
  obtain ⟨F, hFm, hFe⟩ := exists_measurable_bdyTrace_annulus hh ha hab hρ
  refine ⟨F ⁻¹' S, hFm hS, (ae_preimage_trace hh (lt_of_lt_of_le ha hρ.1) S).trans ?_⟩
  refine Filter.eventuallyEq_set.2 ?_
  filter_upwards [hFe] with ω hω
  show bdyTrace ρ (h ω) ∈ S ↔ F ω ∈ S
  rw [hω]

/-- **Locality of condition 7** (unit scale): a.s. equal to an event of `σ(h|_{A_{a,b}(0)})`, for every
`0 < a ≤ 1/3 ≤ b`, `a < b`. -/
theorem aeEventIn_cond7T_annulus (hh : IsWholePlaneGFF h P) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h3 : (1 / 3 : ℝ) ∈ Icc a b) {lo hi : (ℕ × Bool → ℝ) → ℝ≥0∞} (hlo : Measurable lo)
    (hhi : Measurable hi) (L : ℝ) :
    AEEventIn P (fieldSigma h (annulus 0 a b))
      ((fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' cond7T lo hi L) :=
  aeEventIn_trace_annulus hh ha hab h3 (RN.measurableSet_goodSet hlo hhi L)

end Trace

end LQGBallBdyDim
