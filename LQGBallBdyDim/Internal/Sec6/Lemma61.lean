import LQGBallBdyDim.Internal.Sec6.Lemma61Det
import LQGBallBdyDim.Internal.Sec6.Lemma61Bump
import LQGBallBdyDim.Internal.Sec6.Lemma62
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinDistC
import LQGMetric.Papers.GM.S3.GoodAnnulusMeas4a
import LQGMetricKPZ.Internal.BaseInputs
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# Lemma 6.1 (AUTO-11 form)

Gwynne, arXiv:1909.08588, Lemma 6.1 in the form fixed by ruling AUTO-11 (no disconnecting paths):
for `0 < a < b < r < c` (`r ≠ 1`) and `δ > 0`, with positive probability
`D_h(∂B_r, ∂B_r; A_{b,c}) ≤ δ · D_h(∂B_a, ∂B_b)`, i.e.
`internalDiam (D h) (sphere 0 r) (annulus 0 b c) ≤ δ * setDist (D h) (sphere 0 a) (sphere 0 b)`.

Proof (route `lem:6.1#route-bump`, AUTO-7/AUTO-11).
* `E_C = {D_h(∂B_a,∂B_b) ≥ 1/C} ∩ {internalDiam (∂B_r) (A_{r₁,r₂}) ≤ C}`; the union over `C = n+1` is
  everything on `lenSet` (positive distances between disjoint compacta, `exists_pos_setDist`; finite
  internal diameters of compacta in a connected open set for a length metric, `internalDiam_lt_top`),
  so some `E_C` has positive probability.
* the shift `ξ⁻¹ log(δ/C²) φ`, `φ` a radial bump equal to `1` on `A_{r₁,r₂}`, `0` on `cl B_b`, and `0` on
  `∂𝔻` (`exists_annulus_bump`; `r ≠ 1` lets the support avoid `∂𝔻`), maps `E_C` into the event (`shift_event`);
* transfer back by absolute continuity of the law of `h + φ'` w.r.t. the law of `h`
  (`map_addFun_absolutelyContinuous`).
The event is null-measurable (`BorelOnLen` plus a.s. `D_h ∈ lenSet`).

The restriction `r ≠ 1` is the S4-02 repair: for `r = 1` a bump equal to `1` on a neighbourhood of `∂𝔻`
has nonzero mean on `∂𝔻` and the laws of `h` and `h + c φ` are singular.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- the event of Lemma 6.1 as a set of distributions -/
def lem61Event (Dm : DistC → ContMetric) (a b c r δ : ℝ) : Set DistC :=
  {g | Blueprint.internalDiam (Dm g) (sphere (0 : ℂ) r) (Blueprint.annulus 0 b c : Set ℂ) ≤
    ENNReal.ofReal δ * Blueprint.setDist (Dm g) (sphere (0 : ℂ) a) (sphere (0 : ℂ) b)}

theorem borelOnLen_lem61Event {Dm : DistC → ContMetric} (hDm : Measurable Dm) {a b c r δ : ℝ}
    (hbr : b < r) (hrc : r < c) :
    GM.BorelOnLen Dm (lem61Event Dm a b c r δ) := by
  have hhi : Measurable fun g => ENNReal.ofReal δ * Blueprint.setDist (Dm g) (sphere (0 : ℂ) a)
      (sphere (0 : ℂ) b) :=
    measurable_const.mul ((GM.measurable_setDist _ _).comp hDm)
  have hmaps : MapsTo (fun x : ℂ × ℂ => x.1) (sphere (0 : ℂ) r ×ˢ sphere (0 : ℂ) r)
      (Blueprint.annulus 0 b c : Set ℂ) := by
    intro x hx
    have := mem_sphere_zero_iff_norm.1 hx.1
    show b < ‖x.1 - 0‖ ∧ ‖x.1 - 0‖ < c
    rw [sub_zero]
    exact ⟨by linarith, by linarith⟩
  have hmaps' : MapsTo (fun x : ℂ × ℂ => x.2) (sphere (0 : ℂ) r ×ˢ sphere (0 : ℂ) r)
      (Blueprint.annulus 0 b c : Set ℂ) := by
    intro x hx
    have := mem_sphere_zero_iff_norm.1 hx.2
    show b < ‖x.2 - 0‖ ∧ ‖x.2 - 0‖ < c
    rw [sub_zero]
    exact ⟨by linarith, by linarith⟩
  have key := GM.borelOnLen_forall_internal hDm (Blueprint.annulus 0 b c).isOpen
    (A := sphere (0 : ℂ) r ×ˢ sphere (0 : ℂ) r) (p := fun x => x.1) (q := fun x => x.2)
    continuous_fst.continuousOn continuous_snd.continuousOn hmaps hmaps'
    (lo := fun _ => 0) (measurable_const) hhi
  have e : lem61Event Dm a b c r δ = {g | ∀ x ∈ sphere (0 : ℂ) r ×ˢ sphere (0 : ℂ) r,
      (fun _ : DistC => (0 : ℝ≥0∞)) g ≤ (Dm g).internal (Blueprint.annulus 0 b c : Set ℂ) x.1 x.2 ∧
      (Dm g).internal (Blueprint.annulus 0 b c : Set ℂ) x.1 x.2 ≤
        ENNReal.ofReal δ * Blueprint.setDist (Dm g) (sphere (0 : ℂ) a) (sphere (0 : ℂ) b)} := by
    ext g
    simp only [lem61Event, Blueprint.internalDiam, mem_ofPred_eq, iSup₂_le_iff, zero_le, true_and,
      Prod.forall, mem_prod, and_imp]
    exact ⟨fun H u v hu hv => H u hu v hv, fun H u hu v hv => H u v hu hv⟩
  rw [e]
  exact key

theorem exists_bump_params {b r c : ℝ} (hb : 0 < b) (hbr : b < r) (hrc : r < c) (hr1 : r ≠ 1) :
    ∃ s₁ s₂ : ℝ, b ≤ s₁ ∧ s₁ < r ∧ r < s₂ ∧ s₂ ≤ c ∧ (s₂ ≤ 1 ∨ 1 ≤ s₁) := by
  rcases lt_or_gt_of_ne hr1 with h | h
  · exact ⟨b, min c 1, le_rfl, hbr, lt_min hrc h, min_le_left _ _, Or.inl (min_le_right _ _)⟩
  · exact ⟨max b 1, c, le_max_left _ _, max_lt hbr h, hrc, le_rfl, Or.inr (le_max_right _ _)⟩

theorem lemma_6_1 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {a b c r δ : ℝ} (ha : 0 < a) (hab : a < b) (hbr : b < r)
    (hrc : r < c) (hr1 : r ≠ 1) (hδ : 0 < δ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) :
    NullMeasurableSet {ω | Blueprint.internalDiam (Dm (h ω)) (sphere (0 : ℂ) r)
        (Blueprint.annulus 0 b c : Set ℂ) ≤
      ENNReal.ofReal δ * Blueprint.setDist (Dm (h ω)) (sphere (0 : ℂ) a) (sphere (0 : ℂ) b)} P ∧
    0 < P {ω | Blueprint.internalDiam (Dm (h ω)) (sphere (0 : ℂ) r)
        (Blueprint.annulus 0 b c : Set ℂ) ≤
      ENNReal.ofReal δ * Blueprint.setDist (Dm (h ω)) (sphere (0 : ℂ) a) (sphere (0 : ℂ) b)} := by
  have hb : 0 < b := ha.trans hab
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  have h38 := CONFW.dfgpsLem3_8_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21
  have hlen := GM.ae_mem_lenSet h38 hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) P h hh.1
  have hhm : Measurable h := hh.1.measurable
  have hgp := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  obtain ⟨s₁, s₂, hbs₁, hs₁r, hrs₂, hs₂c, hcirc⟩ := exists_bump_params hb hbr hrc hr1
  set r₁ : ℝ := (s₁ + r) / 2 with hr₁
  set r₂ : ℝ := (r + s₂) / 2 with hr₂
  have hs₁r₁ : s₁ < r₁ := by rw [hr₁]; linarith
  have hr₁r : r₁ < r := by rw [hr₁]; linarith
  have hrr₂ : r < r₂ := by rw [hr₂]; linarith
  have hr₂s₂ : r₂ < s₂ := by rw [hr₂]; linarith
  obtain ⟨φ, hφ0, hφ1, hφmid, hφin, hφout⟩ :=
    exists_annulus_bump (hb.trans_le hbs₁) hs₁r₁ (hr₁r.trans hrr₂).le hr₂s₂
  set S : Set DistC := lem61Event Dm a b c r δ with hS
  have hSbor : GM.BorelOnLen Dm S := borelOnLen_lem61Event hD.measurable hbr hrc
  have hSnm : NullMeasurableSet S (P.map h) := GM.nullMeasurableSet_of_borelOnLen hD.measurable hSbor hhm hlen
  have hpre : NullMeasurableSet (h ⁻¹' S) P :=
    hSnm.preimage (hhm.measurePreserving P).quasiMeasurePreserving
  refine ⟨hpre, ?_⟩
  show 0 < P (h ⁻¹' S)
  -- the base events
  set V₁ : Set ℂ := (Blueprint.annulus 0 r₁ r₂ : Set ℂ) with hV₁
  have hsph : sphere (0 : ℂ) r ⊆ V₁ := by
    intro x hx
    have := mem_sphere_zero_iff_norm.1 hx
    show r₁ < ‖x - 0‖ ∧ ‖x - 0‖ < r₂
    rw [sub_zero]; exact ⟨by linarith, by linarith⟩
  set T : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
      Blueprint.setDist (Dm (h ω)) (sphere (0 : ℂ) a) (sphere (0 : ℂ) b) ∧
    Blueprint.internalDiam (Dm (h ω)) (sphere (0 : ℂ) r) V₁ ≤ ENNReal.ofReal ((n : ℝ) + 1)} with hT
  have hgood : ∀ᵐ ω ∂P, ∃ n, ω ∈ T n := by
    filter_upwards [hlen] with ω hω
    have hL := LocalEvent.isLength_of_mem_lenSet hω
    obtain ⟨κ, hκ0, hκ⟩ := exists_pos_setDist (Dm (h ω)) (isCompact_sphere (0 : ℂ) a)
      (isCompact_sphere (0 : ℂ) b) (by
        rw [Set.disjoint_left]
        intro x hx hx'
        have h1 := mem_sphere_zero_iff_norm.1 hx
        have h2 := mem_sphere_zero_iff_norm.1 hx'
        linarith)
    have hfin := internalDiam_lt_top hL (Blueprint.annulus 0 r₁ r₂).isOpen
      (GM.Bilip.isPreconnected_annulus_zero (by linarith)) (isCompact_sphere (0 : ℂ) r) hsph
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hκ0
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (Blueprint.internalDiam (Dm (h ω)) (sphere (0 : ℂ) r) V₁).toReal
    refine ⟨n₁ + n₂, ?_, ?_⟩
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) hκ
      refine le_trans ?_ hn₁.le
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      linarith
    · rw [← ENNReal.ofReal_toReal hfin.ne]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      have : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
      linarith
  have hex : ∃ n, 0 < P (T n) := by
    by_contra hcon
    have h0 : ∀ n, P (T n) = 0 := fun n =>
      le_antisymm (not_lt.1 fun hlt => hcon ⟨n, hlt⟩) bot_le
    have hU : P (⋃ n, T n) = 0 := measure_iUnion_null h0
    have hbad : P {ω | ¬ ∃ n, ω ∈ T n} = 0 := ae_iff.1 hgood
    have : (univ : Set Ω) ⊆ (⋃ n, T n) ∪ {ω | ¬ ∃ n, ω ∈ T n} := by
      intro ω _
      by_cases hω : ∃ n, ω ∈ T n
      · obtain ⟨n, hn⟩ := hω; exact Or.inl (mem_iUnion.2 ⟨n, hn⟩)
      · exact Or.inr hω
    have := measure_mono_null this (measure_union_null hU hbad)
    simp at this
  obtain ⟨n, hn⟩ := hex
  -- the shift
  set C : ℝ := (n : ℝ) + 1 with hC
  have hC1 : 1 ≤ C := by rw [hC]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hC0 : 0 < C := by linarith
  set lam : ℝ := Real.log (δ / C ^ 2) with hlam
  have hexp : Real.exp lam = δ / C ^ 2 := Real.exp_log (by positivity)
  set φ' : TestC := (ξ⁻¹ * lam) • φ with hφ'
  have hφ'val : ∀ w, testCont φ' w = ξ⁻¹ * lam * φ w := fun w => rfl
  have hcirc0 : Real.circleAverage (testCont φ') 0 1 = 0 := by
    refine circleAverage_testCont_eq_zero_of_sphere fun x hx => ?_
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have : φ x = 0 := by
      rcases hcirc with h' | h'
      · exact hφout x (by rw [hx1]; exact h')
      · exact hφin x (by rw [hx1]; exact h')
    show ξ⁻¹ * lam * φ x = 0
    rw [this, mul_zero]
  -- the event for the shifted field
  have hshift : ∀ᵐ ω ∂P, ω ∈ T n → addFun (h ω) (testCont φ') ∈ S := by
    filter_upwards [hD.weyl P h hgp] with ω hw hωT
    obtain ⟨hT1, hT2⟩ := hωT
    have hξF : ∀ w, ξ * testCont φ' w = lam * φ w := fun w => by
      rw [hφ'val]; field_simp
    obtain ⟨hA1, hA2⟩ := shift_event (D := Dm (h ω)) (D' := Dm (addFun (h ω) (testCont φ')))
      (F := testCont φ') (ξ := ξ) (fun x y => (hw (testCont φ') x y).symm) (a := a) (b := b)
      (c := c) (r := r) (r₁ := r₁) (r₂ := r₂) (lam := lam) (κ := 1 / C) hab
      (by linarith) (by linarith)
      (fun w hw0 => by rw [hξF, hφin w (hw0.trans hbs₁), mul_zero])
      (fun w hw1 hw2 => by rw [hξF, hφmid w hw1.le hw2.le, mul_one]) hT1
    show Blueprint.internalDiam (Dm (addFun (h ω) (testCont φ'))) (sphere (0 : ℂ) r)
        (Blueprint.annulus 0 b c : Set ℂ) ≤ ENNReal.ofReal δ *
      Blueprint.setDist (Dm (addFun (h ω) (testCont φ'))) (sphere (0 : ℂ) a) (sphere (0 : ℂ) b)
    refine hA2.trans ?_
    refine le_trans (mul_le_mul' le_rfl hT2) ?_
    rw [hexp, ← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (δ / C ^ 2 * C) = ENNReal.ofReal δ * ENNReal.ofReal (1 / C) := by
          rw [← ENNReal.ofReal_mul hδ.le]; congr 1; field_simp
      _ ≤ _ := mul_le_mul' le_rfl hA1
  -- measurability of the shifted field and transfer
  have hshm : Measurable fun ω => addFun (h ω) (testCont φ') :=
    (measurable_addFun_left _).comp hhm
  have h1 : 0 < P ((fun ω => addFun (h ω) (testCont φ')) ⁻¹' S) :=
    lt_of_lt_of_le hn (measure_mono_ae (hshift.mono fun ω hω hωT => hω hωT))
  have h2 : 0 < (P.map fun ω => addFun (h ω) (testCont φ')) S :=
    lt_of_lt_of_le h1 (Measure.le_map_apply hshm.aemeasurable S)
  have hac := map_addFun_absolutelyContinuous hh hcirc0
  have h3 : 0 < (P.map h) S := by
    by_contra hz
    have hz0 : (P.map h) S = 0 := le_antisymm (not_lt.1 hz) (bot_le)
    exact absurd (hac hz0) h2.ne'
  rwa [Measure.map_apply₀ hhm.aemeasurable hSnm] at h3

end LQGBallBdyDim
