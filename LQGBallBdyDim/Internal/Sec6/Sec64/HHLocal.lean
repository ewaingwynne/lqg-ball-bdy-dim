import LQGBallBdyDim.Internal.Sec6.Sec64.HHLocData
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48OutBase
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusLemma46

/-!
# Lemma 4.6 (locality of `H^{out}`, `H^{in}`): ingredients

Gwynne, arXiv:1909.08588, Lemma 4.6 (`source/paper.txt` L1480-L1600).  Let `e > 0`, `V = A_{e/3,e}(z)` and
`hhSig h z e = σ((h - h_e(z))|_V)` (this is `outSig h z j` for `e = ε_{j-1}`).

* the circle averages `h_r(z) - h_e(z)` and the modes of `h` on `∂B_r(z)`, `r ∈ [e/3, e]`, are a.s. functions of
  `hhSig h z e` (collar locality of GT1, `exists_measurable_circleAvg_closed`,
  `exists_measurable_circlePair_closed`);
* hence the continuous extensions `harmOutExt`, `harmInExt` are a.s. `hhSig`-measurable maps into `C(ℂ, ℝ)`
  (`exists_measurable_harmOutExt`, `exists_measurable_harmInExt`; no convergence of the series is needed);
* the internal diameter of `D` applied to `centred field - (continuous function)` on an open `U ⊆ V` is a.s. an
  event of `hhSig h z e` (`aeEventIn_diam_centered`, locality of the metric).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

/-- `σ((h - h_e(z))|_{A_{e/3,e}(z)})`; `outSig h z j = hhSig h z (epsJ (j - 1))` -/
@[instance_reducible] def hhSig {Ω : Type} (h : Ω → DistC) (z : ℂ) (e : ℝ) : MeasurableSpace Ω :=
  fieldSigma (fun ω => centerAt e z (h ω)) (annulus z (e / 3) e)

theorem outSig_eq_hhSig {Ω : Type} (h : Ω → DistC) (z : ℂ) (j : ℕ) :
    outSig h z j = hhSig h z (epsJ (j - 1)) := rfl

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem hh_lt {e : ℝ} (he : 0 < e) : e / 3 < e := by linarith

theorem hh_mem_Icc {e r : ℝ} (hr1 : e / 3 ≤ r) (hr2 : r ≤ e) : r ∈ Icc (e / 3) e := ⟨hr1, hr2⟩

/-- circle averages relative to `h_e(z)` on `[e/3, e]` -/
theorem exists_measurable_avgdiff (hh : IsWholePlaneGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) {r : ℝ}
    (hr : r ∈ Icc (e / 3) e) :
    ∃ F : Ω → ℝ, Measurable[hhSig h z e] F ∧
      (fun ω => circleAvg (h ω) r z - circleAvg (h ω) e z) =ᵐ[P] F := by
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨F, hF, hae⟩ := exists_measurable_circleAvg_closed (isWholePlaneGFF_centerAt hh z e) z he3
    (hh_lt he) hr
  refine ⟨F, hF, ?_⟩
  filter_upwards [hae, ae_circleAvg_centerAt hh z e (he3.trans_le hr.1)] with ω h1 h2
  rw [← h1, h2]

theorem exists_measurable_modeC (hh : IsWholePlaneGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) {r : ℝ}
    (hr : r ∈ Icc (e / 3) e) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[hhSig h z e] F ∧ (fun ω => cmode (h ω) z r k) =ᵐ[P] F := by
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨F, hF, hω⟩ := exists_measurable_circlePair_closed (isWholePlaneGFF_centerAt hh z e) z he3
    (hh_lt he) hr true hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [hω] with ω h1
  rw [circlePair_cos_eq, ← h1, circlePair_centerAt _ z (h ω) true hk]

theorem exists_measurable_modeS (hh : IsWholePlaneGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) {r : ℝ}
    (hr : r ∈ Icc (e / 3) e) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[hhSig h z e] F ∧ (fun ω => smode (h ω) z r k) =ᵐ[P] F := by
  have he3 : 0 < e / 3 := by positivity
  obtain ⟨F, hF, hω⟩ := exists_measurable_circlePair_closed (isWholePlaneGFF_centerAt hh z e) z he3
    (hh_lt he) hr false hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [hω] with ω h1
  rw [circlePair_sin_eq, ← h1, circlePair_centerAt _ z (h ω) false hk]

/-- a coefficient sequence whose terms `k ≥ 1` are a.s. `m`-measurable has an everywhere `m`-measurable
version for `k ≥ 1`, a.s. equal for all `k ≥ 1` simultaneously -/
theorem exists_measurable_seq {m : MeasurableSpace Ω} (c : Ω → ℕ → ℝ)
    (hc : ∀ k, 1 ≤ k → ∃ F : Ω → ℝ, Measurable[m] F ∧ (fun ω => c ω k) =ᵐ[P] F) :
    ∃ C : ℕ → Ω → ℝ, (∀ k, Measurable[m] (C k)) ∧ ∀ᵐ ω ∂P, ∀ k, 1 ≤ k → c ω k = C k ω := by
  have hC' : ∀ k, ∃ F : Ω → ℝ, Measurable[m] F ∧ (1 ≤ k → (fun ω => c ω k) =ᵐ[P] F) := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := hc k hk; exact ⟨F, hF, fun _ => e⟩
    · exact ⟨fun _ => 0, @measurable_const ℝ Ω _ m 0, fun h => absurd h hk⟩
  choose C hC eC using hC'
  refine ⟨C, hC, ?_⟩
  refine ae_all_iff.2 fun k => ?_
  by_cases hk : 1 ≤ k
  · filter_upwards [eC k hk] with ω hω _ using hω
  · exact Filter.Eventually.of_forall fun _ h => absurd h hk

theorem exists_measurable_harmOutExt (hh : IsWholePlaneGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) (m : ℝ) :
    ∃ G : Ω → C(ℂ, ℝ), Measurable[hhSig h z e] G ∧
      (fun ω => harmOutExt (h ω) z (e / 3) e m) =ᵐ[P] G := by
  have hr : e ∈ Icc (e / 3) e := hh_mem_Icc (by linarith) le_rfl
  obtain ⟨C, hC, eC⟩ := exists_measurable_seq (P := P) (m := hhSig h z e) (fun ω k => cmode (h ω) z e k)
    (fun k hk => exists_measurable_modeC hh z he hr hk)
  obtain ⟨S, hS, eS⟩ := exists_measurable_seq (P := P) (m := hhSig h z e) (fun ω k => smode (h ω) z e k)
    (fun k hk => exists_measurable_modeS hh z he hr hk)
  refine ⟨fun ω => harmOutExtD (fun k => C k ω) (fun k => S k ω) z (e / 3) e m,
    @measurable_harmOutExtD_comp Ω (hhSig h z e) (fun ω k => C k ω) (fun ω k => S k ω) hC hS z _ _ _, ?_⟩
  filter_upwards [eC, eS] with ω h1 h2
  rw [harmOutExt_eq_D]
  exact harmOutExtD_congr h1 h2 z _ _ _

theorem exists_measurable_harmInExt (hh : IsWholePlaneGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) (m : ℝ) :
    ∃ G : Ω → C(ℂ, ℝ), Measurable[hhSig h z e] G ∧
      (fun ω => harmInExt (h ω) z (e / 3) e m) =ᵐ[P] G := by
  have hr : e / 3 ∈ Icc (e / 3) e := hh_mem_Icc le_rfl (by linarith)
  obtain ⟨C, hC, eC⟩ := exists_measurable_seq (P := P) (m := hhSig h z e)
    (fun ω k => cmode (h ω) z (e / 3) k) (fun k hk => exists_measurable_modeC hh z he hr hk)
  obtain ⟨S, hS, eS⟩ := exists_measurable_seq (P := P) (m := hhSig h z e)
    (fun ω k => smode (h ω) z (e / 3) k) (fun k hk => exists_measurable_modeS hh z he hr hk)
  obtain ⟨d, hd, ed⟩ := exists_measurable_avgdiff hh z he hr
  refine ⟨fun ω => harmInExtD (d ω) (fun k => C k ω) (fun k => S k ω) z (e / 3) e m,
    @measurable_harmInExtD_comp Ω (hhSig h z e) d (fun ω k => C k ω) (fun ω k => S k ω) hd hC hS
      z _ _ _, ?_⟩
  filter_upwards [eC, eS, ed] with ω h1 h2 h3
  rw [harmInExt_eq_D]
  exact harmInExtD_congr h3 h1 h2 z _ _ _

end

/-! ### Measurability of the restriction of `Ψ + F` -/

theorem measurable_restrictTo_addFun_gen {Ω : Type} {M : MeasurableSpace Ω} (O : TopologicalSpace.Opens ℂ)
    {Ψ : Ω → DistC} {F : Ω → C(ℂ, ℝ)} (hΨ : Measurable[M] fun ω => restrictTo O (Ψ ω))
    (hF : Measurable[M] F) : Measurable[M] fun ω => restrictTo O (addFun (Ψ ω) (F ω)) := by
  refine (measurable_distOn_iff (α := Ω)).2 fun φ => ?_
  have e : ∀ ω, restrictTo O (addFun (Ψ ω) (F ω)) φ = restrictTo O (Ψ ω) φ +
      ofCont (F ω) (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := O) (Ω₂ := ⊤) φ) := fun ω => rfl
  simp_rw [e]
  exact ((measurable_distOn_apply φ).comp hΨ).add
    ((measurable_ofCont_apply (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := O) (Ω₂ := ⊤) φ)).comp hF)

/-- the diameter event of a GFF plus a continuous function, on a general probability space -/
theorem exists_diam_set_gen {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → DistC} (hgp : IsGFFPlusCont Y P)
    (U : TopologicalSpace.Opens ℂ) (hne : (U : Set ℂ).Nonempty) (c : ℝ≥0∞) :
    ∃ S : Set (DistOn U), MeasurableSet S ∧ ∀ᵐ ω ∂P,
      (Blueprint.internalDiam (p.D (Y ω)) (U : Set ℂ) (U : Set ℂ) ≤ c ↔ restrictTo U (Y ω) ∈ S) := by
  obtain ⟨Φ, hΦ, hΦae⟩ := hD.locality P Y hgp U
  obtain ⟨v, hvU, hvD⟩ := DFGPS.L32M.exists_denseSeq hne
  set S : Set (DistOn U) := {x | ⨆ q : ℕ × ℕ, Φ x (v q.1) (v q.2) ≤ c} with hS
  refine ⟨S, ?_, ?_⟩
  · have hG : Measurable fun x : DistOn U => fun p' : ℕ × ℕ => Φ x (v p'.1) (v p'.2) :=
      measurable_pi_iff.2 fun p' => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hΦ)
    exact measurableSet_le (Measurable.iSup fun q => (measurable_pi_apply q).comp hG) measurable_const
  · filter_upwards [hΦae, hD.length P Y hgp] with ω h1 hl
    have hdiam := DFGPS.L32M.internalDiam_eq_iSup (p.D (Y ω)) hl U.isOpen subset_rfl hvU hvD
    have hRe : ∀ q : ℕ × ℕ, Φ (restrictTo U (Y ω)) (v q.1) (v q.2) = (p.D (Y ω)).internal U (v q.1) (v q.2) :=
      fun q => (h1 _ (hvU _) _ (hvU _)).symm
    show _ ↔ ⨆ q : ℕ × ℕ, Φ (restrictTo U (Y ω)) (v q.1) (v q.2) ≤ c
    simp only [hRe]
    rw [← hdiam]

theorem isGFFPlusCont_centered_gen {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) (e : ℝ) {H : Ω → C(ℂ, ℝ)} (hH : Measurable H) :
    IsGFFPlusCont (fun ω => addFun (centerAt e z (h ω)) (-(H ω))) P := by
  refine ⟨measurable_addFun.comp (((measurable_centerAt e z).comp hh.measurable).prodMk
    (measurable_neg_ext hH)), fun ω => ContinuousMap.const ℂ (-circleAvg (h ω) e z) + -(H ω), ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have h1 : Measurable fun ω => -circleAvg (h ω) e z :=
      ((measurable_circleAvg_left e z).comp hh.measurable).neg
    have h2 : Measurable fun ω => (-(H ω)) u :=
      (ContinuousMap.measurable_iff_eval.1 (measurable_neg_ext hH)) u
    exact h1.add h2
  · have : (fun ω => addFun (centerAt e z (h ω)) (-(H ω)) -
        ofCont (ContinuousMap.const ℂ (-circleAvg (h ω) e z) + -(H ω))) = h := by
      funext ω
      show h ω + ofCont (ContinuousMap.const ℂ (-circleAvg (h ω) e z)) + ofCont (-(H ω)) -
        ofCont (ContinuousMap.const ℂ (-circleAvg (h ω) e z) + -(H ω)) = h ω
      rw [DFGPS.T12.ofCont_add']
      simp
    rw [this]; exact hh

/-- **Locality of the metric on `U ⊆ A_{e/3,e}(z)`** applied to `(h - h_e(z)) - Hc` with `Hc` a.s. equal to an
`hhSig`-measurable continuous function. -/
theorem aeEventIn_diam_centered {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (z : ℂ)
    {e : ℝ} (U : TopologicalSpace.Opens ℂ) (hUV : U ≤ annulus z (e / 3) e) (hne : (U : Set ℂ).Nonempty)
    {Hc G : Ω → C(ℂ, ℝ)} (hHc : Measurable Hc) (hG : Measurable[hhSig h z e] G) (hae : Hc =ᵐ[P] G)
    (c : ℝ≥0∞) :
    AEEventIn P (hhSig h z e) {ω | Blueprint.internalDiam
      (p.D (addFun (centerAt e z (h ω)) (-(Hc ω)))) (U : Set ℂ) (U : Set ℂ) ≤ c} := by
  obtain ⟨S, hS, hSae⟩ := exists_diam_set_gen hD (isGFFPlusCont_centered_gen hh z e hHc) U hne c
  have hΨ : Measurable[hhSig h z e] fun ω => restrictTo U (centerAt e z (h ω)) :=
    (comap_measurable (fun ω => restrictTo U (centerAt e z (h ω)))).mono
      (GM.fieldSigma_mono (fun ω => centerAt e z (h ω)) hUV) le_rfl
  have hGm : Measurable[hhSig h z e] fun ω => restrictTo U (addFun (centerAt e z (h ω)) (-(G ω))) :=
    measurable_restrictTo_addFun_gen (M := hhSig h z e) U hΨ (@measurable_neg_ext Ω (hhSig h z e) G hG)
  refine ⟨(fun ω => restrictTo U (addFun (centerAt e z (h ω)) (-(G ω)))) ⁻¹' S, hGm hS, ?_⟩
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [hSae, hae] with ω h1 h2
  show Blueprint.internalDiam (p.D (addFun (centerAt e z (h ω)) (-(Hc ω)))) (U : Set ℂ) (U : Set ℂ) ≤ c ↔
    restrictTo U (addFun (centerAt e z (h ω)) (-(G ω))) ∈ S
  rw [h2] at h1 ⊢
  exact h1

/-! ### Countable conjunctions -/

theorem measurableSet_forall_abs_le {Ω ι : Type*} {m : MeasurableSpace Ω} [Countable ι] (F : ι → Ω → ℝ)
    (hF : ∀ i, Measurable (F i)) (A : ℝ) : MeasurableSet {ω | ∀ i, |F i ω| ≤ A} := by
  have : {ω | ∀ i, |F i ω| ≤ A} = ⋂ i, {ω | |F i ω| ≤ A} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_abs.measurable.comp (hF i)) measurable_const

theorem aeEventIn_forall_abs_le {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Countable ι] (f : ι → Ω → ℝ) (A : ℝ)
    (hf : ∀ i, ∃ F : Ω → ℝ, Measurable[m] F ∧ f i =ᵐ[P] F) :
    AEEventIn P m {ω | ∀ i, |f i ω| ≤ A} := by
  choose F hF eF using hf
  refine ⟨{ω | ∀ i, |F i ω| ≤ A}, ?_, ?_⟩
  · exact @measurableSet_forall_abs_le Ω ι m _ F hF A
  · refine Filter.eventuallyEqSet_iff.2 ?_
    have : ∀ᵐ ω ∂P, ∀ i, f i ω = F i ω := ae_all_iff.2 eF
    filter_upwards [this] with ω hω
    simp only [hω]

theorem aeEventIn_forall_mem_abs_le {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} {S : Set ι} (hS : S.Countable) (f : ι → Ω → ℝ) (A : ℝ)
    (hf : ∀ r ∈ S, ∃ F : Ω → ℝ, Measurable[m] F ∧ f r =ᵐ[P] F) :
    AEEventIn P m {ω | ∀ r ∈ S, |f r ω| ≤ A} := by
  haveI := hS.to_subtype
  have := aeEventIn_forall_abs_le m (P := P) (ι := S) (fun i => f i) A (fun i => hf i i.2)
  have e : {ω | ∀ r ∈ S, |f r ω| ≤ A} = {ω | ∀ i : S, |f i ω| ≤ A} := by
    ext ω; simp [Subtype.forall]
  rw [e]; exact this

theorem aeEventIn_inter_gen' {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {E F : Set Ω} (hE : AEEventIn P m E) (hF : AEEventIn P m F) : AEEventIn P m (E ∩ F) := by
  obtain ⟨E', hE', e⟩ := hE
  obtain ⟨F', hF', f⟩ := hF
  exact ⟨E' ∩ F', @MeasurableSet.inter _ m _ _ hE' hF', e.inter f⟩

end LQGBallBdyDim
