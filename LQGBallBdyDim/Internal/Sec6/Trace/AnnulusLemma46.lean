import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusLemma45
import LQGBallBdyDim.Internal.Sec4.Lemma43Metric
import LQGMetric.Papers.DFGPS.T12P6B

/-!
# Lemma 4.6: locality of `H^{in}`, `H^{out}`

Gwynne, arXiv:1909.08588, Lemma 4.6 (`source/paper.txt` L1480-L1600).  The internal diameter of `D_h` on an open
set `U` is a.s. determined by `h|_U` (locality of the metric); applied to the field `h^{in}_{z,j}`, resp.
`h^{out}_{z,j}` (a whole-plane GFF plus a continuous function) this shows that the diameter conjunct of
`H^{in}`, `H^{out}` is a.s. `{restrictTo U h^{in} ∈ S}` for a measurable `S`.  The circle conjunct is a function
of `(hz, trace)` by `lemma45_in`, `lemma45_out`.  Hence `H^{in}`, `H^{out}` are null-measurable and satisfy the
Markov property (`hMin_of`, `hMout_of`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (fieldSigma fieldSigmaClosed nbhdO annulus)
open LQGMetric.DFGPS.L32M (exists_denseSeq internalDiam_eq_iSup)

namespace LQGBallBdyDim

namespace Trace

theorem isGFFPlusCont_centered_addFun {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (z : ℂ) (ε : ℝ) {H : DistC → C(ℂ, ℝ)} (hH : Measurable H) :
    IsGFFPlusCont (fun f => addFun (centerAt ε z f) (-(H f))) μ := by
  refine ⟨measurable_addFun.comp ((measurable_centerAt ε z).prodMk (measurable_neg_ext hH)),
    fun f => ContinuousMap.const ℂ (-circleAvg f ε z) + -(H f), ?_, ?_⟩
  · refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have h1 : Measurable fun f : DistC => -circleAvg f ε z := (measurable_circleAvg_left ε z).neg
    have h2 : Measurable fun f : DistC => (-(H f)) u := (ContinuousMap.measurable_iff_eval.1 (measurable_neg_ext hH)) u
    exact h1.add h2
  · have : (fun f : DistC => addFun (centerAt ε z f) (-(H f)) -
        ofCont (ContinuousMap.const ℂ (-circleAvg f ε z) + -(H f))) = id := by
      funext f
      show f + ofCont (ContinuousMap.const ℂ (-circleAvg f ε z)) + ofCont (-(H f)) -
        ofCont (ContinuousMap.const ℂ (-circleAvg f ε z) + -(H f)) = f
      rw [DFGPS.T12.ofCont_add']
      simp
    rw [this]; exact hμ.1

theorem exists_diam_set {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC}
    [IsProbabilityMeasure μ] {Y : DistC → DistC} (hgp : IsGFFPlusCont Y μ) (U : Opens ℂ)
    (hne : (U : Set ℂ).Nonempty) (c : ℝ≥0∞) :
    ∃ S : Set (DistOn U), MeasurableSet S ∧ ∀ᵐ f ∂μ,
      (Blueprint.internalDiam (p.D (Y f)) (U : Set ℂ) (U : Set ℂ) ≤ c ↔ restrictTo U (Y f) ∈ S) := by
  obtain ⟨Φ, hΦ, hΦae⟩ := hD.locality μ Y hgp U
  obtain ⟨v, hvU, hvD⟩ := exists_denseSeq hne
  set S : Set (DistOn U) := {x | ⨆ q : ℕ × ℕ, Φ x (v q.1) (v q.2) ≤ c} with hS
  refine ⟨S, ?_, ?_⟩
  · have hG : Measurable fun x : DistOn U => fun p' : ℕ × ℕ => Φ x (v p'.1) (v p'.2) :=
      measurable_pi_iff.2 fun p' => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hΦ)
    exact measurableSet_le (Measurable.iSup fun q => (measurable_pi_apply q).comp hG) measurable_const
  · filter_upwards [hΦae, hD.length μ Y hgp] with f h1 hl
    have hdiam := internalDiam_eq_iSup (p.D (Y f)) hl U.isOpen subset_rfl hvU hvD
    have hRe : ∀ q : ℕ × ℕ, Φ (restrictTo U (Y f)) (v q.1) (v q.2) = (p.D (Y f)).internal U (v q.1) (v q.2) :=
      fun q => (h1 _ (hvU _) _ (hvU _)).symm
    show _ ↔ ⨆ q : ℕ × ℕ, Φ (restrictTo U (Y f)) (v q.1) (v q.2) ≤ c
    simp only [hRe]
    rw [← hdiam]


variable (p : EvPar)

theorem nonempty_annulus {z : ℂ} {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) :
    ((annulus z a b : Opens ℂ) : Set ℂ).Nonempty :=
  ⟨z + (((a + b) / 2 : ℝ) : ℂ), by
    show a < ‖z + (((a + b) / 2 : ℝ) : ℂ) - z‖ ∧ _
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith⟩

theorem measurable_nzModes (z : ℂ) (r : ℝ) : Measurable (nzModes z r) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) (measurable_pi_iff.2 fun k => ?_)
  · by_cases hk : k = 0
    · simp only [hk, ite_true]; exact measurable_const
    · simp only [hk, ite_false]; exact measurable_cmode z r k
  · by_cases hk : k = 0
    · simp only [hk, ite_true]; exact measurable_const
    · simp only [hk, ite_false]; exact measurable_smode z r k

/-- **Markov property for `H^{in}_{z,j}`** (`hMin` of `cond10_ae_of_markov`) and its null-measurability -/
theorem hMin_of (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    NullMeasurableSet (Hin p z j) μ ∧
      μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | innerAnnSigma z j] =ᵐ[μ]
        μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | annTraceSigma z j] := by
  have he := epsJ_pos j
  obtain ⟨hz, hzm, hcirc, hcond⟩ := lemma45_in hμ z hj
  have hgp : IsGFFPlusCont (fieldIn z j) μ :=
    isGFFPlusCont_centered_addFun hμ z (epsJ j)
      (H := fun f => harmInExt f z (epsJ j / 3) (epsJ j) (epsJ j / 2)) (measurable_harmInExt z _ _ _)
  obtain ⟨S, hS, hSae⟩ := exists_diam_set hD hgp (annulus z (epsJ j / 2) (epsJ j))
    (nonempty_annulus (by linarith) (by linarith))
    (ENNReal.ofReal (p.A * epsJ j ^ (xiGamma p.γ * Q p.γ)))
  set R : Set (DistC × ((ℕ → ℝ) × (ℕ → ℝ))) := {q | ∀ r ∈ ratRadii (epsJ j / 2) (epsJ j),
    |if r < epsJ j then circleAvg q.1 r z else 0| ≤ p.A} with hR
  have hRm : MeasurableSet R := by
    have : R = ⋂ r ∈ ratRadii (epsJ j / 2) (epsJ j),
        {q : DistC × ((ℕ → ℝ) × (ℕ → ℝ)) | |if r < epsJ j then circleAvg q.1 r z else 0| ≤ p.A} := by
      ext q; simp [hR]
    rw [this]
    refine MeasurableSet.biInter (countable_ratRadii _ _) fun r _ => ?_
    by_cases hr : r < epsJ j
    · simp only [hr, ite_true]
      exact measurableSet_le (continuous_abs.measurable.comp
        ((measurable_circleAvg_left r z).comp measurable_fst)) measurable_const
    · simp only [hr, ite_false]
      exact MeasurableSet.const _
  obtain ⟨ψ, hψm, h1, h2⟩ := hcond hS hRm
  set G : Set DistC := {f | restrictTo (annulus z (epsJ j / 2) (epsJ j)) (fieldIn z j f) ∈ S ∧
    (hz f, nzModes z (epsJ j) f) ∈ R} with hG
  have hGm : MeasurableSet G :=
    (((measurable_restrictTo _).comp (measurable_fieldIn z j)) hS).inter
      ((hzm.prodMk (measurable_nzModes z (epsJ j))) hRm)
  have hae : Hin p z j =ᵐ[μ] G := by
    filter_upwards [hSae, hcirc] with f hs hc
    refine propext ⟨fun h => ⟨(hs.1 h.1), ?_⟩, fun h => ⟨hs.2 h.1, ?_⟩⟩
    · intro r hr
      by_cases hrb : r < epsJ j
      · simp only [hrb, ite_true]
        rw [← hc r hr hrb]; exact h.2 r hr
      · have : r = epsJ j := le_antisymm hr.2.1 (not_lt.1 hrb)
        subst this
        have h3 := h.2 _ hr
        simp at h3 ⊢
        exact h3
    · intro r hr
      by_cases hrb : r < epsJ j
      · have := h.2 r hr
        simp only [hrb, ite_true] at this
        rw [hc r hr hrb]; exact this
      · have : r = epsJ j := le_antisymm hr.2.1 (not_lt.1 hrb)
        subst this
        have h3 := h.2 _ hr
        simp at h3 ⊢
        exact h3
  have hind := indicator_ae_eq_of_ae_eq_set (f := fun _ => (1 : ℝ)) hae
  refine ⟨hGm.nullMeasurableSet.congr hae.symm, ?_⟩
  exact ((condExp_congr_ae hind).trans h1).trans (condExp_congr_ae hind |>.trans h2).symm


/-- **Markov property for `H^{out}_{z,j-1}`** (`hMout` of `cond10_ae_of_markov`) and its null-measurability -/
theorem hMout_of (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    NullMeasurableSet (Hout p z (j - 1)) μ ∧
      μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | outCircSigma z j] =ᵐ[μ]
        μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | annTraceSigma z j] := by
  have he := epsJ_pos (j - 1)
  obtain ⟨hz, hzm, hcirc, hcond⟩ := lemma45_out hμ z hj
  have hgp : IsGFFPlusCont (fieldOut z (j - 1)) μ :=
    isGFFPlusCont_centered_addFun hμ z (epsJ (j - 1))
      (H := fun f => harmOutExt f z (epsJ (j - 1) / 3) (epsJ (j - 1)) (epsJ (j - 1) / 2))
      (measurable_harmOutExt z _ _ _)
  obtain ⟨S, hS, hSae⟩ := exists_diam_set hD hgp (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2))
    (nonempty_annulus (by linarith) (by linarith))
    (ENNReal.ofReal (p.A * epsJ (j - 1) ^ (xiGamma p.γ * Q p.γ)))
  set R : Set (DistC × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ))) := {q | ∀ r ∈ ratRadii (epsJ (j - 1) / 3) (epsJ (j - 1) / 2),
    |if r = epsJ (j - 1) / 3 then q.2.1.1 else q.2.1.1 *
      (Real.log (epsJ (j - 1) / r) / Real.log (epsJ (j - 1) / (epsJ (j - 1) / 3))) + circleAvg q.1 r z| ≤ p.A}
    with hR
  have hRm : MeasurableSet R := by
    have : R = ⋂ r ∈ ratRadii (epsJ (j - 1) / 3) (epsJ (j - 1) / 2),
        {q : DistC × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) | |if r = epsJ (j - 1) / 3 then q.2.1.1 else q.2.1.1 *
      (Real.log (epsJ (j - 1) / r) / Real.log (epsJ (j - 1) / (epsJ (j - 1) / 3))) + circleAvg q.1 r z| ≤ p.A} := by
      ext q; simp [hR]
    rw [this]
    refine MeasurableSet.biInter (countable_ratRadii _ _) fun r _ => ?_
    have hc : Measurable fun q : DistC × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) => q.2.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    by_cases hr : r = epsJ (j - 1) / 3
    · simp only [hr, ite_true]
      exact measurableSet_le (continuous_abs.measurable.comp hc) measurable_const
    · simp only [hr, ite_false]
      exact measurableSet_le (continuous_abs.measurable.comp
        ((hc.mul_const _).add ((measurable_circleAvg_left r z).comp measurable_fst))) measurable_const
  obtain ⟨ψ, hψm, h1, h2⟩ := hcond hS hRm
  set G : Set DistC := {f | restrictTo (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1) / 2)) (fieldOut z (j - 1) f) ∈ S ∧
    (hz f, circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f)) ∈ R} with hG
  have hGm : MeasurableSet G :=
    (((measurable_restrictTo _).comp (measurable_fieldOut z (j - 1))) hS).inter
      ((hzm.prodMk ((measurable_circTrace z _).comp (measurable_centerAt _ z))) hRm)
  have hae : Hout p z (j - 1) =ᵐ[μ] G := by
    filter_upwards [hSae, hcirc] with f hs hc
    refine propext ⟨fun h => ⟨(hs.1 h.1), ?_⟩, fun h => ⟨hs.2 h.1, ?_⟩⟩
    · intro r hr
      rw [← hc r hr]; exact h.2 r hr
    · intro r hr
      rw [hc r hr]; exact h.2 r hr
  have hind := indicator_ae_eq_of_ae_eq_set (f := fun _ => (1 : ℝ)) hae
  refine ⟨hGm.nullMeasurableSet.congr hae.symm, ?_⟩
  exact ((condExp_congr_ae hind).trans h1).trans (condExp_congr_ae hind |>.trans h2).symm

end Trace

end LQGBallBdyDim
