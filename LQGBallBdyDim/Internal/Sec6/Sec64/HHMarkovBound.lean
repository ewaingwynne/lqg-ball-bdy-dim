import LQGBallBdyDim.Internal.Sec6.Sec64.HHMarkovPkg
import LQGBallBdyDim.Internal.Sec6.Sec64.MarkovTower
import LQGBallBdyDim.Internal.Sec5.ShiftModes

/-!
# `H^{out}_{z,m}` has conditional probability `≥ 3/4` given the whole outside of `A_{ε_m/3,ε_m}(z)`

Gwynne, arXiv:1909.08588, proof of Lemma 4.11 (`source/paper.txt` L1750-L1815), the steps (4.18)-(4.21).

On the event `cond10` the conditional probability of `H^{out}_{z,m} ∩ H^{in}_{z,m+1}` given the two traces
is `≥ 3/4`.  By Lemma 4.5 (`Trace.pkg_out`) the conditional probability of `H^{out}_{z,m}` given the full outside
`σ((h - h_{ε_m}(z))|_{ℂ∖A_{ε_m/3,ε_m}(z)})` is the same function of the traces.  Hence for every a.s. event `F`
of this outside σ-algebra on which `cond10` holds, `P[F ∩ H^{out}] ≥ (3/4) P[F]` (`hout_bound`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (fieldSigma fieldSigmaClosed nbhdO annulus AEEventIn)

namespace LQGBallBdyDim

namespace Trace

section generic

variable {Ω : Type} {𝒥 𝒜 : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_indicator_of_nullMeasurable [IsFiniteMeasure μ] {T : Set Ω}
    (hT : NullMeasurableSet T μ) : Integrable (T.indicator fun _ => (1 : ℝ)) μ := by
  obtain ⟨t, -, ht, e⟩ := hT.exists_measurable_superset_ae_eq
  have : T.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] t.indicator (fun _ => (1 : ℝ)) :=
    indicator_ae_eq_of_ae_eq_set e.symm
  exact ((integrable_const (1 : ℝ)).indicator ht).congr this.symm

theorem condExp_indicator_mono [IsFiniteMeasure μ] {T S : Set Ω}
    (hT : NullMeasurableSet T μ) (hS : NullMeasurableSet S μ) (hTS : T ⊆ S) :
    μ[T.indicator (fun _ => (1 : ℝ)) | 𝒜] ≤ᵐ[μ] μ[S.indicator (fun _ => (1 : ℝ)) | 𝒜] :=
  condExp_mono (integrable_indicator_of_nullMeasurable hT) (integrable_indicator_of_nullMeasurable hS)
    (Eventually.of_forall fun f => indicator_le_indicator_of_subset hTS (fun _ => zero_le_one) f)

/-- the abstract tower step: `P[F ∩ Hs] ≥ c P[F]` for an a.s. event `F` of `𝒥` whose conditional probability of `Hs`
given `𝒜` is `≥ c`, when `Hs` has the same conditional probability given `𝒥` and `𝒜` -/
theorem tower_of_eq [IsProbabilityMeasure μ] (h𝒥 : 𝒥 ≤ m0) {Hs B : Set Ω} (hB : MeasurableSet B)
    (hHB : Hs =ᵐ[μ] B)
    (heq : μ[B.indicator (fun _ => (1 : ℝ)) | 𝒥] =ᵐ[μ] μ[B.indicator (fun _ => (1 : ℝ)) | 𝒜])
    {F : Set Ω} (hF : AEEventIn μ 𝒥 F) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ᵐ f ∂μ, f ∈ F → c ≤ (μ[Hs.indicator (fun _ => (1 : ℝ)) | 𝒜]) f) :
    ENNReal.ofReal c * μ F ≤ μ (F ∩ Hs) := by
  have hind : Hs.indicator (fun _ => (1 : ℝ)) =ᵐ[μ] B.indicator (fun _ => (1 : ℝ)) :=
    indicator_ae_eq_of_ae_eq_set hHB
  have hcE : μ[Hs.indicator (fun _ => (1 : ℝ)) | 𝒜] =ᵐ[μ] μ[B.indicator (fun _ => (1 : ℝ)) | 𝒜] :=
    condExp_congr_ae hind
  rw [measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl hHB)]
  refine tower_ge h𝒥 hB hF hc0 ?_
  filter_upwards [hc, heq, hcE] with f h1 h2 h3 hf
  rw [h2, ← h3]
  exact h1 hf

end generic

theorem hout_bound {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (z : ℂ) (m : ℕ) {F : Set DistC}
    (hF : AEEventIn μ (fieldSigmaClosed (fun f : DistC => centerAt (epsJ m) z f)
      ((annulus z (epsJ m / 3) (epsJ m) : Opens ℂ) : Set ℂ)ᶜ) F)
    (hF10 : ∀ᵐ f ∂μ, f ∈ F → f ∈ cond10 p μ z (m + 1)) :
    ENNReal.ofReal (3 / 4) * μ F ≤ μ (F ∩ Hout p z m) := by
  have he := epsJ_pos m
  have hej := epsJ_pos (m + 1)
  have hlt := epsJ_lt_third (j := m + 1) (by omega)
  have hlt' : epsJ (m + 1) < epsJ m / 3 := by simpa using hlt
  obtain ⟨hz', hm, hcirc, hY', hindJ, hindΨ⟩ := pkg_out hμ z m
  have hgp : IsGFFPlusCont (fieldOut z m) μ :=
    isGFFPlusCont_centered_addFun hμ z (epsJ m)
      (H := fun f => harmOutExt f z (epsJ m / 3) (epsJ m) (epsJ m / 2)) (measurable_harmOutExt z _ _ _)
  obtain ⟨S, hS, hSae⟩ := exists_diam_set hD hgp (annulus z (epsJ m / 3) (epsJ m / 2))
    (nonempty_annulus (by linarith) (by linarith))
    (ENNReal.ofReal (p.A * epsJ m ^ (xiGamma p.γ * Q p.γ)))
  set R : Set (DistC × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ))) := {q | ∀ r ∈ ratRadii (epsJ m / 3) (epsJ m / 2),
    |if r = epsJ m / 3 then q.2.1.1 else q.2.1.1 *
      (Real.log (epsJ m / r) / Real.log (epsJ m / (epsJ m / 3))) + circleAvg q.1 r z| ≤ p.A}
    with hR
  have hRm : MeasurableSet R := by
    have : R = ⋂ r ∈ ratRadii (epsJ m / 3) (epsJ m / 2),
        {q : DistC × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) | |if r = epsJ m / 3 then q.2.1.1 else q.2.1.1 *
      (Real.log (epsJ m / r) / Real.log (epsJ m / (epsJ m / 3))) + circleAvg q.1 r z| ≤ p.A} := by
      ext q; simp [hR]
    rw [this]
    refine MeasurableSet.biInter (countable_ratRadii _ _) fun r _ => ?_
    have hc : Measurable fun q : DistC × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) => q.2.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    by_cases hr : r = epsJ m / 3
    · simp only [hr, ite_true]
      exact measurableSet_le (continuous_abs.measurable.comp hc) measurable_const
    · simp only [hr, ite_false]
      exact measurableSet_le (continuous_abs.measurable.comp
        ((hc.mul_const _).add ((measurable_circleAvg_left r z).comp measurable_fst))) measurable_const
  set G : Set DistC := {f | restrictTo (annulus z (epsJ m / 3) (epsJ m / 2)) (fieldOut z m f) ∈ S ∧
    (hz' f, circTrace z (epsJ m / 3) (centerAt (epsJ m) z f)) ∈ R} with hG
  have hGm : MeasurableSet G :=
    (((measurable_restrictTo _).comp (measurable_fieldOut z m)) hS).inter
      ((hm.prodMk ((measurable_circTrace z _).comp (measurable_centerAt _ z))) hRm)
  have hae : Hout p z m =ᵐ[μ] G := by
    filter_upwards [hSae, hcirc] with f hs hc
    refine propext ⟨fun h => ⟨(hs.1 h.1), ?_⟩, fun h => ⟨hs.2 h.1, ?_⟩⟩
    · intro r hr
      rw [← hc r hr]; exact h.2 r hr
    · intro r hr
      rw [hc r hr]; exact h.2 r hr
  obtain ⟨ψ, hψm, hψ⟩ := exists_condExp_eq_comp (P := μ) (hz := hz') (Y := fieldOut z m) hm
    (annulus z (epsJ m / 3) (epsJ m / 2)) (FmIn (epsJ m / 3) (epsJ m) z)
    (measurable_FmIn (epsJ m / 3) (epsJ m) z)
    (τ := fun f => circTrace z (epsJ m / 3) (centerAt (epsJ m) z f)) hY' hS hRm
  have hτ𝒢 : Measurable[fieldSigmaClosed (fun f : DistC => centerAt (epsJ m) z f)
      ((annulus z (epsJ m / 3) (epsJ m) : Opens ℂ) : Set ℂ)ᶜ]
      fun f => circTrace z (epsJ m / 3) (centerAt (epsJ m) z f) :=
    measurable_circTrace_closed (fun f : DistC => centerAt (epsJ m) z f) z (by linarith)
      (sphere_subset_compl_annulus' z (Or.inl le_rfl))
  have hle𝒥 : fieldSigmaClosed (fun f : DistC => centerAt (epsJ m) z f)
      ((annulus z (epsJ m / 3) (epsJ m) : Opens ℂ) : Set ℂ)ᶜ ≤ (inferInstance : MeasurableSpace DistC) :=
    GM.fieldSigmaClosed_le_gm (measurable_centerAt (epsJ m) z) _
  have e𝒥 := hψ _ hle𝒥 hindJ _ hτ𝒢 Filter.EventuallyEq.rfl
  have hΨ' : Measurable[fieldSigmaClosed (fun f : DistC => centerAt (epsJ m) z f)
      ((annulus z (epsJ m / 3) (epsJ m) : Opens ℂ) : Set ℂ)ᶜ] (annTrace z (m + 1)) :=
    (measurable_circTrace_closed (fun f : DistC => centerAt (epsJ m) z f) z hej
      (sphere_subset_compl_annulus' z (Or.inl hlt'.le))).prodMk hτ𝒢
  have hindA := hindΨ (Ψ := annTrace z (m + 1)) hΨ' Filter.EventuallyEq.rfl
  have hmeas : Measurable[annTraceSigma z (m + 1)]
      fun f => circTrace z (epsJ m / 3) (centerAt (epsJ m) z f) :=
    measurable_snd.comp (comap_measurable (annTrace z (m + 1)))
  have e𝒜 := hψ (annTraceSigma z (m + 1)) (annTraceSigma_le z (m + 1)) hindA _ hmeas Filter.EventuallyEq.rfl
  have hNout := (hMout_of p hD hμ z (j := m + 1) (by omega)).1
  have hNin := (hMin_of p hD hμ z (j := m + 1) (by omega)).1
  have hmono := condExp_indicator_mono (μ := μ) (𝒜 := annTraceSigma z (m + 1))
    (T := Hout p z m ∩ Hin p z (m + 1)) (S := Hout p z m) (hNout.inter hNin) hNout inter_subset_left
  refine tower_of_eq (B := G) hle𝒥 hGm hae (e𝒥.trans e𝒜.symm) hF (by norm_num) ?_
  filter_upwards [hF10, hmono] with f h10 hm' hf
  exact (h10 hf).trans hm'

/-- the nonzero modes as a function of the circle trace -/
def nzOfTrace (x : (ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℝ) :=
  (fun k : ℕ => if k = 0 then (0 : ℝ) else x.1.2 k, fun k : ℕ => if k = 0 then (0 : ℝ) else x.2 k)

theorem measurable_nzOfTrace : Measurable nzOfTrace := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) (measurable_pi_iff.2 fun k => ?_)
  · by_cases hk : k = 0
    · simp only [hk, ite_true]; exact measurable_const
    · simp only [hk, ite_false]
      exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
  · by_cases hk : k = 0
    · simp only [hk, ite_true]; exact measurable_const
    · simp only [hk, ite_false]
      exact (measurable_pi_apply k).comp measurable_snd

theorem nzModes_eq_nzOfTrace (z : ℂ) (r : ℝ) (f : DistC) : nzModes z r f = nzOfTrace (circTrace z r f) := rfl

theorem hin_core {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (z : ℂ) (j : ℕ) {e' : ℝ} (hbe : epsJ j ≤ e') (he' : 0 < e')
    {F : Set DistC}
    (hF : AEEventIn μ (fieldSigmaClosed (fun f : DistC => centerAt e' z f)
      ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ) F)
    {β : Type} [mβ : MeasurableSpace β] {Ψ Ψ' : DistC → β} (hΨm : Measurable Ψ)
    (hΨ' : Measurable[fieldSigmaClosed (fun f : DistC => centerAt e' z f)
      ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ] Ψ') (hΨ : Ψ =ᵐ[μ] Ψ')
    (hτ : Measurable[MeasurableSpace.comap Ψ mβ] fun f => nzModes z (epsJ j) f)
    (hc : ∀ᵐ f ∂μ, f ∈ F → (3 / 4 : ℝ) ≤
      (μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap Ψ mβ]) f) :
    NullMeasurableSet (Hin p z j) μ ∧ ENNReal.ofReal (3 / 4) * μ F ≤ μ (F ∩ Hin p z j) := by
  have he := epsJ_pos j
  obtain ⟨hz', hm, hcirc, hY', hindJ, hindΨ⟩ := pkg_in hμ z j hbe he'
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
  set G : Set DistC := {f | restrictTo (annulus z (epsJ j / 2) (epsJ j)) (fieldIn z j f) ∈ S ∧
    (hz' f, nzModes z (epsJ j) f) ∈ R} with hG
  have hGm : MeasurableSet G :=
    (((measurable_restrictTo _).comp (measurable_fieldIn z j)) hS).inter
      ((hm.prodMk (measurable_nzModes z (epsJ j))) hRm)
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
  obtain ⟨ψ, hψm, hψ⟩ := exists_condExp_eq_comp (P := μ) (hz := hz') (Y := fieldIn z j) hm
    (annulus z (epsJ j / 2) (epsJ j)) (FmOut (epsJ j / 3) (epsJ j) z)
    (measurable_FmOut (epsJ j / 3) (epsJ j) z) (τ := fun f => nzModes z (epsJ j) f) hY' hS hRm
  have hτ𝒥 : Measurable[fieldSigmaClosed (fun f : DistC => centerAt e' z f)
      ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ]
      fun f => nzModes z (epsJ j) (centerAt e' z f) :=
    measurable_nzOfTrace.comp (measurable_circTrace_closed (fun f : DistC => centerAt e' z f) z he
      (sphere_subset_compl_annulus' z (Or.inr le_rfl)))
  have hle𝒥 : fieldSigmaClosed (fun f : DistC => centerAt e' z f)
      ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ ≤ (inferInstance : MeasurableSpace DistC) :=
    GM.fieldSigmaClosed_le_gm (measurable_centerAt e' z) _
  have e𝒥 := hψ _ hle𝒥 hindJ _ hτ𝒥
    (Eventually.of_forall fun f => (nzModes_centerAt e' z f z (epsJ j)).symm)
  have hindA := hindΨ hΨ' hΨ
  have e𝒜 := hψ (MeasurableSpace.comap Ψ mβ) hΨm.comap_le hindA _ hτ Filter.EventuallyEq.rfl
  exact ⟨hGm.nullMeasurableSet.congr hae.symm,
    tower_of_eq (B := G) hle𝒥 hGm hae (e𝒥.trans e𝒜.symm) hF (by norm_num) hc⟩

theorem hin_bound {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) {F : Set DistC}
    (hF : AEEventIn μ (fieldSigmaClosed (fun f : DistC => centerAt (epsJ (j - 1)) z f)
      ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ) F)
    (hF10 : ∀ᵐ f ∂μ, f ∈ F → f ∈ cond10 p μ z j) :
    ENNReal.ofReal (3 / 4) * μ F ≤ μ (F ∩ Hin p z j) := by
  have he := epsJ_pos j
  have he' := epsJ_pos (j - 1)
  have hlt := epsJ_lt_third hj
  have hbe : epsJ j ≤ epsJ (j - 1) := by linarith
  have hΨ' : Measurable[fieldSigmaClosed (fun f : DistC => centerAt (epsJ (j - 1)) z f)
      ((annulus z (epsJ j / 3) (epsJ j) : Opens ℂ) : Set ℂ)ᶜ] (annTrace z j) :=
    (measurable_circTrace_closed (fun f : DistC => centerAt (epsJ (j - 1)) z f) z he
      (sphere_subset_compl_annulus' z (Or.inr le_rfl))).prodMk
      (measurable_circTrace_closed (fun f : DistC => centerAt (epsJ (j - 1)) z f) z (by linarith)
        (sphere_subset_compl_annulus' z (Or.inr (by linarith))))
  have hτ : Measurable[annTraceSigma z j] fun f => nzModes z (epsJ j) f := by
    have h1 : Measurable[annTraceSigma z j]
        fun f => nzModes z (epsJ j) (centerAt (epsJ (j - 1)) z f) :=
      measurable_nzOfTrace.comp (measurable_fst.comp (comap_measurable (annTrace z j)))
    convert h1 using 1
    funext f
    exact (nzModes_centerAt (epsJ (j - 1)) z f z (epsJ j)).symm
  have hNout := (hMout_of p hD hμ z hj).1
  have hNin := (hMin_of p hD hμ z hj).1
  have hmono := condExp_indicator_mono (μ := μ) (𝒜 := annTraceSigma z j)
    (T := Hout p z (j - 1) ∩ Hin p z j) (S := Hin p z j) (hNout.inter hNin) hNin inter_subset_right
  refine (hin_core hD hμ z j hbe he' hF (Ψ := annTrace z j) (measurable_annTrace z j) hΨ'
    Filter.EventuallyEq.rfl hτ ?_).2
  filter_upwards [hF10, hmono] with f h10 hm' hf
  exact (h10 hf).trans hm'

/-- the normalized circle average: `h_r(z) = -((h - h_r(z))_1(0))` a.s. -/
theorem ae_circleAvg_eq_neg_centred {μ : Measure DistC} (hμ : IsNormalizedWPGFF id μ) (z : ℂ) (r : ℝ) :
    ∀ᵐ f ∂μ, circleAvg f r z = -circleAvg (centerAt r z f) 1 0 := by
  filter_upwards [CircleAvg.ae_circleAvg_addConst hμ.1 0 one_pos, hμ.2] with f h1 h2
  have e3 : circleAvg (centerAt r z f) 1 0 = -circleAvg f r z := by
    show circleAvg (addConst f (-circleAvg f r z)) 1 0 = _
    simp only [id] at h1 h2
    rw [h1, h2, zero_add]
  rw [e3, neg_neg]

theorem hin0_bound {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) {μ : Measure DistC} [IsProbabilityMeasure μ]
    (hμ : IsNormalizedWPGFF id μ) {z : ℂ} (hz : ‖z‖ < 1 / 3) {F : Set DistC}
    (hF : AEEventIn μ (fieldSigmaClosed (fun f : DistC => centerAt (epsJ 0) z f)
      ((annulus z (epsJ 0 / 3) (epsJ 0) : Opens ℂ) : Set ℂ)ᶜ) F)
    (hF10 : ∀ᵐ f ∂μ, f ∈ F → f ∈ cond10Zero p μ z) :
    NullMeasurableSet (Hin p z 0) μ ∧ ENNReal.ofReal (3 / 4) * μ F ≤ μ (F ∩ Hin p z 0) := by
  have he := epsJ_pos 0
  have h3 := epsJ_le_third 0
  set K : Set ℂ := ((annulus z (epsJ 0 / 3) (epsJ 0) : Opens ℂ) : Set ℂ)ᶜ with hK
  set X : DistC → DistC := fun f => centerAt (epsJ 0) z f with hX
  have hunit : sphere (0 : ℂ) |(1 : ℝ)| ⊆ K := by
    intro w hw hwA
    have h1 : ‖w‖ = 1 := by simpa using hw
    have h2 : ‖w - z‖ < epsJ 0 := hwA.2
    have h4 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    linarith
  have hs0 : sphere z |epsJ 0| ⊆ K := by
    rw [abs_of_pos he]; exact sphere_subset_compl_annulus' z (Or.inr le_rfl)
  have hc' : Measurable[fieldSigmaClosed X K] fun f => -circleAvg (X f) 1 0 :=
    (GM.measurable_circleAvg_fieldSigmaClosed X 1 0 hunit).neg
  set Ψ' : DistC → (ℝ × (ℕ → ℝ)) × (ℕ → ℝ) := fun f =>
    ((-circleAvg (X f) 1 0, fun k => if k = 0 then 2 * -circleAvg (X f) 1 0 else cmode (X f) z (epsJ 0) k),
      fun k => smode (X f) z (epsJ 0) k) with hΨ'def
  have hΨ'm : Measurable[fieldSigmaClosed X K] Ψ' := by
    let _ : MeasurableSpace DistC := fieldSigmaClosed X K
    refine (hc'.prodMk (measurable_pi_iff.2 fun k => ?_)).prodMk (measurable_pi_iff.2 fun k => ?_)
    · by_cases hk : k = 0
      · simp only [hk, ite_true]; exact hc'.const_mul 2
      · simp only [hk, ite_false]
        exact (measurable_circlePair_closed X z (epsJ 0) (w := fun θ => Real.cos (k * θ)) (by fun_prop)
          hs0).const_mul _
    · exact (measurable_circlePair_closed X z (epsJ 0) (w := fun θ => Real.sin (k * θ)) (by fun_prop)
        hs0).const_mul _
  have hae : circTrace z (epsJ 0) =ᵐ[μ] Ψ' := by
    filter_upwards [ae_circleAvg_eq_neg_centred hμ z (epsJ 0)] with f hf
    have hf' : circleAvg f (epsJ 0) z = -circleAvg (X f) 1 0 := hf
    refine Prod.ext (Prod.ext hf' ?_) ?_
    · funext k
      by_cases hk : k = 0
      · subst hk
        show cmode f z (epsJ 0) 0 = if (0 : ℕ) = 0 then 2 * -circleAvg (X f) 1 0 else cmode (X f) z (epsJ 0) 0
        rw [if_pos rfl, cmode_zero, hf']
      · show cmode f z (epsJ 0) k = if k = 0 then 2 * -circleAvg (X f) 1 0 else cmode (X f) z (epsJ 0) k
        rw [if_neg hk]
        exact (cmode_centerAt (epsJ 0) z f z (epsJ 0) (Nat.one_le_iff_ne_zero.2 hk)).symm
    · funext k
      by_cases hk : k = 0
      · subst hk
        show smode f z (epsJ 0) 0 = smode (X f) z (epsJ 0) 0
        rw [smode_zero, smode_zero]
      · exact (smode_centerAt (epsJ 0) z f z (epsJ 0) (Nat.one_le_iff_ne_zero.2 hk)).symm
  have hτ : Measurable[MeasurableSpace.comap (circTrace z (epsJ 0)) inferInstance]
      fun f => nzModes z (epsJ 0) f :=
    measurable_nzOfTrace.comp (comap_measurable (circTrace z (epsJ 0)))
  refine hin_core hD hμ z 0 le_rfl he hF (Ψ := circTrace z (epsJ 0)) (measurable_circTrace z _) hΨ'm hae hτ ?_
  filter_upwards [hF10] with f h10 hf
  exact h10 hf

end Trace

end LQGBallBdyDim
