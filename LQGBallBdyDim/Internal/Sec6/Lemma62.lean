import LQGBallBdyDim.Internal.Sec6.Lemma62Chain
import LQGBallBdyDim.Internal.Sec6.Lemma62Tail
import LQGBallBdyDim.Internal.Foundations.Params
import LQGMetric.Papers.GM.S5.Event5Dense
import LQGMetric.Papers.GM.S1.Eq115
import LQGMetric.Papers.DFGPS.DFGPSM2Asm
import LQGMetric.Papers.CONF.S3Sec3W1
import LQGMetricKPZ.Internal.BaseInputs

/-!
# Lemma 6.2: moment bound for internal diameters of annuli

Gwynne, arXiv:1909.08588, Lemma 6.2 (`source/paper.txt` L3155-L3205).  There is `η = η(γ) > 0` such that
for every `0 < a < 1` the random variable `sup_{u,v ∈ A_{a,1}(0)} D_h(u, v; A_{a,1}(0))`
(`Blueprint.internalDiam`) is a.e.-measurable (S4-G3e) and has a finite `η`-th moment (6.2).

Proof (S4-G3).  `χ := min(1/2, ξ(Q-2)/2)`.  DFGPS Lemma 3.20 (first display) at `𝕣 = 1`, `K = cl 𝔻`
(`DFGPS.dfgpsLem3_20_cited`, discharged by `LM.lmLem3_1a`, `dgThm1_5KU`, `dgProp3_21`), together with the
normalisation `h_1(0) = 0`, `c_1 = 1` (S4-03; strong ⇒ weak with `c_r = r^{ξQ}`, `GM.gm_eq1_15`) gives the
chaining hypothesis `ChainHyp` with polynomially high probability `1 - O(ε^p)`.  The deterministic chain
(`Lemma62Chain`) then bounds the diameter by `(9 + 2 c_χ) ε^{χ-1}` for `ε ≤ (1-a)/4`.  Rewriting `ε` in terms of
`t = (9 + 2c_χ) ε^{χ-1}` gives `P[X > t] ≲ t^{-p/(1-χ)}`, hence a finite moment of every order `η < p/(1-χ)`
(`lintegral_rpow_lt_top_of_tail`).  Measurability: continuity of `D_h(·,·;A)` on `A × A` for a length metric
(base `borelOnLen_forall_internalDiam`).

Deviation from the printed proof: instead of chaining dyadic squares (the second display of Lemma 3.20), the
chain is along a radial segment to the middle circle and then along the circle, using the first display; this
gives the stronger deterministic bound `O(ε^{χ-1})` instead of `O(ε^{-2})`.  The statement is unchanged.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

theorem aemeasurable_internalDiam {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {V : Set ℂ}
    (hV : IsOpen V) :
    AEMeasurable (fun ω => Blueprint.internalDiam (Dm (h ω)) V V) P := by
  have h38 := CONFW.dfgpsLem3_8_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21
  have hlen := GM.ae_mem_lenSet h38 hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) P h hh.1
  have hhm : Measurable h := hh.1.measurable
  refine (NullMeasurable.aemeasurable ?_)
  refine measurable_of_Iic (α := ℝ≥0∞) (δ := NullMeasurableSpace Ω P) fun c => ?_
  have hB := GM.borelOnLen_forall_internalDiam hD.measurable (ι := Unit) (I := univ)
    (V := fun _ => V) (by simp) (fun _ _ => hV) (hi := fun _ => c) measurable_const
  have hnm := GM.nullMeasurableSet_of_borelOnLen hD.measurable hB hhm hlen
  have := hnm.preimage (hhm.measurePreserving P).quasiMeasurePreserving
  have e : (fun ω => Blueprint.internalDiam (Dm (h ω)) V V) ⁻¹' Iic c =
      h ⁻¹' {g | ∀ i ∈ (univ : Set Unit), Blueprint.internalDiam (Dm g) V V ≤ c} := by
    ext ω; simp
  show NullMeasurableSet _ P
  exact e ▸ this

theorem annulus_coe_eq (a : ℝ) : ((Blueprint.annulus 0 a 1 : TopologicalSpace.Opens ℂ) : Set ℂ) = annSet a := by
  ext w; simp [Blueprint.annulus, annSet]

/-- the tail bound at scale `ε` (deterministic consequence of the chaining hypothesis) -/
theorem internalDiam_le_of_chainHyp {D : ContMetric} {a ε χ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) (hε4 : 4 * ε ≤ 1 - a) (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) (hE : ChainHyp D ε χ) :
    Blueprint.internalDiam D (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ) ≤
      ENNReal.ofReal ((9 + 2 * cχ χ) * ε ^ (χ - 1)) := by
  rw [annulus_coe_eq]
  unfold Blueprint.internalDiam
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  exact internal_le_of_chainHyp ha0 ha1 hε hε4 hχ0 hχ1 hE hu hv

theorem lemma_6_2_unif {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ, 0 < a → a < 1 → ∃ M : ℝ≥0∞, M < ∞ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsNormalizedWPGFF h P →
      AEMeasurable (fun ω => Blueprint.internalDiam (Dm (h ω))
        (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)) P ∧
      ∫⁻ ω, (Blueprint.internalDiam (Dm (h ω))
        (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)) ^ η ∂P ≤ M := by
  have hξQ := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  set χ : ℝ := min (1 / 2) (xiGamma γ * (Q γ - 2) / 2) with hχ
  have hχ0 : 0 < χ := lt_min (by norm_num) (by linarith)
  have hχ1 : χ ≤ 1 / 2 := min_le_left _ _
  have hχξ : χ < xiGamma γ * (Q γ - 2) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlem := DFGPS.dfgpsLem3_20_cited LM.lmLem3_1a LQGMetricKPZ.Base.dgThm1_5KU
    LQGMetricKPZ.Base.dgProp3_21 γ hγ0 hγ2 Dm _ (GM.gm_eq1_15 hγ0 hD) (Metric.closedBall (0 : ℂ) 1)
    (isCompact_closedBall 0 1) χ hχ0 hχξ
  obtain ⟨p, hp, C, ε₀, hε₀, H⟩ := hlem.1
  have h1χ : 0 < 1 - χ := by linarith
  set β : ℝ := p / (1 - χ) with hβ
  have hβ0 : 0 < β := div_pos hp h1χ
  refine ⟨β / 2, by positivity, ?_⟩
  intro a ha0 ha1
  set K0 : ℝ := 9 + 2 * cχ χ with hK0
  have hK0pos : 0 < K0 := by have := cχ_nonneg hχ0; rw [hK0]; linarith
  set ε₁ : ℝ := min (ε₀ / 2) ((1 - a) / 4) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by linarith)
  have hε₁a : ε₁ ≤ (1 - a) / 4 := min_le_right _ _
  have hε₁b : ε₁ ≤ ε₀ / 2 := min_le_left _ _
  set t₁ : ℝ := K0 * ε₁ ^ (χ - 1) with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  refine ⟨tailConst t₁ (|C| * ε₁ ^ p * t₁ ^ β) β (β / 2), tailConst_lt_top ht₁0 (by positivity) (by linarith), ?_⟩
  intro Ω _ P _ h hh
  have hAm := aemeasurable_internalDiam hγ0 hγ2 hD P hh (Blueprint.annulus 0 a 1).isOpen
  refine ⟨hAm, ?_⟩
  refine lintegral_rpow_le_tailConst hAm (t₁ := t₁) (K := |C| * ε₁ ^ p * t₁ ^ β) (β := β)
    ht₁0 (by positivity) (by positivity) (by linarith) ?_
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le ht₁0 ht
  set r : ℝ := (t₁ / t) ^ (1 / (1 - χ)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one ht0).2 ht) (by positivity)
  set ε : ℝ := ε₁ * r with hε
  have hε0 : 0 < ε := by positivity
  have hεle : ε ≤ ε₁ := by rw [hε]; nlinarith
  have hrχ : r ^ (χ - 1) = t / t₁ := by
    rw [hr, ← Real.rpow_mul (by positivity)]
    have : 1 / (1 - χ) * (χ - 1) = -1 := by field_simp; ring
    rw [this, Real.rpow_neg_one, inv_div]
  have hkey : K0 * ε ^ (χ - 1) = t := by
    rw [hε, Real.mul_rpow hε₁0.le hr0.le, hrχ]
    have : K0 * (ε₁ ^ (χ - 1) * (t / t₁)) = t₁ * (t / t₁) := by rw [ht₁]; ring
    rw [this]; field_simp
  have hεp : ε ^ p = ε₁ ^ p * t₁ ^ β * t ^ (-β) := by
    rw [hε, Real.mul_rpow hε₁0.le hr0.le, hr, ← Real.rpow_mul (by positivity)]
    have : 1 / (1 - χ) * p = β := by rw [hβ]; field_simp
    rw [this, Real.div_rpow ht₁0.le ht0.le, Real.rpow_neg ht0.le]
    ring
  have hεK : ε ∈ Ioo (0 : ℝ) ε₀ := ⟨hε0, by linarith⟩
  have h4 : 4 * ε ≤ 1 - a := by linarith
  have hbad := H P h hh ε hεK 1 one_pos
  have hnull : P {ω | ¬ circleAvg (h ω) 1 0 = 0} = 0 := ae_iff.1 hh.2
  have key : ∀ (E : Set DistC), (∀ g ∈ E, circleAvg g 1 0 = 0 →
      Blueprint.internalDiam (Dm g) (Blueprint.annulus 0 a 1 : Set ℂ)
        (Blueprint.annulus 0 a 1 : Set ℂ) ≤ ENNReal.ofReal t) →
      P {ω | ENNReal.ofReal t < Blueprint.internalDiam (Dm (h ω))
        (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)} ≤ P (h ⁻¹' E)ᶜ := by
    intro E hE
    calc _ ≤ P ((h ⁻¹' E)ᶜ ∪ {ω | ¬ circleAvg (h ω) 1 0 = 0}) := by
          refine measure_mono fun ω hω => ?_
          by_contra hcon
          simp only [mem_union, mem_compl_iff, mem_preimage, not_or, not_not, mem_ofPred_eq] at hcon
          exact absurd (hE _ hcon.1 hcon.2) (not_le.2 hω)
      _ ≤ P (h ⁻¹' E)ᶜ + P {ω | ¬ circleAvg (h ω) 1 0 = 0} := measure_union_le _ _
      _ = P (h ⁻¹' E)ᶜ := by rw [hnull, add_zero]
  refine (key _ ?_).trans (hbad.trans ?_)
  · intro g hg hca
    have hch : ChainHyp (Dm g) ε χ := by
      intro u hu v hv huv hle
      have hu' : u ∈ Blueprint.scaleSet 1 0 (Metric.closedBall (0 : ℂ) 1) := ⟨u, hu, by simp⟩
      have hv' : v ∈ Blueprint.scaleSet 1 0 (Metric.closedBall (0 : ℂ) 1) := ⟨v, hv, by simp⟩
      have := hg u hu' v hv' huv (by simpa using hle)
      simpa [hca] using this
    refine (internalDiam_le_of_chainHyp ha0 ha1 hε0 h4 hχ0 (by linarith) hch).trans ?_
    rw [← hK0, hkey]
  · rw [hεp]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ ε ^ p := by positivity
    calc C * (ε₁ ^ p * t₁ ^ β * t ^ (-β)) ≤ |C| * (ε₁ ^ p * t₁ ^ β * t ^ (-β)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = |C| * ε₁ ^ p * t₁ ^ β * t ^ (-β) := by ring

theorem lemma_6_2 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ η : ℝ, 0 < η ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsNormalizedWPGFF h P → ∀ a : ℝ, 0 < a → a < 1 →
      AEMeasurable (fun ω => Blueprint.internalDiam (Dm (h ω))
        (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)) P ∧
      ∫⁻ ω, (Blueprint.internalDiam (Dm (h ω))
        (Blueprint.annulus 0 a 1 : Set ℂ) (Blueprint.annulus 0 a 1 : Set ℂ)) ^ η ∂P < ∞ := by
  obtain ⟨η, hη, H⟩ := lemma_6_2_unif hγ0 hγ2 hD
  refine ⟨η, hη, fun {Ω} _ P _ h hh a ha0 ha1 => ?_⟩
  obtain ⟨M, hM, HM⟩ := H a ha0 ha1
  obtain ⟨h1, h2⟩ := HM P hh
  exact ⟨h1, lt_of_le_of_lt h2 hM⟩

end LQGBallBdyDim
