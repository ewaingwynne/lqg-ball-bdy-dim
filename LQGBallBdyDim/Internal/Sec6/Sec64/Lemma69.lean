import LQGBallBdyDim.Internal.Sec6.Sec64.HoutHinProb
import LQGBallBdyDim.Internal.Sec6.Sec64.CondProb
import LQGBallBdyDim.Internal.Sec6.Sec64.Defs

/-!
# §6.4: Lemma 6.9

Gwynne, arXiv:1909.08588, Lemma 6.9 (`source/paper.txt` L3467-L3490).  For each `q ∈ (0, 1)` there is `A₀ = A₀(q, γ)`
(depending on the metric and `q` only) such that for every `p : EvPar` with `p.D = Dm`, `p.γ = γ`, `A₀ ≤ p.A`, every
whole-plane GFF `h`, `z`, `j`, with `μ = P.map h` the law of `h`:

* `P[H^{out}_{z,j}] ≥ q`, `P[H^{in}_{z,j}] ≥ q`;
* for every sub-σ-algebra `𝒢` of the Borel σ-algebra of `DistC`:
  `μ[ μ[1_{H^{out}_{z,j}} | 𝒢] ≥ q ] ≥ q`, and the same for `H^{in}`.

The paper's σ-algebra is `σ((h - h_{ε_j})|_{A_{ε_j, ε_{j-1}/3}(z)})`; since the proof only uses the tower property and
Markov's inequality (`condProb_ge_prob_ge`), the statement is proved for an arbitrary sub-σ-algebra, and in
particular for `outCircSigma z j`, `innerAnnSigma z j` and `annTraceSigma z j` (the σ-algebras of items d of
`E^{out}`, `E^{in}`; these instances are used in `Lemma610.lean`, `Lemma611.lean`).  The value `q = 7/8` is the one needed there.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- the ambient Borel σ-algebra of `DistC` (named, so that it is not captured by a bound σ-algebra variable) -/
abbrev distCSigma : MeasurableSpace DistC := inferInstance

/-- the set of good fields is Borel -/
theorem measurableSet_goodSet' (p : EvPar) (hD : Measurable p.D) (z : ℂ) : MeasurableSet (goodSet p z) := by
  have h1 : MeasurableSet {g : DistC | p.D g ∈ LocalEvent.lenSet} := LocalEvent.measurableSet_lenSet.preimage hD
  have h2 : ∀ j, MeasurableSet {g : DistC | p.D (fieldOut z j g) ∈ LocalEvent.lenSet} := fun j =>
    LocalEvent.measurableSet_lenSet.preimage (hD.comp (measurable_fieldOut z j))
  have h3 : ∀ j, MeasurableSet {g : DistC | p.D (fieldIn z j g) ∈ LocalEvent.lenSet} := fun j =>
    LocalEvent.measurableSet_lenSet.preimage (hD.comp (measurable_fieldIn z j))
  have : goodSet p z = {g | p.D g ∈ LocalEvent.lenSet} ∩ ⋂ j, ({g | p.D (fieldOut z j g) ∈ LocalEvent.lenSet} ∩
      {g | p.D (fieldIn z j g) ∈ LocalEvent.lenSet}) := by
    ext g; simp [goodSet]
  rw [this]
  exact h1.inter (MeasurableSet.iInter fun j => (h2 j).inter (h3 j))

/-- an event Borel on the good set is null-measurable for the law of a whole-plane GFF -/
theorem nullMeasurableSet_map_of_borelOnGood {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {p : EvPar} (hγ0 : 0 < p.γ)
    (hγ2 : p.γ < 2) (hD : IsStrongLQGMetric p.γ p.D) (z : ℂ) {E : Set DistC}
    (hE : BorelOnGood (goodSet p z) E) : NullMeasurableSet E (P.map h) := by
  obtain ⟨B, hB, hBE⟩ := hE
  refine hB.nullMeasurableSet.congr ?_
  filter_upwards [(ae_map_iff hh.measurable.aemeasurable (measurableSet_goodSet' p hD.measurable z)).2
    (ae_mem_goodSet p hγ0 hγ2 hD hh z)] with g hg
  exact propext (hBE g hg).symm

theorem nullMeasurableSet_map_Hout {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {p : EvPar} (hγ0 : 0 < p.γ)
    (hγ2 : p.γ < 2) (hD : IsStrongLQGMetric p.γ p.D) (z : ℂ) (j : ℕ) :
    NullMeasurableSet (Hout p z j) (P.map h) :=
  nullMeasurableSet_map_of_borelOnGood hh hγ0 hγ2 hD z (borelOnGood_Hout p hD.measurable z j)

theorem nullMeasurableSet_map_Hin {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {p : EvPar} (hγ0 : 0 < p.γ)
    (hγ2 : p.γ < 2) (hD : IsStrongLQGMetric p.γ p.D) (z : ℂ) (j : ℕ) :
    NullMeasurableSet (Hin p z j) (P.map h) :=
  nullMeasurableSet_map_of_borelOnGood hh hγ0 hγ2 hD z (borelOnGood_Hin p hD.measurable z j)

/-- abstract form: from `P[h ∉ H] ≤ (1-q)²` to `P[H] ≥ q` and `μ[μ[H | 𝒢] ≥ q] ≥ q` -/
theorem prob_and_condProb_ge {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : Measurable h) {μ : Measure DistC} (hμ : μ = P.map h) {H : Set DistC}
    (hH : NullMeasurableSet H μ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hbad : P (h ⁻¹' Hᶜ) ≤ ENNReal.ofReal ((1 - q) ^ 2)) :
    ENNReal.ofReal q ≤ P (h ⁻¹' H) ∧ ∀ m : MeasurableSpace DistC, m ≤ distCSigma →
      ENNReal.ofReal q ≤ μ {f | q ≤ (μ[H.indicator (fun _ => (1 : ℝ)) | m]) f} := by
  subst hμ
  have : IsProbabilityMeasure (P.map h) :=
    ⟨by rw [Measure.map_apply hh MeasurableSet.univ]; simp⟩
  have hbad' : (P.map h) Hᶜ ≤ ENNReal.ofReal ((1 - q) ^ 2) := by
    rw [Measure.map_apply₀ hh.aemeasurable hH.compl]; exact hbad
  refine ⟨?_, fun m hm => condProb_ge_prob_ge (m0 := distCSigma) hm hH hq0 hq1 hbad'⟩
  rw [← Measure.map_apply₀ hh.aemeasurable hH]
  have := prob_compl_eq_one_sub₀ hH
  have h2 : (P.map h) H = 1 - (P.map h) Hᶜ := by
    rw [this]; exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
  rw [h2]
  refine le_trans ?_ (tsub_le_tsub_left hbad' 1)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **Lemma 6.9** (`H^{out}` and `H^{in}`, all `(z, j)`, arbitrary conditioning σ-algebra). -/
theorem lemma_6_9 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ A₀ : ℝ, ∀ (p : EvPar), p.D = Dm → p.γ = γ → A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P →
      ∀ {μ : Measure DistC}, μ = P.map h → ∀ (z : ℂ) (j : ℕ),
      (ENNReal.ofReal q ≤ P (h ⁻¹' Hout p z j) ∧ ∀ m : MeasurableSpace DistC,
        m ≤ distCSigma →
        ENNReal.ofReal q ≤ μ {f | q ≤ (μ[(Hout p z j).indicator (fun _ => (1 : ℝ)) | m]) f}) ∧
      (ENNReal.ofReal q ≤ P (h ⁻¹' Hin p z j) ∧ ∀ m : MeasurableSpace DistC,
        m ≤ distCSigma →
        ENNReal.ofReal q ≤ μ {f | q ≤ (μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | m]) f}) := by
  have hδ : ENNReal.ofReal ((1 - q) ^ 2) ≠ 0 := by
    have : 0 < (1 - q) ^ 2 := by have : 0 < 1 - q := by linarith
                                 positivity
    exact (ENNReal.ofReal_pos.2 this).ne'
  obtain ⟨A1, hA1, H1⟩ := prob_Hout_compl_le hγ0 hγ2 hD hδ
  obtain ⟨A2, hA2, H2⟩ := prob_Hin_compl_le hγ0 hγ2 hD hδ
  refine ⟨max A1 A2, fun p hDp hγp hp Ω _ P _ h hh μ hμ z j => ?_⟩
  have hγ0' : 0 < p.γ := hγp ▸ hγ0
  have hγ2' : p.γ < 2 := hγp ▸ hγ2
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hDp, hγp]; exact hD
  subst hμ
  exact ⟨prob_and_condProb_ge hh.measurable rfl (nullMeasurableSet_map_Hout hh hγ0' hγ2' hD' z j) hq0 hq1
      (H1 p hDp hγp ((le_max_left _ _).trans hp) P hh z j),
    prob_and_condProb_ge hh.measurable rfl (nullMeasurableSet_map_Hin hh hγ0' hγ2' hD' z j) hq0 hq1
      (H2 p hDp hγp ((le_max_right _ _).trans hp) P hh z j)⟩

end LQGBallBdyDim
