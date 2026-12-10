import LQGBallBdyDim.Internal.Sec6.Sec64.Transport

/-!
# Lemma 6.8: `P[E^3_{z,j}] ≥ p₀(γ)`

Gwynne, arXiv:1909.08588, Lemma 6.8 (`source/paper.txt` L3452-L3460).  `E^3_{z,j} = cond3 p z j` (condition 3 of
`E_{z,j}`, AUTO-11 form; no dependence on `A`, `K`, `α`).  By Axioms III/IV (`ae_cond3_iff`) the probability
of `E^3_{z,j}` for a whole-plane GFF `h` equals the probability that the normalized field
`h̃ = h(ε_j·+z) - h_{ε_j}(z)` lies in the event of Lemma 6.1 with radii `(4, 5, 11/2, 6)` and `δ = 1/100`; the
law of a normalized whole-plane GFF is unique (`GFFLaw.map_eq_of_normalized_ae`), and the event is
null-measurable for it (`GM.nullMeasurableSet_of_borelOnLen`).  The constant `p₀` is the probability of the
unit event for a reference field (`GFFExist.exists_wholePlaneGFF`); it is positive by `lemma_6_1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- the unit event is null-measurable for the law of any whole-plane GFF -/
theorem nullMeasurableSet_cond3Unit {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) :
    NullMeasurableSet (cond3Unit Dm) (P.map h) := by
  have h38 := CONFW.dfgpsLem3_8_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21
  have hlen := GM.ae_mem_lenSet h38 hγ0 hγ2 (GM.gm_eq1_15 hγ0 hD) P h hh
  exact GM.nullMeasurableSet_of_borelOnLen hD.measurable
    (borelOnLen_lem61Event hD.measurable (by norm_num) (by norm_num)) hh.measurable hlen

/-- **Lemma 6.8**: there is `p₀ = p₀(γ) > 0` (depending on the metric only) such that
`P[E^3_{z,j}] ≥ p₀` for every whole-plane GFF `h`, `z ∈ ℂ`, `j ∈ ℕ`. -/
theorem lemma_6_8 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) :
    ∃ p0 : ℝ, 0 < p0 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ (p : EvPar), p.D = Dm → ∀ (z : ℂ) (j : ℕ),
      ENNReal.ofReal p0 ≤ P (h ⁻¹' cond3 p z j) := by
  obtain ⟨Ω₀, m₀, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  have hn₀ := isNormalizedWPGFF_rescaledField hh₀ one_pos (0 : ℂ)
  set g₀ : Ω₀ → DistC := fun ω => rescaledField 1 0 (h₀ ω) with hg₀
  obtain ⟨-, hpos⟩ := lemma_6_1 hγ0 hγ2 hD (a := 4) (b := 5) (c := 6) (r := 11 / 2) (δ := 1 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) P₀ hn₀
  set S : Set DistC := cond3Unit Dm with hS
  have hpos' : 0 < P₀ (g₀ ⁻¹' S) := hpos
  have hfin : P₀ (g₀ ⁻¹' S) ≠ ∞ := measure_ne_top _ _
  refine ⟨(P₀ (g₀ ⁻¹' S)).toReal, ENNReal.toReal_pos hpos'.ne' hfin, ?_⟩
  intro Ω _ P _ h hh p hp z j
  subst hp
  rw [ENNReal.ofReal_toReal hfin]
  have hn := isNormalizedWPGFF_rescaledField hh (epsJ_pos j) z
  set g : Ω → DistC := fun ω => rescaledField (epsJ j) z (h ω) with hg
  have hlaw : P.map g = P₀.map g₀ :=
    GFFLaw.map_eq_of_normalized_ae (GFFLaw.integral_bumpTest 0 0) (measurable_circleAvg_left 1 0) hn.1 hn₀.1
      (CircleAvg.ae_circleAvg_addConst hn.1 0 one_pos) (CircleAvg.ae_circleAvg_addConst hn₀.1 0 one_pos)
      hn.2 hn₀.2
  have hnm : NullMeasurableSet S (P.map g) :=
    nullMeasurableSet_cond3Unit hγ0 hγ2 hD P hn.1
  have h1 : P (g ⁻¹' S) = P₀ (g₀ ⁻¹' S) := by
    rw [← Measure.map_apply₀ hn.1.measurable.aemeasurable hnm, hlaw,
      Measure.map_apply₀ hn₀.1.measurable.aemeasurable (hlaw ▸ hnm)]
  have h2 : P (h ⁻¹' cond3 p z j) = P (g ⁻¹' S) := by
    refine measure_congr ?_
    filter_upwards [ae_cond3_iff p hD hh z j] with ω hω
    exact propext hω
  rw [h2, h1]

end LQGBallBdyDim
