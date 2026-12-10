import LQGMetric.Field.MarkovFinal
import LQGMetric.Papers.DFGPS.MarkovNorm

/-!
# Lemma A.1: Markov property of the whole-plane GFF (restated in project terms)

Gwynne, arXiv:1909.08588, Appendix A, Lemma A.1 (`source/paper.txt` L3866-L3882), proved in
[GMS19, Lemma 2.2].  The base formalization proves it for open `V` disjoint from the normalization
circle (`LQGMetric.MarkovFinal.lmLem2_1`; at an arbitrary normalization circle
`LQGMetric.DFGPS.markov_normAt`).  This file restates those theorems with a named `Prop` package
`IsMarkovDecomp` (harmonic part, zero-boundary part) and two existence theorems:

* `exists_markovDecomp` : normalized field `h` (`h_1(0) = 0`), `V` open and disjoint from `∂𝔻`.
* `exists_markovDecomp_circle` : whole-plane GFF `h` with `h_r(z) = 0` a.s., `V` open disjoint from
  `∂B_r(z)` (the form needed after the scale/translation reduction `h(ε ·+z) − h_ε(z) =_d h`).

Scope.  Per audit item S4-07 (and a check of the consumers: Lemmas 4.4, 4.5, 4.11, 4.13, 5.10, 6.4,
6.10, 6.11 and the event `E_{z_0}`; the plane step of `lem:5.18` is routed through the KPZ circle-average
modulus instead of a `V ∩ ∂𝔻 ≠ ∅` Markov property), only `V` disjoint from the normalization circle
is used.  The case `V ∩ ∂𝔻 ≠ ∅` of the printed Lemma A.1 ("zero-boundary GFF minus its average over
`∂𝔻 ∩ V`") is not formalised: the base lacks it and nothing consumes it.

Base theorems used (hard rule 13): `MarkovFinal.lmLem2_1` (unconditional), `DFGPS.markov_normAt`
(hypothesis `LMLem2_1`, discharged by `MarkovFinal.lmLem2_1`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric TopologicalSpace
open LQGMetric LQGMetric.Blueprint

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω]

/-- `(hh, hz)` is a **Markov decomposition** of `h` on the open set `V` under `P`: `h = hh + hz`;
`hh` is a.s. (the distribution of) a harmonic function on `V`; `hh` is a.e. equal to a
`σ(h|_{ℂ∖V})`-measurable map (`fieldSigmaClosed h Vᶜ`, the σ-algebra of the restriction of `h` to the
closed set `ℂ∖V`); `hh` and `hz` are independent; `hz|_V` is a zero-boundary GFF on `V`; `hz`
vanishes off `cl V`; and `hz` is independent of `h|_{ℂ∖V}`. -/
def IsMarkovDecomp (P : Measure Ω) (h : Ω → DistC) (V : Opens ℂ) (hh hz : Ω → DistC) : Prop :=
  (∀ ω, h ω = hh ω + hz ω) ∧
  (∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (V : Set ℂ) ∧
    ∀ φ : TestOn V, restrictTo V (hh ω) φ = ∫ x, g x * φ x) ∧
  (∃ G : Ω → DistC, @Measurable Ω DistC (fieldSigmaClosed h (V : Set ℂ)ᶜ) _ G ∧ hh =ᵐ[P] G) ∧
  IndepFun hh hz P ∧
  IsZeroBoundaryGFF V (fun ω => restrictTo V (hz ω)) P ∧
  (∀ ω, restrictTo (toOpens (closure (V : Set ℂ))ᶜ isClosed_closure.isOpen_compl) (hz ω) = 0) ∧
  Indep (MeasurableSpace.comap hz inferInstance) (fieldSigmaClosed h (V : Set ℂ)ᶜ) P

/-- **Lemma A.1** (Markov property of the normalized whole-plane GFF), for `V` disjoint from `∂𝔻`. -/
theorem exists_markovDecomp (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) (V : Opens ℂ) (hV : Disjoint (V : Set ℂ) (sphere (0 : ℂ) 1)) :
    ∃ hhar hz : Ω → DistC, IsMarkovDecomp P h V hhar hz :=
  MarkovFinal.lmLem2_1 P h hh V hV

/-- **Lemma A.1 at an arbitrary normalization circle**: a whole-plane GFF with `h_r(z) = 0` a.s. and
`V` open disjoint from `∂B_r(z)`. -/
theorem exists_markovDecomp_circle (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) (z : ℂ)
    (hn : ∀ᵐ ω ∂P, circleAvg (h ω) r z = 0) (V : Opens ℂ)
    (hV : Disjoint (V : Set ℂ) (sphere z r)) :
    ∃ hhar hz : Ω → DistC, IsMarkovDecomp P h V hhar hz :=
  DFGPS.markov_normAt MarkovFinal.lmLem2_1 P h hh hr z hn V hV

namespace IsMarkovDecomp

variable {P : Measure Ω} {h : Ω → DistC} {V : Opens ℂ} {hhar hz : Ω → DistC}

/-- The zero-boundary part is independent of the field outside `V`. -/
theorem indep_outside (H : IsMarkovDecomp P h V hhar hz) :
    Indep (MeasurableSpace.comap hz inferInstance) (fieldSigmaClosed h (V : Set ℂ)ᶜ) P := H.2.2.2.2.2.2

/-- The harmonic part and the zero-boundary part are independent. -/
theorem indepFun (H : IsMarkovDecomp P h V hhar hz) : IndepFun hhar hz P := H.2.2.2.1

/-- The zero-boundary part restricted to `V` is a zero-boundary GFF on `V`. -/
theorem zeroBoundary (H : IsMarkovDecomp P h V hhar hz) :
    IsZeroBoundaryGFF V (fun ω => restrictTo V (hz ω)) P := H.2.2.2.2.1

/-- The harmonic part is determined by `h|_{ℂ∖V}` (a.e. equal to a `σ(h|_{ℂ∖V})`-measurable map). -/
theorem determined (H : IsMarkovDecomp P h V hhar hz) :
    ∃ G : Ω → DistC, @Measurable Ω DistC (fieldSigmaClosed h (V : Set ℂ)ᶜ) _ G ∧ hhar =ᵐ[P] G :=
  H.2.2.1

end IsMarkovDecomp

end LQGBallBdyDim
