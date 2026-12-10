import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma411

/-!
# §4.2: Lemma 4.12 (splitting `P[E^n(z)]` at the scale `m`)

Gwynne, arXiv:1909.08588, Lemma 4.12 (`source/paper.txt` L1752-L1766): for `n ≥ m + 1`, `m ≥ 0`,

* `lemma_4_12_upper` (4.24): `P[E^n(z)] ≤ L P[E^n_{m+2}(z)] P[E^m(z)]`;
* `lemma_4_12_lower_of_markov` (4.25): `(4L)⁻¹ P[E^n_{m+1}(z)] P[E^m(z)] ≤ P[E^n(z)]`
  (conditional on `HoutHinMarkov`, see `Lemma411`).

Proof as in the paper: `E^n(z) = E^m(z) ∩ E^n_{m+1}(z)` (`En_eq_inter`), `E^m(z) ⊂ E_{z,m}` and
`E^m(z) ∈ σ(h|_{ℂ∖B_{ε_m}(z)})` a.s. (4.10) (`aeEventIn_En_out`), then Lemma 4.11 with `G = E^m(z)`.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the splitting identities of the proof of Lemma 4.12 -/
theorem split_En [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D)
    (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ) (hM : Meas410 p μ (Trace.c7can p.A L) P h)
    (z : ℂ) {m n : ℕ} (hmn : m ≤ n) :
    ∃ G : Set Ω, MeasurableSet[Trace.outSig h z (epsJ m)] G ∧
      P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) = P (h ⁻¹' En p μ (Trace.c7can p.A L) m z) ∧
      P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m ∩
          h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) = P (h ⁻¹' En p μ (Trace.c7can p.A L) n z) := by
  obtain ⟨G, hG, eG⟩ := aeEventIn_En_out hM z m
  have hsub : h ⁻¹' En p μ (Trace.c7can p.A L) m z ⊆ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m :=
    preimage_mono (En_subset_Ezm p μ _ z m)
  have e1 : (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) =ᵐ[P] h ⁻¹' En p μ (Trace.c7can p.A L) m z := by
    have : (h ⁻¹' En p μ (Trace.c7can p.A L) m z ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) =
        h ⁻¹' En p μ (Trace.c7can p.A L) m z := inter_eq_left.2 hsub
    refine Filter.EventuallyEq.trans (Filter.EventuallyEqSet.inter eG.symm
      (Filter.EventuallyEq.refl _ _)) ?_
    rw [this]
  refine ⟨G, hG, measure_congr e1, ?_⟩
  have e2 : (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m ∩
        h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) =ᵐ[P] h ⁻¹' En p μ (Trace.c7can p.A L) n z := by
    have : h ⁻¹' En p μ (Trace.c7can p.A L) n z =
        h ⁻¹' En p μ (Trace.c7can p.A L) m z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z := by
      rw [En_eq_inter p μ _ z hmn]; rfl
    rw [this]
    exact Filter.EventuallyEqSet.inter e1 (Filter.EventuallyEq.refl _ _)
  exact measure_congr e2

/-- **(4.24)** -/
theorem lemma_4_12_upper [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3) {m n : ℕ} (hmn : m + 1 ≤ n) :
    P (h ⁻¹' En p μ (Trace.c7can p.A L) n z) ≤
      ENNReal.ofReal L * P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 2) z) *
        P (h ⁻¹' En p μ (Trace.c7can p.A L) m z) := by
  obtain ⟨G, hG, e1, e2⟩ := split_En p hD hh μ L hM z (m := m) (n := n) (by omega)
  rw [← e1, ← e2]
  exact lemma_4_11_upper p hD hh μ L hM hz hmn hG

/-- **(4.25)**, conditional on `HoutHinMarkov` -/
theorem lemma_4_12_lower_of_markov [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3) {m n : ℕ} (hmn : m + 1 ≤ n)
    (hHH : HoutHinMarkov p μ (Trace.c7can p.A L) P h z m n) :
    (1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) *
        P (h ⁻¹' En p μ (Trace.c7can p.A L) m z) ≤ P (h ⁻¹' En p μ (Trace.c7can p.A L) n z) := by
  obtain ⟨G, hG, e1, e2⟩ := split_En p hD hh μ L hM z (m := m) (n := n) (by omega)
  rw [← e1, ← e2]
  exact lemma_4_11_lower_of_markov p hD hh μ L hM hz hmn hHH hG

end LQGBallBdyDim
