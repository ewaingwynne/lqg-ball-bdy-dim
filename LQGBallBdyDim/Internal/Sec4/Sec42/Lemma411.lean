import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma411Core

/-!
# §4.2: Lemma 4.11 (approximate independence across scales), with S2-T4

Gwynne, arXiv:1909.08588, Lemma 4.11 (`source/paper.txt` L1705-L1750), repaired by S2-T4: the conditioning
σ-algebra is `𝒪_m = σ(h|_{ℂ∖B_{ε_m}(z)})` (`Trace.outSig h z (epsJ m)`) in both (4.14) and (4.15), and both are
inequalities on `E_{z,m}` (`Ezm`: `E_{z,0}` for `m = 0`).  They are stated in the integrated form explained in
`Lemma411Core` (`G ∈ 𝒪_m`; `P[Y | 𝒪_m] 1_{E_{z,m}} ≍ c 1_{E_{z,m}}` iff `P[G ∩ E_{z,m} ∩ Y] ≍ c P[G ∩ E_{z,m}]`
for all `G ∈ 𝒪_m`).

* `lemma_4_11_upper` (4.14): `P[G ∩ E_{z,m} ∩ E^n_{m+1}(z)] ≤ L P[E^n_{m+2}(z)] P[G ∩ E_{z,m}]`.
* `lemma_4_11_lower_of_markov` (4.15): `(4L)⁻¹ P[E^n_{m+1}(z)] P[G ∩ E_{z,m}] ≤ P[G ∩ E_{z,m} ∩ E^n_{m+1}(z)]`,
  conditional on `HoutHinMarkov` (the paper's steps (4.18)-(4.22): `P[H^{out}_{z,m} ∩ H^{in}_{z,m} | …] ≥ 1/4` on
  `E_{z,m} ∩ E_{z,m+1}` from condition 10 and the Markov property of the annulus, Lemma 4.5).

Constants: `L` (the parameter of `c7 = c7can A L`) and `1/4`; the dependence on `(K, α, γ)` is through `A, L`.
Hypotheses: `Meas410` (the measurability (4.10); Lemma 4.6 for `H^{out}`, `H^{in}` is not yet in the project).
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

/-- **(4.14)**, integrated form (see the module docstring). -/
theorem lemma_4_11_upper [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3) {m n : ℕ} (hmn : m + 1 ≤ n)
    {G : Set Ω} (hG : MeasurableSet[Trace.outSig h z (epsJ m)] G) :
    P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) ≤
      ENNReal.ofReal L * P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 2) z) *
        P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) := by
  obtain ⟨-, hup⟩ := compare_X p hD hh μ L hM hz m n hG
  refine le_trans (measure_mono ?_) (hup.trans ?_)
  · exact inter_subset_inter_right _ (preimage_mono (Enm_succ_subset p μ _ z hmn))
  · refine mul_le_mul' (mul_le_mul' le_rfl (measure_mono (preimage_mono inter_subset_left))) le_rfl

/-- **Markov inputs of (4.15)** (steps (4.18)-(4.22) of the paper): on `E_{z,m}`, an event `X = E^n_{m+2}(z) ∩
E_{z,m+1}` of the inner field keeps conditional probability `≥ 1/4` of `H^{out}_{z,m} ∩ H^{in}_{z,m}` given
`σ(h|_{ℂ∖B_{ε_m}(z)})`.  In integrated form: for `G ∈ σ(h|_{ℂ∖B_{ε_m}(z)})`,
`(1/4) P[G ∩ E_{z,m} ∩ X] ≤ P[G ∩ E_{z,m} ∩ E^n_{m+1}(z)]`.  Consumed only by `lemma_4_11_lower_of_markov`. -/
def HoutHinMarkov (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (P : Measure Ω)
    (h : Ω → DistC) (z : ℂ) (m n : ℕ) : Prop :=
  ∀ G : Set Ω, MeasurableSet[Trace.outSig h z (epsJ m)] G →
    (1 / 4 : ℝ≥0∞) * P (G ∩ h ⁻¹' Ezm p μ c7 z m ∩ h ⁻¹' (Enm p μ c7 n (m + 2) z ∩ Ezj p μ c7 z (m + 1))) ≤
      P (G ∩ h ⁻¹' Ezm p μ c7 z m ∩ h ⁻¹' Enm p μ c7 n (m + 1) z)

/-- **(4.15)**, integrated form, conditional on `HoutHinMarkov`. -/
theorem lemma_4_11_lower_of_markov [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3) {m n : ℕ} (hmn : m + 1 ≤ n)
    (hHH : HoutHinMarkov p μ (Trace.c7can p.A L) P h z m n)
    {G : Set Ω} (hG : MeasurableSet[Trace.outSig h z (epsJ m)] G) :
    (1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) *
        P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) ≤
      P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) := by
  obtain ⟨hlo, -⟩ := compare_X p hD hh μ L hM hz m n hG
  refine le_trans ?_ (hHH G hG)
  calc (1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) *
        P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m)
      = (1 / 4 : ℝ≥0∞) * (ENNReal.ofReal L⁻¹ * P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) *
        P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m)) := by ring
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (le_trans ?_ hlo)
        exact mul_le_mul' (mul_le_mul' le_rfl (measure_mono (preimage_mono
          (Enm_succ_subset p μ _ z hmn)))) le_rfl

end LQGBallBdyDim
