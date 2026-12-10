import LQGBallBdyDim.Internal.Sec6.RN.Majorant
import LQGBallBdyDim.Internal.Sec6.RN.Comparison

/-!
# Lemmas 6.4 and 6.5 and the comparison (4.17), unconditional (unit scale)

Gwynne, arXiv:1909.08588, Lemmas 6.4 and 6.5 (`source/paper.txt` L3246-L3262, proofs L3299-L3377)
and the comparison (4.17) of Lemma 4.11.  These are the conditional statements of `Lemma65`, `Lemma64`
and `Comparison` with the `GaussMajorant A` hypothesis discharged by `gaussMajorant_nonempty`
(packet GM1).  The restrictions of the conditional forms are unchanged: unit scale, `s = s₀ = 1/3`,
`r = 1/2`, with simultaneous versions (S4-05).

* `lemma_6_5`, `lemma_6_4`: no hypothesis besides the GFF/Markov data;
* `comparison_4_17_final`: Lemma 6.4's output together with the kernel comparison (4.17) for every
  measurable `G' ⊆ cond7 lo hi L`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.Blueprint

namespace LQGBallBdyDim

/-- **Lemma 6.5** (unit scale, `s = s₀ = 1/3`, `r = 1/2`; unconditional). -/
theorem lemma_6_5 (A : ℝ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → DistOn (ballO 0 1)}
    (hg : IsZeroBoundaryGFF (ballO 0 1) g P) :
    ∃ (lo hi : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞)
      (Mv : harmClass A → DistOn (ballO 0 (1 / 3)) → ℝ≥0∞),
      Measurable lo ∧ Measurable hi ∧ (∀ f, Measurable (Mv f)) ∧
      (∀ f : harmClass A,
        (P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (g ω)).withDensity (Mv f) =
          P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (g ω + shiftDist f.1 f.2.1)) ∧
      (∀ f w, lo w ≤ Mv f w ∧ Mv f w ≤ hi w) ∧
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
        (P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (g ω))
          (RN.goodSet lo hi L)ᶜ ≤ ε := by
  obtain ⟨M⟩ := gaussMajorant_nonempty A
  exact lemma_6_5_of_majorant M hg

/-- **Lemma 6.4** (unit scale, `s = s₀ = 1/3`, `r = 1/2`; unconditional). -/
theorem lemma_6_4 (A : ℝ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {hhar hz : Ω → DistC} (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) :
    ∃ (lo hi : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞)
      (Mv : harmClass A → DistOn (ballO 0 (1 / 3)) → ℝ≥0∞),
      Measurable lo ∧ Measurable hi ∧ (∀ f, Measurable (Mv f)) ∧
      (∀ f : harmClass A,
        (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity (Mv f) =
          P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (restrictTo (ballO 0 1) (hz ω) + shiftDist f.1 f.2.1)) ∧
      (∀ f w, lo w ≤ Mv f w ∧ Mv f w ≤ hi w) ∧
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
        P ((fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' (RN.goodSet lo hi L)ᶜ) ≤ ε := by
  obtain ⟨M⟩ := gaussMajorant_nonempty A
  exact lemma_6_4_of_majorant M hh H

/-- **Lemma 6.4 together with the comparison (4.17)** (unconditional).  The simultaneous versions
`Mv` of Lemma 6.4 and, for every measurable `G' ⊆ cond7 lo hi L`, the freezing identity and the
two-sided comparison of `shiftKernel` with `P[h|_{B_{1/3}} ∈ G']` on `{𝔥 ∈ F_A}`. -/
theorem comparison_4_17_final (A : ℝ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    {hhar hz : Ω → DistC} (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) :
    ∃ (lo hi : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞)
      (Mv : harmClass A → DistOn (ballO 0 (1 / 3)) → ℝ≥0∞),
      Measurable lo ∧ Measurable hi ∧ (∀ f, Measurable (Mv f)) ∧
      (∀ f : harmClass A,
        (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)).withDensity (Mv f) =
          P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (restrictTo (ballO 0 1) (hz ω) + shiftDist f.1 f.2.1)) ∧
      (∀ f w, lo w ≤ Mv f w ∧ Mv f w ≤ hi w) ∧
      (∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
        P ((fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' (RN.goodSet lo hi L)ᶜ) ≤ ε) ∧
      ∀ {L : ℝ} {G' : Set (DistOn (ballO 0 (1 / 3)))}, MeasurableSet G' → G' ⊆ cond7 lo hi L →
        ∃ a' : Ω → DistOn (ballO 0 1),
          Measurable[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] a' ∧
          (fun ω => restrictTo (ballO 0 1) (hhar ω)) =ᵐ[P] a' ∧
          (∀ S : Set Ω, MeasurableSet[fieldSigmaClosed h ((ballO 0 1 : Opens ℂ) : Set ℂ)ᶜ] S →
            P (S ∩ (fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) ⁻¹' G') =
              ∫⁻ ω in S, shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∂P) ∧
          ∀ᵐ ω ∂P, harmPartMem A hhar ω →
            ENNReal.ofReal L⁻¹ * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' ≤
                shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ∧
              shiftKernel P (fun ω => restrictTo (ballO 0 1) (hz ω)) G' (a' ω) ≤
                ENNReal.ofReal L * (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (h ω)) G' := by
  obtain ⟨lo, hi, Mv, h1, h2, h3, h4, h5, h6⟩ := lemma_6_4 A hh H
  exact ⟨lo, hi, Mv, h1, h2, h3, h4, h5, h6, fun hG' hsub =>
    comparison_4_17 hh H h4 h5 hG' hsub⟩

end LQGBallBdyDim
