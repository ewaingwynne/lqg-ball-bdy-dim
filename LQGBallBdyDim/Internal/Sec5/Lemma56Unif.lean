import LQGBallBdyDim.Internal.Sec5.Lemma56

/-!
# Lemma 5.6, uniform in `z`

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359), audit S3-04 and S3-01.

`φ_{z,1}` is a translate of `φ_{0,1}`, and the Dirichlet self-pairing
`dirSelf z = ∫ cmTest(φ_{z,1}) φ_{z,1}` is translation invariant, so `dirSelf z = dirSelf 0`
(`dirSelf_eq`).  Hence the threshold on `K` of Lemma 5.6 is a function `K₀ R` of `R` and the data `(A, γ)` only
(`kZero`), and `ae_lemma_5_6_unif` is the statement of Lemma 5.6 with a `z`-independent `K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

theorem phiZJ_one_eq_trans (z : ℂ) : phiZJ z 1 = GM.transTest z (phiZJ 0 1) := by
  have ha : epsJ 1 ≠ 0 := (epsJ_pos 1).ne'
  ext y
  rw [GM.transTest_apply, phiZJ_apply, phiZJ_apply, sub_zero]

/-- the Dirichlet self-pairing of `φ_{z,1}` does not depend on `z` -/
theorem dirSelf_eq (z : ℂ) : dirSelf z = dirSelf 0 := by
  unfold dirSelf
  rw [phiZJ_one_eq_trans z, GM.cmTest_transTest]
  simp only [GM.transTest_apply]
  exact integral_sub_right_eq_self (fun y => cmTest (phiZJ 0 1) y * phiZJ 0 1 y) z

/-- the `z`-independent threshold for `K` in Lemma 5.6 -/
def kZero (A γ R : ℝ) : ℝ :=
  max (A + R) (max (A * Real.exp (xiGamma γ * R)) (A + R * |dirSelf 0|))

theorem kZero_ge_one (A γ R : ℝ) : A + R ≤ kZero A γ R := le_max_left _ _
theorem kZero_ge_two (A γ R : ℝ) : A * Real.exp (xiGamma γ * R) ≤ kZero A γ R :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem kZero_ge_three (A γ R : ℝ) (z : ℂ) : A + R * |dirSelf z| ≤ kZero A γ R := by
  rw [dirSelf_eq z]; exact (le_max_right _ _).trans (le_max_right _ _)

/-- **Lemma 5.6, uniform in `z`, deterministic form**: `K ≥ kZero A γ R` suffices for all `z`. -/
theorem lemma_5_6_det_unif (p : EvPar) (μ : Measure DistC) {S : Set (ℕ × Bool → ℝ)}
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' S) {n : ℕ} {R : ℝ} {z : ℂ}
    {f : DistC} {x : ℝ} (hA : 0 ≤ p.A) (hξ : 0 ≤ xiGamma p.γ) (hK : kZero p.A p.γ R ≤ p.K)
    (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) (hx : x ∈ Icc (0 : ℝ) R)
    (hf : f ∈ En p.withK μ c7 n z) : shiftBy f (phiZJ z 1) x ∈ En p μ c7 n z :=
  lemma_5_6_det p μ hc7 hA hξ ((kZero_ge_one _ _ _).trans hK) ((kZero_ge_two _ _ _).trans hK)
    ((kZero_ge_three _ _ _ z).trans hK) hS hW hx hf

/-- **Lemma 5.6, uniform in `z`, almost sure form.** -/
theorem ae_lemma_5_6_unif (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) (μ : Measure DistC)
    {S : Set (ℕ × Bool → ℝ)} {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' S) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ) {R : ℝ}
    (hA : 0 ≤ p.A) (hξ : 0 ≤ xiGamma p.γ) (hK : kZero p.A p.γ R ≤ p.K) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) R, h ω ∈ En p.withK μ c7 n z →
      shiftBy (h ω) (phiZJ z 1) x ∈ En p μ c7 n z :=
  ae_lemma_5_6 p hD μ hc7 hh z hA hξ ((kZero_ge_one _ _ _).trans hK) ((kZero_ge_two _ _ _).trans hK)
    ((kZero_ge_three _ _ _ z).trans hK)

end LQGBallBdyDim
