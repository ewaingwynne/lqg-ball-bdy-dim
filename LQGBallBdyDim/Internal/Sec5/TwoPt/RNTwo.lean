import LQGBallBdyDim.Internal.Sec5.TwoPt.Lemma513Det
import LQGBallBdyDim.Internal.Sec5.TwoPt.Energy

/-!
# §5.2: the two-bump Radon-Nikodym step of Lemma 5.11

Gwynne, arXiv:1909.08588, proof of Lemma 5.11 (`source/paper.txt` L2518-L2580; Lemma A.2), audit S3-11.

For a Borel set `B ⊆ {|(g, φ_{z,1})_∇| ≤ K₁, |(g, φ_{w,m+2})_∇| ≤ K₂}` and `ψ_x = x₁φ_{z,1} + x₂φ_{w,m+2}`,
`P[h ∈ B] ≤ e^{K₁+K₂+2E} (P ⊗ Leb_{[0,1]²})[h + ψ_x ∈ B]` with `E = ‖φ‖_∇²` (`measure_le_prod_shift2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem unitSq_univ : unitSq univ = 1 := by
  unfold unitSq
  rw [← univ_prod_univ, Measure.prod_prod]
  simp

instance : IsProbabilityMeasure unitSq := ⟨unitSq_univ⟩

theorem ae_unitSq_mem : ∀ᵐ x ∂unitSq, x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂unitSq, x.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have h2 : ∀ᵐ x ∂unitSq, x.2 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [h1, h2] with x a b using ⟨a, b⟩

theorem abs_cmTest_psi2_le {z w : ℂ} {m : ℕ} {g : DistC} {K₁ K₂ : ℝ} (h1 : |g (cmTest (phiZJ z 1))| ≤ K₁)
    (h2 : |g (cmTest (phiZJ w (m + 2)))| ≤ K₂) {x : ℝ × ℝ}
    (hx1 : x.1 ∈ Icc (0 : ℝ) 1) (hx2 : x.2 ∈ Icc (0 : ℝ) 1) :
    |g (cmTest (psi2 z w m x))| ≤ K₁ + K₂ := by
  have e : g (cmTest (psi2 z w m x)) = x.1 * g (cmTest (phiZJ z 1)) + x.2 * g (cmTest (phiZJ w (m + 2))) := by
    unfold psi2
    rw [cmTest_add, cmTest_smul_testC, cmTest_smul_testC, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e]
  have a1 : |x.1 * g (cmTest (phiZJ z 1))| ≤ K₁ := by
    rw [abs_mul, abs_of_nonneg hx1.1]
    calc x.1 * |g (cmTest (phiZJ z 1))| ≤ 1 * K₁ :=
          mul_le_mul hx1.2 h1 (abs_nonneg _) zero_le_one
      _ = K₁ := one_mul _
  have a2 : |x.2 * g (cmTest (phiZJ w (m + 2)))| ≤ K₂ := by
    rw [abs_mul, abs_of_nonneg hx2.1]
    calc x.2 * |g (cmTest (phiZJ w (m + 2)))| ≤ 1 * K₂ :=
          mul_le_mul hx2.2 h2 (abs_nonneg _) zero_le_one
      _ = K₂ := one_mul _
  exact (abs_add_le _ _).trans (add_le_add a1 a2)

theorem gradEnergy_psi2_le (z w : ℂ) (m : ℕ) {x : ℝ × ℝ} (hx1 : x.1 ∈ Icc (0 : ℝ) 1)
    (hx2 : x.2 ∈ Icc (0 : ℝ) 1) : gradEnergy (psi2 z w m x) ≤ 4 * gradEnergy bumpPhi42 := by
  have := gradEnergy_comb_le (phiZJ z 1) (phiZJ w (m + 2)) hx1 hx2
  rw [gradEnergy_phiZJ, gradEnergy_phiZJ] at this
  have h2 : gradEnergy (psi2 z w m x) ≤ 2 * gradEnergy bumpPhi42 + 2 * gradEnergy bumpPhi42 := this
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

theorem measurable_shift2 (hh : Measurable h) (z w : ℂ) (m : ℕ) :
    Measurable fun q : Ω × (ℝ × ℝ) => addFun (h q.1) (testCont (psi2 z w m q.2)) :=
  measurable_addFun.comp ((hh.comp measurable_fst).prodMk ((measurable_testCont_psi2 z w m).comp measurable_snd))

/-- **the two-bump Radon-Nikodym step** -/
theorem measure_le_prod_shift2 (hh : IsNormalizedWPGFF h P) {z w : ℂ} (hz : ‖z‖ < 1 / 3) (hw : ‖w‖ < 1 / 3)
    {m : ℕ} {B : Set DistC} (hB : MeasurableSet B) {K₁ K₂ : ℝ}
    (hB1 : ∀ g ∈ B, |g (cmTest (phiZJ z 1))| ≤ K₁) (hB2 : ∀ g ∈ B, |g (cmTest (phiZJ w (m + 2)))| ≤ K₂) :
    P (h ⁻¹' B) ≤ ENNReal.ofReal (Real.exp (K₁ + K₂ + 2 * gradEnergy bumpPhi42)) *
      (P.prod unitSq) {q : Ω × (ℝ × ℝ) | addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ B} := by
  have hQ : MeasurableSet {q : Ω × (ℝ × ℝ) | addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ B} :=
    measurable_shift2 hh.1.measurable z w m hB
  rw [Measure.prod_apply_symm hQ]
  have hpt : ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → x.2 ∈ Icc (0 : ℝ) 1 →
      P (h ⁻¹' B) ≤ ENNReal.ofReal (Real.exp (K₁ + K₂ + 2 * gradEnergy bumpPhi42)) *
        P ((fun ω => (ω, x)) ⁻¹' {q : Ω × (ℝ × ℝ) | addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ B}) := by
    intro x hx1 hx2
    have := measure_le_shift hh (ψ := psi2 z w m x) (psi2_vanish_unit hz hw x) hB
      (fun g hg => abs_cmTest_psi2_le (hB1 g hg) (hB2 g hg) hx1 hx2)
    refine this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl)
    have := gradEnergy_psi2_le z w m hx1 hx2
    linarith
  calc P (h ⁻¹' B) = ∫⁻ _x, P (h ⁻¹' B) ∂unitSq := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (K₁ + K₂ + 2 * gradEnergy bumpPhi42)) *
          P ((fun ω => (ω, x)) ⁻¹' {q : Ω × (ℝ × ℝ) | addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ B})
          ∂unitSq := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_unitSq_mem] with x hx using hpt x hx.1 hx.2
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end LQGBallBdyDim
