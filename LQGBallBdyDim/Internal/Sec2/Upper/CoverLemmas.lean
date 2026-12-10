import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Covering tools for the upper bounds of Theorem 1.1

General (source-independent) facts used in the proof of the Theorem 1.1 upper bounds (S1-29 (b)-(d)):

* `dimH_le_of_covers_tendsto`: `dim_H A ≤ ℓ` if for all large `n` the set is covered by sets of diameter
  `≤ r_n → 0` with `∑ diam^ℓ ≤ b_n → 0` (covers at a sequence of scales; no `2^{-n}` rate needed);
* `ae_eventually_lt_of_lintegral_le`: Markov + Borel–Cantelli along a geometric sequence;
* `latticePt`, `latticeBox`, `exists_latticePt`, `card_latticeBox_le`: the `ε/2`-lattice covering
  `closedBall 0 R` by balls `B_ε(latticePt)`, with at most `(4R+5)²/ε²` centres (`#Z^ε = O(ε^{-2})`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem dimH_le_of_covers_tendsto {M : Type*} [MetricSpace M] {A : Set M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {ι : Type*} [Denumerable ι] (t : ℕ → ι → Set M) (r b : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hcov : ∀ᶠ n in atTop, A ⊆ ⋃ i, t n i)
    (hdiam : ∀ᶠ n in atTop, ∀ i, Metric.ediam (t n i) ≤ r n)
    (hsum : ∀ᶠ n in atTop, ∑' i, Metric.ediam (t n i) ^ ℓ ≤ b n) :
    dimH A ≤ ENNReal.ofReal ℓ := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let e : ι ≃ ℕ := Denumerable.eqv ι
  let t' : ℕ → ℕ → Set M := fun n j => t n (e.symm j)
  have hcov' : ∀ᶠ n in atTop, A ⊆ ⋃ j, t' n j := by
    filter_upwards [hcov] with n hn
    refine hn.trans (fun x hx => ?_)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨e i, by simpa [t'] using hi⟩
  have hdiam' : ∀ᶠ n in atTop, ∀ j, Metric.ediam (t' n j) ≤ r n := by
    filter_upwards [hdiam] with n hn j using hn _
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum ℓ A r hr t' hdiam' hcov'
  have hsum' : ∀ᶠ n in atTop, ∑' j, Metric.ediam (t' n j) ^ ℓ ≤ b n := by
    filter_upwards [hsum] with n hn
    have : ∑' j, Metric.ediam (t' n j) ^ ℓ = ∑' i, Metric.ediam (t n i) ^ ℓ :=
      e.symm.tsum_eq (fun i => Metric.ediam (t n i) ^ ℓ)
    rwa [this]
  have hz : liminf (fun n => ∑' j, Metric.ediam (t' n j) ^ ℓ) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    calc liminf (fun n => ∑' j, Metric.ediam (t' n j) ^ ℓ) atTop ≤ liminf b atTop :=
          liminf_le_liminf hsum'
      _ = 0 := hb.liminf_eq
  have hμ0 : μH[ℓ] A = 0 := le_antisymm (hz ▸ hμ) bot_le
  exact dimH_le_of_hausdorffMeasure_ne_top (s := A) (d := ℓ.toNNReal)
    (by rw [Real.coe_toNNReal ℓ hℓ.le, hμ0]; exact ENNReal.zero_ne_top)

/-- Markov + Borel–Cantelli: if `∫ F_k ≤ C q^k T_k` for large `k` (`q < 1`), then a.s. `F_k < T_k` eventually. -/
theorem ae_eventually_lt_of_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ k, AEMeasurable (F k) P) (T : ℕ → ℝ≥0∞) (hT0 : ∀ k, T k ≠ 0)
    (hTtop : ∀ k, T k ≠ ⊤) {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hint : ∀ᶠ k in atTop, ∫⁻ ω, F k ω ∂P ≤ ENNReal.ofReal (C * q ^ k) * T k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, F k ω < T k := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hint
  set s : ℕ → Set Ω := fun k => {ω | T (k + k₀) ≤ F (k + k₀) ω} with hs
  have hmarkov : ∀ k, P (s k) ≤ ENNReal.ofReal (C * q ^ (k + k₀)) := by
    intro k
    refine (meas_ge_le_lintegral_div (hF (k + k₀)) (hT0 _) (hTtop _)).trans ?_
    calc (∫⁻ ω, F (k + k₀) ω ∂P) / T (k + k₀)
        ≤ (ENNReal.ofReal (C * q ^ (k + k₀)) * T (k + k₀)) / T (k + k₀) := by
          gcongr; exact hk₀ _ (Nat.le_add_left _ _)
      _ = _ := ENNReal.mul_div_cancel_right (hT0 _) (hTtop _)
  have hsum : ∑' k, P (s k) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hmarkov)
    have hsm : Summable fun k : ℕ => C * q ^ (k + k₀) := by
      have : Summable fun k : ℕ => q ^ k := summable_geometric_of_lt_one hq0 hq1
      have h2 : Summable fun k : ℕ => q ^ (k + k₀) := by
        simpa [pow_add, mul_comm] using this.mul_right (q ^ k₀)
      exact h2.mul_left C
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  rw [eventually_atTop] at hω ⊢
  obtain ⟨N, hN⟩ := hω
  refine ⟨N + k₀, fun n hn => ?_⟩
  have := hN (n - k₀) (by omega)
  simp only [hs, Set.mem_ofPred_eq, not_le] at this
  have e : n - k₀ + k₀ = n := by omega
  rwa [e] at this

/-- The lattice point `(ε/2)(a + b i)`. -/
def latticePt (ε : ℝ) (x : ℤ × ℤ) : ℂ := ⟨ε / 2 * x.1, ε / 2 * x.2⟩

/-- The index box of lattice points covering `closedBall 0 R`. -/
def latticeBox (ε R : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(⌈2 * R / ε⌉ + 1)) (⌈2 * R / ε⌉ + 1) ×ˢ Finset.Icc (-(⌈2 * R / ε⌉ + 1)) (⌈2 * R / ε⌉ + 1)

theorem exists_round_close {ε : ℝ} (hε : 0 < ε) {R : ℝ} (r : ℝ) (hr : |r| ≤ R) :
    ∃ a : ℤ, |a| ≤ ⌈2 * R / ε⌉ + 1 ∧ |r - ε / 2 * a| ≤ ε / 4 := by
  refine ⟨round (2 * r / ε), ?_, ?_⟩
  · have h1 := abs_sub_round (2 * r / ε)
    have h2 : |2 * r / ε| ≤ 2 * R / ε := by
      rw [abs_div, abs_mul, abs_of_pos hε, abs_two]
      gcongr
    have h3 : (2 * R / ε) ≤ (⌈2 * R / ε⌉ : ℝ) := Int.le_ceil _
    have h4 : |(round (2 * r / ε) : ℝ)| ≤ |2 * r / ε| + |(round (2 * r / ε) : ℝ) - 2 * r / ε| := by
      have := abs_add_le (2 * r / ε) ((round (2 * r / ε) : ℝ) - 2 * r / ε)
      simpa using this
    rw [abs_sub_comm] at h1
    have : (|round (2 * r / ε)| : ℝ) ≤ ⌈2 * R / ε⌉ + 1 := by
      rw [← Int.cast_abs] at h4 ⊢
      linarith
    exact_mod_cast this
  · have h1 := abs_sub_round (2 * r / ε)
    have : r - ε / 2 * (round (2 * r / ε) : ℝ) = ε / 2 * (2 * r / ε - round (2 * r / ε)) := by
      field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc ε / 2 * |2 * r / ε - round (2 * r / ε)| ≤ ε / 2 * (1 / 2) := by gcongr
      _ = ε / 4 := by ring

theorem exists_latticePt {ε : ℝ} (hε : 0 < ε) {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) :
    ∃ x ∈ latticeBox ε R, dist w (latticePt ε x) < ε := by
  obtain ⟨a, ha, ha'⟩ := exists_round_close hε w.re (R := R) ((Complex.abs_re_le_norm w).trans hw)
  obtain ⟨b, hb, hb'⟩ := exists_round_close hε w.im (R := R) ((Complex.abs_im_le_norm w).trans hw)
  refine ⟨(a, b), ?_, ?_⟩
  · simp only [latticeBox, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.1 ha, abs_le.1 hb⟩
  · rw [Complex.dist_eq]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [latticePt, Complex.sub_re, Complex.sub_im]
    linarith

theorem card_latticeBox_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {R : ℝ} (hR : 0 ≤ R) :
    ((latticeBox ε R).card : ℝ) ≤ (4 * R + 5) ^ 2 / ε ^ 2 := by
  have hM : (⌈2 * R / ε⌉ : ℝ) ≤ 2 * R / ε + 1 := (Int.ceil_lt_add_one _).le
  have hM0 : 0 ≤ ⌈2 * R / ε⌉ := Int.ceil_nonneg (by positivity)
  set M : ℤ := ⌈2 * R / ε⌉ + 1 with hMdef
  have hc : (latticeBox ε R).card = ((2 * M + 1).toNat) * ((2 * M + 1).toNat) := by
    simp only [latticeBox, Finset.card_product, Int.card_Icc, hMdef]
    have : (⌈2 * R / ε⌉ + 1 + 1 - -(⌈2 * R / ε⌉ + 1)) = 2 * (⌈2 * R / ε⌉ + 1) + 1 := by ring
    rw [this]
  have h1 : (((2 * M + 1).toNat : ℕ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
    have : 0 ≤ 2 * M + 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  have h2 : ((2 * M + 1 : ℤ) : ℝ) ≤ (4 * R + 5) / ε := by
    push_cast [hMdef]
    rw [le_div_iff₀ hε]
    have : (⌈2 * R / ε⌉ : ℝ) * ε ≤ 2 * R + ε := by
      calc (⌈2 * R / ε⌉ : ℝ) * ε ≤ (2 * R / ε + 1) * ε := by gcongr
        _ = 2 * R + ε := by field_simp
    nlinarith
  rw [hc]
  push_cast
  rw [h1]
  calc ((2 * M + 1 : ℤ) : ℝ) * ((2 * M + 1 : ℤ) : ℝ) ≤ (4 * R + 5) / ε * ((4 * R + 5) / ε) := by
        have : (0 : ℝ) ≤ ((2 * M + 1 : ℤ) : ℝ) := by
          have : 0 ≤ 2 * M + 1 := by omega
          exact_mod_cast this
        exact mul_le_mul h2 h2 this (by positivity)
    _ = _ := by ring

end LQGBallBdyDim

end
