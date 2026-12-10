import LQGBallBdyDim.Internal.Sec2.Upper.CoverSum
import LQGBallBdyDim.Internal.Sec2.Upper.Scales

/-!
# Active lattice balls for a single family of events

Generalises the `coverSum` machinery of `Upper/CoverSum.lean` (which is tied to the grid event
`worstEvent`) to an arbitrary family of events `EE ε z ⊆ DistC`, used for the fixed-`α` events
`E^α_{2ε}(z)` of the Theorem 1.2 upper bound (paper.txt:L949-L1010).

* `activeSet`: lattice indices whose centre lies in `K` and whose event occurs;
* `ae_card_active_lt`: if `P[h ∈ EE ε z] ≤ C₁ ε^a` for `z ∈ K`, then for every `τ > 0` a.s. eventually
  (along `ε_k = 2^{-k}`) the number of active indices is `< ε_k^{a-2-τ}` (first moment + Markov +
  Borel-Cantelli).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

open Classical in
/-- Active lattice indices at scale `ε`: lattice points with centre in `K` whose event occurs for `f`. -/
def activeSet (EE : ℂ → Set DistC) (K : Set ℂ) (R ε : ℝ) (f : DistC) : Finset (ℤ × ℤ) :=
  (latticeBox ε R).filter fun x => latticePt ε x ∈ K ∧ f ∈ EE (latticePt ε x)

open Classical in
theorem card_activeSet_eq_sum (EE : ℝ → ℂ → Set DistC) (K : Set ℂ) (R ε : ℝ) (f : DistC) :
    (((activeSet (EE ε) K R ε f).card : ℕ) : ℝ≥0∞) =
      ∑ x ∈ (latticeBox ε R).filter (fun x => latticePt ε x ∈ K),
        (EE ε (latticePt ε x)).indicator (fun _ => (1 : ℝ≥0∞)) f := by
  classical
  unfold activeSet
  rw [Finset.sum_filter, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : latticePt ε x ∈ K <;> by_cases h2 : f ∈ EE ε (latticePt ε x) <;> simp [h1, h2]

theorem measurable_card_activeSet {EE : ℝ → ℂ → Set DistC} (hEE : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z))
    (K : Set ℂ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Measurable fun f : DistC => (((activeSet (EE ε) K R ε f).card : ℕ) : ℝ≥0∞) := by
  classical
  simp_rw [card_activeSet_eq_sum]
  exact Finset.measurable_sum _ fun x _ => measurable_const.indicator (hEE ε hε _)

theorem lintegral_card_activeSet_le {EE : ℝ → ℂ → Set DistC}
    (hEE : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z)) (K : Set ℂ) (R : ℝ) {ε : ℝ} (hε : 0 < ε)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {h : Ω → DistC} (hh : Measurable h) {B : ℝ≥0∞}
    (hB : ∀ x ∈ latticeBox ε R, latticePt ε x ∈ K → P (h ⁻¹' EE ε (latticePt ε x)) ≤ B) :
    ∫⁻ ω, (((activeSet (EE ε) K R ε (h ω)).card : ℕ) : ℝ≥0∞) ∂P ≤ ((latticeBox ε R).card : ℝ≥0∞) * B := by
  classical
  simp_rw [card_activeSet_eq_sum]
  have hm : ∀ x ∈ (latticeBox ε R).filter (fun x => latticePt ε x ∈ K),
      Measurable fun ω => (EE ε (latticePt ε x)).indicator (fun _ => (1 : ℝ≥0∞)) (h ω) :=
    fun x _ => (measurable_const.indicator (hEE ε hε _)).comp hh
  rw [lintegral_finsetSum _ hm]
  have e2 : ∀ x ∈ (latticeBox ε R).filter (fun x => latticePt ε x ∈ K),
      ∫⁻ ω, (EE ε (latticePt ε x)).indicator (fun _ => (1 : ℝ≥0∞)) (h ω) ∂P ≤ B := by
    intro x hx
    have hx' := Finset.mem_filter.1 hx
    have : ∫⁻ ω, (EE ε (latticePt ε x)).indicator (fun _ => (1 : ℝ≥0∞)) (h ω) ∂P =
        P (h ⁻¹' EE ε (latticePt ε x)) := by
      rw [← lintegral_indicator_one (hh (hEE ε hε _))]
      refine lintegral_congr fun ω => ?_
      by_cases hω : h ω ∈ EE ε (latticePt ε x) <;> simp [hω]
    rw [this]
    exact hB x hx'.1 hx'.2
  calc _ ≤ ∑ x ∈ (latticeBox ε R).filter (fun x => latticePt ε x ∈ K), B := Finset.sum_le_sum e2
    _ = (((latticeBox ε R).filter (fun x => latticePt ε x ∈ K)).card : ℝ≥0∞) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have := Finset.card_filter_le (latticeBox ε R) (fun x => latticePt ε x ∈ K)
        gcongr

/-- First moment + Markov + Borel-Cantelli along `ε_k = 2^{-k}`. -/
theorem ae_card_active_lt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : Measurable h) {EE : ℝ → ℂ → Set DistC}
    (hEE : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z)) {K : Set ℂ} {R : ℝ} (hR : 0 ≤ R)
    {a C₁ ε₀ : ℝ} (hC₁ : 0 < C₁) (hε₀ : 0 < ε₀)
    (hP : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K, P (h ⁻¹' EE ε z) ≤ ENNReal.ofReal (C₁ * ε ^ a))
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      (((activeSet (EE (((1 : ℝ) / 2) ^ k)) K R (((1 : ℝ) / 2) ^ k) (h ω)).card : ℕ) : ℝ≥0∞) <
        ENNReal.ofReal ((((1 : ℝ) / 2) ^ k) ^ (a - 2 - τ)) := by
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set C0 : ℝ := (4 * R + 5) ^ 2 with hC0
  set C : ℝ := C0 * C₁ with hC
  set q : ℝ := ((1 : ℝ) / 2) ^ τ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hτ
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω => (((activeSet (EE (ε k)) K R (ε k) (h ω)).card : ℕ) : ℝ≥0∞) with hF
  set T : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((ε k) ^ (a - 2 - τ)) with hT
  have hT0 : ∀ k, T k ≠ 0 := fun k => (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hε0 k) _)).ne'
  have hTtop : ∀ k, T k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hFm : ∀ k, AEMeasurable (F k) P := fun k =>
    ((measurable_card_activeSet hEE K R (hε0 k)).comp hh).aemeasurable
  have hint : ∀ᶠ k in atTop, ∫⁻ ω, F k ω ∂P ≤ ENNReal.ofReal (C * q ^ k) * T k := by
    filter_upwards [hεlim.eventually (gt_mem_nhds hε₀)] with k hk
    have h1 := lintegral_card_activeSet_le hEE K R (hε0 k) P hh
      (B := ENNReal.ofReal (C₁ * (ε k) ^ a)) fun x _ hxK => hP _ (hε0 k) hk _ hxK
    have hcard := card_latticeBox_le (hε0 k) (hε1 k) hR
    have h2 : ((latticeBox (ε k) R).card : ℝ≥0∞) ≤ ENNReal.ofReal (C0 / (ε k) ^ 2) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard
    refine h1.trans ?_
    calc ((latticeBox (ε k) R).card : ℝ≥0∞) * ENNReal.ofReal (C₁ * (ε k) ^ a)
        ≤ ENNReal.ofReal (C0 / (ε k) ^ 2) * ENNReal.ofReal (C₁ * (ε k) ^ a) := by gcongr
      _ = ENNReal.ofReal (C * q ^ k) * T k := by
        rw [← ENNReal.ofReal_mul (by positivity), hT, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : q ^ k = (ε k) ^ τ := (half_pow_rpow k τ).symm
        have e2 : (ε k) ^ a = (ε k) ^ (a - 2 - τ) * (ε k) ^ τ * (ε k) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (hε0 k), ← Real.rpow_add (hε0 k)]
          congr 1
          push_cast
          ring
        have hne : ε k ≠ 0 := (hε0 k).ne'
        rw [hC, e1, e2]
        field_simp
  exact ae_eventually_lt_of_lintegral_le P F hFm T hT0 hTtop (C := C) (q := q) (by positivity)
    hq0 hq1 hint

end LQGBallBdyDim

end
