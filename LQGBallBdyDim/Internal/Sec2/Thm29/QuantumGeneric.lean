import LQGBallBdyDim.Internal.Sec2.Thm29.CoverGeneric
import LQGBallBdyDim.Internal.Sec2.Thm29.GridF
import LQGBallBdyDim.Internal.Sec2.Upper.Scales

/-!
# A generic covering lemma for the quantum dimension

Gwynne, arXiv:1909.08588, Theorem 2.9 and the proof of the Theorem 1.1 quantum upper bound
(paper.txt:L877-L906): if the weighted first moment `E[1_{EE ε z} S_{2ε}(z)^p] ≤ C₁ ε^{2+b}` holds
uniformly on `K`, the active lattice balls cover `A ω` eventually, and the quantum diameters of the lattice
balls tend to `0`, then a.s. `dim^γ_H(A ω) ≤ p` (`ae_dimQ_le_of_active`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem ae_dimQ_le_of_active {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : Measurable h) {Dm : DistC → ContMetric} (hDm : Measurable Dm)
    {EE : ℝ → ℂ → Set DistC} (hEE : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z)) {K : Set ℂ} {R : ℝ}
    (hR : 0 ≤ R) {p b C₁ ε₀ : ℝ} (hp : 0 < p) (hb : 0 < b) (hC₁ : 0 < C₁) (hε₀ : 0 < ε₀)
    (hP : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
      ∫⁻ ω, (h ⁻¹' EE ε z).indicator
        (fun ω => ENNReal.ofReal (supDistBall (Dm (h ω)) z (2 * ε)) ^ p) ω ∂P ≤
        ENNReal.ofReal (C₁ * ε ^ (2 + b)))
    (A : Ω → Set ℂ) (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hcover : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, A ω ⊆
      ⋃ x ∈ activeSet (EE (((1 : ℝ) / 2) ^ k)) K R (((1 : ℝ) / 2) ^ k) (h ω),
        Metric.ball (latticePt (((1 : ℝ) / 2) ^ k) x) (((1 : ℝ) / 2) ^ k))
    (hdiam : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, ∀ z ∈ K,
      supDistBall (Dm (h ω)) z (2 * (((1 : ℝ) / 2) ^ k)) ≤ B k) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (Dm (h ω)) (A ω) ≤ ENNReal.ofReal p := by
  classical
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set C : ℝ := (4 * R + 5) ^ 2 * C₁ with hC
  set q : ℝ := ((1 : ℝ) / 2) ^ (b / 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  set u : ℕ → ℂ → DistC → ℝ≥0∞ := fun k z f =>
    ENNReal.ofReal (supDistBall (Dm f) z (2 * ε k)) ^ p with hu
  have hum : ∀ k z, Measurable (u k z) := fun k z =>
    (ENNReal.measurable_ofReal.comp ((measurable_supDistBall z (by have := hε0 k; positivity)).comp
      hDm)).pow_const p
  set F : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ∑ x ∈ (latticeBox (ε k) R).filter (fun x => latticePt (ε k) x ∈ K),
      (EE (ε k) (latticePt (ε k) x)).indicator (u k (latticePt (ε k) x)) (h ω) with hF
  set T : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((ε k) ^ (b / 2)) with hT
  have hT0 : ∀ k, T k ≠ 0 := fun k => (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hε0 k) _)).ne'
  have hTtop : ∀ k, T k ≠ ⊤ := fun k => ENNReal.ofReal_ne_top
  have hFm : ∀ k, AEMeasurable (F k) P := fun k => by
    refine (Finset.measurable_sum _ fun x _ => ?_).comp hh |>.aemeasurable
    exact (hum k _).indicator (hEE _ (hε0 k) _)
  have hint : ∀ᶠ k in atTop, ∫⁻ ω, F k ω ∂P ≤ ENNReal.ofReal (C * q ^ k) * T k := by
    filter_upwards [hεlim.eventually (gt_mem_nhds hε₀)] with k hk
    have hm : ∀ x ∈ (latticeBox (ε k) R).filter (fun x => latticePt (ε k) x ∈ K),
        Measurable fun ω => (EE (ε k) (latticePt (ε k) x)).indicator (u k (latticePt (ε k) x)) (h ω) :=
      fun x _ => ((hum k _).indicator (hEE _ (hε0 k) _)).comp hh
    rw [hF]
    simp only
    rw [lintegral_finsetSum _ hm]
    have e2 : ∀ x ∈ (latticeBox (ε k) R).filter (fun x => latticePt (ε k) x ∈ K),
        ∫⁻ ω, (EE (ε k) (latticePt (ε k) x)).indicator (u k (latticePt (ε k) x)) (h ω) ∂P ≤
          ENNReal.ofReal (C₁ * (ε k) ^ (2 + b)) := by
      intro x hx
      have hxK := (Finset.mem_filter.1 hx).2
      refine le_trans (le_of_eq ?_) (hP (ε k) (hε0 k) hk _ hxK)
      refine lintegral_congr fun ω => ?_
      by_cases hω : h ω ∈ EE (ε k) (latticePt (ε k) x) <;> simp [hω, hu]
    have hcard := card_latticeBox_le (hε0 k) (hε1 k) hR
    have h2 : ((latticeBox (ε k) R).card : ℝ≥0∞) ≤ ENNReal.ofReal ((4 * R + 5) ^ 2 / (ε k) ^ 2) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hcard
    calc _ ≤ ∑ x ∈ (latticeBox (ε k) R).filter (fun x => latticePt (ε k) x ∈ K),
            ENNReal.ofReal (C₁ * (ε k) ^ (2 + b)) := Finset.sum_le_sum e2
      _ = (((latticeBox (ε k) R).filter (fun x => latticePt (ε k) x ∈ K)).card : ℝ≥0∞) *
            ENNReal.ofReal (C₁ * (ε k) ^ (2 + b)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((latticeBox (ε k) R).card : ℝ≥0∞) * ENNReal.ofReal (C₁ * (ε k) ^ (2 + b)) := by
          have := Finset.card_filter_le (latticeBox (ε k) R) (fun x => latticePt (ε k) x ∈ K)
          gcongr
      _ ≤ ENNReal.ofReal ((4 * R + 5) ^ 2 / (ε k) ^ 2) * ENNReal.ofReal (C₁ * (ε k) ^ (2 + b)) := by
          gcongr
      _ = ENNReal.ofReal (C * q ^ k) * T k := by
          rw [← ENNReal.ofReal_mul (by positivity), hT, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 : q ^ k = (ε k) ^ (b / 2) := (half_pow_rpow k (b / 2)).symm
          have e3 : (ε k) ^ (2 + b) = (ε k) ^ (b / 2) * (ε k) ^ (b / 2) * (ε k) ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (hε0 k), ← Real.rpow_add (hε0 k)]
            congr 1
            push_cast
            ring
          have hne : ε k ≠ 0 := (hε0 k).ne'
          rw [hC, e1, e3]
          field_simp
  have hBC := ae_eventually_lt_of_lintegral_le P F hFm T hT0 hTtop (C := C) (q := q) (by positivity)
    hq0 hq1 hint
  filter_upwards [hBC, hcover, hdiam] with ω hω1 hcv hd
  unfold LQGMetricKPZ.dimQ
  refine dimH_le_of_covers_tendsto (ι := ℤ × ℤ) hp
    (fun k x => if x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) then
      (Dm (h ω)).pt '' Metric.ball (latticePt (ε k) x) (ε k) else ∅)
    (fun k => ENNReal.ofReal (B k)) T ?_ ?_ ?_ ?_ ?_
  · have := ENNReal.tendsto_ofReal hB
    rwa [ENNReal.ofReal_zero] at this
  · have h1 : Tendsto (fun k : ℕ => (ε k) ^ (b / 2)) atTop (𝓝 0) := tendsto_rpow_half_pow (by positivity)
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this
  · filter_upwards [hcv] with k hk
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hy
    have := hk hw
    simp only [Set.mem_iUnion] at this ⊢
    obtain ⟨x, hx, hwx⟩ := this
    have hx' : x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) := hx
    refine ⟨x, ?_⟩
    show _ ∈ (if x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) then
      (Dm (h ω)).pt '' Metric.ball (latticePt (ε k) x) (ε k) else ∅)
    simp only [hx', ite_true]
    exact ⟨w, hwx, rfl⟩
  · filter_upwards [hd] with k hk x
    split_ifs with hx
    · have hxK : latticePt (ε k) x ∈ K := by
        simp only [activeSet, Finset.mem_filter] at hx
        exact hx.2.1
      rw [← ofReal_supDistBall_eq_ediam _ _ (hε0 k)]
      refine ENNReal.ofReal_le_ofReal ((supDistBall_mono (hε0 k) ?_).trans (hk _ hxK))
      intro y hy
      rw [mem_ball] at hy ⊢
      linarith [hε0 k]
    · simp
  · filter_upwards [hω1] with k hk
    have hεk := hε0 k
    calc ∑' x : ℤ × ℤ, Metric.ediam (if x ∈ activeSet (EE (ε k)) K R (ε k) (h ω) then
            (Dm (h ω)).pt '' Metric.ball (latticePt (ε k) x) (ε k) else ∅) ^ p
        = ∑ x ∈ activeSet (EE (ε k)) K R (ε k) (h ω),
            Metric.ediam ((Dm (h ω)).pt '' Metric.ball (latticePt (ε k) x) (ε k)) ^ p := by
          rw [tsum_eq_sum (s := activeSet (EE (ε k)) K R (ε k) (h ω))]
          · refine Finset.sum_congr rfl fun x hx => ?_
            simp [hx]
          · intro x hx
            simp [hx, ENNReal.zero_rpow_of_pos hp]
      _ ≤ ∑ x ∈ activeSet (EE (ε k)) K R (ε k) (h ω), u k (latticePt (ε k) x) (h ω) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← ofReal_supDistBall_eq_ediam _ _ hεk]
          refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (supDistBall_mono hεk ?_)) hp.le
          intro y hy
          rw [mem_ball] at hy ⊢
          linarith
      _ = F k ω := by
          classical
          rw [hF]
          simp only
          unfold activeSet
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h1 : latticePt (ε k) x ∈ K <;> by_cases h2 : h ω ∈ EE (ε k) (latticePt (ε k) x) <;>
            simp [h1, h2]
      _ ≤ T k := hk.le

end LQGBallBdyDim

end
