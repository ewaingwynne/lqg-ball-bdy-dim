import LQGBallBdyDim.Internal.Sec5.Close.Prop519Final
import LQGBallBdyDim.Internal.Sec5.Close.ScaleBall
import LQGBallBdyDim.Internal.Sec5.Close.Reweight
import LQGBallBdyDim.Internal.Sec5.Close.AeGlue

/-!
# Proposition 5.20 (with the repair S3-24): every `s > 0`

Gwynne, arXiv:1909.08588, Proposition 5.20 (`source/paper.txt` L3100-L3160), audits S3-24, S3-25, S3-26.

`prop_5_20_of_prop_5_19`: from the witnessed Proposition 5.19 for levels `s > S` (hypothesis `h519`) for all `s > 0`.
* `s > S`: immediate (`F_s` is dropped);
* `s ≤ S`: put `s' = 2S`, `c = ξ⁻¹ log(s'/s) ≥ 0` (so `e^{ξ c} s = s'`; the paper's shift has the wrong sign, S3-24),
  `f = h + cφ` with `φ = closeBump` (`= 1` on `B̄_{15/16}`, vanishing on `∂𝔻`).  By Cameron–Martin
  (`exists_reweight`) there is `Q ≪ P` under which `f` is a normalized whole-plane GFF, with circle-average version
  `H + (circle average of cφ)`.  Apply `h519` at `s'` to `(Ω, Q, f)`: on a `Q`-positive event `D_f(∂B_{5/6}, ∂B_{7/8}) ≥ s'`
  and a closed `X ⊆ ∂𝓑_{s'}(D_f) ∩ 𝒯^α(f) ∩ 𝒯̂^α(D_f)` has `dim_H X ≥ Δ`.  By `ScaleBall`, a.s. on that event
  `∂𝓑_{s'}(D_f) = ∂𝓑_s(D_h)`, `𝒯^α(f) = 𝒯^α(h)` on `B̄_{7/8}`, `𝒯̂^α(D_f) = 𝒯̂^α(D_h)`.  `Q E > 0` gives `P E > 0`.
  This avoids measurability of `{dim ≥ Δ}`: the event `E` is produced for `Q` and used for `P` unchanged.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- **Proposition 5.20**, reduction of every `s > 0` to levels above `S`. -/
theorem prop_5_20_of_prop_5_19 {γ α : ℝ} (hγ0 : 0 < γ) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {S : ℝ} (hS : 1 < S)
    (h519 : ∀ s : ℝ, S < s →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}, DFGPS.IsCircleAvgVersion h P H →
        ∀ {Δ : ℝ}, Δ < 2 - α ^ 2 / 2 - xiGamma γ * (Q γ - α) →
        ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E,
          ENNReal.ofReal s ≤ Blueprint.setDist (Dm (h ω)) (sphere (0 : ℂ) (5 / 6)) (sphere (0 : ℂ) (7 / 8)) ∧
          ∃ X : Set ℂ, IsClosed X ∧
            X ⊆ ballBdy (Dm (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩
              metricThickPts γ (Dm (h ω)) α ∧ ENNReal.ofReal Δ ≤ dimH X)
    {s : ℝ} (hs : 0 < s)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsNormalizedWPGFF h P) {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    {Δ : ℝ} (hΔ : Δ < 2 - α ^ 2 / 2 - xiGamma γ * (Q γ - α)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E, ∃ X : Set ℂ, IsClosed X ∧
      X ⊆ ballBdy (Dm (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩
        metricThickPts γ (Dm (h ω)) α ∧ ENNReal.ofReal Δ ≤ dimH X := by
  by_cases hsS : S < s
  · obtain ⟨E, hEm, hEP, hE⟩ := h519 s hsS P h hh hH hΔ
    exact ⟨E, hEm, hEP, fun ω hω => (hE ω hω).2⟩
  push Not at hsS
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  set s' : ℝ := 2 * S with hs'
  have hs'S : S < s' := by rw [hs']; linarith
  have hss' : s ≤ s' := by rw [hs']; linarith
  set c : ℝ := Real.log (s' / s) / xiGamma γ with hc
  have hc0 : 0 ≤ c := div_nonneg (Real.log_nonneg ((one_le_div hs).2 hss')) hξ.le
  have hSs : s' = Real.exp (xiGamma γ * c) * s := by
    rw [hc, mul_div_cancel₀ _ hξ.ne', Real.exp_log (div_pos (by linarith) hs)]
    field_simp
  obtain ⟨Q, hQprob, hQP, hhQ⟩ := exists_reweight hh (circleAverage_testCont_closeBump_smul c)
  have hH' := isCircleAvgVersion_addFun hQP hh.1 hH (shiftFn c)
  obtain ⟨E, hEm, hEQ, hE⟩ := h519 s' hs'S Q (fun ω => addFun (h ω) (shiftFn c)) hhQ hH' hΔ
  set p : EvPar := ⟨γ, Dm, α, 1, 0⟩ with hp
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh.1
  have hW : ∀ᵐ ω ∂P, WeylScalingAt p (h ω) := ae_weylAt hD P hgp p rfl rfl
  obtain ⟨E', hE'm, hE'E, hE'Q, hE'⟩ := exists_event_inter_ae hEm hEQ (hQP.ae_le hW)
  refine ⟨E', hE'm, pos_of_absolutelyContinuous hQP hE'Q, fun ω hω => ?_⟩
  obtain ⟨hFC, X, hXc, hXsub, hXdim⟩ := hE ω (hE'E hω)
  have hWω := hE' ω hω
  have hl' : (Dm (addFun (h ω) (shiftFn c))).IsLength := isLength_addFun (p := p) hWω (shiftFn c)
  refine ⟨X, hXc, ?_, hXdim⟩
  have hbb : ballBdy (Dm (addFun (h ω) (shiftFn c))) s' = ballBdy (Dm (h ω)) s :=
    ballBdy_eq_of_FC (p := p) hWω hξ hc0 hSs hl' hFC
  have hmt : metricThickPts γ (Dm (addFun (h ω) (shiftFn c))) α = metricThickPts γ (Dm (h ω)) α :=
    metricThickPts_eq_of_cmp (b := xiGamma γ * c) (fun u v => (dist_cmp_shiftFn (p := p) hWω hξ.le hc0 u v).1)
      (fun u v => (dist_cmp_shiftFn (p := p) hWω hξ.le hc0 u v).2) α
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hXsub hz
  rw [hbb] at hz1
  rw [hmt] at hz3
  refine ⟨⟨hz1, ?_⟩, hz3⟩
  have hzn : ‖z‖ ≤ 7 / 8 := norm_le_of_mem_ballBdy hl' hFC (by rw [hbb]; exact hz1)
  exact (thickPts_shift_iff (H := fun ε z => H ε z ω) c α hzn).1 hz2

/-- **Proposition 5.20** (unconditional): for every `s > 0`, `α` in the interval and `Δ < 2 - ξ(Q-α) - α²/2` there is a
measurable event of positive probability on which a closed set `X ⊆ ∂𝓑_s ∩ 𝒯^α ∩ 𝒯̂^α` has `dim_H X ≥ Δ`. -/
theorem prop_5_20 {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm)
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2)))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) {H : ℝ → ℂ → Ω → ℝ}
    (hH : DFGPS.IsCircleAvgVersion h P H) {Δ : ℝ} (hΔ : Δ < 2 - α ^ 2 / 2 - xiGamma γ * (Q γ - α)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ ∀ ω ∈ E, ∃ X : Set ℂ, IsClosed X ∧
      X ⊆ ballBdy (Dm (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α ∩
        metricThickPts γ (Dm (h ω)) α ∧ ENNReal.ofReal Δ ≤ dimH X := by
  obtain ⟨S, hS, h519⟩ := prop_5_19_witness hγ0 hγ2 hD hα
  exact prop_5_20_of_prop_5_19 hγ0 hD hS (fun s hs _ _ _ _ h hh _ hH _ hΔ => h519 s hs _ h hh hH hΔ) hs P h hh hH hΔ

end LQGBallBdyDim
