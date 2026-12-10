import LQGBallBdyDim.Internal.Sec2.OnePointEvent
import LQGBallBdyDim.Frozen.Defs.MetricThickPts
import LQGMetricKPZ.Frozen.Defs.DimQ
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lemma 2.8 (deterministic form) and the band estimates for metric thick points

Gwynne, arXiv:1909.08588, Lemma 2.8 (paper.txt:L912-L946), with the repair of S1-30: the set
`X^α(δ)` is taken inside `X ∩ T̂^α`, so that the statement holds for **every** continuous metric `D`
and every `X ⊆ ℂ`, for every `α` with `ξ(Q-α) > 0`:
`dim^γ_H (X ∩ T̂^α) ≤ dim⁰_H (X ∩ T̂^α) / (ξ(Q-α))`.

* `supDistBall_pos`: `S_r(z) > 0`;
* `metricThickPts_eventually_band`: for `z ∈ T̂^α` and `ζ > 0`, eventually
  `r^{e+ζ} ≤ S_r(z) ≤ r^{e-ζ}` (`e = ξ(Q-α)`);
* `dimQ_inter_metricThickPts_le`: Lemma 2.8, via the Hölder bound `D(z,y) ≤ |z-y|^{e-ζ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal NNReal

namespace LQGBallBdyDim

theorem supDistBall_pos (D : ContMetric) (z : ℂ) {r : ℝ} (hr : 0 < r) : 0 < supDistBall D z r := by
  have hv : z + ((r / 2 : ℝ) : ℂ) ∈ Metric.ball z r := by
    rw [mem_ball, dist_eq_norm]
    simp [abs_of_pos hr]
    linarith
  have hne : D.1 (z, z + ((r / 2 : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have := D.2.eq_of_eq_zero _ _ h0
    have h2 : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using this
    have : (r / 2 : ℝ) = 0 := by exact_mod_cast h2
    linarith
  exact lt_of_lt_of_le (lt_of_le_of_ne (contMetric_nonneg D _ _) (Ne.symm hne))
    (le_supDistBall D (mem_ball_self hr) hv)

/-- Band estimate from the limit `log S_r / log r → e`. -/
theorem eventually_band_of_tendsto {S : ℝ → ℝ} {e : ℝ} (hS : ∀ r, 0 < r → 0 < S r)
    (hlim : Tendsto (fun r : ℝ => Real.log (S r) / Real.log r) (𝓝[>] 0) (𝓝 e)) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ (e + ζ) ≤ S r ∧ S r ≤ r ^ (e - ζ) := by
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, e - ζ < Real.log (S r) / Real.log r :=
    hlim.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, Real.log (S r) / Real.log r < e + ζ :=
    hlim.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr using hr
  filter_upwards [h1, h2, h3] with r hr1 hr2 ⟨hr0, hr3⟩
  have hl : Real.log r < 0 := Real.log_neg hr0 hr3
  have hSp := hS r hr0
  have e1 : Real.log (S r) < (e - ζ) * Real.log r := by
    have := (lt_div_iff_of_neg hl).1 hr1
    linarith
  have e2 : (e + ζ) * Real.log r < Real.log (S r) := by
    have := (div_lt_iff_of_neg hl).1 hr2
    linarith
  constructor
  · rw [Real.rpow_def_of_pos hr0]
    calc Real.exp (Real.log r * (e + ζ)) ≤ Real.exp (Real.log (S r)) :=
          Real.exp_le_exp.2 (by linarith [mul_comm (e + ζ) (Real.log r)])
      _ = S r := Real.exp_log hSp
  · rw [Real.rpow_def_of_pos hr0]
    calc S r = Real.exp (Real.log (S r)) := (Real.exp_log hSp).symm
      _ ≤ Real.exp (Real.log r * (e - ζ)) :=
          Real.exp_le_exp.2 (by linarith [mul_comm (e - ζ) (Real.log r)])

theorem metricThickPts_eventually_band {γ : ℝ} {D : ContMetric} {α : ℝ} {z : ℂ}
    (hz : z ∈ metricThickPts γ D α) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ (xiGamma γ * (Q γ - α) + ζ) ≤ supDistBall D z r ∧
      supDistBall D z r ≤ r ^ (xiGamma γ * (Q γ - α) - ζ) :=
  eventually_band_of_tendsto (S := fun r => supDistBall D z r) (fun _ hr => supDistBall_pos D z hr) hz hζ

/-- Hölder bound from the sup estimate on small balls. -/
theorem dist_le_rpow_of_sup {D : ContMetric} {a δ : ℝ} (ha : 0 < a) {z y : ℂ}
    (hS : ∀ r : ℝ, 0 < r → r ≤ δ → supDistBall D z r ≤ r ^ a) (hd : dist y z < δ) :
    D.1 (z, y) ≤ dist y z ^ a := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (dist y z), D.1 (z, y) ≤ r ^ a := by
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr
    have hr0 : 0 < r := lt_of_le_of_lt dist_nonneg hr.1
    refine le_trans ?_ (hS r hr0 hr.2.le)
    exact le_supDistBall D (mem_ball_self hr0) (mem_ball.2 hr.1)
  have hc : Tendsto (fun r : ℝ => r ^ a) (𝓝[>] (dist y z)) (𝓝 (dist y z ^ a)) :=
    ((Real.continuousAt_rpow_const _ _ (Or.inr ha.le)).tendsto).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc hev

/-- The set `Y_{a,δ}`: points of `Y` with `S_r(z) ≤ r^a` for all `r ∈ (0, δ]`. -/
def holderPart (D : ContMetric) (Y : Set ℂ) (a δ : ℝ) : Set ℂ :=
  {z | z ∈ Y ∧ ∀ r : ℝ, 0 < r → r ≤ δ → supDistBall D z r ≤ r ^ a}

theorem dimH_image_holderPart_le (D : ContMetric) (Y : Set ℂ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    dimH (D.pt '' holderPart D Y a δ) ≤ dimH (holderPart D Y a δ) / (ENNReal.ofReal a) := by
  have hr : (0 : ℝ≥0) < a.toNNReal := Real.toNNReal_pos.2 ha
  refine dimH_image_le_of_locally_holder_on (r := a.toNNReal) hr ?_
  intro x hx
  refine ⟨1, holderPart D Y a δ ∩ Metric.ball x (δ / 2), inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hδ))), ?_⟩
  intro y hy z hz
  have hd : dist y z < δ := by
    have h1 := mem_ball.1 hy.2
    have h2 := mem_ball.1 hz.2
    calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := by rw [dist_comm x z]; exact add_lt_add h1 h2
      _ = δ := by ring
  have := dist_le_rpow_of_sup ha (fun r hr0 hrδ => hy.1.2 r hr0 hrδ) (by rwa [dist_comm] at hd)
  have hc : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal a ha.le
  rw [edist_dist, edist_dist]
  show ENNReal.ofReal (D.1 (y, z)) ≤ 1 * ENNReal.ofReal (dist y z) ^ ((a.toNNReal : ℝ≥0) : ℝ)
  rw [hc, one_mul, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ha.le]
  exact ENNReal.ofReal_le_ofReal (by rwa [dist_comm z y] at this)

theorem subset_iUnion_holderPart {γ : ℝ} {D : ContMetric} {α : ℝ} {X : Set ℂ} {ζ : ℝ} (hζ : 0 < ζ) :
    X ∩ metricThickPts γ D α ⊆
      ⋃ n : ℕ, holderPart D (X ∩ metricThickPts γ D α) (xiGamma γ * (Q γ - α) - ζ) (1 / ((n : ℝ) + 1)) := by
  intro z hz
  have hev := metricThickPts_eventually_band hz.2 hζ
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨u, hu, hsub⟩ := hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u by simpa using hu)
  refine mem_iUnion.2 ⟨n, hz, fun r hr0 hrδ => ?_⟩
  exact (hsub ⟨hr0, lt_of_le_of_lt hrδ hn⟩).2

/-- **Lemma 2.8** (S1-30 repair; deterministic): for every continuous metric `D`, every `X ⊆ ℂ` and every
`α` with `ξ(Q-α) > 0`, `dim^γ_H(X ∩ T̂^α) ≤ dim⁰_H(X ∩ T̂^α) / (ξ(Q-α))`. -/
theorem dimQ_inter_metricThickPts_le (γ : ℝ) (D : ContMetric) (α : ℝ) (X : Set ℂ)
    (hb : 0 < xiGamma γ * (Q γ - α)) :
    LQGMetricKPZ.dimQ D (X ∩ metricThickPts γ D α) ≤
      dimH (X ∩ metricThickPts γ D α) / ENNReal.ofReal (xiGamma γ * (Q γ - α)) := by
  set b := xiGamma γ * (Q γ - α) with hbdef
  set Y := X ∩ metricThickPts γ D α with hY
  have key : ∀ ζ : ℝ, 0 < ζ → ζ < b →
      LQGMetricKPZ.dimQ D Y ≤ dimH Y / ENNReal.ofReal (b - ζ) := by
    intro ζ hζ hζb
    have ha : 0 < b - ζ := by linarith
    unfold LQGMetricKPZ.dimQ
    calc dimH (D.pt '' Y) ≤ dimH (D.pt '' ⋃ n : ℕ, holderPart D Y (b - ζ) (1 / ((n : ℝ) + 1))) :=
          dimH_mono (image_mono (subset_iUnion_holderPart hζ))
      _ = ⨆ n : ℕ, dimH (D.pt '' holderPart D Y (b - ζ) (1 / ((n : ℝ) + 1))) := by
          rw [image_iUnion, dimH_iUnion]
      _ ≤ dimH Y / ENNReal.ofReal (b - ζ) := by
          refine iSup_le fun n => ?_
          refine (dimH_image_holderPart_le D Y ha (by positivity)).trans ?_
          gcongr
          intro z hz
          exact hz.1
  have hlim : Tendsto (fun ζ : ℝ => dimH Y * (ENNReal.ofReal (b - ζ))⁻¹) (𝓝[>] 0)
      (𝓝 (dimH Y * (ENNReal.ofReal b)⁻¹)) := by
    have h1 : Tendsto (fun ζ : ℝ => ENNReal.ofReal (b - ζ)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal b)) := by
      have : Tendsto (fun ζ : ℝ => b - ζ) (𝓝[>] 0) (𝓝 (b - 0)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      rw [sub_zero] at this
      exact (ENNReal.continuous_ofReal.tendsto _).comp this
    have h2 := tendsto_inv_iff.2 h1
    exact ENNReal.Tendsto.const_mul h2 (Or.inl (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top))
  have hev : ∀ᶠ ζ : ℝ in 𝓝[>] 0, LQGMetricKPZ.dimQ D Y ≤ dimH Y * (ENNReal.ofReal (b - ζ))⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT hb] with ζ hζ
    rw [← div_eq_mul_inv]
    exact key ζ hζ.1 hζ.2
  rw [div_eq_mul_inv]
  exact ge_of_tendsto hlim hev

end LQGBallBdyDim

end
