import LQGBallBdyDim.Internal.Sec2.Thm29.GridMoment
import LQGBallBdyDim.Internal.Sec2.Thm29.QuantumGeneric

/-!
# Theorem 2.9, display (2.44), quantum part on one stratum

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1027-L1072) and the quantum upper bound of Theorem 1.1
(paper.txt:L877-L906) with `F`: if `p > 0` satisfies `(p+1) ξ(Q-α) + α²/2 + q_α - 2 ≥ e₀ τ` on `[-2, 2]`
(`e₀ = ξ(Q-2)`, `τ > 0`), then a.s. `dim^γ_H(𝒴_s^{(k)} ∩ Vr) ≤ p`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem exists_small_zeta {rζ : ℝ → ℝ} (hrζ : Tendsto rζ (𝓝[>] 0) (𝓝 0)) {p κ e₀ : ℝ} (hp : 0 < p)
    (hκ : 0 < κ) (he₀ : 0 < e₀) :
    ∃ ζ : ℝ, 0 < ζ ∧ 2 * ζ < 1 ∧ ζ < e₀ ∧ ζ * (p + 1) + |rζ (2 * ζ)| < κ := by
  have h2 : Tendsto (fun ζ : ℝ => 2 * ζ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ζ : ℝ => 2 * ζ) (𝓝 0) (𝓝 (2 * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      exact mul_pos two_pos (mem_Ioi.1 hζ)
  have h4 : Tendsto (fun ζ : ℝ => ζ * (p + 1)) (𝓝[>] 0) (𝓝 (0 * (p + 1))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (p + 1)
  have h5 : Tendsto (fun ζ : ℝ => |rζ (2 * ζ)|) (𝓝[>] 0) (𝓝 |(0 : ℝ)|) :=
    (continuous_abs.tendsto 0).comp (hrζ.comp h2)
  have h3 := h4.add h5
  simp only [zero_mul, abs_zero, add_zero] at h3
  have hIoo : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ζ ∈ Ioo 0 (min (1 / 2) e₀) :=
    Ioo_mem_nhdsGT (by positivity)
  have hev := (h3.eventually (gt_mem_nhds hκ)).and hIoo
  obtain ⟨ζ, h31, h32, h33⟩ := hev.exists
  refine ⟨ζ, h32, ?_, ?_, h31⟩
  · have := lt_of_lt_of_le h33 (min_le_left _ _); linarith
  · exact lt_of_lt_of_le h33 (min_le_right _ _)

theorem ae_dimQ_genLevel_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (rζ : ℝ → ℝ)
    (hrζ : Tendsto rζ (𝓝[>] 0) (𝓝 0)) (s : ℝ)
    {V K Vr : Set ℂ} {R δV : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hKV : K ⊆ V)
    (hVR : Vr ⊆ closedBall 0 R) (hδV : 0 < δV) (hVK : ∀ y ∈ Vr, ∀ z : ℂ, dist y z < δV → z ∈ K)
    (h1V : ∀ ζ ∈ Ioo (0 : ℝ) 1, ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧
      ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ)) (ε ^ (xiGamma γ * (Q γ - α) - ζ))} ≤
        ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ ζ + rε ε)))
    (h2V : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
      Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ)
    (hpq : ∀ α ∈ Icc (-2 : ℝ) 2,
      xiGamma γ * (Q γ - 2) * τ ≤ (p + 1) * (xiGamma γ * (Q γ - α)) + α ^ 2 / 2 + q α - 2) (k : ℕ) :
    ∀ᵐ ω ∂P, LQGMetricKPZ.dimQ (Dm (h ω)) (genLevel (Dm (h ω)) s F (h ω) k ∩ Vr) ≤
      ENNReal.ofReal p := by
  classical
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  have he₀ : 0 < xiGamma γ * (Q γ - 2) := Params.xi_mul_Q_sub_two_pos hγ0 hγ2
  set e₀ : ℝ := xiGamma γ * (Q γ - 2) with he₀def
  obtain ⟨ζ, hζ0, hζ1, hζe, hζr⟩ := exists_small_zeta hrζ hp (κ := e₀ * τ / 4) (e₀ := e₀)
    (by positivity) he₀
  set η : ℝ := e₀ * τ / 4 with hη
  set b : ℝ := e₀ * τ / 2 with hb
  have hη0 : 0 < η := by positivity
  have hb0 : 0 < b := by positivity
  have h1V' : ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + 2 * ζ)) (ε ^ (xiGamma γ * (Q γ - α) - 2 * ζ))} ≤
        ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ (2 * ζ) + rε ε)) :=
    fun α hα => h1V (2 * ζ) ⟨by linarith, hζ1⟩ α hα
  have hE : ∀ α ∈ Icc (-2 : ℝ) 2, 2 + b ≤ (xiGamma γ * (Q γ - α) - ζ) * p +
      (xiGamma γ * (Q γ - α) + (α ^ 2 / 2 + q α + rζ (2 * ζ)) - ζ - η) := by
    intro α hα
    have h1 := hpq α hα
    have h2 := neg_abs_le (rζ (2 * ζ))
    have e : (xiGamma γ * (Q γ - α) - ζ) * p +
        (xiGamma γ * (Q γ - α) + (α ^ 2 / 2 + q α + rζ (2 * ζ)) - ζ - η) =
        ((p + 1) * (xiGamma γ * (Q γ - α)) + α ^ 2 / 2 + q α - 2) + 2 - ζ * (p + 1) + rζ (2 * ζ) - η := by
      ring
    rw [e, hb, hη]
    linarith
  obtain ⟨ε₁, hε₁, H⟩ := grid_moment_bound hγ0 hγ2 hD hh F hFm q rζ hK hK0 hKV hζ0 h1V' h2V s hη0
    hp.le hE
  set EE : ℝ → ℂ → Set DistC := fun ε z => worstEventF γ Dm s ζ F z (2 * ε) with hEE
  have hEEm : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z) := fun ε hε z =>
    measurableSet_worstEventF hD.measurable s ζ hFm z (by positivity)
  have hcov := ae_cover_genLevel hγ0 hγ2 hD hh F s hK hVR hδV hVK hζ0 k
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hB : Tendsto (fun m : ℕ => (2 * ε m) ^ (e₀ - ζ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => 2 * ε m) atTop (𝓝 0) := by
      simpa using hεlim.const_mul 2
    have h3 : ContinuousAt (fun y : ℝ => y ^ (e₀ - ζ)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
    have := h3.tendsto.comp h2
    rwa [Real.zero_rpow (by linarith)] at this
  refine ae_dimQ_le_of_active P hh.1.measurable hD.measurable hEEm (K := K) hR (p := p) (b := b)
    (C₁ := ((gridN γ ζ : ℝ) + 1) * (2 : ℝ) ^ (2 + b)) (ε₀ := ε₁ / 2) hp hb0 (by positivity)
    (by positivity) ?_ (fun ω => genLevel (Dm (h ω)) s F (h ω) k ∩ Vr) (fun m => (2 * ε m) ^ (e₀ - ζ))
    hB ?_ ?_
  · intro ε' hε' hεlt z hz
    have := H (2 * ε') (by positivity) (by linarith) z hz
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rfl
    · rw [Real.mul_rpow (by norm_num) hε'.le]
      ring_nf
  · filter_upwards [hcov] with ω hω
    exact hω.mono fun m hm => hm.2
  · filter_upwards [hcov] with ω hω
    filter_upwards [hω] with m hm z hz
    exact (hm.1 z hz).2

end LQGBallBdyDim

end
