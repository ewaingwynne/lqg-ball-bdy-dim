import LQGBallBdyDim.Internal.Sec5.Final.Prop5153
import LQGBallBdyDim.Internal.Foundations.BallBdy

/-!
# Lemma 5.18, first part: the perfect points lie in `∂𝓑_s`

Gwynne, arXiv:1909.08588, Lemma 5.18 (`source/paper.txt` L2865-L2880), audit S3-18.

If `n_j → ∞`, `z_j → w` and `D_h(0, B_{ε_{n_j}}(z_j)) ∈ [s, s + ε_{n_j}^β]` for all `j` (`β > 0`), then `D_h(0, w) = s`
(`dist_zero_eq_of_seq`): `D_h(0, z_j) ≥ s`, and `D_h(0, u_j) ≤ s + ε_{n_j}^β + 1/(j+1)` for some `u_j ∈ B_{ε_{n_j}}(z_j)`,
`u_j → w`.  (The paper argues with the `D_h`-diameter of `B_{ε_{n_j}}(z_j)`; continuity of `D_h(0, ·)` at `w` suffices.)
Together with `∂𝓑_s = {D_h(0, ·) = s}` (`Internal.ballBdy_eq_sphere`, S1-01) this gives
`perfect_subset_ballBdy`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem tendsto_epsJ_rpow {β : ℝ} (hβ : 0 < β) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun j => epsJ (n j) ^ β) atTop (𝓝 0) := by
  have h1 := (tendsto_epsJ.comp hn).rpow_const (p := β) (Or.inr hβ.le)
  simpa [Function.comp_def, Real.zero_rpow hβ.ne'] using h1

/-- `D(0, w) = s` for `w` a limit of centres `z_j` with `D(0, B_{ε_{n_j}}(z_j)) ∈ [s, s + ε_{n_j}^β]` -/
theorem dist_zero_eq_of_seq (D : ContMetric) {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {zs : ℕ → ℂ} {w : ℂ} (hz : Tendsto zs atTop (𝓝 w))
    (hG : ∀ j, (Blueprint.setDist D {0} (ball (zs j) (epsJ (n j)))).toReal ∈
      Icc s (s + epsJ (n j) ^ β)) : D.1 (0, w) = s := by
  have hcont : Continuous fun u : ℂ => D.1 (0, u) :=
    D.1.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hmem : ∀ j, zs j ∈ ball (zs j) (epsJ (n j)) := fun j => mem_ball_self (epsJ_pos _)
  have hle : ∀ j, ∀ u ∈ ball (zs j) (epsJ (n j)),
      Blueprint.setDist D {0} (ball (zs j) (epsJ (n j))) ≤ ENNReal.ofReal (D.1 (0, u)) := by
    intro j u hu
    rw [setDist_eq_iInf_ofReal]
    exact iInf₂_le_of_le 0 (mem_singleton 0) (iInf₂_le_of_le u hu le_rfl)
  have hfin : ∀ j, Blueprint.setDist D {0} (ball (zs j) (epsJ (n j))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle j _ (hmem j))
  -- lower bound
  have hlow : ∀ j, s ≤ D.1 (0, zs j) := by
    intro j
    refine le_trans (hG j).1 ?_
    exact ENNReal.toReal_le_of_le_ofReal (contMetric_nonneg _ _ _) (hle j _ (hmem j))
  -- upper bound: nearby points
  have hup : ∀ j, ∃ u ∈ ball (zs j) (epsJ (n j)), D.1 (0, u) ≤ s + epsJ (n j) ^ β + 1 / ((j : ℝ) + 1) := by
    intro j
    have h1 : Blueprint.setDist D {0} (ball (zs j) (epsJ (n j))) ≤ ENNReal.ofReal (s + epsJ (n j) ^ β) :=
      (ENNReal.le_ofReal_iff_toReal_le (hfin j) (by
        have := epsJ_rpow_pos β (n j); linarith)).2 (hG j).2
    have hp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h2 : Blueprint.setDist D {0} (ball (zs j) (epsJ (n j))) <
        ENNReal.ofReal (s + epsJ (n j) ^ β + 1 / ((j : ℝ) + 1)) := by
      refine lt_of_le_of_lt h1 ?_
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ?_).2 (by linarith)
      have := epsJ_rpow_pos β (n j)
      linarith
    rw [setDist_eq_iInf_ofReal] at h2
    simp only [iInf_lt_iff] at h2
    obtain ⟨a, ha, b, hb, hab⟩ := h2
    have ha0 : a = 0 := mem_singleton_iff.1 ha
    subst ha0
    refine ⟨b, hb, ?_⟩
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (contMetric_nonneg _ _ _)).1 hab
    linarith
  choose u hu hDu using hup
  have hεn : Tendsto (fun j => epsJ (n j)) atTop (𝓝 0) := tendsto_epsJ.comp hn
  have huw : Tendsto u atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_)
      (by simpa using hεn.add (tendsto_iff_dist_tendsto_zero.1 hz))
    have := dist_triangle (u j) (zs j) w
    have h2 : dist (u j) (zs j) < epsJ (n j) := hu j
    linarith
  have h1 : Tendsto (fun j => D.1 (0, zs j)) atTop (𝓝 (D.1 (0, w))) := (hcont.tendsto w).comp hz
  have h2 : Tendsto (fun j => D.1 (0, u j)) atTop (𝓝 (D.1 (0, w))) := (hcont.tendsto w).comp huw
  have h3 : Tendsto (fun j : ℕ => s + epsJ (n j) ^ β + 1 / ((j : ℝ) + 1)) atTop (𝓝 (s + 0 + 0)) :=
    ((tendsto_const_nhds.add (tendsto_epsJ_rpow hβ hn)).add tendsto_one_div_add_atTop_nhds_zero_nat)
  refine le_antisymm ?_ (ge_of_tendsto h1 (Eventually.of_forall hlow))
  have := le_of_tendsto_of_tendsto h2 h3 (Eventually.of_forall hDu)
  simpa using this

/-- every perfect point has `D(0, w) = s` (for any family of events whose points satisfy the `G_{z,n}` bound) -/
theorem perfect_dist_zero {Ω : Type*} (D : ContMetric) {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β)
    (Z : ℕ → Finset ℂ) (G : ℕ → ℂ → Set Ω) (ω : Ω)
    (hG : ∀ n, ∀ z ∈ Z n, ω ∈ G n z →
      (Blueprint.setDist D {0} (ball z (epsJ n))).toReal ∈ Icc s (s + epsJ n ^ β))
    {w : ℂ} (hw : w ∈ perfectSet Z G ω) : D.1 (0, w) = s := by
  rw [perfectSet_eq_seq] at hw
  obtain ⟨n, z, hn, hz, hlim⟩ := hw
  exact dist_zero_eq_of_seq D hs hβ hn.tendsto_atTop hlim fun j => hG _ _ (hz j).1 (hz j).2

end LQGBallBdyDim
