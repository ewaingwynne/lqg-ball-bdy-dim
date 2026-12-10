import LQGBallBdyDim.Internal.Sec5.Final.Lemma518Scale
import LQGBallBdyDim.Internal.Sec5.Final.Lemma518Geom
import LQGBallBdyDim.Internal.Sec5.Final.Lemma518Thick
import LQGBallBdyDim.Frozen.Defs.MetricThickPts

/-!
# Lemma 5.18, third part: perfect points are metric thick

Gwynne, arXiv:1909.08588, Lemma 5.18 (`source/paper.txt` L2865-L2880), audit S3-21.

`metric_thick_of_perfect` is deterministic: given the Lemma 4.15 bounds on `sup_{A_{ε_N, ε_m}(z)} D_h` for all
lattice points `z` with `ω ∈ G n z`, `N ≤ n` and `m` large, every perfect point `w` is in
`metricThickPts γ D (α)` with exponent `a = ξ (Q - α)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem epsJ_le_one (j : ℕ) : epsJ j ≤ 1 := by
  have := epsJ_strictAnti.antitone (Nat.zero_le j)
  rw [epsJ_zero] at this; linarith

theorem metric_thick_of_perfect {Ω : Type*} (D : ContMetric) {Z : ℕ → Finset ℂ} {G : ℕ → ℂ → Set Ω} {ω : Ω}
    {w : ℂ} (hw : w ∈ perfectSet Z G ω) {a : ℝ} (ha : 0 < a)
    (hann : ∀ k : ℕ, ∃ M : ℕ, ∀ n, ∀ z ∈ Z n, ω ∈ G n z → ∀ N m, N ≤ n → M ≤ m → m < N →
      ENNReal.ofReal (epsJ m ^ (a + 1 / ((k : ℝ) + 1))) ≤ annSup D z N m ∧
        annSup D z N m ≤ ENNReal.ofReal (epsJ m ^ (a - 1 / ((k : ℝ) + 1)))) :
    Tendsto (fun r : ℝ => Real.log (supDistBall D w r) / Real.log r) (𝓝[>] 0) (𝓝 a) := by
  refine tendsto_of_scale_bounds _ ha fun δ hδ => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM⟩ := hann k
  set δ' : ℝ := 1 / ((k : ℝ) + 1) with hδ'
  have hδ'δ : δ' ≤ δ := hk.le
  have hδ'0 : 0 < δ' := by positivity
  refine ⟨M + 1, fun m hm r hr => ?_⟩
  obtain ⟨hr1, hr2⟩ := hr
  have hσ0 : 0 < epsJ (m - 1) ^ (a - δ') := Real.rpow_pos_of_pos (epsJ_pos _) _
  -- smallness of D(w, ·) near w
  have hcont : Continuous fun u : ℂ => D.1 (w, u) :=
    D.1.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨ρ, hρ, hρD⟩ := Metric.continuous_iff.1 hcont w _ hσ0
  have hρD' : ∀ u ∈ ball w ρ, D.1 (w, u) ≤ epsJ (m - 1) ^ (a - δ') := by
    intro u hu
    have := hρD u hu
    rw [Real.dist_eq, D.2.self_eq_zero w] at this
    have := (abs_lt.1 this).2
    linarith
  obtain ⟨N₀, hN₀⟩ := (tendsto_epsJ.eventually (gt_mem_nhds (show (0 : ℝ) < ρ / 3 by positivity))).exists_forall_of_atTop
  set N := max (m + 3) N₀ with hN
  have hN1 : m + 3 ≤ N := le_max_left _ _
  have hN2 : epsJ N < ρ / 3 := hN₀ N (le_max_right _ _)
  obtain ⟨n, hn, z, hz, hzd⟩ := perfect_approx hw N (show 0 < epsJ N / 2 by have := epsJ_pos N; positivity)
  have hz' : ‖z - w‖ ≤ epsJ N / 2 := by rw [← dist_eq_norm]; exact hzd.le
  have hMm : M ≤ m - 1 := by omega
  obtain ⟨hl1, -⟩ := hM n z hz.1 hz.2 N (m + 2) hn (by omega) (by omega)
  obtain ⟨-, hu2⟩ := hM n z hz.1 hz.2 N (m - 1) hn hMm (by omega)
  have key := supDist_bounds D (a := a) (δ := δ') (σ := epsJ (m - 1) ^ (a - δ')) (m := m) (N := N)
    (by omega) (by omega) hz' (fun u hu => hρD' u (by
      refine ball_subset_ball ?_ hu; linarith)) le_rfl hl1 hu2 hr1 hr2
  have e1 : 0 < epsJ (m + 2) := epsJ_pos _
  have e2 : 0 < epsJ (m - 1) := epsJ_pos _
  constructor
  · refine le_trans ?_ key.1
    exact Real.rpow_le_rpow_of_exponent_ge e1 (epsJ_le_one _) (by linarith)
  · refine key.2.trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge e2 (epsJ_le_one _) (show a - δ ≤ a - δ' by linarith)
    linarith

end LQGBallBdyDim
