import LQGBallBdyDim.Internal.Sec4.Lemma415
import LQGBallBdyDim.Internal.Sec2.Lemma25Det
import LQGBallBdyDim.Internal.Sec2.OnePointEvent
import LQGBallBdyDim.Frozen.Defs.SupDistBall

/-!
# Lemma 5.18, third part: `sup_{B_r(w)} D_h` from the annulus suprema

Gwynne, arXiv:1909.08588, Lemma 5.18 (`source/paper.txt` L2865-L2880), audit S3-21.

`supDist_bounds` is deterministic.  If `z` is a lattice point near the perfect point `w`
(`|z - w| ≤ ε_N / 2`), if `D_h` has small oscillation `σ` around `w` at scale `3 ε_N`, and the annulus suprema
`sup_{A_{ε_N, ε_j}(z)} D_h` satisfy the two bounds of Lemma 4.15, then for `r ∈ [ε_{m+1}, ε_m]`
`ε_{m+2}^{a+δ} ≤ sup_{u,v ∈ B_r(w)} D_h(u,v) ≤ 4 ε_{m-1}^{a-δ}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem supDist_bounds (D : ContMetric) {w z : ℂ} {a δ σ : ℝ} {m N : ℕ} (hm : 1 ≤ m) (hN : m + 2 ≤ N)
    (hz : ‖z - w‖ ≤ epsJ N / 2) (hσ : ∀ u ∈ ball w (3 * epsJ N), D.1 (w, u) ≤ σ)
    (hσy : σ ≤ epsJ (m - 1) ^ (a - δ))
    (hlow : ENNReal.ofReal (epsJ (m + 2) ^ (a + δ)) ≤ annSup D z N (m + 2))
    (hup : annSup D z N (m - 1) ≤ ENNReal.ofReal (epsJ (m - 1) ^ (a - δ))) {r : ℝ}
    (hr1 : epsJ (m + 1) ≤ r) (hr2 : r ≤ epsJ m) :
    epsJ (m + 2) ^ (a + δ) ≤ supDistBall D w r ∧ supDistBall D w r ≤ 4 * epsJ (m - 1) ^ (a - δ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hσy hup ⊢
  have hr : 0 < r := lt_of_lt_of_le (epsJ_pos _) hr1
  have c1 := epsJ_succ_mul_le k
  have c2 : 19 * epsJ (k + 1 + 2) ≤ epsJ (k + 1 + 1) := epsJ_succ_mul_le (k + 1 + 1)
  have hNk : epsJ N ≤ epsJ (k + 1 + 2) := epsJ_strictAnti.antitone hN
  have hNk2 : epsJ (k + 1 + 2) ≤ epsJ (k + 1 + 1) := (epsJ_succ_lt (k + 1 + 1)).le
  have hNk3 : epsJ (k + 1 + 1) ≤ epsJ (k + 1) := (epsJ_succ_lt (k + 1)).le
  have hp := epsJ_pos N
  have hp3 := epsJ_pos (k + 1 + 2)
  have hp1 := epsJ_pos (k + 1 + 1)
  have hp2 := epsJ_pos (k + 1)
  have hp0 := epsJ_pos k
  have hy : 0 ≤ epsJ k ^ (a - δ) := (Real.rpow_pos_of_pos hp0 _).le
  constructor
  · -- lower bound
    by_contra hcon
    push Not at hcon
    have hx : 0 < epsJ (k + 1 + 2) ^ (a + δ) := Real.rpow_pos_of_pos hp3 _
    have h1 : ENNReal.ofReal (supDistBall D w r) < ENNReal.ofReal (epsJ (k + 1 + 2) ^ (a + δ)) :=
      (ENNReal.ofReal_lt_ofReal_iff hx).2 hcon
    have h2 := lt_of_lt_of_le h1 hlow
    unfold annSup at h2
    simp only [lt_iSup_iff] at h2
    obtain ⟨u, hu, v, hv, huv⟩ := h2
    have hball : ∀ x : ℂ, x ∈ (Blueprint.annulus z (epsJ N) (epsJ (k + 1 + 2)) : Set ℂ) → x ∈ ball w r := by
      intro x hx
      obtain ⟨_, hx2⟩ := hx
      rw [mem_ball, Complex.dist_eq]
      have : ‖x - w‖ ≤ ‖x - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub x z w
      linarith
    have := (ENNReal.ofReal_lt_ofReal_iff'.1 huv).1
    have := le_supDistBall D (hball u hu) (hball v hv)
    linarith
  · refine supDistBall_le_of_forall D hr fun u hu v hv => ?_
    set y := epsJ k ^ (a - δ) with hydef
    have hA : ∀ u' ∈ (Blueprint.annulus z (epsJ N) (epsJ k) : Set ℂ),
        ∀ v' ∈ (Blueprint.annulus z (epsJ N) (epsJ k) : Set ℂ), D.1 (u', v') ≤ y := by
      intro u' hu' v' hv'
      have : ENNReal.ofReal (D.1 (u', v')) ≤ ENNReal.ofReal y :=
        le_trans (le_iSup₂_of_le u' hu'
          (le_iSup₂ (f := fun v (_ : v ∈ (Blueprint.annulus z (epsJ N) (epsJ k) : Set ℂ)) =>
            ENNReal.ofReal (D.1 (u', v))) v' hv')) hup
      exact (ENNReal.ofReal_le_ofReal_iff hy).1 this
    have hnear : ∀ x ∈ ball w r, ‖x - z‖ < epsJ k := by
      intro x hx
      rw [mem_ball, Complex.dist_eq] at hx
      have : ‖x - z‖ ≤ ‖x - w‖ + ‖w - z‖ := norm_sub_le_norm_sub_add_norm_sub x w z
      have h5 : ‖w - z‖ = ‖z - w‖ := norm_sub_rev _ _
      linarith
    have hout : ∀ x ∈ ball w r, ¬ (epsJ N < ‖x - z‖) → D.1 (x, w) ≤ σ := by
      intro x hx hn
      push Not at hn
      rw [D.2.symm x w]
      refine hσ x ?_
      rw [mem_ball, Complex.dist_eq]
      have : ‖x - w‖ ≤ ‖x - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub x z w
      linarith
    set t : ℂ := z + ((3 / 2 * epsJ N : ℝ) : ℂ) with ht
    have htz : ‖t - z‖ = 3 / 2 * epsJ N := by
      rw [ht, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have htA : t ∈ (Blueprint.annulus z (epsJ N) (epsJ k) : Set ℂ) := by
      show epsJ N < ‖t - z‖ ∧ ‖t - z‖ < epsJ k
      rw [htz]; constructor <;> linarith
    have hwt : D.1 (w, t) ≤ σ := by
      refine hσ t ?_
      rw [mem_ball, Complex.dist_eq]
      have : ‖t - w‖ ≤ ‖t - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub t z w
      linarith
    have hwt' : D.1 (t, w) ≤ σ := by rw [D.2.symm]; exact hwt
    have hu1 := hnear u hu
    have hv1 := hnear v hv
    have T := D.2.triangle
    by_cases hua : epsJ N < ‖u - z‖ <;> by_cases hva : epsJ N < ‖v - z‖
    · have := hA u ⟨hua, hu1⟩ v ⟨hva, hv1⟩
      linarith
    · have h1 := hout v hv hva
      have h2 := hA u ⟨hua, hu1⟩ t htA
      have h3 := T u t w
      have h4 := T u w v
      have h5 : D.1 (w, v) = D.1 (v, w) := D.2.symm w v
      linarith
    · have h1 := hout u hu hua
      have h2 := hA t htA v ⟨hva, hv1⟩
      have h3 := T w t v
      have h4 := T u w v
      linarith
    · have h1 := hout u hu hua
      have h2 := hout v hv hva
      have h4 := T u w v
      have h5 : D.1 (w, v) = D.1 (v, w) := D.2.symm w v
      linarith

end LQGBallBdyDim
