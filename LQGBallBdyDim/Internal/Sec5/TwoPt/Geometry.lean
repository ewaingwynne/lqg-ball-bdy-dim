import LQGBallBdyDim.Internal.Sec5.TwoPt.Locality
import LQGBallBdyDim.Internal.Sec5.Lemma55

/-!
# §5.2: geometry of the two-bump shift `ψ_x = x₁ φ_{z,1} + x₂ φ_{w,m+2}`

Gwynne, arXiv:1909.08588, proof of Lemma 5.13 (`source/paper.txt` L2640-L2700), audit S3-11, S3-12.

For `2 ≤ m` and `|z - w| ≤ ε_m` the two bumps have disjoint supports; `φ_{z,1}` vanishes on `B_{3ε_1/2}(z) ∋ w`'s
neighbourhood `B_{7ε_{m+2}/2}(w)`, and `ψ_x` vanishes on the four annuli (and centring circles) of the events
`E^{m-1}_3(z), E^{m-1}_3(w), E^n_{m+3}(z), E^n_{m+3}(w)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- the two-parameter shift `x₁ φ_{z,1} + x₂ φ_{w,m+2}` -/
def psi2 (z w : ℂ) (m : ℕ) (x : ℝ × ℝ) : TestC := x.1 • phiZJ z 1 + x.2 • phiZJ w (m + 2)

theorem testCont_psi2 (z w : ℂ) (m : ℕ) (x : ℝ × ℝ) (u : ℂ) :
    testCont (psi2 z w m x) u = x.1 * phiZJ z 1 u + x.2 * phiZJ w (m + 2) u := rfl

theorem testCont_psi2_eq (z w : ℂ) (m : ℕ) (x : ℝ × ℝ) :
    testCont (psi2 z w m x) = x.1 • testCont (phiZJ z 1) + x.2 • testCont (phiZJ w (m + 2)) := by
  ext u; rfl

theorem measurable_testCont_psi2 (z w : ℂ) (m : ℕ) : Measurable fun x : ℝ × ℝ => testCont (psi2 z w m x) := by
  simp_rw [testCont_psi2_eq]
  exact (by fun_prop : Continuous fun x : ℝ × ℝ =>
    x.1 • testCont (phiZJ z 1) + x.2 • testCont (phiZJ w (m + 2))).measurable

section Eps

variable {z w : ℂ} {m : ℕ}

theorem eps_facts (hm : 2 ≤ m) :
    19 * epsJ (m + 2) ≤ epsJ (m + 1) ∧ 19 * epsJ (m + 1) ≤ epsJ m ∧ 19 * epsJ m ≤ epsJ (m - 1) ∧
      19 * epsJ 2 ≤ epsJ 1 ∧ epsJ m ≤ epsJ 2 ∧ 0 < epsJ (m + 2) ∧ 0 < epsJ (m + 1) ∧ 0 < epsJ m ∧
      0 < epsJ 2 ∧ 0 < epsJ 1 ∧ epsJ (m + 2) ≤ epsJ (m + 1) ∧ epsJ (m + 1) ≤ epsJ m ∧ epsJ 1 ≤ 1 / 57 := by
  refine ⟨epsJ_succ_mul_le _, epsJ_succ_mul_le _, ?_, epsJ_succ_mul_le 1, epsJ_strictAnti.antitone hm,
    epsJ_pos _, epsJ_pos _, epsJ_pos _, epsJ_pos _, epsJ_pos _, (epsJ_succ_lt _).le, (epsJ_succ_lt _).le,
    epsJ_one_le⟩
  have := epsJ_succ_mul_le (m - 1)
  rwa [show m - 1 + 1 = m by omega] at this

theorem phiZ1_zero_of_near (hm : 2 ≤ m) (hd : ‖z - w‖ ≤ epsJ m) {u : ℂ} (hu : ‖u - w‖ ≤ 7 * epsJ (m + 2) / 2) :
    phiZJ z 1 u = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, p1, p2, p3, p4, p5, e6, e7, e8⟩ := eps_facts hm
  apply phiZJ_eq_zero_of_le
  have : ‖u - z‖ ≤ ‖u - w‖ + ‖z - w‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub u w z
    rw [norm_sub_rev w z] at this
    exact this
  linarith

theorem phiZ1_zero_of_le {u : ℂ} (hm : 2 ≤ m) (hu : ‖u - z‖ ≤ 2 * epsJ 2) : phiZJ z 1 u = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, p1, p2, p3, p4, p5, e6, e7, e8⟩ := eps_facts hm
  exact phiZJ_eq_zero_of_le (by linarith)

theorem phiW_zero_of_far {u : ℂ} (hu : 7 * epsJ (m + 2) / 2 ≤ ‖u - w‖) :
    phiZJ w (m + 2) u = 0 := phiZJ_eq_zero_of_ge hu

theorem phiW_zero_of_le {u : ℂ} (hu : ‖u - w‖ ≤ epsJ (m + 2)) : phiZJ w (m + 2) u = 0 := by
  have := epsJ_pos (m + 2)
  exact phiZJ_eq_zero_of_le (by linarith)

/-- the two bumps have disjoint supports: `|ψ_x| ≤ 1` for `x ∈ [0,1]²` -/
theorem abs_psi2_le (hm : 2 ≤ m) (hd : ‖z - w‖ ≤ epsJ m) {x : ℝ × ℝ} (hx1 : x.1 ∈ Icc (0 : ℝ) 1)
    (hx2 : x.2 ∈ Icc (0 : ℝ) 1) (u : ℂ) : |testCont (psi2 z w m x) u| ≤ 1 := by
  rw [testCont_psi2]
  have a0 := phiZJ_nonneg z 1 u
  have a1 := phiZJ_le_one z 1 u
  have b0 := phiZJ_nonneg w (m + 2) u
  have b1 := phiZJ_le_one w (m + 2) u
  by_cases hn : ‖u - w‖ ≤ 7 * epsJ (m + 2) / 2
  · rw [phiZ1_zero_of_near hm hd hn, mul_zero, zero_add]
    rw [abs_le]; constructor <;> nlinarith [hx2.1, hx2.2]
  · have hn := not_le.1 hn
    rw [phiW_zero_of_far hn.le, mul_zero, add_zero]
    rw [abs_le]; constructor <;> nlinarith [hx1.1, hx1.2]

theorem psi2_vanish_unit (hz : ‖z‖ < 1 / 3) (hw : ‖w‖ < 1 / 3) (x : ℝ × ℝ) :
    Real.circleAverage (testCont (psi2 z w m x)) 0 1 = 0 := by
  refine circleAverage_testCont_eq_zero_of_sphere fun u hu => ?_
  have hu1 : ‖u‖ = 1 := by simpa using hu
  show testCont (psi2 z w m x) u = 0
  have h1 : 1 - ‖z‖ ≤ ‖u - z‖ := by
    have := norm_sub_norm_le u z; linarith
  have h2 : 1 - ‖w‖ ≤ ‖u - w‖ := by
    have := norm_sub_norm_le u w; linarith
  have e1 := epsJ_one_le
  have e2 : epsJ (m + 2) ≤ epsJ 1 := epsJ_strictAnti.antitone (by omega)
  rw [testCont_psi2, phiZJ_eq_zero_of_ge (z := z) (j := 1) (by linarith),
    phiZJ_eq_zero_of_ge (z := w) (j := m + 2) (by linarith), mul_zero, mul_zero, add_zero]

/-! ### vanishing on the four event annuli (and their centring circles) -/

theorem psi2_vanish_z_inner (hm : 2 ≤ m) (hd1 : epsJ (m + 1) ≤ ‖z - w‖) (x : ℝ × ℝ)
    {u : ℂ} (hu : ‖u - z‖ ≤ epsJ (m + 2)) : testCont (psi2 z w m x) u = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, p1, p2, p3, p4, p5, e6, e7, e8⟩ := eps_facts hm
  rw [testCont_psi2, phiZ1_zero_of_le hm (by linarith), mul_zero, zero_add,
    phiW_zero_of_far (by
      have : ‖z - w‖ ≤ ‖u - w‖ + ‖u - z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub z u w
        rw [norm_sub_rev z u] at this; linarith
      linarith), mul_zero]

theorem psi2_vanish_w_inner (hm : 2 ≤ m) (hd2 : ‖z - w‖ ≤ epsJ m) (x : ℝ × ℝ)
    {u : ℂ} (hu : ‖u - w‖ ≤ epsJ (m + 2)) : testCont (psi2 z w m x) u = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, p1, p2, p3, p4, p5, e6, e7, e8⟩ := eps_facts hm
  rw [testCont_psi2, phiZ1_zero_of_near hm hd2 (by linarith), mul_zero, zero_add, phiW_zero_of_le hu, mul_zero]

theorem psi2_vanish_z_outer (hm : 2 ≤ m) (hd2 : ‖z - w‖ ≤ epsJ m) (x : ℝ × ℝ)
    {u : ℂ} (hu1 : epsJ (m - 1) < ‖u - z‖) (hu2 : ‖u - z‖ ≤ epsJ 2) : testCont (psi2 z w m x) u = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, p1, p2, p3, p4, p5, e6, e7, e8⟩ := eps_facts hm
  rw [testCont_psi2, phiZ1_zero_of_le hm (by linarith), mul_zero, zero_add,
    phiW_zero_of_far (by
      have : ‖u - z‖ ≤ ‖u - w‖ + ‖z - w‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub u w z
        rw [norm_sub_rev w z] at this; exact this
      linarith), mul_zero]

theorem psi2_vanish_w_outer (hm : 2 ≤ m) (hd2 : ‖z - w‖ ≤ epsJ m) (x : ℝ × ℝ)
    {u : ℂ} (hu1 : epsJ (m - 1) < ‖u - w‖) (hu2 : ‖u - w‖ ≤ epsJ 2) : testCont (psi2 z w m x) u = 0 := by
  obtain ⟨e1, e2, e3, e4, e5, p1, p2, p3, p4, p5, e6, e7, e8⟩ := eps_facts hm
  have hzu : ‖u - z‖ ≤ epsJ 2 + epsJ 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub u w z
    rw [norm_sub_rev w z] at this
    linarith
  rw [testCont_psi2, phiZ1_zero_of_le hm (u := u) (by linarith), mul_zero, zero_add,
    phiW_zero_of_far (by linarith), mul_zero]

end Eps

end LQGBallBdyDim
