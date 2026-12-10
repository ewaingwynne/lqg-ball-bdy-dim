import LQGBallBdyDim.Internal.Sec6.Lemma61Bump
import LQGBallBdyDim.Internal.Sec6.Lemma63Version
import LQGMetric.Papers.GM.S5.EventDefs

/-!
# §4.1: the scales `ε_j`, the bump `φ`, and shared notation of the short-range events

Gwynne, arXiv:1909.08588, §4.1 (`source/paper.txt` L1238-L1300).

* `epsJ` : `ε₀ = 1/3`, `ε_j = 1/(100 (j+18)!)` for `j ≥ 1` (ruling AUTO-3; S2-F1: with the printed
  `1/(100 j!)` the annuli `A_{ε_j, ε_{j-1}/3}` are empty or too thin for `j ≤ 18`).
  Key facts: `ε_{j} > 0`, `ε_{j-1} ≥ 19 ε_j` (so `6 ε_j < ε_{j-1}/3`, `ε_j < ε_{j-1}/3`).
* `logGap j = log (ε_{j-1}/ε_j)` (the paper's `log(ε_{j-1}/ε_j)`), `≥ log 19` for `j ≥ 1`.
* `bumpPhi42 : TestC` is the fixed bump `φ` of (4.2): `φ = 1` on `A_{2,3}` (closed), `0` off `A_{3/2,7/2} ⊂ A_{1,4}` (stronger than (4.2): needed so that `supp φ_{z,j}` is a compact subset of the open annulus),
  `0 ≤ φ ≤ 1`; `phiZJ z j u = φ((u - z)/ε_j)` (`φ_{z,j}`).
* `ratRadii a b` / `ratPts` : rational radii / rational points.  Suprema over radii or points are
  written as countable intersections over these sets (they agree with the paper's suprema for fields
  with continuous circle averages / harmonic parts, i.e. almost surely; see the design note).
* `centerAt r z f = f - f_r(z)` (adds the constant `-circleAvg f r z`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-! ### The scales -/

/-- `ε₀ = 1/3`, `ε_j = 1/(100 (j+18)!)` for `j ≥ 1` (AUTO-3). -/
def epsJ : ℕ → ℝ
  | 0 => 1 / 3
  | j + 1 => 1 / (100 * ((j + 19).factorial : ℝ))

theorem epsJ_zero : epsJ 0 = 1 / 3 := rfl

theorem epsJ_succ (j : ℕ) : epsJ (j + 1) = 1 / (100 * ((j + 19).factorial : ℝ)) := rfl

theorem epsJ_pos (j : ℕ) : 0 < epsJ j := by
  cases j with
  | zero => norm_num [epsJ]
  | succ j => rw [epsJ_succ]; positivity

/-- the gap: `ε_j ≤ ε_{j-1}/19` for `j ≥ 1` -/
theorem epsJ_succ_mul_le (j : ℕ) : 19 * epsJ (j + 1) ≤ epsJ j := by
  cases j with
  | zero =>
    rw [epsJ_succ, epsJ_zero]
    norm_num [Nat.factorial]
  | succ j =>
    rw [epsJ_succ, epsJ_succ]
    have e : ((j + 1 + 19).factorial : ℝ) = ((j + 20 : ℕ) : ℝ) * ((j + 19).factorial : ℝ) := by
      rw [show j + 1 + 19 = (j + 19) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    rw [e]
    have hf : (0 : ℝ) < ((j + 19).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [show (19 : ℝ) * (1 / (100 * (((j + 20 : ℕ) : ℝ) * ((j + 19).factorial : ℝ)))) =
        19 / (100 * (((j + 20 : ℕ) : ℝ) * ((j + 19).factorial : ℝ))) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (19 : ℝ) ≤ ((j + 20 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith [hf]

theorem epsJ_succ_lt (j : ℕ) : epsJ (j + 1) < epsJ j := by
  have := epsJ_succ_mul_le j
  have := epsJ_pos (j + 1)
  linarith

theorem epsJ_strictAnti : StrictAnti epsJ := strictAnti_nat_of_succ_lt epsJ_succ_lt

/-- `ε_0 ≤ 1/3`, all scales are `≤ 1/3` -/
theorem epsJ_le_third (j : ℕ) : epsJ j ≤ 1 / 3 := by
  have := epsJ_strictAnti.antitone (Nat.zero_le j)
  simpa [epsJ_zero] using this

/-- `6 ε_j < ε_{j-1}/3`, i.e. the annulus `A_{ε_j, ε_{j-1}/3}` contains `B_{6ε_j}∖B_{ε_j}` -/
theorem six_epsJ_lt (j : ℕ) : 6 * epsJ (j + 1) < epsJ j / 3 := by
  have := epsJ_succ_mul_le j
  have := epsJ_pos (j + 1)
  linarith

/-- `log(ε_{j-1}/ε_j)` (`T_j` of the audit) -/
def logGap (j : ℕ) : ℝ := Real.log (epsJ (j - 1) / epsJ j)

theorem logGap_ge (j : ℕ) (hj : 1 ≤ j) : Real.log 19 ≤ logGap j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  unfold logGap
  refine Real.log_le_log (by norm_num) ?_
  rw [Nat.add_sub_cancel, le_div_iff₀ (epsJ_pos _)]
  exact epsJ_succ_mul_le i

theorem logGap_pos (j : ℕ) (hj : 1 ≤ j) : 0 < logGap j :=
  lt_of_lt_of_le (Real.log_pos (by norm_num)) (logGap_ge j hj)

/-! ### The bump function `φ` of (4.2) -/

theorem exists_bump42 :
    ∃ φ : TestC, (∀ w, 0 ≤ φ w) ∧ (∀ w, φ w ≤ 1) ∧ (∀ w : ℂ, 2 ≤ ‖w‖ → ‖w‖ ≤ 3 → φ w = 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ 3 / 2 → φ w = 0) ∧ (∀ w : ℂ, 7 / 2 ≤ ‖w‖ → φ w = 0) :=
  exists_annulus_bump (s₁ := 3 / 2) (r₁ := 2) (r₂ := 3) (s₂ := 7 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- the fixed smooth bump `φ` of (4.2) -/
def bumpPhi42 : TestC := Classical.choose exists_bump42

theorem bumpPhi42_nonneg (w : ℂ) : 0 ≤ bumpPhi42 w := (Classical.choose_spec exists_bump42).1 w
theorem bumpPhi42_le_one (w : ℂ) : bumpPhi42 w ≤ 1 := (Classical.choose_spec exists_bump42).2.1 w
theorem bumpPhi42_eq_one {w : ℂ} (h1 : 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 3) : bumpPhi42 w = 1 :=
  (Classical.choose_spec exists_bump42).2.2.1 w h1 h2
theorem bumpPhi42_eq_zero_inner {w : ℂ} (h : ‖w‖ ≤ 3 / 2) : bumpPhi42 w = 0 :=
  (Classical.choose_spec exists_bump42).2.2.2.1 w h
theorem bumpPhi42_eq_zero_outer {w : ℂ} (h : 7 / 2 ≤ ‖w‖) : bumpPhi42 w = 0 :=
  (Classical.choose_spec exists_bump42).2.2.2.2 w h

/-- `φ_{z,j}(u) = φ((u - z)/ε_j)` -/
def phiZJ (z : ℂ) (j : ℕ) : TestC := testAffinePull (epsJ j) z bumpPhi42

theorem phiZJ_apply (z : ℂ) (j : ℕ) (u : ℂ) : phiZJ z j u = bumpPhi42 ((u - z) / (epsJ j : ℂ)) :=
  testAffinePull_apply (epsJ j) z (epsJ_pos j).ne' bumpPhi42 u

theorem phiZJ_eq_one {z : ℂ} {j : ℕ} {u : ℂ} (h1 : 2 * epsJ j ≤ ‖u - z‖) (h2 : ‖u - z‖ ≤ 3 * epsJ j) :
    phiZJ z j u = 1 := by
  rw [phiZJ_apply]
  have hp := epsJ_pos j
  have hn : ‖(u - z) / (epsJ j : ℂ)‖ = ‖u - z‖ / epsJ j := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
  refine bumpPhi42_eq_one ?_ ?_ <;> rw [hn]
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith

theorem phiZJ_eq_zero_of_le {z : ℂ} {j : ℕ} {u : ℂ} (h : ‖u - z‖ ≤ 3 * epsJ j / 2) : phiZJ z j u = 0 := by
  rw [phiZJ_apply]
  have hp := epsJ_pos j
  refine bumpPhi42_eq_zero_inner ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
  linarith

theorem phiZJ_eq_zero_of_ge {z : ℂ} {j : ℕ} {u : ℂ} (h : 7 * epsJ j / 2 ≤ ‖u - z‖) : phiZJ z j u = 0 := by
  rw [phiZJ_apply]
  have hp := epsJ_pos j
  refine bumpPhi42_eq_zero_outer ?_
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, le_div_iff₀ hp]
  linarith

/-! ### Rational radii and points, centering -/

/-- rational radii in `[a, b]` -/
def ratRadii (a b : ℝ) : Set ℝ := {r | a ≤ r ∧ r ≤ b ∧ r ∈ Set.range ((↑) : ℚ → ℝ)}

theorem countable_ratRadii (a b : ℝ) : (ratRadii a b).Countable :=
  (Set.countable_range ((↑) : ℚ → ℝ)).mono fun _ hr => hr.2.2

/-- points of `ℂ` with rational coordinates -/
def ratPts : Set ℂ := {u | ∃ p q : ℚ, u = ⟨p, q⟩}

theorem countable_ratPts : ratPts.Countable := by
  have : ratPts ⊆ Set.range (fun pq : ℚ × ℚ => (⟨pq.1, pq.2⟩ : ℂ)) := by
    rintro u ⟨p, q, rfl⟩; exact ⟨(p, q), rfl⟩
  exact (Set.countable_range _).mono this

theorem dense_ratPts : Dense ratPts := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h2 : 0 < ε / 2 := by linarith
  obtain ⟨p, hp⟩ := exists_rat_btwn (show u.re - ε / 2 < u.re + ε / 2 by linarith)
  obtain ⟨q, hq⟩ := exists_rat_btwn (show u.im - ε / 2 < u.im + ε / 2 by linarith)
  refine ⟨⟨p, q⟩, ⟨p, q, rfl⟩, ?_⟩
  rw [Complex.dist_eq]
  have h1 : |u.re - (p : ℝ)| < ε / 2 := by rw [abs_lt]; constructor <;> linarith [hp.1, hp.2]
  have h3 : |u.im - (q : ℝ)| < ε / 2 := by rw [abs_lt]; constructor <;> linarith [hq.1, hq.2]
  calc ‖u - ⟨p, q⟩‖ ≤ |(u - ⟨p, q⟩).re| + |(u - ⟨p, q⟩).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |u.re - p| + |u.im - q| := by simp
    _ < ε := by linarith

/-- `f - f_r(z)` -/
def centerAt (r : ℝ) (z : ℂ) (f : DistC) : DistC := addConst f (-circleAvg f r z)

theorem centerAt_apply (r : ℝ) (z : ℂ) (f : DistC) (φ : TestC) :
    centerAt r z f φ = f φ + (-circleAvg f r z) * ∫ x, φ x := by
  show (f + ofCont (ContinuousMap.const ℂ (-circleAvg f r z))) φ = _
  rw [add_apply, show (ofCont (ContinuousMap.const ℂ (-circleAvg f r z))) φ =
    _ from ofCont_apply _ φ]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

theorem measurable_centerAt (r : ℝ) (z : ℂ) : Measurable (centerAt r z) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp_rw [centerAt_apply]
  exact ((measurable_distOn_apply φ)).add ((measurable_circleAvg_left r z).neg.mul_const _)

end LQGBallBdyDim
