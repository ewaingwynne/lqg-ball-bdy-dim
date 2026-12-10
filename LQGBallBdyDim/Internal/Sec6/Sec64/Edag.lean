import LQGBallBdyDim.Internal.Sec6.Sec64.Defs
import LQGBallBdyDim.Internal.Sec4.HarmExt
import LQGMetric.Papers.DFGPS.L2_3Tail

/-!
# §6.4.4: the event `E^†_{z,j}` of the mean-zero part (6.26)-(6.29)

Gwynne, arXiv:1909.08588, (6.26)-(6.29) (`source/paper.txt` L3640-L3680) with the audit rulings S2-F2 (AUTO-4),
S2-G9, S2-P3.

* The lateral metric `D_{h - h_{|·-z|}(z)}` is `D` applied to `addFun h F` with `F` the continuous function
  `latF hH z j ω = -H_{clamp |·-z|}(z)(ω)` built from a jointly continuous version `H` of the circle averages
  (`DFGPS.IsCircleAvgVersion`): on every annulus used below it equals `-H_{|·-z|}(z)` (Axiom III: this *is*
  the field `h - h_{|·-z|}(z)` there).  Hence `E^†` is an event of the probability space (`EdagΩ`), exactly as
  `lemma_6_3` is formulated; the σ-algebra statement (6.29) is part of the final independence assembly.
* The annuli: `dagB j k = (ε_{j-1}/3) e^{-k/2}` and `dagA j k = dagB j k / e` (`k = 0, …, dagM j - 1`): aspect
  ratio `e`, spacing `1/2` in log-scale, so consecutive annuli overlap and `dagM j = ⌈2 (T_j - log 3)⌉` of them
  cover `A_{ε_j, ε_{j-1}/3}(z)` (the paper's `M_j = ⌊log(ε_{j-1}/(3 ε_j))⌋ + 1` annuli with unspecified overlap,
  tex L3035; any deterministic cover works, the constants in Lemma 6.12 / (6.37) change only by universal factors).
* `EdagΩ`: for every annulus `k`, `sup_{u,v ∈ A^k} D_{h - h_{|·-z|}(z)}(u,v; A^k) ≤ A e^{-κ k} ε_{j-1}^{ξQ}`.
  The decay rate `κ` replaces `(ξQ - ζ)` of (6.28) (`κ = (ξQ - ζ)/2` in the spacing-`1/2` indexing);
  admissible range `ξ max(α,0)/2 < κ < ξQ/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- outer radius of the `k`-th annulus of the cover (6.26), `k = 0, 1, …`:
`max (ε_{j-1}/3 · e^{-k/2}) (e ε_j)` (the `max` makes the innermost annuli flush with `∂B_{ε_j}`) -/
def dagB (j k : ℕ) : ℝ := max (epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2))) (Real.exp 1 * epsJ j)

/-- inner radius of the `k`-th annulus (aspect ratio `e`) -/
def dagA (j k : ℕ) : ℝ := dagB j k / Real.exp 1

/-- the number of annuli of the cover -/
def dagM (j : ℕ) : ℕ := ⌈2 * (logGap j - Real.log 3)⌉₊

theorem dagB_pos (j k : ℕ) : 0 < dagB j k :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (epsJ_pos j)) (le_max_right _ _)

theorem dagA_pos (j k : ℕ) : 0 < dagA j k := by
  unfold dagA; have := dagB_pos j k; positivity

theorem dagA_eq (j k : ℕ) : dagA j k = Real.exp (-1) * dagB j k := by
  unfold dagA; rw [Real.exp_neg]; field_simp

theorem epsJ_le_dagA (j k : ℕ) : epsJ j ≤ dagA j k := by
  unfold dagA
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact le_max_right _ _

theorem exp_one_epsJ_le {j : ℕ} (hj : 1 ≤ j) : Real.exp 1 * epsJ j ≤ epsJ (j - 1) / 3 := by
  have h19 : 19 * epsJ j ≤ epsJ (j - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simpa using epsJ_succ_mul_le i
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have := epsJ_pos j
  nlinarith

theorem dagB_le {j : ℕ} (hj : 1 ≤ j) (k : ℕ) : dagB j k ≤ epsJ (j - 1) / 3 := by
  unfold dagB
  have := epsJ_pos (j - 1)
  have h1 : Real.exp (-((k : ℝ) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  refine max_le (by nlinarith) (exp_one_epsJ_le hj)

/-- `ε_j < ε_{j-1}/3 · e^{-k/2}` for `k < M_j` (since `k/2 < log(ε_{j-1}/(3 ε_j))`) -/
theorem epsJ_lt_of_lt_dagM {j k : ℕ} (hj : 1 ≤ j) (hk : k < dagM j) :
    epsJ j < epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)) := by
  have hk' : (k : ℝ) < 2 * (logGap j - Real.log 3) := (Nat.lt_ceil.1 hk)
  have hε := epsJ_pos j
  have hε' := epsJ_pos (j - 1)
  have h1 : logGap j - Real.log 3 = Real.log (epsJ (j - 1) / 3 / epsJ j) := by
    unfold logGap
    rw [Real.log_div hε'.ne' hε.ne', Real.log_div (by positivity) hε.ne',
      Real.log_div hε'.ne' (by norm_num)]
    ring
  rw [h1] at hk'
  have h2 : (k : ℝ) / 2 < Real.log (epsJ (j - 1) / 3 / epsJ j) := by linarith
  have h3 : Real.exp ((k : ℝ) / 2) < epsJ (j - 1) / 3 / epsJ j := by
    rw [← Real.exp_log (by positivity : 0 < epsJ (j - 1) / 3 / epsJ j)]
    exact Real.exp_lt_exp.2 h2
  rw [lt_div_iff₀ hε] at h3
  rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
  linarith

theorem dagB_le_exp_mul {j k : ℕ} (hj : 1 ≤ j) (hk : k < dagM j) :
    dagB j k ≤ Real.exp 1 * (epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2))) := by
  have h1 := epsJ_lt_of_lt_dagM hj hk
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hpos : 0 < epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)) :=
    mul_pos (by have := epsJ_pos (j - 1); positivity) (Real.exp_pos _)
  unfold dagB
  exact max_le (by nlinarith) (by nlinarith [Real.exp_pos 1])

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- the continuous function `-H_{|·-z|}(z)` (clamped to `[ε_j, ε_{j-1}/3]`) -/
def latF (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) (j : ℕ) (ω : Ω) : C(ℂ, ℝ) where
  toFun w := -H (clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖) z ω
  continuous_toFun := by
    have hc := hH.cont ω
    have hg : Continuous fun w : ℂ => (clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖, z) :=
      (continuous_clampR_norm z _ _).prodMk continuous_const
    refine (ContinuousOn.comp_continuous (g := fun p : ℝ × ℂ => H p.1 p.2 ω) (f := fun w : ℂ =>
      (clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖, z)) hc hg fun w => ?_).neg
    refine ⟨?_, mem_univ _⟩
    show 0 < clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖
    unfold clampR
    exact lt_of_lt_of_le (epsJ_pos j) (le_max_left _ _)

theorem latF_apply_of_mem {hH : DFGPS.IsCircleAvgVersion h P H} {z : ℂ} {j : ℕ} (hj : 1 ≤ j) {ω : Ω}
    {k : ℕ} {w : ℂ} (hw : w ∈ (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)) :
    latF hH z j ω w = -H ‖w - z‖ z ω := by
  have hw' : Real.exp (-1) * dagB j k < ‖w - z‖ ∧ ‖w - z‖ < dagB j k := hw
  rw [← dagA_eq] at hw'
  have h1 : epsJ j ≤ ‖w - z‖ := (epsJ_le_dagA j k).trans hw'.1.le
  have h2 : ‖w - z‖ ≤ epsJ (j - 1) / 3 := hw'.2.le.trans (dagB_le hj k)
  show -H (clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖) z ω = _
  have : clampR (epsJ j) (epsJ (j - 1) / 3) ‖w - z‖ = ‖w - z‖ := by
    unfold clampR; rw [min_eq_right h2, max_eq_right h1]
  rw [this]

variable (p : EvPar)

/-- `E^†_{z,j}` (6.28), as an event of the probability space: for every annulus `A^k` of the cover,
`sup_{u,v ∈ A^k} D_{h - h_{|·-z|}(z)}(u,v;A^k) ≤ A e^{-κ k} ε_{j-1}^{ξQ}`. -/
def EdagΩ (κ : ℝ) (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) (j : ℕ) : Set Ω :=
  {ω | ∀ k ∈ Finset.range (dagM j),
    Blueprint.internalDiam (p.D (addFun (h ω) (latF hH z j ω)))
      (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)
      (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ) ≤
    ENNReal.ofReal (p.A * Real.exp (-(κ * k)) * epsJ (j - 1) ^ (xiGamma p.γ * Q p.γ))}

end LQGBallBdyDim
