import LQGBallBdyDim.Internal.Sec4.ScalesAsymp

/-!
# §5.2: the `o_m(1)` bookkeeping of Lemma 5.11

Gwynne, arXiv:1909.08588, proof of Lemma 5.11 (`source/paper.txt` L2740-L2805), audit S3-11.

The factors `ε_{m+2}^{-ξ(Q-α)-ξχ(m+2)}` of Lemma 5.14 (centred at `w` at scale `m+2`) must be compared with
`ε_m^{-ξ(Q-α)-ζ}`; the ratio is bounded because `L_{m+2} - L_m = o(L_m)` and `χ(m) → 0`
(`exists_bound_asymp`).  `exists_bound_of_eventually` turns an eventual bound into a bound for all `m`
(finitely many exceptional `m`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace LQGBallBdyDim

theorem exists_bound_of_eventually (r : ℕ → ℝ) (hr : ∀ m, 0 < r m) (M : ℕ) (h : ∀ m ≥ M, r m ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m, r m ≤ C := by
  refine ⟨1 + ∑ m ∈ Finset.range M, r m, ?_, fun m => ?_⟩
  · have : 0 ≤ ∑ m ∈ Finset.range M, r m := Finset.sum_nonneg fun m _ => (hr m).le
    linarith
  · have hs : 0 ≤ ∑ m ∈ Finset.range M, r m := Finset.sum_nonneg fun m _ => (hr m).le
    by_cases hm : M ≤ m
    · linarith [h m hm]
    · have : r m ≤ ∑ m ∈ Finset.range M, r m :=
        Finset.single_le_sum (f := r) (fun m _ => (hr m).le) (Finset.mem_range.2 (lt_of_not_ge hm))
      linarith

theorem isLittleL_Lscale_add_two : IsLittleL fun i : ℕ => Lscale (i + 2) - Lscale i := by
  have h1 := isLittleL_logGap_succ
  have h2 := h1.shift
  have := h1.add h2
  refine (IsLittleL.of_abs_le this ⟨0, fun i _ => ?_⟩)
  have e : Lscale (i + 2) - Lscale i = logGap (i + 1) + logGap (i + 1 + 1) := by
    rw [Lscale_succ (i + 1), Lscale_succ i]; ring
  rw [e]

theorem exists_bound_asymp {ξ q cc t : ℝ} (hξ : 0 < ξ) (hcc : 0 < cc) (ht : 0 < t) {χ : ℕ → ℝ}
    (hχ : Tendsto χ atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      cc * Real.exp (q * (Lscale (m + 2) - Lscale m) + ξ * χ (m + 2) * Lscale (m + 2) - t * Lscale m) ≤ C := by
  set D : ℝ := |q| + 2 * ξ + 1 with hD
  have hD0 : 0 < D := by positivity
  set δ : ℝ := min 1 (t / (2 * D)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : δ * D ≤ t / 2 := by
    have := min_le_right 1 (t / (2 * D))
    calc δ * D ≤ t / (2 * D) * D := by gcongr
      _ = t / 2 := by field_simp
  obtain ⟨M1, hM1⟩ := isLittleL_Lscale_add_two δ hδ0
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.1 hχ) δ hδ0
  obtain ⟨M3, hM3⟩ : ∃ M3 : ℕ, ∀ i ≥ M3, Real.log cc ≤ t / 2 * Lscale i := by
    have hl : 0 < Real.log 19 := Real.log_pos (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log cc / (t / 2 * Real.log 19))
    refine ⟨N, fun i hi => ?_⟩
    have h1 := Lscale_mono_add 0 i
    have h2 : (N : ℝ) ≤ i := by exact_mod_cast hi
    have h3 : Real.log cc < N * (t / 2 * Real.log 19) := by
      rw [div_lt_iff₀ (by positivity)] at hN; exact hN
    have h4 : (N : ℝ) * (t / 2 * Real.log 19) ≤ i * (t / 2 * Real.log 19) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h6 : 0 < Lscale 0 := Lscale_pos 0
    rw [zero_add] at h1
    have h7 : (i : ℝ) * Real.log 19 ≤ Lscale i := by linarith
    have h8 : t / 2 * ((i : ℝ) * Real.log 19) ≤ t / 2 * Lscale i :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    nlinarith
  have hev : ∀ m ≥ max M1 (max M2 M3),
      cc * Real.exp (q * (Lscale (m + 2) - Lscale m) + ξ * χ (m + 2) * Lscale (m + 2) - t * Lscale m) ≤ 1 := by
    intro m hm
    have hm1 : M1 ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : M2 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm3 : M3 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hg := hM1 m hm1
    have hχm := hM2 (m + 2) (by omega)
    rw [Real.dist_eq, sub_zero] at hχm
    set a := Lscale m with ha
    set b := Lscale (m + 2) with hb
    have ha0 : 0 < a := Lscale_pos m
    have hb0 : 0 < b := Lscale_pos (m + 2)
    have hgb : |b - a| ≤ δ * a := hg
    have hb2 : b ≤ 2 * a := by
      have := (abs_le.1 hgb).2
      nlinarith
    have t1 : q * (b - a) ≤ |q| * (δ * a) := by
      calc q * (b - a) ≤ |q * (b - a)| := le_abs_self _
        _ = |q| * |b - a| := abs_mul _ _
        _ ≤ |q| * (δ * a) := mul_le_mul_of_nonneg_left hgb (abs_nonneg _)
    have t2 : ξ * χ (m + 2) * b ≤ ξ * (δ * (2 * a)) := by
      calc ξ * χ (m + 2) * b ≤ |ξ * χ (m + 2) * b| := le_abs_self _
        _ = ξ * |χ (m + 2)| * b := by
          rw [abs_mul, abs_mul, abs_of_pos hξ, abs_of_pos hb0]
        _ ≤ ξ * δ * (2 * a) := by
          have : |χ (m + 2)| ≤ δ := hχm.le
          gcongr
        _ = ξ * (δ * (2 * a)) := by ring
    have hE : q * (b - a) + ξ * χ (m + 2) * b - t * a ≤ -(t / 2 * a) := by
      have : (|q| + 2 * ξ) * δ * a ≤ t / 2 * a := by
        have : (|q| + 2 * ξ) * δ ≤ t / 2 := by nlinarith [abs_nonneg q, hδD, hD, hδ0]
        exact mul_le_mul_of_nonneg_right this ha0.le
      nlinarith
    have hcc' := hM3 m hm3
    calc cc * Real.exp (q * (b - a) + ξ * χ (m + 2) * b - t * a)
        ≤ cc * Real.exp (-(t / 2 * a)) := by gcongr
      _ = Real.exp (Real.log cc - t / 2 * a) := by
          rw [Real.exp_sub, Real.exp_log hcc, Real.exp_neg]; field_simp
      _ ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.2 (by linarith)
  exact exists_bound_of_eventually _ (fun m => by positivity) _ hev

end LQGBallBdyDim
