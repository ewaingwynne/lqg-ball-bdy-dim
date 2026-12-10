import LQGBallBdyDim.Internal.Sec4.ScalesAsymp
import LQGBallBdyDim.Internal.Sec5.Prop51

/-!
# Lemma 5.18, third part: from scale bounds to the metric thick-point limit

Gwynne, arXiv:1909.08588, Lemma 5.18 (`source/paper.txt` L2865-L2880), audit S3-21.

`tendsto_of_scale_bounds` is purely real-variable: if for every `δ > 0` and all large `m` and `r ∈ [ε_{m+1}, ε_m]`
one has `ε_{m+2}^{a+δ} ≤ S r ≤ 4 ε_{m-1}^{a-δ}`, then `log (S r) / log r → a` as `r → 0+`.  The proof uses only
`L_{j+1} ≤ (1+δ) L_j` eventually (`logGap` is `o(L)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace LQGBallBdyDim

theorem tendsto_Lscale : Tendsto Lscale atTop atTop := by
  have h19 : 0 < Real.log 19 := Real.log_pos (by norm_num)
  refine tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const h19)
  have := Lscale_mono_add 0 i
  simp only [zero_add] at this
  linarith [Lscale_pos 0]

/-- `r` lies in some scale interval `[ε_{m+1}, ε_m]` with `m ≥ j` -/
theorem exists_scale_interval {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : r < epsJ j) :
    ∃ m ≥ j, epsJ (m + 1) ≤ r ∧ r ≤ epsJ m := by
  have hex : ∃ k, epsJ k ≤ r := by
    obtain ⟨k, hk⟩ := (tendsto_epsJ.eventually (gt_mem_nhds hr)).exists
    exact ⟨k, hk.le⟩
  classical
  set k := Nat.find hex with hk
  have hk1 : epsJ k ≤ r := Nat.find_spec hex
  have hkj : j < k := by
    by_contra hcon
    have : epsJ k ≥ epsJ j := epsJ_strictAnti.antitone (not_lt.1 hcon)
    linarith
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · rw [Nat.sub_add_cancel (by omega)]; exact hk1
  · have := Nat.find_min hex (show k - 1 < k by omega)
    exact (not_le.1 this).le

theorem tendsto_of_scale_bounds (S : ℝ → ℝ) {a : ℝ} (ha : 0 < a)
    (Hb : ∀ δ > 0, ∃ m0 : ℕ, ∀ m ≥ m0, ∀ r ∈ Icc (epsJ (m + 1)) (epsJ m),
      epsJ (m + 2) ^ (a + δ) ≤ S r ∧ S r ≤ 4 * epsJ (m - 1) ^ (a - δ)) :
    Tendsto (fun r => Real.log (S r) / Real.log r) (𝓝[>] 0) (𝓝 a) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hg1 : Tendsto (fun t : ℝ => (a + t) * (1 + t) ^ 2) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun t : ℝ => (a + t) * (1 + t) ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hg2 : Tendsto (fun t : ℝ => (a - t) / (1 + t) ^ 2) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun t : ℝ => (a - t) / (1 + t) ^ 2) (𝓝 0) (𝓝 ((a - 0) / (1 + 0) ^ 2)) :=
      ((continuous_const.sub continuous_id).tendsto 0).div
        (((continuous_const.add continuous_id).pow 2).tendsto 0) (by norm_num)
    simpa using this.mono_left nhdsWithin_le_nhds
  have e1 := hg1.eventually (gt_mem_nhds (show a < a + η by linarith))
  have e2 := hg2.eventually (lt_mem_nhds (show a - η / 2 < a by linarith))
  have e3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min 1 a :=
    (gt_mem_nhds (lt_min one_pos ha)).filter_mono nhdsWithin_le_nhds
  have e4 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have ht1' : t < 1 := lt_of_lt_of_le ht3 (min_le_left _ _)
  have hta : t < a := lt_of_lt_of_le ht3 (min_le_right _ _)
  obtain ⟨m0, hm0⟩ := Hb t ht4
  obtain ⟨M1, hM1⟩ := isLittleL_logGap_succ t ht4
  obtain ⟨M2, hM2⟩ := (tendsto_Lscale.eventually_gt_atTop (2 * Real.log 4 / η)).exists_forall_of_atTop
  set K := max (max m0 M1) M2 with hK
  refine ⟨epsJ (K + 1), epsJ_pos _, fun r hr0 hrd => ?_⟩
  have hr : 0 < r := hr0
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hrd
  obtain ⟨m, hmJ, hm1, hm2⟩ := exists_scale_interval hr hrd
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have hiK : K ≤ i := by omega
  have hi0 : m0 ≤ i + 1 := by have : m0 ≤ K := (le_max_left _ _).trans (le_max_left _ _); omega
  have hiM1 : M1 ≤ i := by have : M1 ≤ K := (le_max_right _ _).trans (le_max_left _ _); omega
  have hiM2 : M2 ≤ i := by have : M2 ≤ K := le_max_right _ _; omega
  obtain ⟨hlow, hup⟩ := hm0 (i + 1) hi0 r ⟨hm1, hm2⟩
  have hratio : ∀ j, M1 ≤ j → Lscale (j + 1) ≤ (1 + t) * Lscale j := by
    intro j hj
    have := hM1 j hj
    rw [Lscale_succ]
    have := (abs_le.1 this).2
    linarith
  have r0 := hratio i hiM1
  have r1 := hratio (i + 1) (by omega)
  have r2 := hratio (i + 2) (by omega)
  have p0 := Lscale_pos i
  have p1 := Lscale_pos (i + 1)
  have p2 := Lscale_pos (i + 2)
  have p3 := Lscale_pos (i + 3)
  have m01 : Lscale i ≤ Lscale (i + 1) := by have := Lscale_succ_ge i; have : 0 < Real.log 19 := Real.log_pos (by norm_num); linarith
  -- Λ bounds
  have hΛ1 : Lscale (i + 1) ≤ -Real.log r := by
    rw [Lscale_eq]; have := Real.log_le_log hr hm2; linarith
  have hΛ2 : -Real.log r ≤ Lscale (i + 2) := by
    rw [Lscale_eq]; have := Real.log_le_log (epsJ_pos _) hm1; linarith
  have hΛ : 0 < -Real.log r := by linarith
  have hSpos : 0 < S r := lt_of_lt_of_le (Real.rpow_pos_of_pos (epsJ_pos _) _) hlow
  have hlogl : Real.log (S r) ≥ -(a + t) * Lscale (i + 3) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (epsJ_pos _) _) hlow
    rw [Real.log_rpow (epsJ_pos _)] at this
    have e : Lscale (i + 3) = -Real.log (epsJ (i + 1 + 2)) := Lscale_eq _
    nlinarith
  have hlogu : Real.log (S r) ≤ Real.log 4 - (a - t) * Lscale i := by
    have := Real.log_le_log hSpos hup
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (epsJ_pos _) _).ne',
      Real.log_rpow (epsJ_pos _)] at this
    have e : Lscale i = -Real.log (epsJ (i + 1 - 1)) := by simpa using Lscale_eq i
    nlinarith
  have hf : Real.log (S r) / Real.log r = (-Real.log (S r)) / (-Real.log r) := by
    rw [neg_div_neg_eq]
  rw [Real.dist_eq, hf, abs_lt]
  set Λ := -Real.log r with hΛdef
  have hl3 : Lscale (i + 3) ≤ (1 + t) ^ 2 * Lscale (i + 1) := by
    have : Lscale (i + 3) ≤ (1 + t) * Lscale (i + 2) := r2
    nlinarith
  have hl2 : Lscale (i + 2) ≤ (1 + t) ^ 2 * Lscale i := by nlinarith
  constructor
  · -- lower bound
    have h1 : (a - t) * Lscale i / Λ ≥ (a - t) / (1 + t) ^ 2 := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) hΛ]
      nlinarith [mul_pos (sub_pos.2 hta) p0]
    have h2 : Real.log 4 / Λ ≤ η / 2 := by
      have := hM2 i hiM2
      have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      rw [div_le_iff₀ hΛ]
      have : 2 * Real.log 4 / η < Lscale i := this
      rw [div_lt_iff₀ hη] at this
      nlinarith
    have h3 : (-Real.log (S r)) / Λ ≥ ((a - t) * Lscale i - Real.log 4) / Λ :=
      div_le_div_of_nonneg_right (by linarith) hΛ.le
    rw [sub_div] at h3
    linarith
  · have h1 : (-Real.log (S r)) / Λ ≤ (a + t) * (1 + t) ^ 2 := by
      rw [div_le_iff₀ hΛ]
      have : -Real.log (S r) ≤ (a + t) * Lscale (i + 3) := by linarith
      have h5 : (a + t) * Lscale (i + 3) ≤ (a + t) * ((1 + t) ^ 2 * Lscale (i + 1)) :=
        mul_le_mul_of_nonneg_left hl3 (by linarith)
      have h6 : (a + t) * (1 + t) ^ 2 * Lscale (i + 1) ≤ (a + t) * (1 + t) ^ 2 * Λ :=
        mul_le_mul_of_nonneg_left hΛ1 (by positivity)
      linarith
    linarith

end LQGBallBdyDim
