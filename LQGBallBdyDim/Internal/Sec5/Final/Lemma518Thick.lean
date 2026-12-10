import LQGBallBdyDim.Internal.Sec5.Final.Lemma518Ball
import LQGBallBdyDim.Internal.Sec4.AeLemmas
import LQGMetricKPZ.Internal.CircleAvg.Modulus

/-!
# Lemma 5.18, second part: the perfect points are `α`-thick

Gwynne, arXiv:1909.08588, Lemma 5.18 (`source/paper.txt` L2865-L2880), audit S3-19/S3-20.

(5.48) as printed is false (S3-19); it is repaired as follows.  For `w` a perfect point and `r` small, choose
`n` large and a lattice point `z` of `Z'_n` with `|z - w| < r^6`; then `|H_r(w) - H_r(z)| ≤ C r`
(the Hölder modulus `circleAvg_modulus_ae` of the continuous version `H`, exponent `1/4`), while
`|H_r(z) - α log r⁻¹| ≤ χ(r) log r⁻¹` by Lemma 4.14 for `r ∈ [ε_n, ε_0]`.
`thick_of_perfect` is the deterministic statement; `ae_H_eq_circleAvg` identifies `H` with the circle average
at all radii simultaneously (almost surely, at a fixed centre).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology

namespace LQGBallBdyDim

theorem perfect_approx {Ω : Type*} {Z : ℕ → Finset ℂ} {G : ℕ → ℂ → Set Ω} {ω : Ω} {w : ℂ}
    (hw : w ∈ perfectSet Z G ω) (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n ≥ N, ∃ z ∈ goodPts Z G n ω, dist z w < ρ := by
  have := (Metric.mem_closure_iff.1 (mem_iInter.1 hw N)) ρ hρ
  obtain ⟨v, hv, hd⟩ := this
  simp only [mem_iUnion, mem_Ici] at hv
  obtain ⟨n, hn, hvz⟩ := hv
  exact ⟨n, hn, v, hvz, by rwa [dist_comm]⟩

/-- a.s. the continuous version `H` agrees with `circleAvg` at all radii, at a fixed centre -/
theorem ae_H_eq_circleAvg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {H : ℝ → ℂ → Ω → ℝ} (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → H r z ω = circleAvg (h ω) r z := by
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 < (q : ℝ) → H q z ω = circleAvg (h ω) q z := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < (q : ℝ)
    · filter_upwards [hH.ae_eq q hq z] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h' => absurd h' hq
  filter_upwards [hq, ae_continuousOn_circleAvg hh z] with ω hω hc r hr
  have hHc : ContinuousOn (fun r : ℝ => H r z ω) (Ioi 0) := by
    have hc1 : ContinuousOn (fun r : ℝ => (r, z)) (Ioi 0) := continuousOn_id.prodMk continuousOn_const
    exact (hH.cont ω).comp hc1 (fun r hr => ⟨hr, mem_univ _⟩)
  have hs : EqOn (fun r : ℝ => H r z ω) (fun r => circleAvg (h ω) r z) {r | ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) = r} := by
    rintro _ ⟨q, hq0, rfl⟩
    exact hω q hq0
  refine hs.of_subset_closure hHc hc ?_ ?_ hr
  · rintro _ ⟨q, hq0, rfl⟩; exact hq0
  · intro r hr
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + ε by linarith)
    refine ⟨q, ⟨q, by simpa using lt_trans hr hq1, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- deterministic thickness at perfect points -/
theorem thick_of_perfect {Ω : Type*} {Z : ℕ → Finset ℂ} {G : ℕ → ℂ → Set Ω} {ω : Ω} {w : ℂ}
    (hw : w ∈ perfectSet Z G ω) (hw1 : ‖w‖ ≤ 1) (Hf : ℝ → ℂ → ℝ) (α C : ℝ) (χt : ℝ → ℝ)
    (hχ : Tendsto χt (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hmod : ∀ z z' : ℂ, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → ∀ ε ε' : ℝ, 0 < ε → ε ≤ 1 → 0 < ε' → ε' ≤ 1 →
      ε / ε' ∈ Set.Icc (1 / 2 : ℝ) 2 →
      |Hf ε z - Hf ε' z'| ≤ C * (‖z - z'‖ + |ε - ε'|) ^ (1 / 4 : ℝ) / Real.sqrt ε)
    (hZ : ∀ n, ∀ z ∈ Z n, ‖z‖ ≤ 1)
    (hgood : ∀ n, ∀ z ∈ Z n, ω ∈ G n z → ∀ r ∈ Icc (epsJ n) (epsJ 0),
      |Hf r z - α * Real.log r⁻¹| ≤ χt r * Real.log r⁻¹) :
    Tendsto (fun r => Hf r w / Real.log r⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 α) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hχ (η / 2) (by positivity)
  have hC : 0 < 4 * |C| + 1 := by positivity
  refine ⟨min (min δ1 (1 / 3)) (η / (4 * |C| + 1)), by positivity, fun r hr0 hrd => ?_⟩
  have hr : 0 < r := hr0
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hrd
  have hrδ1 : r < δ1 := lt_of_lt_of_le hrd ((min_le_left _ _).trans (min_le_left _ _))
  have hr3 : r < 1 / 3 := lt_of_lt_of_le hrd ((min_le_left _ _).trans (min_le_right _ _))
  have hrη : r < η / (4 * |C| + 1) := lt_of_lt_of_le hrd (min_le_right _ _)
  have hε0 : epsJ 0 = 1 / 3 := epsJ_zero
  -- choose n
  obtain ⟨N, hN⟩ := (tendsto_epsJ.eventually (gt_mem_nhds hr)).exists_forall_of_atTop
  obtain ⟨n, hn, z, hz, hzd⟩ := perfect_approx hw N (show 0 < r ^ 6 by positivity)
  have hεn : epsJ n ≤ r := (hN n hn).le
  have hgz := hgood n z hz.1 hz.2 r ⟨hεn, by rw [hε0]; exact hr3.le⟩
  have hL : 1 / 2 ≤ Real.log r⁻¹ := by
    have : r⁻¹ ≥ 3 := by
      rw [ge_iff_le, le_inv_comm₀ (by norm_num) hr]; linarith
    have h3 : (1 : ℝ) / 2 ≤ Real.log 3 := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      have h4 : Real.exp (1 / 2) ≤ 3 := by
        have := Real.exp_one_lt_d9
        have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      calc (1 : ℝ) / 2 = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos _) h4
    exact h3.trans (Real.log_le_log (by norm_num) this)
  have hLpos : 0 < Real.log r⁻¹ := by linarith
  -- the modulus bound
  have hm := hmod z w (hZ n z hz.1) hw1 r r hr (by linarith) hr (by linarith)
    (by rw [div_self hr.ne']; constructor <;> norm_num)
  rw [sub_self, abs_zero, add_zero] at hm
  have hpow : (‖z - w‖ ^ (1 / 4 : ℝ)) ≤ r * Real.sqrt r := by
    have h1 : ‖z - w‖ ≤ r ^ 6 := by rw [← dist_eq_norm]; exact hzd.le
    calc ‖z - w‖ ^ (1 / 4 : ℝ) ≤ (r ^ 6) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
      _ = r * Real.sqrt r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, Real.sqrt_eq_rpow]
        have : r * r ^ (1 / 2 : ℝ) = r ^ (1 : ℝ) * r ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        rw [this, ← Real.rpow_add hr]; norm_num
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hmod2 : |Hf r z - Hf r w| ≤ |C| * r := by
    refine hm.trans ?_
    rw [div_le_iff₀ hsq]
    calc C * ‖z - w‖ ^ (1 / 4 : ℝ) ≤ |C| * ‖z - w‖ ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ |C| * (r * Real.sqrt r) := mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
      _ = |C| * r * Real.sqrt r := by ring
  have hχr : |χt r| < η / 2 := by
    have := h1 hr0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ1)
    simpa [Real.dist_eq] using this
  set L := Real.log r⁻¹ with hLdef
  have hmain : |Hf r w - α * L| ≤ |C| * r + χt r * L := by
    calc |Hf r w - α * L| = |(Hf r w - Hf r z) + (Hf r z - α * L)| := by ring_nf
      _ ≤ |Hf r w - Hf r z| + |Hf r z - α * L| := abs_add_le _ _
      _ ≤ |C| * r + χt r * L := by
        rw [abs_sub_comm] at hmod2; exact add_le_add hmod2 hgz
  rw [Real.dist_eq]
  have e : Hf r w / L - α = (Hf r w - α * L) / L := by field_simp
  rw [e, abs_div, abs_of_pos hLpos, div_lt_iff₀ hLpos]
  have h2 : |C| * r < η / 4 := by
    have := (lt_div_iff₀ hC).1 hrη
    nlinarith [abs_nonneg C]
  have h3 : χt r * L ≤ |χt r| * L := mul_le_mul_of_nonneg_right (le_abs_self _) hLpos.le
  have h4 : |χt r| * L ≤ (η / 2) * L := mul_le_mul_of_nonneg_right hχr.le hLpos.le
  nlinarith

end LQGBallBdyDim
