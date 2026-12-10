import Mathlib

/-!
# §5.2: from `∀ ζ ∃ C_ζ` to a single rate `ρ(d) → 0`

Gwynne, arXiv:1909.08588, Proposition 5.2 / (5.45) (`source/paper.txt` L2192-L2200), audit S3-13.

Given constants `C_ζ` (`ζ > 0`), the function
`ρ(d) = inf_{ζ ∈ (0,1]} (ζ + log(max(C_ζ,1)) / log(1/d)) + 1/log(1/d)` on `(0, 1/2]` (and `0` elsewhere) satisfies

* `ρ(d) → 0` as `d → 0⁺` and `ρ` is bounded;
* for every `d ∈ (0, 1/2]` there is `ζ ∈ (0,1]` with `max(C_ζ,1) d^{-(s₀+ζ)} ≤ d^{-(s₀+ρ(d))}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace LQGBallBdyDim

/-- the rate `ρ` built from the constants `C_ζ` -/
def rhoOf (C : ℝ → ℝ) (d : ℝ) : ℝ :=
  if 0 < d ∧ d ≤ 1 / 2 then
    (⨅ ζ : Ioc (0 : ℝ) 1, ((ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / d))) + 1 / Real.log (1 / d)
  else 0

theorem log_inv_pos {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) : 0 < Real.log (1 / d) := by
  apply Real.log_pos
  rw [lt_div_iff₀ hd0]; linarith

theorem log_inv_ge {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) : Real.log 2 ≤ Real.log (1 / d) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hd0]; linarith

theorem term_nonneg (C : ℝ → ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (ζ : Ioc (0 : ℝ) 1) :
    0 ≤ (ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / d) := by
  have h1 := log_inv_pos hd0 hd
  have h2 : 0 ≤ Real.log (max (C ζ) 1) := Real.log_nonneg (le_max_right _ _)
  have h3 : 0 < (ζ : ℝ) := ζ.2.1
  positivity

theorem bddBelow_terms (C : ℝ → ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) :
    BddBelow (Set.range fun ζ : Ioc (0 : ℝ) 1 => (ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / d)) :=
  ⟨0, by rintro _ ⟨ζ, rfl⟩; exact term_nonneg C hd0 hd ζ⟩

theorem rhoOf_of_mem (C : ℝ → ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) :
    rhoOf C d = (⨅ ζ : Ioc (0 : ℝ) 1, ((ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / d))) +
      1 / Real.log (1 / d) := by
  unfold rhoOf
  split_ifs with h
  · rfl
  · exact absurd ⟨hd0, hd⟩ h

theorem iInf_nonneg_terms (C : ℝ → ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) :
    0 ≤ ⨅ ζ : Ioc (0 : ℝ) 1, ((ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / d)) :=
  le_ciInf fun ζ => term_nonneg C hd0 hd ζ

theorem rhoOf_nonneg (C : ℝ → ℝ) (d : ℝ) : 0 ≤ rhoOf C d := by
  unfold rhoOf
  split_ifs with h
  · have := iInf_nonneg_terms C h.1 h.2
    have := log_inv_pos h.1 h.2
    positivity
  · exact le_rfl

theorem rhoOf_bdd (C : ℝ → ℝ) : ∃ B : ℝ, ∀ t, |rhoOf C t| ≤ B := by
  set ζ1 : Ioc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  refine ⟨1 + Real.log (max (C 1) 1) / Real.log 2 + 1 / Real.log 2, fun t => ?_⟩
  rw [abs_of_nonneg (rhoOf_nonneg C t)]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : 0 ≤ Real.log (max (C 1) 1) := Real.log_nonneg (le_max_right _ _)
  unfold rhoOf
  split_ifs with h
  · have hL := log_inv_ge h.1 h.2
    have hLp := log_inv_pos h.1 h.2
    have e1 : (⨅ ζ : Ioc (0 : ℝ) 1, ((ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / t))) ≤
        1 + Real.log (max (C 1) 1) / Real.log (1 / t) :=
      ciInf_le (bddBelow_terms C h.1 h.2) ζ1
    have e2 : Real.log (max (C 1) 1) / Real.log (1 / t) ≤ Real.log (max (C 1) 1) / Real.log 2 :=
      div_le_div_of_nonneg_left h2 hl2 hL
    have e3 : 1 / Real.log (1 / t) ≤ 1 / Real.log 2 := one_div_le_one_div_of_le hl2 hL
    linarith
  · have : 0 ≤ Real.log (max (C 1) 1) / Real.log 2 := by positivity
    have : 0 ≤ 1 / Real.log 2 := by positivity
    linarith

theorem tendsto_log_inv : Tendsto (fun d : ℝ => Real.log (1 / d)) (𝓝[>] 0) atTop := by
  have := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine this.congr fun d => ?_
  simp [one_div, Real.log_inv]

theorem rhoOf_tendsto (C : ℝ → ℝ) : Tendsto (rhoOf C) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  set ζ0 : ℝ := min 1 (η / 2) with hζ0
  have hζ0p : 0 < ζ0 := lt_min one_pos (by positivity)
  set ζ0' : Ioc (0 : ℝ) 1 := ⟨ζ0, hζ0p, min_le_left _ _⟩
  set K : ℝ := Real.log (max (C ζ0') 1) + 1 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Real.log (max (C ζ0') 1) := Real.log_nonneg (le_max_right _ _)
    linarith
  have hT : Tendsto (fun d : ℝ => K / Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_inv
  have hev1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), K / Real.log (1 / d) < η / 2 :=
    hT.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 ∧ 0 < d := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [h1] with d hd using ⟨hd.2.le, hd.1⟩
  filter_upwards [hev1, hev2] with d h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rhoOf_nonneg C d)]
  rw [rhoOf_of_mem C h2.2 h2.1]
  have e1 : (⨅ ζ : Ioc (0 : ℝ) 1, ((ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / d))) ≤
      ζ0 + Real.log (max (C ζ0') 1) / Real.log (1 / d) := ciInf_le (bddBelow_terms C h2.2 h2.1) ζ0'
  have hL := log_inv_pos h2.2 h2.1
  have e2 : (Real.log (max (C ζ0') 1) + 1) / Real.log (1 / d) =
      Real.log (max (C ζ0') 1) / Real.log (1 / d) + 1 / Real.log (1 / d) := by
    rw [add_div]
  have e3 : ζ0 ≤ η / 2 := min_le_right _ _
  linarith

theorem rhoOf_spec (C : ℝ → ℝ) {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (s0 : ℝ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ max (C ζ) 1 * d ^ (-(s0 + ζ)) ≤ d ^ (-(s0 + rhoOf C d)) := by
  have hL := log_inv_pos hd0 hd
  rw [rhoOf_of_mem C hd0 hd]
  set I := ⨅ ζ : Ioc (0 : ℝ) 1, ((ζ : ℝ) + Real.log (max (C ζ) 1) / Real.log (1 / d)) with hI
  have hlt : I < I + 1 / Real.log (1 / d) := by
    have : 0 < 1 / Real.log (1 / d) := by positivity
    linarith
  obtain ⟨ζ, hζ⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨ζ, ζ.2.1, ζ.2.2, ?_⟩
  have hM : 0 < max (C ζ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hrp : ∀ t : ℝ, d ^ (-t) = Real.exp (t * Real.log (1 / d)) := by
    intro t
    rw [Real.rpow_def_of_pos hd0, one_div, Real.log_inv]
    congr 1; ring
  rw [hrp, hrp]
  have e : Real.log (max (C ζ) 1) / Real.log (1 / d) < I + 1 / Real.log (1 / d) - ζ := by linarith
  rw [div_lt_iff₀ hL] at e
  calc max (C ζ) 1 * Real.exp ((s0 + ζ) * Real.log (1 / d))
      = Real.exp (Real.log (max (C ζ) 1) + (s0 + ζ) * Real.log (1 / d)) := by
        rw [Real.exp_add, Real.exp_log hM]
    _ ≤ Real.exp ((s0 + (I + 1 / Real.log (1 / d))) * Real.log (1 / d)) := by
        apply Real.exp_le_exp.2
        have : (I + 1 / Real.log (1 / d) - ζ) * Real.log (1 / d) =
            I * Real.log (1 / d) + 1 - ζ * Real.log (1 / d) := by field_simp
        nlinarith

end LQGBallBdyDim
