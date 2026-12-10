import LQGBallBdyDim.Internal.Sec5.Frostman.Generic
import LQGBallBdyDim.Internal.Sec5.Frostman.ScalesGlue

/-!
# Frostman glue (packet D1): Proposition 5.19 from the one-point, two-point and first-moment estimates

Gwynne, arXiv:1909.08588, §5.3 (`source/paper.txt` L2827–L3075).

* `exists_event_frostman_glue`: the generic theorem for every `Δ < 2 - b` (no sign condition on `Δ`);
* `frostmanLattice`: the lattice `Z_n = (ε_{n-3} ℤ²) ∩ B̄_{ε_6}(z₀)` of (5.43) with the repair S3-13
  (`B_{ε_6}(z₀)` instead of `B_{ε_4}(z₀)`: every pair then has `m ≥ 5`);
* `frostmanPerfectPts`: the set `𝒫` of (5.44) (limits of `z_j ∈ Z'_{n_j}`);
* `prop_5_19_of_estimates`: the conditional helper in the paper's notation: from the estimates of
  Props 5.1, 5.2, 5.3 (taken as explicit hypotheses) it produces a measurable event `E ⊆ F_C` of positive
  probability on which `dim_H 𝒫 ≥ Δ`, for every `Δ < 2 - α²/2 - ξ(Q - α)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Generic Frostman glue**, for every `Δ < 2 - b`. -/
theorem exists_event_frostman_glue (P : Measure Ω) [IsProbabilityMeasure P]
    (e h : ℕ → ℝ) (he0 : ∀ n, 0 < e n) (hh0 : ∀ n, 0 < h n) (he : Tendsto e atTop (𝓝 0))
    (hhe : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ n in atTop, h n ≤ e n ^ (1 - θ))
    (z₀ : ℂ) {R : ℝ} (hR : 0 < R)
    (G : ℕ → ℂ → Set Ω) (F : Set Ω) (hGm : ∀ n z, MeasurableSet (G n z)) (hFm : MeasurableSet F)
    {a b : ℝ} (hb0 : 0 < b) (hab : a ≤ b) (hb2 : b < 2)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hone : ∀ᶠ n in atTop, ∀ z ∈ latticeBallFinset (h n) z₀ R,
      (P (G n z))⁻¹ ≤ ENNReal.ofReal (e n ^ (-(a + r n))))
    (ρ : ℝ → ℝ) (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0)) (hρB : ∃ B, ∀ t, |ρ t| ≤ B)
    (htwo : ∀ᶠ n in atTop, ∀ z ∈ latticeBallFinset (h n) z₀ R, ∀ w ∈ latticeBallFinset (h n) z₀ R,
      z ≠ w → P (G n z ∩ G n w) ≤
        ENNReal.ofReal (dist z w ^ (-(b + ρ (dist z w)))) * (P (G n z) * P (G n w)))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfirst : ∀ᶠ n in atTop, ∀ z ∈ latticeBallFinset (h n) z₀ R,
      ENNReal.ofReal c₀ * P (G n z) ≤ P (G n z ∩ F))
    {Δ : ℝ} (hΔ : Δ < 2 - b) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ E ⊆ F ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤
        dimH (perfectSet (fun n => latticeBallFinset (h n) z₀ R) G ω) := by
  have hΔ1 : max Δ ((2 - b) / 2) < 2 - b := max_lt hΔ (by linarith)
  obtain ⟨E, hEm, hEP, hEF, hE⟩ := exists_event_frostman_glue_pos P e h he0 hh0 he hhe z₀ hR G F hGm
    hFm hb0 hab hb2 r hr hone ρ hρ hρB htwo hc₀ hfirst
    (Δ := max Δ ((2 - b) / 2)) (lt_max_of_lt_right (by linarith)) hΔ1
  exact ⟨E, hEm, hEP, hEF, fun ω hω =>
    (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans (hE ω hω)⟩

/-- the lattice `Z_n = (ε_{n-3} ℤ²) ∩ B̄_{ε_6}(z₀)` of (5.43), with the repair S3-13 -/
def frostmanLattice (ε : ℕ → ℝ) (z₀ : ℂ) (n : ℕ) : Finset ℂ :=
  latticeBallFinset (ε (n - 3)) z₀ (ε 6)

/-- the set `𝒫` of perfect points (5.44): limits of `z_j ∈ Z'_{n_j}` with `n_j → ∞` -/
def frostmanPerfectPts (ε : ℕ → ℝ) (z₀ : ℂ) (G : ℕ → ℂ → Set Ω) (ω : Ω) : Set ℂ :=
  perfectSet (frostmanLattice ε z₀) G ω

lemma sq_div_two_add_lt_two {α ξ Q : ℝ}
    (hαI : α ∈ Ioo (ξ - √(4 - 2 * ξ * Q + ξ ^ 2)) (ξ + √(4 - 2 * ξ * Q + ξ ^ 2))) :
    α ^ 2 / 2 + ξ * (Q - α) < 2 := by
  obtain ⟨h1, h2⟩ := hαI
  have habs : |α - ξ| < √(4 - 2 * ξ * Q + ξ ^ 2) := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
  have := (Real.lt_sqrt (abs_nonneg _)).1 habs
  rw [sq_abs] at this
  nlinarith

/-- **Proposition 5.19, conditional helper.**  In the paper's notation: `ε_j` the scales of AUTO-3,
`Z_n` the lattice of (5.43) (S3-13), `F = F_C`, `α` in the interval of Prop 5.19, `β ∈ (0, ξ(Q - α))`.
The three estimates (one-point of Prop 5.1, two-point of Prop 5.2 in the form (5.45), first moment of
Prop 5.3) are explicit hypotheses.  Conclusion: for every `Δ < 2 - α²/2 - ξ(Q - α)` there is a measurable
event `E ⊆ F_C` of positive probability on which `dim_H 𝒫 ≥ Δ`. -/
theorem prop_5_19_of_estimates (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → ℝ) (hε0 : ε 0 = 1 / 3)
    (hεs : ∀ j, ε (j + 1) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ)))
    (z₀ : ℂ) (G : ℕ → ℂ → Set Ω) (F : Set Ω) (hGm : ∀ n z, MeasurableSet (G n z))
    (hFm : MeasurableSet F) (α β ξ Q : ℝ) (hξ : 0 < ξ) (hαQ : α < Q) (hβ : β < ξ * (Q - α))
    (hαI : α ∈ Ioo (ξ - √(4 - 2 * ξ * Q + ξ ^ 2)) (ξ + √(4 - 2 * ξ * Q + ξ ^ 2)))
    (hone : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n,
      (P (G n z))⁻¹ ≤ ENNReal.ofReal (ε n ^ (-(α ^ 2 / 2 + β) - r n)))
    (htwo : ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧ (∃ B, ∀ t, |ρ t| ≤ B) ∧
      ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n, ∀ w ∈ frostmanLattice ε z₀ n, z ≠ w →
        P (G n z ∩ G n w) ≤
          ENNReal.ofReal (dist z w ^ (-(α ^ 2 / 2 + ξ * (Q - α)) - ρ (dist z w))) *
            (P (G n z) * P (G n w)))
    (hfirst : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n,
      ENNReal.ofReal c * P (G n z) ≤ P (G n z ∩ F))
    {Δ : ℝ} (hΔ : Δ < 2 - α ^ 2 / 2 - ξ * (Q - α)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ E ⊆ F ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (frostmanPerfectPts ε z₀ G ω) := by
  have hε0' : 0 < ε 0 := by rw [hε0]; norm_num
  have hpos := epsScale_pos hεs hε0'
  obtain ⟨r, hr, hone'⟩ := hone
  obtain ⟨ρ, hρ, hρB, htwo'⟩ := htwo
  obtain ⟨c, hc, hfirst'⟩ := hfirst
  have hb2 := sq_div_two_add_lt_two hαI
  have hb0 : 0 < α ^ 2 / 2 + ξ * (Q - α) := by
    have : 0 < ξ * (Q - α) := mul_pos hξ (by linarith)
    positivity
  refine exists_event_frostman_glue P ε (fun n => ε (n - 3)) hpos (fun n => hpos _)
    (epsScale_tendsto_zero hεs) (fun θ h0 h1 => epsScale_shift_le_rpow hεs h0 h1) z₀ (hpos 6) G F hGm
    hFm hb0 (a := α ^ 2 / 2 + β) (by linarith) hb2 r hr ?_ ρ hρ hρB ?_ hc ?_ (by linarith)
  · filter_upwards [hone'] with n hn z hz
    have e : -(α ^ 2 / 2 + β + r n) = -(α ^ 2 / 2 + β) - r n := by ring
    rw [e]
    exact hn z hz
  · filter_upwards [htwo'] with n hn z hz w hw hzw
    have e : ∀ t : ℝ, -(α ^ 2 / 2 + ξ * (Q - α) + ρ t) = -(α ^ 2 / 2 + ξ * (Q - α)) - ρ t :=
      fun t => by ring
    rw [e]
    exact hn z hz w hw hzw
  · exact hfirst'

/-- the form delivered to the lower-bound anchors: the event `{ω ∈ F ∧ Δ ≤ dim_H 𝒫}` has positive measure
(it contains the measurable event of `prop_5_19_of_estimates`) -/
theorem measure_pos_of_event {P : Measure Ω} {F : Set Ω} {X : Ω → Set ℂ} {Δ : ℝ}
    (h : ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ E ⊆ F ∧ ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (X ω)) :
    0 < P {ω | ω ∈ F ∧ ENNReal.ofReal Δ ≤ dimH (X ω)} := by
  obtain ⟨E, -, hEP, hEF, hE⟩ := h
  exact lt_of_lt_of_le hEP (measure_mono fun ω hω => ⟨hEF hω, hE ω hω⟩)

/-- **Non-vacuity of the hypotheses of `prop_5_19_of_estimates`**: for the trivial events `G n z = F = univ`
and the parameters `α = 1`, `β = 1/4`, `ξ = 1`, `Q = 2` (so `α` lies in the interval of Prop 5.19) all three
estimates hold, with `r = 0`, `ρ = 0`, `c = 1`. -/
theorem prop_5_19_hypotheses_satisfiable (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → ℝ) (hε0 : ε 0 = 1 / 3)
    (hεs : ∀ j, ε (j + 1) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ))) (z₀ : ℂ) :
    (1 : ℝ) ∈ Ioo ((1 : ℝ) - √(4 - 2 * 1 * 2 + 1 ^ 2)) (1 + √(4 - 2 * 1 * 2 + 1 ^ 2)) ∧
    (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n,
      (P (Set.univ : Set Ω))⁻¹ ≤ ENNReal.ofReal (ε n ^ (-((1 : ℝ) ^ 2 / 2 + 1 / 4) - r n))) ∧
    (∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧ (∃ B, ∀ t, |ρ t| ≤ B) ∧
      ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n, ∀ w ∈ frostmanLattice ε z₀ n, z ≠ w →
        P ((Set.univ : Set Ω) ∩ Set.univ) ≤
          ENNReal.ofReal (dist z w ^ (-((1 : ℝ) ^ 2 / 2 + 1 * (2 - 1)) - ρ (dist z w))) *
            (P (Set.univ : Set Ω) * P (Set.univ : Set Ω))) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n,
      ENNReal.ofReal c * P (Set.univ : Set Ω) ≤ P ((Set.univ : Set Ω) ∩ Set.univ)) := by
  have hεle : ∀ n, ε n ≤ 1 / 3 := by
    intro n
    cases n with
    | zero => rw [hε0]
    | succ j =>
      rw [hεs]
      have : (1 : ℝ) ≤ (((j + 19).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  have hε0' : 0 < ε 0 := by rw [hε0]; norm_num
  have hpos := epsScale_pos hεs hε0'
  have hε6 : ε 6 ≤ 1 / 2 := (hεle 6).trans (by norm_num)
  refine ⟨?_, ⟨fun _ => 0, tendsto_const_nhds, ?_⟩, ⟨fun _ => 0, tendsto_const_nhds, ⟨0, by simp⟩, ?_⟩,
    ⟨1, one_pos, ?_⟩⟩
  · have h3 : (0 : ℝ) < √(4 - 2 * 1 * 2 + 1 ^ 2) := by
      rw [Real.sqrt_pos]; norm_num
    constructor <;> linarith
  · refine Eventually.of_forall fun n z _ => ?_
    simp only [measure_univ, inv_one, sub_zero]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hpos n) ((hεle n).trans (by norm_num))
        (by norm_num))
  · refine Eventually.of_forall fun n z hz w hw hzw => ?_
    have hz' := (mem_latticeBallFinset (hpos _)).1 hz
    have hw' := (mem_latticeBallFinset (hpos _)).1 hw
    have hd : dist z w ≤ 1 := by
      linarith [dist_triangle z z₀ w, dist_comm w z₀, hz'.2, hw'.2]
    simp only [inter_self, measure_univ, mul_one, sub_zero]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (dist_pos.2 hzw) hd (by norm_num))
  · exact Eventually.of_forall fun n z _ => by simp

end LQGBallBdyDim
