import LQGBallBdyDim.Internal.Sec2.Prop22

/-!
# Proposition 2.7: the "worst case `α`" estimates (2.24) and (2.25)

Gwynne, arXiv:1909.08588, Proposition 2.7 (paper.txt:L804-L852), with S1-26 (the grid), S1-27 (the worst
exponent is the *smallest* one), in η-form.

* `gridAlpha`, `gridN`: the partition `α_0 = -2, ..., α_N = 2` of mesh `ζ/ξ` (`N = ⌈4ξ/ζ⌉`);
* `worstEvent γ Dm s ζ z ε`: the union over the grid of `E^{α_j}_ε(z)` (a set of fields; measurable);
* `lemma_2_7_det` (`#discretize`): `B_ε(z) ∩ ∂𝓑_s ≠ ∅` and `S_ε(z)` in the Hölder range imply
  `f ∈ worstEvent` (deterministic; no measurability of the Hölder event is needed);
* `prop_2_7_prob` (2.24): `P[h ∈ worstEvent] ≤ ε^{ξQ - ξ²/2 - r_ζ - η}`;
* `prop_2_7_moment` (2.25): `E[S_ε(z)^p 1_{worstEvent}] ≤ ε^{(p+1)ξQ - (p+1)²ξ²/2 - ζp - r_ζ - η}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- The mesh `ζ/ξ` grid of `α`-values of Prop 2.7: `α_j = min 2 (-2 + j ζ/ξ)`, `j ≤ gridN`. -/
def gridAlpha (γ ζ : ℝ) (j : ℕ) : ℝ := min 2 (-2 + (j : ℝ) * (ζ / xiGamma γ))

/-- Number of grid steps `N = ⌈4ξ/ζ⌉`. -/
def gridN (γ ζ : ℝ) : ℕ := ⌈4 * xiGamma γ / ζ⌉₊

theorem gridAlpha_le_two (γ ζ : ℝ) (j : ℕ) : gridAlpha γ ζ j ≤ 2 :=
  min_le_left _ _

theorem neg_two_le_gridAlpha (γ ζ : ℝ) (hξ : 0 < xiGamma γ) (hζ : 0 < ζ) (j : ℕ) :
    -2 ≤ gridAlpha γ ζ j := by
  refine le_min (by norm_num) ?_
  have : 0 ≤ (j : ℝ) * (ζ / xiGamma γ) := by positivity
  linarith

theorem exists_grid_index (γ ζ : ℝ) (hξ : 0 < xiGamma γ) (hζ : 0 < ζ) {e : ℝ}
    (h1 : xiGamma γ * (Q γ - 2) - ζ ≤ e) (h2 : e ≤ xiGamma γ * (Q γ + 2) + ζ) :
    ∃ j ∈ Finset.range (gridN γ ζ + 1), |e - xiGamma γ * (Q γ - gridAlpha γ ζ j)| ≤ ζ := by
  set ξ := xiGamma γ with hξdef
  set d : ℝ := ζ / ξ with hd
  have hd0 : 0 < d := by positivity
  have hdξ : d * ξ = ζ := by rw [hd]; field_simp
  set β : ℝ := Q γ - e / ξ with hβ
  have hNd : 4 / d ≤ (gridN γ ζ : ℝ) := by
    have : 4 / d = 4 * ξ / ζ := by rw [hd]; field_simp
    rw [this]; exact Nat.le_ceil _
  have hNd' : 4 ≤ (gridN γ ζ : ℝ) * d := by
    have := (div_le_iff₀ hd0).1 hNd
    linarith
  -- goal reduces to |β - α_j| ≤ d
  have key : ∀ j, |β - gridAlpha γ ζ j| ≤ d → |e - ξ * (Q γ - gridAlpha γ ζ j)| ≤ ζ := by
    intro j hj
    have : e - ξ * (Q γ - gridAlpha γ ζ j) = ξ * (gridAlpha γ ζ j - β) := by
      rw [hβ]; field_simp; ring
    rw [this, abs_mul, abs_of_pos hξ, abs_sub_comm]
    calc ξ * |β - gridAlpha γ ζ j| ≤ ξ * d := mul_le_mul_of_nonneg_left hj hξ.le
      _ = ζ := by rw [mul_comm]; exact hdξ
  have hβ1 : β ≤ 2 + d := by
    have : e / ξ ≥ Q γ - 2 - d := by
      rw [ge_iff_le, le_div_iff₀ hξ]
      nlinarith
    rw [hβ]; linarith
  have hβ2 : -2 - d ≤ β := by
    have : e / ξ ≤ Q γ + 2 + d := by
      rw [div_le_iff₀ hξ]; nlinarith
    rw [hβ]; linarith
  rcases le_or_gt β (-2) with hb | hb
  · refine ⟨0, by simp, key 0 ?_⟩
    have : gridAlpha γ ζ 0 = -2 := by simp [gridAlpha]
    rw [this, abs_le]; constructor <;> linarith
  rcases le_or_gt 2 β with hb2 | hb2
  · refine ⟨gridN γ ζ, by simp, key _ ?_⟩
    have : gridAlpha γ ζ (gridN γ ζ) = 2 := by
      simp only [gridAlpha]
      exact min_eq_left (by nlinarith)
    rw [this, abs_le]; constructor <;> linarith
  · set j : ℕ := ⌊(β + 2) / d⌋₊ with hj
    have hjle : (j : ℝ) ≤ (β + 2) / d := Nat.floor_le (div_nonneg (by linarith) hd0.le)
    have hjlt : (β + 2) / d < j + 1 := Nat.lt_floor_add_one _
    have hjd : (j : ℝ) * d ≤ β + 2 := by rwa [le_div_iff₀ hd0] at hjle
    have hjd' : β + 2 < ((j : ℝ) + 1) * d := by rwa [div_lt_iff₀ hd0] at hjlt
    have hjN : j ≤ gridN γ ζ := by
      have : (j : ℝ) ≤ (gridN γ ζ : ℝ) := by
        have h3 : (β + 2) / d ≤ 4 / d := by
          apply div_le_div_of_nonneg_right _ hd0.le; linarith
        linarith
      exact_mod_cast this
    refine ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hjN), key j ?_⟩
    have : gridAlpha γ ζ j = -2 + j * d := by
      simp only [gridAlpha]
      exact min_eq_right (by linarith)
    rw [this, abs_le]; constructor <;> nlinarith

/-- The union over the `α`-grid of the one-point events (Prop 2.7, `#discretize`). -/
def worstEvent (γ : ℝ) (Dm : DistC → ContMetric) (s ζ : ℝ) (z : ℂ) (ε : ℝ) : Set DistC :=
  ⋃ j ∈ Finset.range (gridN γ ζ + 1), onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε

theorem measurableSet_worstEvent {γ : ℝ} {Dm : DistC → ContMetric} (hDm : Measurable Dm) (s ζ : ℝ)
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) : MeasurableSet (worstEvent γ Dm s ζ z ε) :=
  Finset.measurableSet_biUnion _ fun j _ => measurableSet_onePointEvent hDm s ζ _ z hε

/-- Deterministic core of Prop 2.7 (`#discretize`, S1-26): if `B_ε(z)` meets `∂𝓑_s` and `S_ε(z)` lies in the
Hölder range, then `E^{α_j}_ε(z)` occurs for some grid point `α_j`. -/
theorem lemma_2_7_det {γ : ℝ} (hγ0 : 0 < γ) (Dm : DistC → ContMetric) (s : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    {z : ℂ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (f : DistC)
    (hmeet : (Metric.ball z ε ∩ ballBdy (Dm f) s).Nonempty)
    (hS : ε ^ (xiGamma γ * (Q γ + 2) + ζ) ≤ supDistBall (Dm f) z ε ∧
      supDistBall (Dm f) z ε ≤ ε ^ (xiGamma γ * (Q γ - 2) - ζ)) :
    f ∈ worstEvent γ Dm s ζ z ε := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  have hSpos : 0 < supDistBall (Dm f) z ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hε _) hS.1
  set S := supDistBall (Dm f) z ε with hSdef
  set e := Real.logb ε S with he
  have hee : ε ^ e = S := Real.rpow_logb hε hε1.ne hSpos
  have h1 : xiGamma γ * (Q γ - 2) - ζ ≤ e := by
    have := hS.2; rw [← hee] at this
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one hε hε1).1 this
  have h2 : e ≤ xiGamma γ * (Q γ + 2) + ζ := by
    have := hS.1; rw [← hee] at this
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one hε hε1).1 this
  obtain ⟨j, hj, hjd⟩ := exists_grid_index γ ζ hξ hζ h1 h2
  have hjd' := abs_le.1 hjd
  unfold worstEvent
  simp only [Set.mem_iUnion]
  refine ⟨j, hj, lemma_2_1 γ Dm s ζ _ z hε f hmeet ⟨?_, ?_⟩⟩
  · show _ ≤ S
    rw [← hee]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)
  · show S ≤ _
    rw [← hee]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)

theorem mul_rpow_le_one {C ε κ : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) (hκ : 0 < κ)
    (hle : ε ≤ C ^ (-(1 / κ))) : C * ε ^ κ ≤ 1 := by
  have h1 : ε ^ κ ≤ (C ^ (-(1 / κ))) ^ κ := Real.rpow_le_rpow hε.le hle hκ.le
  have h2 : (C ^ (-(1 / κ))) ^ κ = C⁻¹ := by
    rw [← Real.rpow_mul (by linarith)]
    have : -(1 / κ) * κ = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  rw [h2] at h1
  calc C * ε ^ κ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 1 := mul_inv_cancel₀ (by linarith)

/-- **Proposition 2.7, moment form (2.25)** (paper.txt:L804-L852; S1-26, S1-27), η-form: for `p ≥ 0`,
`E[S_ε(z)^p 1_{worstEvent}] ≤ ε^{(p+1)ξQ - (p+1)²ξ²/2 - ζp - r_ζ - η}`.  The exponent comes from the grid
bound `Σ_j ε^{(ξ(Q-α_j)-ζ)p + ξ(Q-α_j) + α_j²/2 - r_ζ - η/2}` and the completion of the square
`(p+1)ξ(Q-α) + α²/2 = (α-(p+1)ξ)²/2 + (p+1)ξQ - (p+1)²ξ²/2`.  (The restriction `p ≤ 2d_γ/γ - 1` of the paper is
not needed for an upper bound.) -/
theorem prop_2_7_moment {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (s : ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) {η : ℝ} (hη : 0 < η) {p : ℝ} (hp : 0 ≤ p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
        ∫⁻ ω, (h ⁻¹' worstEvent γ Dm s ζ z ε).indicator
            (fun ω => ENNReal.ofReal (supDistBall (Dm (h ω)) z ε) ^ p) ω ∂P ≤
          ENNReal.ofReal (ε ^ ((p + 1) * xiGamma γ * Q γ - (p + 1) ^ 2 * xiGamma γ ^ 2 / 2 - ζ * p -
            rateZeta γ ζ - η)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  set ξ := xiGamma γ with hξdef
  set N := gridN γ ζ with hN
  have hη2 : 0 < η / 2 := half_pos hη
  have hex : ∀ j : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
        P (h ⁻¹' onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε) ≤
          ENNReal.ofReal (ε ^ (ξ * (Q γ - gridAlpha γ ζ j) + gridAlpha γ ζ j ^ 2 / 2 -
            rateZeta γ ζ - η / 2)) := fun j =>
    prop_2_2 hγ0 hγ2 hD hK hK0 s (gridAlpha_le_two γ ζ j) (neg_two_le_gridAlpha γ ζ hξ hζ j) hζ hη2
  choose ε₁ hε₁0 hε₁ using hex
  set ε₂ : ℝ := (Finset.range (N + 1)).inf' ⟨0, by simp⟩ ε₁ with hε₂
  have hε₂0 : 0 < ε₂ := (Finset.lt_inf'_iff _).2 fun j _ => hε₁0 j
  have hCN : (1 : ℝ) ≤ (N : ℝ) + 1 := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
                                         linarith
  refine ⟨min (min ε₂ (1 / 2)) (((N : ℝ) + 1) ^ (-(1 / (η / 2)))),
    lt_min (lt_min hε₂0 (by norm_num)) (by positivity), ?_⟩
  intro Ω _ P _ h hh ε hε hεlt z hz
  have hεε₂ : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hε12 : ε < 1 / 2 := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have hεC : ε ≤ ((N : ℝ) + 1) ^ (-(1 / (η / 2))) := (lt_of_lt_of_le hεlt (min_le_right _ _)).le
  have hε1 : ε < 1 := by linarith
  set G : ℝ := (p + 1) * ξ * Q γ - (p + 1) ^ 2 * ξ ^ 2 / 2 with hG
  -- pointwise bound by a finite sum
  set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (ε ^ (ξ * (Q γ - gridAlpha γ ζ j) - ζ)) ^ p with hc
  have hmeasE : ∀ j, MeasurableSet (h ⁻¹' onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε) := fun j =>
    hh.1.measurable (measurableSet_onePointEvent hD.measurable s ζ _ z hε)
  have hpt : ∀ ω, (h ⁻¹' worstEvent γ Dm s ζ z ε).indicator
      (fun ω => ENNReal.ofReal (supDistBall (Dm (h ω)) z ε) ^ p) ω ≤
      ∑ j ∈ Finset.range (N + 1),
        (h ⁻¹' onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε).indicator (fun _ => c j) ω := by
    intro ω
    by_cases hω : ω ∈ h ⁻¹' worstEvent γ Dm s ζ z ε
    · rw [Set.indicator_of_mem hω]
      unfold worstEvent at hω
      simp only [Set.mem_preimage, Set.mem_iUnion] at hω
      obtain ⟨j, hj, hjω⟩ := hω
      refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
        (h ⁻¹' onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε).indicator (fun _ => c j) ω)
        (fun _ _ => zero_le) hj)
      rw [Set.indicator_of_mem (show ω ∈ h ⁻¹' onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε from hjω)]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hjω.2.2) hp
    · rw [Set.indicator_of_notMem hω]; exact zero_le
  calc _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range (N + 1),
        (h ⁻¹' onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε).indicator (fun _ => c j) ω ∂P :=
        lintegral_mono hpt
    _ = ∑ j ∈ Finset.range (N + 1), c j * P (h ⁻¹' onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε) := by
        rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hmeasE j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_indicator_const (hmeasE j)]
    _ ≤ ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal (ε ^ (G - ζ * p - rateZeta γ ζ - η / 2)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjε : ε < ε₁ j := lt_of_lt_of_le hεε₂ (Finset.inf'_le _ hj)
        have h1 := hε₁ j P h hh ε hε hjε z hz
        set a := gridAlpha γ ζ j with ha
        calc c j * P (h ⁻¹' onePointEvent γ Dm s ζ a z ε)
            ≤ ENNReal.ofReal (ε ^ (ξ * (Q γ - a) - ζ)) ^ p *
                ENNReal.ofReal (ε ^ (ξ * (Q γ - a) + a ^ 2 / 2 - rateZeta γ ζ - η / 2)) := by
              gcongr
          _ = ENNReal.ofReal ((ε ^ (ξ * (Q γ - a) - ζ)) ^ p *
                ε ^ (ξ * (Q γ - a) + a ^ 2 / 2 - rateZeta γ ζ - η / 2)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hε.le _) hp,
                ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hε.le _) _)]
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]
              apply Real.rpow_le_rpow_of_exponent_ge hε hε1.le
              have : (ξ * (Q γ - a) - ζ) * p + (ξ * (Q γ - a) + a ^ 2 / 2 - rateZeta γ ζ - η / 2) -
                  (G - ζ * p - rateZeta γ ζ - η / 2) = (a - (p + 1) * ξ) ^ 2 / 2 := by
                rw [hG]; ring
              nlinarith [sq_nonneg (a - (p + 1) * ξ)]
    _ = ENNReal.ofReal (((N : ℝ) + 1) * ε ^ (G - ζ * p - rateZeta γ ζ - η / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by linarith)]
        congr 1
        rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one]
        simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h3 := mul_rpow_le_one hCN hε hη2 hεC
        have e : ε ^ (G - ζ * p - rateZeta γ ζ - η / 2) = ε ^ (G - ζ * p - rateZeta γ ζ - η) * ε ^ (η / 2) := by
          rw [← Real.rpow_add hε]; congr 1; ring
        rw [e]
        calc ((N : ℝ) + 1) * (ε ^ (G - ζ * p - rateZeta γ ζ - η) * ε ^ (η / 2))
            = (((N : ℝ) + 1) * ε ^ (η / 2)) * ε ^ (G - ζ * p - rateZeta γ ζ - η) := by ring
          _ ≤ 1 * ε ^ (G - ζ * p - rateZeta γ ζ - η) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hε.le _)
          _ = _ := by rw [one_mul]


/-- **Proposition 2.7, probability form (2.24)** (the case `p = 0` of `prop_2_7_moment`):
`P[h ∈ worstEvent] ≤ ε^{ξQ - ξ²/2 - r_ζ - η}`. -/
theorem prop_2_7_prob {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (s : ℝ)
    {ζ : ℝ} (hζ : 0 < ζ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
        P (h ⁻¹' worstEvent γ Dm s ζ z ε) ≤
          ENNReal.ofReal (ε ^ (xiGamma γ * Q γ - xiGamma γ ^ 2 / 2 - rateZeta γ ζ - η)) := by
  obtain ⟨ε₀, hε₀, H⟩ := prop_2_7_moment hγ0 hγ2 hD hK hK0 s hζ hη (p := 0) le_rfl
  refine ⟨ε₀, hε₀, fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
  have := H P h hh ε hε hεlt z hz
  have e : (0 + 1) * xiGamma γ * Q γ - (0 + 1) ^ 2 * xiGamma γ ^ 2 / 2 - ζ * 0 - rateZeta γ ζ - η =
      xiGamma γ * Q γ - xiGamma γ ^ 2 / 2 - rateZeta γ ζ - η := by ring
  rw [e] at this
  refine le_trans (le_of_eq ?_) this
  simp only [ENNReal.rpow_zero]
  rw [← lintegral_indicator_one (hh.1.measurable (measurableSet_worstEvent hD.measurable s ζ z hε))]
  rfl

end LQGBallBdyDim

end
