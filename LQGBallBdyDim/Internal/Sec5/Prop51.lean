import LQGBallBdyDim.Internal.Sec5.Lemma55
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma49Lower

/-!
# Propositions 5.1 and 5.3 (one-point and truncated one-point estimates), conditional form

Gwynne, arXiv:1909.08588, Propositions 5.1, 5.3 (`source/paper.txt` L2211-L2245; proofs L2515, L2830), audit S3-06.

* `prop_5_1_of_prop48`: `P[𝒢^n(z)] ≥ ε_n^{α²/2+β+ζ}` for `n ≥ N(ζ)`, `z ∈ A_{1/4,1/3}(0)`, from `lemma_5_5_of_prop48` and
  Lemma 4.9 (lower bound, `lemma_4_9_lower_of_prop48`).
* `hone_of_one_point` (via `exists_rate_of_forall_zeta`): the `hone` shape of `prop_5_19_of_estimates`, with `r_n → 0`.
* `prop_5_3_of_prop48`: `c P[𝒢^n(z)] ≤ P[𝒢^n(z) ∩ F_C]`, from `lemma_5_5_of_prop48` and the upper bound of
  Lemma 5.16 (explicit hypothesis `hupper`).

All are conditional on `Prop48Lower`, `Meas410`, `HoutHinMarkovAll` (discharged by the Sec6.4 DAG files).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

theorem epsJ_le_geom (n : ℕ) : epsJ n ≤ (1 / 19 : ℝ) ^ n * (1 / 3) := by
  induction n with
  | zero => simp [epsJ_zero]
  | succ k ih =>
    have h1 := epsJ_succ_mul_le k
    rw [pow_succ]
    nlinarith [pow_pos (show (0 : ℝ) < 1 / 19 by norm_num) k]

theorem tendsto_epsJ : Tendsto epsJ atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (epsJ_pos n).le) epsJ_le_geom ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 19 : ℝ)) (by norm_num) (by norm_num)).mul_const
    (1 / 3 : ℝ)

theorem epsJ_lt_one (n : ℕ) : epsJ n < 1 := lt_of_le_of_lt (epsJ_le_third n) (by norm_num)

/-- from "for every `ζ > 0`, eventually `f n z ≥ e_n^{a+ζ}`" to a single sequence `r_n → 0` with
`(f n z)⁻¹ ≤ e_n^{-a - r_n}` eventually, uniformly in `z ∈ T n` -/
theorem exists_rate_of_forall_zeta {ι : Type*} {T : ℕ → Set ι} {f : ℕ → ι → ℝ≥0∞} {e : ℕ → ℝ}
    (he0 : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1) (a : ℝ)
    (H : ∀ ζ : ℝ, 0 < ζ → ∀ᶠ n in atTop, ∀ z ∈ T n, ENNReal.ofReal (e n ^ (a + ζ)) ≤ f n z) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ z ∈ T n, (f n z)⁻¹ ≤ ENNReal.ofReal (e n ^ (-a - r n)) := by
  let S : ℕ → Set ℝ := fun n => {ρ | 0 ≤ ρ ∧ ∀ z ∈ T n, ENNReal.ofReal (e n ^ (a + ρ)) ≤ f n z}
  have hbdd : ∀ n, BddBelow (S n) := fun n => ⟨0, fun ρ hρ => hρ.1⟩
  have hsup : ∀ n, 0 ≤ sInf (S n) := fun n => Real.sInf_nonneg fun ρ hρ => hρ.1
  refine ⟨fun n => sInf (S n) + 1 / ((n : ℝ) + 1), ?_, ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a' ha' => Eventually.of_forall fun n => ?_, fun a' ha' => ?_⟩
    · have := hsup n
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · have hh : ∀ᶠ n in atTop, ∀ z ∈ T n, ENNReal.ofReal (e n ^ (a + a' / 2)) ≤ f n z := H _ (by linarith)
      have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < a' / 2 := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        exact this.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hh, h2] with n h1 h2
      have : sInf (S n) ≤ a' / 2 := csInf_le (hbdd n) ⟨by linarith, h1⟩
      linarith
  · filter_upwards [H 1 one_pos] with n h1 z hz
    have hne : (S n).Nonempty := ⟨1, zero_le_one, h1⟩
    have hlt : sInf (S n) < sInf (S n) + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨ρ', hρ', hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    have hpos : 0 < e n ^ (a + (sInf (S n) + 1 / ((n : ℝ) + 1))) := Real.rpow_pos_of_pos (he0 n) _
    have h3 : e n ^ (a + (sInf (S n) + 1 / ((n : ℝ) + 1))) ≤ e n ^ (a + ρ') :=
      Real.rpow_le_rpow_of_exponent_ge (he0 n) (he1 n).le (by linarith)
    have h4 : ENNReal.ofReal (e n ^ (a + (sInf (S n) + 1 / ((n : ℝ) + 1)))) ≤ f n z :=
      (ENNReal.ofReal_le_ofReal h3).trans (hρ'.2 z hz)
    calc (f n z)⁻¹ ≤ (ENNReal.ofReal (e n ^ (a + (sInf (S n) + 1 / ((n : ℝ) + 1)))))⁻¹ := ENNReal.inv_le_inv.2 h4
      _ = ENNReal.ofReal (e n ^ (-a - (sInf (S n) + 1 / ((n : ℝ) + 1)))) := by
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← Real.rpow_neg (he0 n).le]
        congr 2
        ring


theorem En_subset_Enm_two (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {n : ℕ} (hn : 1 ≤ n) : En p μ c7 n z ⊆ Enm p μ c7 n 2 z := by
  rw [En_eq_inter p μ c7 z hn]
  exact inter_subset_right

/-- **Proposition 5.1 (one-point estimate), conditional form**: for `s > S` and `K ≥ K₀(s, α, γ)`,
`P[𝒢^n(z)] ≥ ε_n^{α²/2 + β + ζ}` for every `ζ > 0`, `n ≥ N(ζ)` and `z ∈ A_{1/4,1/3}(0)`.
Conditional on `Prop48Lower`, `Meas410`, `HoutHinMarkovAll` for `p` and `p.withK`. -/
theorem prop_5_1_of_prop48 {γ α A β : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hA : 0 < A) (hα : α < Q γ)
    (hβ : 0 ≤ β) :
    ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s → ∃ K₀ : ℝ,
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → K₀ ≤ p.K → IsStrongLQGMetric γ p.D →
      ∀ {L : ℝ}, 0 < L → Prop48Lower p L → Prop48Lower p.withK L →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P →
        Meas410 p (P.map h) (Trace.c7can p.A L) P h →
        HoutHinMarkovAll p (P.map h) (Trace.c7can p.A L) P h →
        Meas410 p.withK (P.map h) (Trace.c7can p.A L) P h →
        HoutHinMarkovAll p.withK (P.map h) (Trace.c7can p.A L) P h →
      ∀ ζ : ℝ, 0 < ζ → ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ),
        ENNReal.ofReal (epsJ n ^ (α ^ 2 / 2 + β + ζ)) ≤
          P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z) := by
  obtain ⟨S, hS1, hS⟩ := lemma_5_5_of_prop48 (γ := γ) (α := α) (A := A) (β := β) 1 hγ0 hγ2 hA hα hβ
  refine ⟨S, hS1, fun s hs => ?_⟩
  obtain ⟨R, hR, h55⟩ := hS s hs
  refine ⟨kZero A γ R, fun p hγ hα' hA' hK hD L hL hP hPK Ω _ P _ h hh hM hHH hMK hHHK ζ hζ => ?_⟩
  obtain ⟨c, hc, hcP⟩ := h55 p hγ hα' hA' hK hD hL hPK P h hh hMK hHHK
  obtain ⟨N₁, hN₁⟩ := lemma_4_9_lower_of_prop48 p (hγ ▸ hD) hL hP (ζ := ζ / 2) (by positivity)
  have hε : Tendsto (fun n => epsJ n ^ (ζ / 2)) atTop (𝓝 0) := by
    have := tendsto_epsJ.rpow_const (p := ζ / 2) (Or.inr (by positivity))
    simpa [Real.zero_rpow (show ζ / 2 ≠ 0 by positivity)] using this
  obtain ⟨N₂, hN₂⟩ := (hε.eventually (gt_mem_nhds hc)).exists_forall_of_atTop
  refine ⟨max (max N₁ N₂) 1, fun n hn z hz => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hz3 : ‖z‖ < 1 / 3 := by simpa using hz.2
  have h4 := hN₁ n hnN₁ P h hh hM z hz3 (fun m => hHH z hz3 m (m + 1) le_rfl)
  have h5 := hcP z hz n hn1
  have h6 : ENNReal.ofReal (c * epsJ n ^ β) * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) ≤
      P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z) := by
    refine le_trans (mul_le_mul' le_rfl (measure_mono (preimage_mono (En_subset_Enm_two p _ _ z hn1)))) ?_
    refine le_trans h5 (measure_mono (preimage_mono inter_subset_left))
  refine le_trans ?_ h6
  refine le_trans ?_ (mul_le_mul' le_rfl h4)
  rw [← ENNReal.ofReal_mul (by have := epsJ_rpow_pos β n; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hα']
  have hp := epsJ_pos n
  have e1 : epsJ n ^ (p.α ^ 2 / 2 + β + ζ) = epsJ n ^ β * epsJ n ^ (p.α ^ 2 / 2 + ζ / 2) * epsJ n ^ (ζ / 2) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]; congr 1; ring
  have hq := epsJ_rpow_pos β n
  have hq' := Real.rpow_pos_of_pos hp (p.α ^ 2 / 2 + ζ / 2)
  rw [e1]
  have := (hN₂ n hnN₂).le
  calc epsJ n ^ β * epsJ n ^ (p.α ^ 2 / 2 + ζ / 2) * epsJ n ^ (ζ / 2)
      ≤ epsJ n ^ β * epsJ n ^ (p.α ^ 2 / 2 + ζ / 2) * c := by gcongr
    _ = c * epsJ n ^ β * epsJ n ^ (p.α ^ 2 / 2 + ζ / 2) := by ring


/-- the `hone`-shape consumed by `prop_5_19_of_estimates` (`Frostman/Prop519.lean`): from the one-point estimate
(`prop_5_1_of_prop48`, with `a = α²/2 + β`) for every point of the sets `T n ⊆ A_{1/4,1/3}(0)`, there is `r_n → 0` with
`(P[G^n(z)])⁻¹ ≤ ε_n^{-a - r_n}` eventually, uniformly in `z ∈ T n`. -/
theorem hone_of_one_point {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : ℕ → ℂ → Set Ω} {a : ℝ}
    {T : ℕ → Set ℂ} (hT : ∀ n, T n ⊆ (annulus 0 (1 / 4) (1 / 3) : Set ℂ))
    (H : ∀ ζ : ℝ, 0 < ζ → ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ),
      ENNReal.ofReal (epsJ n ^ (a + ζ)) ≤ P (G n z)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ z ∈ T n, (P (G n z))⁻¹ ≤ ENNReal.ofReal (epsJ n ^ (-a - r n)) := by
  refine exists_rate_of_forall_zeta (T := T) (f := fun n z => P (G n z)) epsJ_pos epsJ_lt_one a ?_
  intro ζ hζ
  obtain ⟨N, hN⟩ := H ζ hζ
  filter_upwards [eventually_ge_atTop N] with n hn z hz using hN n hn z (hT n hz)

/-- **Proposition 5.3 (truncated one-point estimate), conditional form.**  In addition to the hypotheses of
`prop_5_1_of_prop48`, the upper bound of Lemma 5.16, `P[𝒢^n(z)] ≤ C₁ ε_n^β P[E^n(z)]` (`hupper`, packet S5b),
is an explicit hypothesis.  Conclusion: `c P[𝒢^n(z)] ≤ P[𝒢^n(z) ∩ F_C]` for all `n ≥ 1`, `z ∈ A_{1/4,1/3}(0)`. -/
theorem prop_5_3_of_prop48 {γ α A β : ℝ} (C : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) (hA : 0 < A) (hα : α < Q γ)
    (hβ : 0 ≤ β) :
    ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s → ∃ K₀ : ℝ,
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → K₀ ≤ p.K → IsStrongLQGMetric γ p.D →
      ∀ {L : ℝ}, 0 < L → Prop48Lower p.withK L →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P →
        Meas410 p.withK (P.map h) (Trace.c7can p.A L) P h →
        HoutHinMarkovAll p.withK (P.map h) (Trace.c7can p.A L) P h →
        (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ),
          P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z) ≤
            ENNReal.ofReal (C₁ * epsJ n ^ β) * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z)) →
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ),
        ENNReal.ofReal c * P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z) ≤
          P (h ⁻¹' (calGn p (P.map h) (Trace.c7can p.A L) s β n z ∩ FC p C)) := by
  obtain ⟨S, hS1, hS⟩ := lemma_5_5_of_prop48 (γ := γ) (α := α) (A := A) (β := β) C hγ0 hγ2 hA hα hβ
  refine ⟨S, hS1, fun s hs => ?_⟩
  obtain ⟨R, hR, h55⟩ := hS s hs
  refine ⟨kZero A γ R, fun p hγ hα' hA' hK hD L hL hPK Ω _ P _ h hh hMK hHHK ⟨C₁, hC₁, hup⟩ => ?_⟩
  obtain ⟨c, hc, hcP⟩ := h55 p hγ hα' hA' hK hD hL hPK P h hh hMK hHHK
  refine ⟨c / C₁, div_pos hc hC₁, fun n hn z hz => ?_⟩
  have h5 := hcP z hz n hn
  have h6 := hup n hn z hz
  have hp := epsJ_rpow_pos β n
  have h7 : ENNReal.ofReal (c * epsJ n ^ β) * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) ≤
      P (h ⁻¹' (calGn p (P.map h) (Trace.c7can p.A L) s β n z ∩ FC p C)) :=
    le_trans (mul_le_mul' le_rfl (measure_mono (preimage_mono (En_subset_Enm_two p _ _ z hn)))) h5
  refine le_trans ?_ h7
  calc ENNReal.ofReal (c / C₁) * P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z)
      ≤ ENNReal.ofReal (c / C₁) * (ENNReal.ofReal (C₁ * epsJ n ^ β) *
          P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z)) := mul_le_mul' le_rfl h6
    _ = ENNReal.ofReal (c * epsJ n ^ β) * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (div_pos hc hC₁).le]
      congr 2
      field_simp

end LQGBallBdyDim
