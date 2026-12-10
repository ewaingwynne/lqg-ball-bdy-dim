import LQGBallBdyDim.Internal.Sec6.Sec64.Edag
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma63Major
import LQGBallBdyDim.Internal.Sec6.Sec64.CondProb

/-!
# Lemma 6.12: `P[E^†_{z,j}] ≥ 1 - ε` for `A` large

Gwynne, arXiv:1909.08588, Lemma 6.12 (`source/paper.txt` L3655-L3680): by Lemma 6.3 (here the majorant form
`lemma_6_3_major`, constants depending only on `γ`), Chebyshev's inequality and the geometric decay of the
thresholds `A e^{-κ k} ε_{j-1}^{ξQ}` against the scale factors `dagB j k ^ ξQ ∝ e^{-kξQ/2}`: for a
decay rate `κ < ξQ/2` (`κ = (ξQ - ζ)/2`) the failure probabilities of the annuli
sum to at most `M A^{-η} / (1 - e^{-(ξQ/2-κ)η})`, uniformly in `j` and `z`.
The statement is for every `ε > 0` (the paper takes `ε = p_0/100`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem dagB_pow_le {j k : ℕ} (hj : 1 ≤ j) (hk : k < dagM j) {A s ξQ κ : ℝ} (hs : s = ξQ / 2 - κ)
    (hA : 0 ≤ A) (hξQ : 0 ≤ ξQ) :
    dagB j k ^ ξQ * (A * (3 / Real.exp 1) ^ ξQ * Real.exp (k * s)) ≤
      A * Real.exp (-(κ * k)) * epsJ (j - 1) ^ ξQ := by
  have hε := epsJ_pos (j - 1)
  have hle := dagB_le_exp_mul hj hk
  have hr := dagB_pos j k
  have h1 : dagB j k ^ ξQ ≤ (Real.exp 1 * (epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)))) ^ ξQ :=
    Real.rpow_le_rpow hr.le hle hξQ
  have hc : 0 ≤ A * (3 / Real.exp 1) ^ ξQ * Real.exp (k * s) := by positivity
  refine (mul_le_mul_of_nonneg_right h1 hc).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), Real.mul_rpow (by positivity) (Real.exp_pos _).le,
    Real.div_rpow hε.le (by norm_num), Real.div_rpow (by norm_num) (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have h3 : (3 : ℝ) ^ ξQ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h4 : Real.exp (1 * ξQ) ≠ 0 := (Real.exp_pos _).ne'
  have h5 : Real.exp (-(↑k / 2) * ξQ) * Real.exp (↑k * s) = Real.exp (-(κ * ↑k)) := by
    rw [← Real.exp_add]; congr 1; rw [hs]; ring
  calc Real.exp (1 * ξQ) * (epsJ (j - 1) ^ ξQ / 3 ^ ξQ * Real.exp (-(↑k / 2) * ξQ)) *
        (A * (3 ^ ξQ / Real.exp (1 * ξQ)) * Real.exp (↑k * s))
      = A * epsJ (j - 1) ^ ξQ * (Real.exp (-(↑k / 2) * ξQ) * Real.exp (↑k * s)) := by
        field_simp
    _ = _ := by rw [h5]; ring

/-- **Lemma 6.12.**  For `κ < ξQ/2` and every `ε > 0` there is `A₀` (depending only on `γ`, `κ`, `ε` and the
metric) such that for all `A ≥ A₀`, all whole-plane GFFs `h` with a jointly continuous circle-average version
`H`, all `z ∈ ℂ` and `j ∈ ℕ`: `P[E^†_{z,j}] ≥ 1 - ε`. -/
theorem lemma_6_12 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {κ : ℝ} (hκ : κ < xiGamma γ * Q γ / 2) :
    ∀ ε : ℝ, 0 < ε → ∃ A0 : ℝ, 0 < A0 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P →
      ∀ {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H) (p : EvPar), p.D = Dm → p.γ = γ →
      A0 ≤ p.A → ∀ (z : ℂ) (j : ℕ), 1 ≤ j → 1 - ENNReal.ofReal ε ≤ P (EdagΩ p κ hH z j) := by
  intro ε hε
  obtain ⟨η, hη, H0⟩ := lemma_6_3_major hγ0 hγ2 hD
  have ha0 : 0 < Real.exp (-1) := Real.exp_pos _
  have ha1 : Real.exp (-1) < 1 := (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num))
  obtain ⟨M, hMtop, HM⟩ := H0 _ ha0 ha1
  set ξQ : ℝ := xiGamma γ * Q γ with hξQ
  set s : ℝ := ξQ / 2 - κ with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  set q : ℝ := Real.exp (-(s * η)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith))
  set Mr : ℝ := M.toReal with hMr
  have hMr0 : 0 ≤ Mr := ENNReal.toReal_nonneg
  set X : ℝ := (Mr / ((1 - q) * ε)) ^ (1 / η) with hX
  have h3pos : 0 < (3 / Real.exp 1 : ℝ) ^ ξQ := Real.rpow_pos_of_pos (by positivity) _
  have hX0 : 0 ≤ X := Real.rpow_nonneg (by have : 0 < 1 - q := by linarith
                                           positivity) _
  set A0 : ℝ := max (X / (3 / Real.exp 1) ^ ξQ) 1 with hA0
  have hA0pos : 0 < A0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨A0, hA0pos, ?_⟩
  intro Ω _ P _ h hh H hH p hp hpγ hA z j hj
  have hApos : 0 < p.A := lt_of_lt_of_le hA0pos hA
  set N := dagM j with hN
  -- the majorants
  have key : ∀ k : ℕ, k < N → ∃ G : Ω → ℝ≥0∞, AEMeasurable G P ∧
      (∀ᵐ ω ∂P, ENNReal.ofReal (dagB j k ^ (-(xiGamma γ * Q γ))) *
        Blueprint.internalDiam (Dm (addFun (h ω) (latF hH z j ω)))
          (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)
          (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ) ≤ G ω) ∧
      ∫⁻ ω, G ω ^ η ∂P ≤ M := by
    intro k hk
    refine HM P hh hH z (dagB j k) (dagB_pos j k) (latF hH z j) (Filter.Eventually.of_forall fun ω w hw => ?_)
    exact latF_apply_of_mem hj hw
  choose! G hGm hGb hGint using key
  set c : ℝ := p.A * (3 / Real.exp 1) ^ ξQ with hc
  have hc0 : 0 < c := by positivity
  have hξQ0 : 0 ≤ ξQ := by
    have := Params.xi_pos hγ0
    have := Q_pos hγ0
    positivity
  set t : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (c * Real.exp (k * s)) with ht
  -- the good event
  set S : ℕ → Set Ω := fun k => {ω | G k ω ≤ t k} with hSdef
  have hsub : (⋂ k ∈ Finset.range N, S k) ≤ᵐ[P] EdagΩ p κ hH z j := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range N, ENNReal.ofReal (dagB j k ^ (-(xiGamma γ * Q γ))) *
        Blueprint.internalDiam (Dm (addFun (h ω) (latF hH z j ω)))
          (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)
          (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ) ≤ G k ω := by
      rw [Filter.eventually_all_finset]
      intro k hk
      exact (hGb k (Finset.mem_range.1 hk))
    filter_upwards [hall] with ω hω hmem k hk
    have h1 := hω k hk
    have h2 : G k ω ≤ t k := by
      have := mem_iInter₂.1 hmem k hk
      exact this
    have hr := dagB_pos j k
    have h3 : Blueprint.internalDiam (p.D (addFun (h ω) (latF hH z j ω)))
        (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)
        (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ) ≤
        ENNReal.ofReal (dagB j k ^ (xiGamma γ * Q γ)) * t k := by
      rw [hp]
      calc _ = ENNReal.ofReal (dagB j k ^ (xiGamma γ * Q γ)) *
            (ENNReal.ofReal (dagB j k ^ (-(xiGamma γ * Q γ))) * Blueprint.internalDiam (Dm (addFun (h ω) (latF hH z j ω)))
              (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)
              (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
            simp
        _ ≤ _ := mul_le_mul' le_rfl (h1.trans h2)
    refine h3.trans ?_
    rw [ht]
    simp only
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hpγ]
    exact dagB_pow_le hj (Finset.mem_range.1 hk) hs hApos.le hξQ0
  -- Chebyshev for each annulus
  have hcheb : ∀ k ∈ Finset.range N, P (S k)ᶜ ≤ ENNReal.ofReal (Mr / (c ^ η) * q ^ k) := by
    intro k hk
    have hkN := Finset.mem_range.1 hk
    have hcpos : 0 < c * Real.exp (k * s) := by positivity
    have htη : t k ^ η = ENNReal.ofReal ((c * Real.exp (k * s)) ^ η) := by
      rw [ht]; simp only; rw [ENNReal.ofReal_rpow_of_pos hcpos]
    have hsub' : (S k)ᶜ ⊆ {ω | t k ^ η ≤ G k ω ^ η} := by
      intro ω hω
      have : t k < G k ω := by simpa [hSdef] using hω
      exact (ENNReal.rpow_lt_rpow this hη).le
    have hne0 : t k ^ η ≠ 0 := by
      rw [htη]; exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hcpos _)).ne'
    have hnetop : t k ^ η ≠ ∞ := by rw [htη]; exact ENNReal.ofReal_ne_top
    calc P (S k)ᶜ ≤ P {ω | t k ^ η ≤ G k ω ^ η} := measure_mono hsub'
      _ ≤ (∫⁻ ω, G k ω ^ η ∂P) / t k ^ η := meas_ge_le_lintegral_div ((hGm k hkN).pow_const η) hne0 hnetop
      _ ≤ M / t k ^ η := by gcongr; exact hGint k hkN
      _ = ENNReal.ofReal (Mr / ((c * Real.exp (k * s)) ^ η)) := by
          rw [htη, ← ENNReal.ofReal_toReal hMtop.ne]
          rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hcpos _)]
      _ = ENNReal.ofReal (Mr / (c ^ η) * q ^ k) := by
          congr 1
          rw [Real.mul_rpow hc0.le (Real.exp_pos _).le, ← Real.exp_mul, hq, ← Real.exp_nat_mul]
          have he : Real.exp (↑k * -(s * η)) = (Real.exp (↑k * s * η))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          rw [he]
          have : 0 < c ^ η := Real.rpow_pos_of_pos hc0 _
          field_simp
  -- union bound
  have hunion := measure_inter_ge (μ := P) (Finset.range N) S
  have hsum : ∑ k ∈ Finset.range N, P (S k)ᶜ ≤ ENNReal.ofReal ε := by
    calc ∑ k ∈ Finset.range N, P (S k)ᶜ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (Mr / (c ^ η) * q ^ k) :=
          Finset.sum_le_sum hcheb
      _ = ENNReal.ofReal (∑ k ∈ Finset.range N, Mr / (c ^ η) * q ^ k) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity).symm
      _ ≤ ENNReal.ofReal ε := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_sum]
          have hgeo : ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ :=
            sum_le_hasSum (Finset.range N) (fun k _ => by positivity)
              (hasSum_geometric_of_lt_one hq0.le hq1)
          have hcη : Mr / ((1 - q) * ε) ≤ c ^ η := by
            have hcA : X ≤ c := by
              have : X / (3 / Real.exp 1) ^ ξQ ≤ p.A := (le_max_left _ _).trans hA
              rw [hc]; calc X = X / (3 / Real.exp 1) ^ ξQ * (3 / Real.exp 1) ^ ξQ := by field_simp
                _ ≤ p.A * (3 / Real.exp 1) ^ ξQ := mul_le_mul_of_nonneg_right this h3pos.le
            calc Mr / ((1 - q) * ε) = X ^ η := by
                  rw [hX, ← Real.rpow_mul (by have : 0 < 1 - q := by linarith
                                              positivity)]
                  rw [one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one]
              _ ≤ c ^ η := Real.rpow_le_rpow hX0 hcA hη.le
          have h1q : 0 < 1 - q := by linarith
          have hcηpos : 0 < c ^ η := Real.rpow_pos_of_pos hc0 _
          calc Mr / c ^ η * ∑ k ∈ Finset.range N, q ^ k ≤ Mr / c ^ η * (1 - q)⁻¹ :=
                mul_le_mul_of_nonneg_left hgeo (by positivity)
            _ ≤ ε := by
                have hle : Mr ≤ c ^ η * ((1 - q) * ε) := (div_le_iff₀ (by positivity)).1 hcη
                rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
                nlinarith [hle]
  calc 1 - ENNReal.ofReal ε ≤ 1 - ∑ k ∈ Finset.range N, P (S k)ᶜ := tsub_le_tsub_left hsum _
    _ ≤ P (⋂ k ∈ Finset.range N, S k) := hunion
    _ ≤ P (EdagΩ p κ hH z j) := measure_mono_ae hsub

end LQGBallBdyDim
