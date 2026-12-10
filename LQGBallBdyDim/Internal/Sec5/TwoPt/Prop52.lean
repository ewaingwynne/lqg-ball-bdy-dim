import LQGBallBdyDim.Internal.Sec5.TwoPt.Lemma511
import LQGBallBdyDim.Internal.Sec5.TwoPt.Asymp
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Final

/-!
# §5.2: Lemma 5.11 and Proposition 5.2 (two-point estimate)

Gwynne, arXiv:1909.08588, Lemma 5.11 and Proposition 5.2 (`source/paper.txt` L2192-L2200, L2518-L2805), audit
S3-09 to S3-15.

`prop_5_2`: all inputs from Section 4 are discharged (`section4_package`, `meas410`, `houtHinMarkovAll`).  For
`ζ > 0` there is `C` with, for all `m ≥ 5`, `n ≥ m + 2`, `z, w ∈ A_{1/4,1/3}(0)`, `ε_{m+1} ≤ |z - w| ≤ ε_m`:

  `P[𝒢^n(z) ∩ 𝒢^n(w)] ≤ C ε_m^{-(α²/2 + ξ(Q-α) + ζ)} P[𝒢^n(z)] P[𝒢^n(w)]`.

Proof: `lemma_5_11_core` (Lemmas 5.13/5.14 + the Cameron-Martin step) bounds the left side by
`ε_n^{2β} ε_{m+2}^{-ξ(Q-α)-ξχ} P[slice(z) ∩ slice(w)]`; `lemma_5_12` bounds the slice probability by
`ε_m^{-(α²/2+ζ/2)} P[E^n(z)] P[E^n(w)]`; Lemma 5.5 gives `P[𝒢^n(z)] ≥ c ε_n^β P[E^n_2(z)] ≥ c ε_n^β P[E^n(z)]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus)

namespace LQGBallBdyDim

theorem ennreal_cancel {X Y : ℝ≥0∞} {u v : ℝ} (hu : 0 < u) (h : X * ENNReal.ofReal u ≤ ENNReal.ofReal v * Y) :
    X ≤ ENNReal.ofReal (v / u) * Y := by
  have hinv : ENNReal.ofReal u * (ENNReal.ofReal u)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top
  calc X = X * ENNReal.ofReal u * (ENNReal.ofReal u)⁻¹ := by rw [mul_assoc, hinv, mul_one]
    _ ≤ ENNReal.ofReal v * Y * (ENNReal.ofReal u)⁻¹ := mul_le_mul' h le_rfl
    _ = ENNReal.ofReal (v / u) * Y := by
        rw [ENNReal.ofReal_div_of_pos hu, div_eq_mul_inv]; ring

theorem rpow_ident (q ξχ s' t : ℝ) (m : ℕ) :
    epsJ (m + 2) ^ (-q - ξχ) * epsJ m ^ (-s') =
      Real.exp (q * (Lscale (m + 2) - Lscale m) + ξχ * Lscale (m + 2) - t * Lscale m) *
        epsJ m ^ (-(s' + q + t)) := by
  rw [epsJ_rpow, epsJ_rpow, epsJ_rpow, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem prop_5_2_of_pkg {γ α β A₀ L₀ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hβ : 0 ≤ β) (hA₀ : 0 < A₀) (hL₀ : 1 ≤ L₀)
    (H : ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → A₀ ≤ p.K → Prop48Lower p L₀) :
    ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s → ∃ R : ℝ, 0 < R ∧
      ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → kZero A₀ γ R ≤ p.K →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
        ∀ (z w : ℂ) (m n : ℕ), 5 ≤ m → m + 2 ≤ n → z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) →
          w ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) → epsJ (m + 1) ≤ ‖z - w‖ → ‖z - w‖ ≤ epsJ m →
        P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z ∩
            h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w) ≤
          ENNReal.ofReal (C * epsJ m ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ))) *
            (P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z) *
              P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w)) := by
  obtain ⟨S, hS1, hS⟩ := lemma_5_5_of_prop48 (α := α) (A := A₀) (β := β) hγ0 hγ2 hA₀ hα hβ
  refine ⟨S, hS1, fun s hs => ?_⟩
  obtain ⟨R, hR, hR5⟩ := hS 0 s hs
  refine ⟨R, hR, fun p hpγ hpD hpα hpA hK Ω _ P _ h hh ζ hζ => ?_⟩
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
  have hKA : A₀ ≤ p.K := le_trans (by have := kZero_ge_one A₀ γ R; linarith) hK
  have hK0 : 0 ≤ p.K := le_trans hA₀.le hKA
  have hP : Prop48Lower p L₀ := H p hpγ hpD hpα hpA hKA
  have hPK : Prop48Lower p.withK L₀ := H p.withK hpγ hpD hpα hpA (by show A₀ ≤ p.A; rw [hpA])
  have hL0 : 0 < L₀ := lt_of_lt_of_le one_pos hL₀
  have hM := meas410 hD' hh (P.map h) L₀
  have hMK : Meas410 p.withK (P.map h) (Trace.c7can p.A L₀) P h := meas410 (p := p.withK) hD' hh (P.map h) L₀
  have hHHK : HoutHinMarkovAll p.withK (P.map h) (Trace.c7can p.A L₀) P h :=
    houtHinMarkovAll (p := p.withK) hD' hh L₀
  obtain ⟨c, hc, h55⟩ := hR5 p hpγ hpα hpA hK (by rw [← hpγ]; exact hD') hL0 hPK P h hh hMK hHHK
  obtain ⟨C₁₂, hC₁₂, h512⟩ := lemma_5_12 p hD' hL₀ hP (ζ' := ζ / 2) (by positivity)
  obtain ⟨χ, hχ0, hχ1, h511⟩ := lemma_5_11_core (α := α) hγ0 hγ2 hA₀
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hEn : 0 < Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42) := Real.exp_pos _
  have hC514 : 0 < C514 γ A₀ 1 := C514_pos hγ0 hA₀
  set cc : ℝ := Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42) * (C514 γ A₀ 1 * C514 γ A₀ 1 *
    epsJ 1 ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)) * C₁₂ / (c * c) with hcc
  have hcc0 : 0 < cc := by
    have := Real.rpow_pos_of_pos (epsJ_pos 1) (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)
    positivity
  obtain ⟨C, hC0, hCb⟩ := exists_bound_asymp (ξ := xiGamma γ) (q := xiGamma γ * (Q γ - α)) hξ hcc0
    (t := ζ / 2) (by positivity) hχ1
  refine ⟨C, hC0, fun z w m n hm hmn hz hw hd1 hd2 => ?_⟩
  have hz1 : 1 / 4 < ‖z‖ := by simpa using hz.1
  have hz3 : ‖z‖ < 1 / 3 := by simpa using hz.2
  have hw1 : 1 / 4 < ‖w‖ := by simpa using hw.1
  have hw3 : ‖w‖ < 1 / 3 := by simpa using hw.2
  have hn1 : 1 ≤ n := by omega
  set c7 := Trace.c7can p.A L₀ with hc7
  set μ := P.map h with hμ
  have hcore := h511 p hpγ hpα hpA hK0 hD' P h hh hM (z := z) (w := w) (m := m) (n := n) hm hmn hz1 hz3 hw1 hw3
    hd1 hd2 s β
  have hsl := h512 m n P h hh z w hz3 hw3 hd1 hd2
  rw [hpα] at hsl
  have hNz : P (h ⁻¹' En p μ c7 n z) ≤ P (h ⁻¹' Enm p μ c7 n 2 z) :=
    measure_mono (preimage_mono (En_subset_Enm p μ c7 z n 2 (by norm_num)))
  have hNw : P (h ⁻¹' En p μ c7 n w) ≤ P (h ⁻¹' Enm p μ c7 n 2 w) :=
    measure_mono (preimage_mono (En_subset_Enm p μ c7 w n 2 (by norm_num)))
  have h5z : ENNReal.ofReal (c * epsJ n ^ β) * P (h ⁻¹' Enm p μ c7 n 2 z) ≤
      P (h ⁻¹' calGn p μ c7 s β n z) :=
    (h55 z hz n hn1).trans (measure_mono (preimage_mono inter_subset_left))
  have h5w : ENNReal.ofReal (c * epsJ n ^ β) * P (h ⁻¹' Enm p μ c7 n 2 w) ≤
      P (h ⁻¹' calGn p μ c7 s β n w) :=
    (h55 w hw n hn1).trans (measure_mono (preimage_mono inter_subset_left))
  set X := P (h ⁻¹' calGn p μ c7 s β n z ∩ h ⁻¹' calGn p μ c7 s β n w) with hX
  set Gz := P (h ⁻¹' calGn p μ c7 s β n z)
  set Gw := P (h ⁻¹' calGn p μ c7 s β n w)
  set Nz := P (h ⁻¹' En p μ c7 n z)
  set Nw := P (h ⁻¹' En p μ c7 n w)
  have hεn : 0 < epsJ n ^ β := epsJ_rpow_pos β n
  have hεm : 0 < epsJ m ^ (-(α ^ 2 / 2 + ζ / 2)) := Real.rpow_pos_of_pos (epsJ_pos m) _
  have hu : 0 < (c * epsJ n ^ β) * (c * epsJ n ^ β) := by positivity
  -- the real constant
  set c1 := C514 γ A₀ 1 * epsJ n ^ β * epsJ 1 ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1) with hc1
  set c2 := C514 γ A₀ 1 * epsJ n ^ β *
    epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2)) with hc2
  have hc1p : 0 < c1 := by
    have := Real.rpow_pos_of_pos (epsJ_pos 1) (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)
    positivity
  have hc2p : 0 < c2 := by
    have := Real.rpow_pos_of_pos (epsJ_pos (m + 2)) (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2))
    positivity
  set V : ℝ := Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42) * (c1 * c2) *
    (C₁₂ * epsJ m ^ (-(α ^ 2 / 2 + ζ / 2))) with hV
  have hV0 : 0 < V := mul_pos (mul_pos hEn (mul_pos hc1p hc2p)) (mul_pos hC₁₂ hεm)
  have hstep : X * ENNReal.ofReal ((c * epsJ n ^ β) * (c * epsJ n ^ β)) ≤ ENNReal.ofReal V * (Gz * Gw) := by
    have e1 : X * ENNReal.ofReal ((c * epsJ n ^ β) * (c * epsJ n ^ β)) ≤
        (ENNReal.ofReal (Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42)) *
            (ENNReal.ofReal c1 * ENNReal.ofReal c2) *
          (ENNReal.ofReal (C₁₂ * epsJ m ^ (-(α ^ 2 / 2 + ζ / 2))) * (Nz * Nw))) *
          ENNReal.ofReal ((c * epsJ n ^ β) * (c * epsJ n ^ β)) := by
      refine mul_le_mul' ?_ le_rfl
      refine hcore.trans ?_
      exact mul_le_mul' le_rfl hsl
    refine e1.trans ?_
    have e2 : (ENNReal.ofReal (Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42)) *
            (ENNReal.ofReal c1 * ENNReal.ofReal c2) *
          (ENNReal.ofReal (C₁₂ * epsJ m ^ (-(α ^ 2 / 2 + ζ / 2))) * (Nz * Nw))) *
          ENNReal.ofReal ((c * epsJ n ^ β) * (c * epsJ n ^ β)) =
        ENNReal.ofReal V * ((ENNReal.ofReal (c * epsJ n ^ β) * Nz) * (ENNReal.ofReal (c * epsJ n ^ β) * Nw)) := by
      have hVeq : ENNReal.ofReal V = ENNReal.ofReal (Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42)) *
          (ENNReal.ofReal c1 * ENNReal.ofReal c2) * ENNReal.ofReal (C₁₂ * epsJ m ^ (-(α ^ 2 / 2 + ζ / 2))) := by
        rw [hV, ENNReal.ofReal_mul (mul_nonneg hEn.le (mul_nonneg hc1p.le hc2p.le)),
          ENNReal.ofReal_mul hEn.le, ENNReal.ofReal_mul hc1p.le]
      rw [hVeq, ENNReal.ofReal_mul (mul_pos hc hεn).le]
      ring
    rw [e2]
    exact mul_le_mul' le_rfl (mul_le_mul' ((mul_le_mul' le_rfl hNz).trans h5z) ((mul_le_mul' le_rfl hNw).trans h5w))
  have hX1 := ennreal_cancel hu hstep
  refine hX1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  -- the real inequality `V / u ≤ C ε_m^{-(...)}`
  have hid : V / ((c * epsJ n ^ β) * (c * epsJ n ^ β)) =
      cc * (epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2)) *
        epsJ m ^ (-(α ^ 2 / 2 + ζ / 2))) := by
    rw [hV, hc1, hc2, hcc]
    field_simp
  rw [hid, rpow_ident (xiGamma γ * (Q γ - α)) (xiGamma γ * χ (m + 2)) (α ^ 2 / 2 + ζ / 2) (ζ / 2) m]
  have hb := hCb m
  have e3 : α ^ 2 / 2 + ζ / 2 + xiGamma γ * (Q γ - α) + ζ / 2 =
      α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ := by ring
  rw [e3]
  have hpos := Real.rpow_pos_of_pos (epsJ_pos m) (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ))
  calc cc * (Real.exp _ * epsJ m ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ)))
      = (cc * Real.exp (xiGamma γ * (Q γ - α) * (Lscale (m + 2) - Lscale m) +
          xiGamma γ * χ (m + 2) * Lscale (m + 2) - ζ / 2 * Lscale m)) *
        epsJ m ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ)) := by ring
    _ ≤ C * epsJ m ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ)) := mul_le_mul_of_nonneg_right hb hpos.le


theorem prop_5_2 {γ α β : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hβ : 0 ≤ β) :
    ∃ A₀ L₀ S : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ 1 < S ∧ ∀ s : ℝ, S < s → ∃ R : ℝ, 0 < R ∧
      ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → kZero A₀ γ R ≤ p.K →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧
        ∀ (z w : ℂ) (m n : ℕ), 5 ≤ m → m + 2 ≤ n → z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) →
          w ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) → epsJ (m + 1) ≤ ‖z - w‖ → ‖z - w‖ ≤ epsJ m →
        P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z ∩
            h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w) ≤
          ENNReal.ofReal (C * epsJ m ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ))) *
            (P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z) *
              P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w)) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := section4_package hγ0 hγ2 hD hα
  obtain ⟨S, hS1, hS⟩ := prop_5_2_of_pkg hγ0 hγ2 hD hα hβ hA₀ hL₀ (fun p a b c d e => (H p a b c d e).1)
  exact ⟨A₀, L₀, S, hA₀, hL₀, hS1, hS⟩

end LQGBallBdyDim
