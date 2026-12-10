import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48ConsumeDag
import LQGBallBdyDim.Internal.Sec6.Sec64.DagMain

/-!
# Proposition 4.8 and Lemmas 4.9 (lower bound), 4.10, unconditionally

Gwynne, arXiv:1909.08588, Proposition 4.8, Lemma 4.9 (lower bound of (4.12)) and Lemma 4.10 (second inequality
of (4.13)).  The last remaining locality input `Prop48DagLoc` is `prop48DagLoc`, so the `_of_dag` results become
unconditional.  `section4_package` states all three with one choice of the constants `A₀, L₀`, which is the form
consumed in Section 5 (the events `E^n(z)` there use the same `A, L` as Proposition 4.8).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- **Proposition 4.8** (lower bound (4.11) and `P[E_{z,0}] ≳ 1`), unconditional. -/
theorem prop_4_8 {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K → Prop48Lower p L₀ :=
  prop_4_8_of_dag hγ0 hγ2 hD hα (prop48DagLoc hγ0 hγ2 hD)

/-- Proposition 4.8 together with the lower bound of Lemma 4.9 and Lemma 4.10, for one choice of `A₀, L₀`. -/
theorem section4_package {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K →
      Prop48Lower p L₀ ∧
      (∀ {ζ : ℝ}, 0 < ζ →
        ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P) (z : ℂ) (_hz : ‖z‖ < 1 / 3),
          ENNReal.ofReal (epsJ n ^ (p.α ^ 2 / 2 + ζ)) ≤
            P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n z)) ∧
      (∀ {ζ' : ℝ}, 0 < ζ' →
        ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
          [IsProbabilityMeasure P] (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P) (z w : ℂ)
          (_hz : ‖z‖ < 1 / 3) (_hw : ‖w‖ < 1 / 3) (_hd1 : epsJ (m + 1) ≤ ‖z - w‖) (_hd2 : ‖z - w‖ ≤ epsJ m),
          P ((h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) (m - 1) 3 z ∩
                h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) (m - 1) 3 w) ∩
              (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) n (m + 3) z ∩
                h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) n (m + 3) w)) ≤
            ENNReal.ofReal (epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) *
              (P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n z) *
                P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n w))) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := prop_4_8 hγ0 hγ2 hD hα
  refine ⟨A₀, L₀, hA₀, hL₀, fun p hpγ hpD hpα hpA hK => ⟨H p hpγ hpD hpα hpA hK, ?_, ?_⟩⟩
  · intro ζ hζ
    have hD' : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
    obtain ⟨N, hN⟩ := lemma_4_9_lower_of_prop48 p hD' (lt_of_lt_of_le one_pos hL₀)
      (H p hpγ hpD hpα hpA hK) hζ
    refine ⟨N, fun n hn Ω _ P _ h hh z hz => ?_⟩
    exact hN n hn P h hh (meas410 hD' hh _ L₀) z hz
      (fun m => houtHinMarkovAll hD' hh L₀ z hz m (m + 1) le_rfl)
  · intro ζ' hζ'
    have hD' : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
    obtain ⟨M, hM⟩ := lemma_4_10 p hD' hL₀ (H p hpγ hpD hpα hpA hK) hζ'
    refine ⟨M, fun m hm n Ω _ P _ h hh z w hz hw hd1 hd2 => ?_⟩
    exact hM m hm n P h hh (meas410 hD' hh _ L₀) (houtHinMarkovAll hD' hh L₀) z w hz hw hd1 hd2

end LQGBallBdyDim
