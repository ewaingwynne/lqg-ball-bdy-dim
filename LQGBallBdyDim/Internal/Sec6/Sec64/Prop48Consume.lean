import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Main
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma49Lower
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma410

/-!
# Proposition 4.8 feeds Lemmas 4.9 (lower bound) and 4.10

Gwynne, arXiv:1909.08588, Lemmas 4.9 and 4.10: the conditional theorem `prop_4_8_of_cond10` supplies the
hypothesis `Prop48Lower p L₀` of `lemma_4_9_lower_of_prop48` and `lemma_4_10`, for parameters `p` with
`p.A = A₀` and `p.K ≥ A₀` (constants depending only on `α, γ`).  The hypotheses `Meas410`, `HoutHinMarkov`
of the downstream lemmas are unchanged.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- **Lemma 4.9 (lower bound)** with `A, L` from Proposition 4.8 (conditional on the three locality statements). -/
theorem lemma_4_9_lower_of_cond10 {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hDag : Prop48DagLoc γ Dm)
    (hHH : Prop48HHLoc γ Dm) (hC10 : Prop48C10 γ Dm) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K → ∀ {ζ : ℝ}, 0 < ζ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P)
        (_hM : Meas410 p (P.map h) (Trace.c7can p.A L₀) P h) (z : ℂ) (_hz : ‖z‖ < 1 / 3)
        (_hHH : ∀ m, HoutHinMarkov p (P.map h) (Trace.c7can p.A L₀) P h z m (m + 1)),
        ENNReal.ofReal (epsJ n ^ (p.α ^ 2 / 2 + ζ)) ≤
          P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n z) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := prop_4_8_of_cond10 hγ0 hγ2 hD hα hDag hHH hC10
  refine ⟨A₀, L₀, hA₀, hL₀, fun p hpγ hpD hpα hpA hK ζ hζ => ?_⟩
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
  exact lemma_4_9_lower_of_prop48 p hD' (lt_of_lt_of_le one_pos hL₀) (H p hpγ hpD hpα hpA hK) hζ

/-- **Lemma 4.10 (4.13)** with `A, L` from Proposition 4.8 (conditional on the three locality statements). -/
theorem lemma_4_10_of_cond10 {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hDag : Prop48DagLoc γ Dm)
    (hHH : Prop48HHLoc γ Dm) (hC10 : Prop48C10 γ Dm) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K → ∀ {ζ' : ℝ}, 0 < ζ' →
      ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P)
        (_hM : Meas410 p (P.map h) (Trace.c7can p.A L₀) P h)
        (_hHH : HoutHinMarkovAll p (P.map h) (Trace.c7can p.A L₀) P h) (z w : ℂ) (_hz : ‖z‖ < 1 / 3)
        (_hw : ‖w‖ < 1 / 3) (_hd1 : epsJ (m + 1) ≤ ‖z - w‖) (_hd2 : ‖z - w‖ ≤ epsJ m),
        P ((h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) (m - 1) 3 z ∩
              h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) (m - 1) 3 w) ∩
            (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) n (m + 3) z ∩
              h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) n (m + 3) w)) ≤
          ENNReal.ofReal (epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) *
            (P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n z) *
              P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n w)) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := prop_4_8_of_cond10 hγ0 hγ2 hD hα hDag hHH hC10
  refine ⟨A₀, L₀, hA₀, hL₀, fun p hpγ hpD hpα hpA hK ζ' hζ' => ?_⟩
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
  exact lemma_4_10 p hD' hL₀ (H p hpγ hpD hpα hpA hK) hζ'

end LQGBallBdyDim
