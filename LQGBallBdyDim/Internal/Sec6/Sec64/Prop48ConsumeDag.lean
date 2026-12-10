import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Consume
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48OfDag
import LQGBallBdyDim.Internal.Sec6.Sec64.HHMarkovFinal

/-!
# Lemmas 4.9 (lower bound) and 4.10 from the DAG locality statement alone

Gwynne, arXiv:1909.08588, Lemmas 4.9 and 4.10.  `Prop48Consume.lean` proves these results conditional on the
locality statements `Prop48HHLoc`, `Prop48C10` and the explicit hypotheses `Meas410`, `HoutHinMarkov(All)`.  All of
these are now theorems (`prop48_hhloc`, `prop48_c10`, `meas410`, `houtHinMarkovAll`), so the only remaining input is
the DAG locality `Prop48DagLoc`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- **Lemma 4.9 (lower bound)** with `A, L` from Proposition 4.8, conditional only on `Prop48DagLoc`. -/
theorem lemma_4_9_lower_of_dag {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hDag : Prop48DagLoc γ Dm) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K → ∀ {ζ : ℝ}, 0 < ζ →
      ∃ N : ℕ, ∀ n ≥ N, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P) (z : ℂ) (_hz : ‖z‖ < 1 / 3),
        ENNReal.ofReal (epsJ n ^ (p.α ^ 2 / 2 + ζ)) ≤
          P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n z) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := prop_4_8_of_dag hγ0 hγ2 hD hα hDag
  refine ⟨A₀, L₀, hA₀, hL₀, fun p hpγ hpD hpα hpA hK ζ hζ => ?_⟩
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
  obtain ⟨N, hN⟩ := lemma_4_9_lower_of_prop48 p hD' (lt_of_lt_of_le one_pos hL₀)
    (H p hpγ hpD hpα hpA hK) hζ
  refine ⟨N, fun n hn Ω _ P _ h hh z hz => ?_⟩
  exact hN n hn P h hh (meas410 hD' hh _ L₀) z hz
    (fun m => houtHinMarkovAll hD' hh L₀ z hz m (m + 1) le_rfl)

/-- **Lemma 4.10 (4.13)** with `A, L` from Proposition 4.8, conditional only on `Prop48DagLoc`. -/
theorem lemma_4_10_of_dag {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hDag : Prop48DagLoc γ Dm) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K → ∀ {ζ' : ℝ}, 0 < ζ' →
      ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P) (z w : ℂ) (_hz : ‖z‖ < 1 / 3)
        (_hw : ‖w‖ < 1 / 3) (_hd1 : epsJ (m + 1) ≤ ‖z - w‖) (_hd2 : ‖z - w‖ ≤ epsJ m),
        P ((h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) (m - 1) 3 z ∩
              h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) (m - 1) 3 w) ∩
            (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) n (m + 3) z ∩
              h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L₀) n (m + 3) w)) ≤
          ENNReal.ofReal (epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) *
            (P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n z) *
              P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L₀) n w)) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := prop_4_8_of_dag hγ0 hγ2 hD hα hDag
  refine ⟨A₀, L₀, hA₀, hL₀, fun p hpγ hpD hpα hpA hK ζ' hζ' => ?_⟩
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
  obtain ⟨M, hM⟩ := lemma_4_10 p hD' hL₀ (H p hpγ hpD hpα hpA hK) hζ'
  refine ⟨M, fun m hm n Ω _ P _ h hh z w hz hw hd1 hd2 => ?_⟩
  exact hM m hm n P h hh (meas410 hD' hh _ L₀) (houtHinMarkovAll hD' hh L₀) z w hz hw hd1 hd2
end LQGBallBdyDim
