import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48C10Proof
import LQGBallBdyDim.Internal.Sec6.Sec64.HHLocFinal

/-!
# Proposition 4.8, conditional only on `Prop48DagLoc`

`Prop48HHLoc` (Lemma 4.6, `prop48_hhloc`) and `Prop48C10` (Lemmas 4.5/4.6 Markov property, `prop48_c10`) are
proved, so `prop_4_8_of_cond10` only keeps the hypothesis `Prop48DagLoc` (the consequence (6.29) of Lemma 6.7).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory LQGMetric

namespace LQGBallBdyDim

/-- **Proposition 4.8, conditional on `Prop48DagLoc`.** -/
theorem prop_4_8_of_dag {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hDag : Prop48DagLoc γ Dm) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K → Prop48Lower p L₀ :=
  prop_4_8_of_cond10 hγ0 hγ2 hD hα hDag (prop48_hhloc hD) (prop48_c10 hD)

end LQGBallBdyDim
