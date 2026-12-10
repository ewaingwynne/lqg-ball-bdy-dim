import LQGBallBdyDim.Internal.Sec4.Sec42.Locality

/-!
# Proposition 4.8 (lower bound (4.11)) as a named hypothesis

`Prop48Lower p L` is the quantitative content of (4.11) of Proposition 4.8 (Gwynne, arXiv
1909.08588) in the form consumed by Lemma 4.9:

* for each `ζ > 0` there is a constant `b > 0` (depending only on `p`, `L`, `ζ`: this is the
  uniformity "the rate of the `o_j(1)` depends only on `A, L, K, α, γ`") such that, for every
  probability space carrying a normalised whole-plane GFF `h` and every `z ∈ B_{1/3}(0)`:
  * `P[E_{z,0}] ≥ b`;
  * for **every** `j ≥ 1` (the repair S2-F1 of the source audit: the printed `o_j(1)` clause says
    nothing about finitely many `j`, so the finitely many initial scales are absorbed in `b`),
    `P[E_{z,j} ∩ H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}] ≥ b (ε_j/ε_{j-1})^{α²/2 + ζ}`.

The events use `μ = Law(h)` and `c7 = c7can A L`, as in the rest of Section 4.
The restriction to `z ∈ B_{1/3}(0)` is the repair S2-P6 (it is the only range used).

This statement is *not* proved in this file (it is Proposition 4.8, proved in Section 6.4); it is
an explicit hypothesis of `lemma_4_9_lower_of_prop48`.  No non-vacuity lemma is available: any
satisfiability proof would amount to proving Proposition 4.8 itself.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

/-- (4.11) of Proposition 4.8, in the `∃ b` form with `ζ`-loss (see the module docstring). -/
def Prop48Lower (p : EvPar) (L : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ b : ℝ, 0 < b ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
      IsNormalizedWPGFF h P → ∀ z : ℂ, ‖z‖ < 1 / 3 →
        ENNReal.ofReal b ≤ P (h ⁻¹' Ez0 p (P.map h) z) ∧
        ∀ j : ℕ, 1 ≤ j →
          ENNReal.ofReal (b * (epsJ j / epsJ (j - 1)) ^ (p.α ^ 2 / 2 + ζ)) ≤
            P (h ⁻¹' (Ezj p (P.map h) (Trace.c7can p.A L) z j ∩ Hout p z (j - 1) ∩ Hin p z (j - 1)))

end LQGBallBdyDim
