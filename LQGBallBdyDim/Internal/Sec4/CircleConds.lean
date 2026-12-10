import LQGBallBdyDim.Internal.Sec4.Scales

/-!
# §4.1: conditions 1, 2 and 5 of `E_{z,j}` (circle averages, Dirichlet pairing)

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1296-L1310).  All conditions are sets of fields
`f : DistC` (design note `review/plans/S1-events-design.md`).

* `EvPar` : the parameters `(γ, D, α, A, K)` of the events (the metric `D : DistC → ContMetric`
  is a variable of the statements; `K` enters only at `j = 1`).
* `cond1` : `|f_{ε_j}(z) - f_{ε_{j-1}}(z) - α log(ε_{j-1}/ε_j)| ≤ A [log(ε_{j-1}/ε_j)]^{3/4}`.
* `cond2` : `sup_{r ∈ [ε_j, ε_{j-1}/3]} |f_r(z) - f_{ε_{j-1}}(z) - α log(ε_{j-1}/r)| ≤ (K or A) T^{3/4}`;
  the supremum over `r` is taken over the rational radii (`ratRadii`; equal to the supremum over all radii
  for fields with continuous circle averages, i.e. a.s.).
* `cond5` : `|(f, φ_{z,j})_∇| ≤ (K or A)` with `(f, φ)_∇ = ⟨f, -Δφ/(2π)⟩` (`GM.dirInner`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- parameters of the short-range events: `γ`, the metric `D`, `α`, and the constants `A`, `K`
(`K ≥ A`; `K` replaces `A` in conditions 2, 5, 6 at `j = 1`). -/
structure EvPar where
  γ : ℝ
  D : DistC → ContMetric
  α : ℝ
  A : ℝ
  K : ℝ

namespace EvPar

/-- the constant `K` if `j = 1`, else `A` -/
def kA (p : EvPar) (j : ℕ) : ℝ := if j = 1 then p.K else p.A

end EvPar

variable (p : EvPar)

/-- Condition 1 (α-thickness at the scale endpoints). -/
def cond1 (z : ℂ) (j : ℕ) : Set DistC :=
  {f | |circleAvg f (epsJ j) z - circleAvg f (epsJ (j - 1)) z - p.α * logGap j| ≤
    p.A * logGap j ^ ((3 : ℝ) / 4)}

/-- Condition 2 (α-thickness at all intermediate radii, rational radii). -/
def cond2 (z : ℂ) (j : ℕ) : Set DistC :=
  {f | ∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3),
    |circleAvg f r z - circleAvg f (epsJ (j - 1)) z - p.α * Real.log (epsJ (j - 1) / r)| ≤
      p.kA j * logGap j ^ ((3 : ℝ) / 4)}

/-- Condition 5 (Dirichlet pairing with the bump `φ_{z,j}`). -/
def cond5 (z : ℂ) (j : ℕ) : Set DistC :=
  {f | |GM.dirInner f (phiZJ z j)| ≤ p.kA j}

theorem measurableSet_cond1 (z : ℂ) (j : ℕ) : MeasurableSet (cond1 p z j) := by
  have h1 := measurable_circleAvg_left (epsJ j) z
  have h2 := measurable_circleAvg_left (epsJ (j - 1)) z
  exact measurableSet_le (continuous_abs.measurable.comp ((h1.sub h2).sub_const _))
    measurable_const

theorem measurableSet_cond2 (z : ℂ) (j : ℕ) : MeasurableSet (cond2 p z j) := by
  have : cond2 p z j = ⋂ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3),
      {f | |circleAvg f r z - circleAvg f (epsJ (j - 1)) z -
        p.α * Real.log (epsJ (j - 1) / r)| ≤ p.kA j * logGap j ^ ((3 : ℝ) / 4)} := by
    ext f; simp [cond2]
  rw [this]
  refine MeasurableSet.biInter (countable_ratRadii _ _) fun r _ => ?_
  have h1 := measurable_circleAvg_left r z
  have h2 := measurable_circleAvg_left (epsJ (j - 1)) z
  exact measurableSet_le (continuous_abs.measurable.comp ((h1.sub h2).sub_const _))
    measurable_const

theorem measurableSet_cond5 (z : ℂ) (j : ℕ) : MeasurableSet (cond5 p z j) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_evalDist _)) measurable_const

end LQGBallBdyDim
