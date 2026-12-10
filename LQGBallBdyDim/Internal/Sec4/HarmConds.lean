import LQGBallBdyDim.Internal.Sec4.HarmPart
import LQGBallBdyDim.Internal.Sec4.MetricConds

/-!
# §4.1: conditions 8, 9 of `E_{z,j}` and the events `H^{out}_{z,j}`, `H^{in}_{z,j}` (4.6)

Gwynne, arXiv:1909.08588, §4.1.1-4.1.2 (`source/paper.txt` L1316-L1340, L1520-L1545).

* `cond8 : sup_{u ∈ B_{ε_j/2}(z)} |𝔥_{z,j}(u)| ≤ A`, supremum over rational points (`harmBall`).
* `cond9 : sup_{A_{ε_j/3,ε_j/2}} |𝔥^{out}_{z,j}| ≤ A` and `sup_{A_{ε_{j-1}/2,ε_{j-1}}} |𝔥^{in}_{z,j-1}| ≤ A`
  (S2-T3: the printed `𝔥(z)` is a typo for `𝔥(u)`).
* `Hout p z j`, `Hin p z j`: (4.6).  The metric `D_{h^{out}}` is `D` applied to the field
  `h^{out} = h - h_{ε_j}(z) - 𝔥^{out}_{z,j}` (S2-G3: `D_{h^out}` is defined by Weyl scaling with the random
  continuous function `𝔥^{out}` and locality; applying `D` to the distribution `h^{out}` with the
  continuous extension `harmOutExt` of `𝔥^{out}` from `A_{ε/3,ε/2}` to `ℂ` is the same object a.s.).
  The circle averages of `h^{out}`: `(h^{out})_r(z) = h_r(z) - h_{ε_j}(z)` (the harmonic function `𝔥^{out}`
  has zero circle averages), and `(h^{in})_r(z) = h_r(z) - h_{ε_j}(z) - (h_{ε_j/3}(z) - h_{ε_j}(z))
  log(ε_j/r)/log 3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

variable (p : EvPar)

/-- Condition 8: `𝔥_{z,j} ∈ F_{z,j}` (sup over `B_{ε_j/2}(z)` bounded by `A`; `𝔥_{z,j}(z) = 0` is automatic). -/
def cond8 (z : ℂ) (j : ℕ) : Set DistC :=
  {f | ∀ u ∈ ratPts ∩ ball z (epsJ j / 2), |harmBall f z (epsJ j) u| ≤ p.A}

/-- Condition 9, first half: `sup_{A_{ε_j/3,ε_j/2}(z)} |𝔥^{out}_{z,j}| ≤ A`. -/
def cond9Out (z : ℂ) (j : ℕ) : Set DistC :=
  {f | ∀ u ∈ ratPts ∩ (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ),
      |harmOut f z (epsJ j / 3) (epsJ j) u| ≤ p.A}

/-- Condition 9, second half: `sup_{A_{ε_{j-1}/2,ε_{j-1}}(z)} |𝔥^{in}_{z,j-1}| ≤ A`. -/
def cond9In (z : ℂ) (j : ℕ) : Set DistC :=
  {f | ∀ u ∈ ratPts ∩ (Blueprint.annulus z (epsJ (j - 1) / 2) (epsJ (j - 1)) : Set ℂ),
      |harmIn f z (epsJ (j - 1) / 3) (epsJ (j - 1)) u| ≤ p.A}

/-- Condition 9. -/
def cond9 (z : ℂ) (j : ℕ) : Set DistC := cond9Out p z j ∩ cond9In p z j

theorem measurableSet_cond8 (z : ℂ) (j : ℕ) : MeasurableSet (cond8 p z j) := by
  have : cond8 p z j = ⋂ u ∈ ratPts ∩ ball z (epsJ j / 2),
      {f | |harmBall f z (epsJ j) u| ≤ p.A} := by ext f; simp [cond8]
  rw [this]
  exact MeasurableSet.biInter (countable_ratPts.mono inter_subset_left) fun u _ =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_harmBall _ _ _)) measurable_const

theorem measurableSet_cond9Out (z : ℂ) (j : ℕ) : MeasurableSet (cond9Out p z j) := by
  have : cond9Out p z j = ⋂ u ∈ ratPts ∩ (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ),
        {f | |harmOut f z (epsJ j / 3) (epsJ j) u| ≤ p.A} := by ext f; simp [cond9Out]
  rw [this]
  exact MeasurableSet.biInter (countable_ratPts.mono inter_subset_left) fun u _ =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_harmOut _ _ _ _)) measurable_const

theorem measurableSet_cond9In (z : ℂ) (j : ℕ) : MeasurableSet (cond9In p z j) := by
  have : cond9In p z j = ⋂ u ∈ ratPts ∩ (Blueprint.annulus z (epsJ (j - 1) / 2) (epsJ (j - 1)) : Set ℂ),
        {f | |harmIn f z (epsJ (j - 1) / 3) (epsJ (j - 1)) u| ≤ p.A} := by ext f; simp [cond9In]
  rw [this]
  exact MeasurableSet.biInter (countable_ratPts.mono inter_subset_left) fun u _ =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_harmIn _ _ _ _)) measurable_const

theorem measurableSet_cond9 (z : ℂ) (j : ℕ) : MeasurableSet (cond9 p z j) :=
  (measurableSet_cond9Out p z j).inter (measurableSet_cond9In p z j)

/-! ### Continuous extensions of the harmonic parts -/

/-- a function as an element of `C(ℂ, ℝ)` if continuous, `0` otherwise -/
def extOf (F : ℂ → ℝ) : C(ℂ, ℝ) := by
  classical
  exact if h : Continuous F then ⟨F, h⟩ else 0

/-- extension of a function `G`, nice on the closed annulus `r₁ ≤ |u - z| ≤ r₂`, to `ℂ`: radial retraction
onto the closed annulus and a linear cutoff at the inner radius (so the result is continuous at `z`) -/
def extRad (G : ℂ → ℝ) (z : ℂ) (r₁ r₂ : ℝ) (u : ℂ) : ℝ :=
  min 1 (‖u - z‖ / r₁) * G (z + ((max r₁ (min r₂ ‖u - z‖) / ‖u - z‖ : ℝ) : ℂ) * (u - z))

/-- continuous extension of `𝔥^{out}_{z,·}` from `A_{a,m}` (`m < b`) -/
def harmOutExt (f : DistC) (z : ℂ) (a b m : ℝ) : C(ℂ, ℝ) := extOf (extRad (harmOut f z a b) z a m)

/-- continuous extension of `𝔥^{in}` from `A_{m,b}` (`a < m`) -/
def harmInExt (f : DistC) (z : ℂ) (a b m : ℝ) : C(ℂ, ℝ) := extOf (extRad (harmIn f z a b) z m b)

/-- the field `h^{out}_{z,j} = h - h_{ε_j}(z) - 𝔥^{out}_{z,j}` (on `A_{ε_j/3,ε_j/2}`; extended continuously
elsewhere) -/
def fieldOut (z : ℂ) (j : ℕ) (f : DistC) : DistC :=
  addFun (centerAt (epsJ j) z f) (-(harmOutExt f z (epsJ j / 3) (epsJ j) (epsJ j / 2)))

/-- the field `h^{in}_{z,j} = h - h_{ε_j}(z) - 𝔥^{in}_{z,j}` (on `A_{ε_j/2,ε_j}`) -/
def fieldIn (z : ℂ) (j : ℕ) (f : DistC) : DistC :=
  addFun (centerAt (epsJ j) z f) (-(harmInExt f z (epsJ j / 3) (epsJ j) (epsJ j / 2)))

/-- `H^{out}_{z,j}` of (4.6) -/
def Hout (z : ℂ) (j : ℕ) : Set DistC :=
  {f | Blueprint.internalDiam (p.D (fieldOut z j f)) (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ)
      (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ) ≤
        ENNReal.ofReal (p.A * epsJ j ^ (xiGamma p.γ * Q p.γ))} ∩
  {f | ∀ r ∈ ratRadii (epsJ j / 3) (epsJ j / 2), |circleAvg f r z - circleAvg f (epsJ j) z| ≤ p.A}

/-- `H^{in}_{z,j}` of (4.6) -/
def Hin (z : ℂ) (j : ℕ) : Set DistC :=
  {f | Blueprint.internalDiam (p.D (fieldIn z j f)) (Blueprint.annulus z (epsJ j / 2) (epsJ j) : Set ℂ)
      (Blueprint.annulus z (epsJ j / 2) (epsJ j) : Set ℂ) ≤
        ENNReal.ofReal (p.A * epsJ j ^ (xiGamma p.γ * Q p.γ))} ∩
  {f | ∀ r ∈ ratRadii (epsJ j / 2) (epsJ j),
    |circleAvg f r z - circleAvg f (epsJ j) z -
      (circleAvg f (epsJ j / 3) z - circleAvg f (epsJ j) z) * (Real.log (epsJ j / r) / Real.log 3)| ≤ p.A}

theorem measurableSet_Hout_avg (z : ℂ) (j : ℕ) :
    MeasurableSet {f : DistC | ∀ r ∈ ratRadii (epsJ j / 3) (epsJ j / 2),
      |circleAvg f r z - circleAvg f (epsJ j) z| ≤ p.A} := by
  have : {f : DistC | ∀ r ∈ ratRadii (epsJ j / 3) (epsJ j / 2),
      |circleAvg f r z - circleAvg f (epsJ j) z| ≤ p.A} = ⋂ r ∈ ratRadii (epsJ j / 3) (epsJ j / 2),
      {f | |circleAvg f r z - circleAvg f (epsJ j) z| ≤ p.A} := by ext f; simp
  rw [this]
  exact MeasurableSet.biInter (countable_ratRadii _ _) fun r _ =>
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_circleAvg_left r z).sub (measurable_circleAvg_left _ z))) measurable_const

theorem measurableSet_Hin_avg (z : ℂ) (j : ℕ) :
    MeasurableSet {f : DistC | ∀ r ∈ ratRadii (epsJ j / 2) (epsJ j),
    |circleAvg f r z - circleAvg f (epsJ j) z -
      (circleAvg f (epsJ j / 3) z - circleAvg f (epsJ j) z) * (Real.log (epsJ j / r) / Real.log 3)| ≤ p.A} := by
  have : {f : DistC | ∀ r ∈ ratRadii (epsJ j / 2) (epsJ j),
    |circleAvg f r z - circleAvg f (epsJ j) z -
      (circleAvg f (epsJ j / 3) z - circleAvg f (epsJ j) z) * (Real.log (epsJ j / r) / Real.log 3)| ≤ p.A} =
      ⋂ r ∈ ratRadii (epsJ j / 2) (epsJ j), {f | |circleAvg f r z - circleAvg f (epsJ j) z -
      (circleAvg f (epsJ j / 3) z - circleAvg f (epsJ j) z) * (Real.log (epsJ j / r) / Real.log 3)| ≤ p.A} := by
    ext f; simp
  rw [this]
  refine MeasurableSet.biInter (countable_ratRadii _ _) fun r _ => measurableSet_le
    (continuous_abs.measurable.comp (((measurable_circleAvg_left r z).sub (measurable_circleAvg_left _ z)).sub
      (((measurable_circleAvg_left _ z).sub (measurable_circleAvg_left _ z)).mul_const _))) measurable_const

end LQGBallBdyDim
