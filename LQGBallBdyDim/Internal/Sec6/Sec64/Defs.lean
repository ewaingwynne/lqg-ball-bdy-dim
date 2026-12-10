import LQGBallBdyDim.Internal.Sec4.EventsMeas
import LQGBallBdyDim.Internal.Sec4.Lemma43Metric

/-!
# §6.4: the four field-part events `E^3`, `E^{in}`, `E^{out}`, `E^∘` (definitions, measurability)

Gwynne, arXiv:1909.08588, §6.4 (`source/paper.txt` L3430-L3640, L3690-L3700), in the conventions of
`LQGBallBdyDim/Internal/Sec4/{Events,CircleConds,MetricConds,HarmConds}.lean` (events are sets of fields
`Set DistC`; the law of the field is a parameter `μ : Measure DistC` entering only through the conditional
probabilities of items d; condition 7 enters through the parameter `c7`, so the trace-determined
redesign of condition 7 can be plugged in later).

* `E^3_{z,j}` is `cond3 p z j` (condition 3 of `E_{z,j}`; scale-free, no parameter `A`).
* `Ein p μ z j` (6.23): items a (conditions 4, 5, 8 with `K = A`), b, c, d.
* `Eout p μ c7 z j` (6.25): items a (condition 7), b, c, d, e.
* `Ecirc p z j` (6.32): the corridor of the radial process on `[6ε_j, ε_{j-1}/3]` (rational radii).

Conditional probabilities in items d are `μ[1_B | σ]` with the canonical version of the conditional
expectation, the same convention as `cond10`.  The σ-algebras are
`innerAnnSigma z j = σ((f - f_{ε_j}(z))|_{A_{ε_j,6ε_j}(z)})` (S2-P3: the centring at `ε_j` makes the event
`σ((h - h_{6ε_j})|_{B_{6ε_j}})`-measurable) and `outCircSigma z j = σ((f - f_{ε_{j-1}}(z))|_{∂B_{ε_{j-1}/3}(z)})`
(circle average and Fourier modes of the centred field; S2-G2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

/-- `p` with `K := A` (Prop 4.8 is proved with `K = A`, paper.txt L3395) -/
def EvPar.withK (p : EvPar) : EvPar := { p with K := p.A }

theorem EvPar.withK_kA (p : EvPar) (j : ℕ) : p.withK.kA j = p.A := by
  unfold EvPar.kA EvPar.withK; split_ifs <;> rfl

/-! ### σ-algebras -/

/-- `σ((f - f_{ε_j}(z))|_{A_{ε_j,6ε_j}(z)})` -/
def innerAnnSigma (z : ℂ) (j : ℕ) : MeasurableSpace DistC :=
  MeasurableSpace.comap (fun f : DistC => restrictTo (Blueprint.annulus z (epsJ j) (6 * epsJ j))
    (centerAt (epsJ j) z f)) inferInstance

theorem innerAnnSigma_le (z : ℂ) (j : ℕ) : innerAnnSigma z j ≤ (inferInstance : MeasurableSpace DistC) :=
  ((measurable_restrictTo _).comp (measurable_centerAt _ z)).comap_le

/-- `σ((f - f_{ε_{j-1}}(z))|_{∂B_{ε_{j-1}/3}(z)})`: the circle trace of the centred field -/
def outCircSigma (z : ℂ) (j : ℕ) : MeasurableSpace DistC :=
  MeasurableSpace.comap (fun f : DistC =>
    ((circleAvg (centerAt (epsJ (j - 1)) z f) (epsJ (j - 1) / 3) z,
      fun k => cmode (centerAt (epsJ (j - 1)) z f) z (epsJ (j - 1) / 3) k),
      fun k => smode (centerAt (epsJ (j - 1)) z f) z (epsJ (j - 1) / 3) k)) inferInstance

theorem outCircSigma_le (z : ℂ) (j : ℕ) : outCircSigma z j ≤ (inferInstance : MeasurableSpace DistC) :=
  ((measurable_trace z (epsJ (j - 1) / 3)).comp (measurable_centerAt _ z)).comap_le

/-! ### The events -/

variable (p : EvPar)

/-- Item b of `E^{in}`: `sup_{r ∈ [ε_j, 6ε_j]} |f_r(z) - f_{ε_j}(z)| ≤ A` (rational radii). -/
def EinB (z : ℂ) (j : ℕ) : Set DistC :=
  {f | ∀ r ∈ ratRadii (epsJ j) (6 * epsJ j), |circleAvg f r z - circleAvg f (epsJ j) z| ≤ p.A}

/-- Item d of `E^{in}`: `μ[1_{H^{in}_{z,j}} | σ((f - f_{ε_j}(z))|_{A_{ε_j,6ε_j}(z)})] ≥ 7/8`. -/
def EinD (μ : Measure DistC) (z : ℂ) (j : ℕ) : Set DistC :=
  {f | (7 / 8 : ℝ) ≤ (μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | innerAnnSigma z j]) f}

/-- `E^{in}_{z,j}` (6.23): items a (conditions 4, 5, 8 with `K = A`), b, c (`cond9Out`), d. -/
def Ein (μ : Measure DistC) (z : ℂ) (j : ℕ) : Set DistC :=
  cond4 p z j ∩ cond5 p.withK z j ∩ cond8 p z j ∩ EinB p z j ∩ cond9Out p z j ∩ EinD p μ z j

/-- Item b of `E^{out}`: `|f_{ε_{j-1}/3}(z) - f_{ε_{j-1}}(z)| ≤ A`. -/
def EoutB (z : ℂ) (j : ℕ) : Set DistC :=
  {f | |circleAvg f (epsJ (j - 1) / 3) z - circleAvg f (epsJ (j - 1)) z| ≤ p.A}

/-- Item d of `E^{out}`: `μ[1_{H^{out}_{z,j-1}} | σ((f - f_{ε_{j-1}}(z))|_{∂B_{ε_{j-1}/3}(z)})] ≥ 7/8`. -/
def EoutD (μ : Measure DistC) (z : ℂ) (j : ℕ) : Set DistC :=
  {f | (7 / 8 : ℝ) ≤ (μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | outCircSigma z j]) f}

/-- `E^{out}_{z,j}` (6.25): items a (condition 7, through `c7`), b, c (`cond9In`), d, e
(`H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}`). -/
def Eout (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) (j : ℕ) : Set DistC :=
  cond7Ev c7 z j ∩ EoutB p z j ∩ cond9In p z j ∩ EoutD p μ z j ∩ (Hout p z (j - 1) ∩ Hin p z (j - 1))

/-- `E^∘_{z,j}` (6.32): `|f_r(z) - f_{ε_{j-1}/3}(z) - α log(ε_{j-1}/r)| ≤ A [log(ε_{j-1}/ε_j)]^{3/4}`
for all (rational) `r ∈ [6ε_j, ε_{j-1}/3]`. -/
def Ecirc (z : ℂ) (j : ℕ) : Set DistC :=
  {f | ∀ r ∈ ratRadii (6 * epsJ j) (epsJ (j - 1) / 3),
    |circleAvg f r z - circleAvg f (epsJ (j - 1) / 3) z - p.α * Real.log (epsJ (j - 1) / r)| ≤
      p.A * logGap j ^ ((3 : ℝ) / 4)}

/-! ### Measurability -/

theorem measurableSet_EinB (z : ℂ) (j : ℕ) : MeasurableSet (EinB p z j) := by
  have : EinB p z j = ⋂ r ∈ ratRadii (epsJ j) (6 * epsJ j),
      {f : DistC | |circleAvg f r z - circleAvg f (epsJ j) z| ≤ p.A} := by ext f; simp [EinB]
  rw [this]
  exact MeasurableSet.biInter (countable_ratRadii _ _) fun r _ =>
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_circleAvg_left r z).sub (measurable_circleAvg_left _ z))) measurable_const

theorem measurableSet_EinD (μ : Measure DistC) (z : ℂ) (j : ℕ) : MeasurableSet (EinD p μ z j) :=
  innerAnnSigma_le z j _ (measurableSet_le measurable_const
    ((stronglyMeasurable_condExp (m := innerAnnSigma z j)).measurable))

theorem measurableSet_EoutB (z : ℂ) (j : ℕ) : MeasurableSet (EoutB p z j) :=
  measurableSet_le (continuous_abs.measurable.comp
    ((measurable_circleAvg_left _ z).sub (measurable_circleAvg_left _ z))) measurable_const

theorem measurableSet_EoutD (μ : Measure DistC) (z : ℂ) (j : ℕ) : MeasurableSet (EoutD p μ z j) :=
  outCircSigma_le z j _ (measurableSet_le measurable_const
    ((stronglyMeasurable_condExp (m := outCircSigma z j)).measurable))

theorem measurableSet_Ecirc (z : ℂ) (j : ℕ) : MeasurableSet (Ecirc p z j) := by
  have : Ecirc p z j = ⋂ r ∈ ratRadii (6 * epsJ j) (epsJ (j - 1) / 3),
      {f : DistC | |circleAvg f r z - circleAvg f (epsJ (j - 1) / 3) z - p.α * Real.log (epsJ (j - 1) / r)| ≤
        p.A * logGap j ^ ((3 : ℝ) / 4)} := by ext f; simp [Ecirc]
  rw [this]
  exact MeasurableSet.biInter (countable_ratRadii _ _) fun r _ =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_circleAvg_left r z).sub (measurable_circleAvg_left _ z)).sub_const _)) measurable_const

/-- `E^3` is Borel on the length-metric fields -/
theorem borelOnLen_E3 (hD : Measurable p.D) (z : ℂ) (j : ℕ) : GM.BorelOnLen p.D (cond3 p z j) :=
  borelOnLen_cond3 p hD z j

theorem borelOnGood_Ein (hD : Measurable p.D) (μ : Measure DistC) (z : ℂ) (j : ℕ) :
    BorelOnGood (goodSet p z) (Ein p μ z j) :=
  (((((BorelOnGood.of_measurableSet (measurableSet_cond4 p hD z j)).inter
    (BorelOnGood.of_measurableSet (measurableSet_cond5 p.withK z j))).inter
    (BorelOnGood.of_measurableSet (measurableSet_cond8 p z j))).inter
    (BorelOnGood.of_measurableSet (measurableSet_EinB p z j))).inter
    (BorelOnGood.of_measurableSet (measurableSet_cond9Out p z j))).inter
    (BorelOnGood.of_measurableSet (measurableSet_EinD p μ z j))

theorem borelOnGood_Eout (hD : Measurable p.D) (μ : Measure DistC) {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc : MeasurableSet c7) (z : ℂ) (j : ℕ) : BorelOnGood (goodSet p z) (Eout p μ c7 z j) :=
  (((((BorelOnGood.of_measurableSet (measurableSet_cond7Ev hc z j)).inter
    (BorelOnGood.of_measurableSet (measurableSet_EoutB p z j))).inter
    (BorelOnGood.of_measurableSet (measurableSet_cond9In p z j))).inter
    (BorelOnGood.of_measurableSet (measurableSet_EoutD p μ z j))).inter
    ((borelOnGood_Hout p hD z (j - 1)).inter (borelOnGood_Hin p hD z (j - 1))))

end LQGBallBdyDim
