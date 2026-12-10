import LQGBallBdyDim.Internal.Sec4.CircleConds
import LQGBallBdyDim.Internal.Sec6.Lemma61

/-!
# §4.1: conditions 3, 4 and 6 of `E_{z,j}` (metric conditions)

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1299-L1316), with the rulings
* AUTO-11 (condition 3): `D_h(∂B_{11ε_j/2}, ∂B_{11ε_j/2}; A_{5ε_j,6ε_j}) ≤ (1/100) D_h(∂B_{4ε_j}, ∂B_{5ε_j})`
  (internal diameter of the circle `∂B_{11ε_j/2}(z)` in the annulus `A_{5ε_j,6ε_j}(z)`);
* AUTO-4 (condition 6): for `j ≥ 2` the constant is `A exp(ξ A [log(ε_{j-1}/ε_j)]^{3/4})`.

`BorelOnLen D E`: `E` agrees with a Borel set on the fields whose metric is a boundedly compact length
metric; hence `E` is null-measurable for the law of every field with `D_h` a length metric a.s.
Condition 4 is genuinely measurable (`measurable_setDist`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

variable (p : EvPar)

/-- Condition 3 (AUTO-11 form). -/
def cond3 (z : ℂ) (j : ℕ) : Set DistC :=
  {f | Blueprint.internalDiam (p.D f) (sphere z (11 * epsJ j / 2))
      (Blueprint.annulus z (5 * epsJ j) (6 * epsJ j) : Set ℂ) ≤
    ENNReal.ofReal (1 / 100) * Blueprint.setDist (p.D f) (sphere z (4 * epsJ j))
      (sphere z (5 * epsJ j))}

/-- Condition 4: `D_h(∂B_{2ε_j}, ∂B_{3ε_j}) ≥ A⁻¹ ε_j^{ξQ} e^{ξ h_{ε_j}(z)}`. -/
def cond4 (z : ℂ) (j : ℕ) : Set DistC :=
  {f | ENNReal.ofReal (p.A⁻¹ * epsJ j ^ (xiGamma p.γ * Q p.γ) *
      Real.exp (xiGamma p.γ * circleAvg f (epsJ j) z)) ≤
    Blueprint.setDist (p.D f) (sphere z (2 * epsJ j)) (sphere z (3 * epsJ j))}

/-- the constant of condition 6: `K` for `j = 1`, `A exp(ξ A T_j^{3/4})` for `j ≥ 2` (AUTO-4) -/
def c6 (j : ℕ) : ℝ :=
  if j = 1 then p.K else p.A * Real.exp (xiGamma p.γ * p.A * logGap j ^ ((3 : ℝ) / 4))

/-- the open annulus `A_{ε_j, ε_{j-1}/3}(z)` as a set -/
def annJ (z : ℂ) (j : ℕ) : Set ℂ := (Blueprint.annulus z (epsJ j) (epsJ (j - 1) / 3) : Set ℂ)

/-- Condition 6 (internal diameter of `A_{ε_j,ε_{j-1}/3}(z)`, AUTO-4 constant). -/
def cond6 (z : ℂ) (j : ℕ) : Set DistC :=
  {f | Blueprint.internalDiam (p.D f) (annJ z j) (annJ z j) ≤
    ENNReal.ofReal (c6 p j * epsJ (j - 1) ^ (xiGamma p.γ * Q p.γ) *
      Real.exp (xiGamma p.γ * circleAvg f (epsJ (j - 1)) z))}

/-! ### Measurability -/

/-- an upper bound on the internal diameter of a set `S ⊆ V` (`V` open) by a measurable function
is Borel on `lenSet`. -/
theorem borelOnLen_internalDiam_le {D : DistC → ContMetric} (hD : Measurable D) {S V : Set ℂ}
    (hV : IsOpen V) (hSV : S ⊆ V) {hi : DistC → ℝ≥0∞} (hhi : Measurable hi) :
    GM.BorelOnLen D {g | Blueprint.internalDiam (D g) S V ≤ hi g} := by
  have key := GM.borelOnLen_forall_internal hD hV (A := S ×ˢ S) (p := fun x => x.1)
    (q := fun x => x.2) continuous_fst.continuousOn continuous_snd.continuousOn
    (fun x hx => hSV hx.1) (fun x hx => hSV hx.2) (lo := fun _ => 0) measurable_const hhi
  have e : {g | Blueprint.internalDiam (D g) S V ≤ hi g} = {g | ∀ x ∈ S ×ˢ S,
      (fun _ : DistC => (0 : ℝ≥0∞)) g ≤ (D g).internal V x.1 x.2 ∧
      (D g).internal V x.1 x.2 ≤ hi g} := by
    ext g
    simp only [Blueprint.internalDiam, mem_ofPred_eq, iSup₂_le_iff, zero_le, true_and,
      Prod.forall, mem_prod, and_imp]
    exact ⟨fun H u v hu hv => H u hu v hv, fun H u hu v hv => H u v hu hv⟩
  rw [e]
  exact key

theorem borelOnLen_cond3 (hD : Measurable p.D) (z : ℂ) (j : ℕ) : GM.BorelOnLen p.D (cond3 p z j) := by
  have hε := epsJ_pos j
  have hhi : Measurable fun g => ENNReal.ofReal (1 / 100) * Blueprint.setDist (p.D g)
      (sphere z (4 * epsJ j)) (sphere z (5 * epsJ j)) :=
    measurable_const.mul ((GM.measurable_setDist _ _).comp hD)
  refine borelOnLen_internalDiam_le hD (Blueprint.annulus z (5 * epsJ j) (6 * epsJ j)).isOpen
    (fun x hx => ?_) hhi
  have := mem_sphere_iff_norm.1 hx
  show 5 * epsJ j < ‖x - z‖ ∧ ‖x - z‖ < 6 * epsJ j
  rw [this]; constructor <;> linarith

theorem measurableSet_cond4 (hD : Measurable p.D) (z : ℂ) (j : ℕ) : MeasurableSet (cond4 p z j) := by
  refine measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_circleAvg_left _ z)))))
    ((GM.measurable_setDist _ _).comp hD)

theorem borelOnLen_cond6 (hD : Measurable p.D) (z : ℂ) (j : ℕ) : GM.BorelOnLen p.D (cond6 p z j) := by
  have hhi : Measurable fun g : DistC => ENNReal.ofReal (c6 p j * epsJ (j - 1) ^ (xiGamma p.γ * Q p.γ) *
      Real.exp (xiGamma p.γ * circleAvg g (epsJ (j - 1)) z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_circleAvg_left _ z))))
  exact borelOnLen_internalDiam_le hD (Blueprint.annulus z (epsJ j) (epsJ (j - 1) / 3)).isOpen
    subset_rfl hhi

end LQGBallBdyDim
