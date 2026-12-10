import LQGBallBdyDim.Frozen.Defs.BallBdy
import LQGBallBdyDim.Frozen.Defs.MetricThickPts
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Thick points: monotonicity and independence of the circle-average version

* `aux:thick-mono`: trivial inclusions and the induced inequalities for `dimH` and `LQGMetricKPZ.dimQ`
  of `ballBdy D s ∩ …` (the forms consumed by the dimension roots).
* `aux:thickpts-version` (S1-05, AUTO-2): two `DFGPS.IsCircleAvgVersion`s `H`, `H'` of the same field have a.s.
  the same Euclidean `α`-thick point sets, for all `α` simultaneously
  (`ae_thickPts_eq_of_isCircleAvgVersion`).  Proof: the two versions agree a.s. at the (countably many) points of
  a countable dense subset of `(0,∞) × ℂ`, hence everywhere there by continuity, and `thickPts` only depends on
  values at positive radii.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim

namespace Internal

/-! ### `aux:thick-mono` -/

theorem thickPts_inter_metricThickPts_subset_left (H : ℝ → ℂ → ℝ) (γ : ℝ) (D : ContMetric) (α : ℝ) :
    LQGMetricKPZ.thickPts H α ∩ metricThickPts γ D α ⊆ LQGMetricKPZ.thickPts H α :=
  inter_subset_left

theorem thickPts_inter_metricThickPts_subset_right (H : ℝ → ℂ → ℝ) (γ : ℝ) (D : ContMetric) (α : ℝ) :
    LQGMetricKPZ.thickPts H α ∩ metricThickPts γ D α ⊆ metricThickPts γ D α :=
  inter_subset_right

/-- Hausdorff dimension of `∂𝓑_s ∩ (Euclidean thick ∩ metric thick)` is at most that of `∂𝓑_s ∩ metric thick`. -/
theorem dimH_ballBdy_inter_le_metricThick (H : ℝ → ℂ → ℝ) (γ : ℝ) (D : ContMetric) (s α : ℝ) :
    dimH (ballBdy D s ∩ (LQGMetricKPZ.thickPts H α ∩ metricThickPts γ D α)) ≤
      dimH (ballBdy D s ∩ metricThickPts γ D α) :=
  dimH_mono (inter_subset_inter_right _ inter_subset_right)

/-- Hausdorff dimension of `∂𝓑_s ∩ (Euclidean thick ∩ metric thick)` is at most that of `∂𝓑_s ∩ Euclidean thick`. -/
theorem dimH_ballBdy_inter_le_thick (H : ℝ → ℂ → ℝ) (γ : ℝ) (D : ContMetric) (s α : ℝ) :
    dimH (ballBdy D s ∩ (LQGMetricKPZ.thickPts H α ∩ metricThickPts γ D α)) ≤
      dimH (ballBdy D s ∩ LQGMetricKPZ.thickPts H α) :=
  dimH_mono (inter_subset_inter_right _ inter_subset_left)

/-- Quantum-dimension analogue of `dimH_ballBdy_inter_le_metricThick`. -/
theorem dimQ_ballBdy_inter_le_metricThick (H : ℝ → ℂ → ℝ) (γ : ℝ) (D : ContMetric) (s α : ℝ) :
    LQGMetricKPZ.dimQ D (ballBdy D s ∩ (LQGMetricKPZ.thickPts H α ∩ metricThickPts γ D α)) ≤
      LQGMetricKPZ.dimQ D (ballBdy D s ∩ metricThickPts γ D α) :=
  dimH_mono (image_mono (inter_subset_inter_right _ inter_subset_right))

/-- Quantum-dimension analogue of `dimH_ballBdy_inter_le_thick`. -/
theorem dimQ_ballBdy_inter_le_thick (H : ℝ → ℂ → ℝ) (γ : ℝ) (D : ContMetric) (s α : ℝ) :
    LQGMetricKPZ.dimQ D (ballBdy D s ∩ (LQGMetricKPZ.thickPts H α ∩ metricThickPts γ D α)) ≤
      LQGMetricKPZ.dimQ D (ballBdy D s ∩ LQGMetricKPZ.thickPts H α) :=
  dimH_mono (image_mono (inter_subset_inter_right _ inter_subset_left))

/-! ### `aux:thickpts-version` -/

/-- `thickPts` only depends on the values of the process at positive radii. -/
theorem thickPts_congr_of_pos {H H' : ℝ → ℂ → ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ z, H ε z = H' ε z) (α : ℝ) :
    LQGMetricKPZ.thickPts H α = LQGMetricKPZ.thickPts H' α := by
  ext z
  simp only [LQGMetricKPZ.thickPts, mem_ofPred_eq]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [h ε hε z]

/-- Two circle-average versions of the same field agree a.s. at all positive radii and all centres
simultaneously. -/
theorem ae_eq_of_isCircleAvgVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    {H H' : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    (hH' : DFGPS.IsCircleAvgVersion h P H') :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ z : ℂ, H r z ω = H' r z ω := by
  set U : Set (ℝ × ℂ) := Ioi 0 ×ˢ univ with hU
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense U
  have : Countable S := hSc.to_subtype
  have hall : ∀ᵐ ω ∂P, ∀ p : S, H (p.1.1.1) (p.1.1.2) ω = H' (p.1.1.1) (p.1.1.2) ω := by
    rw [ae_all_iff]
    intro p
    have hp : 0 < p.1.1.1 := p.1.2.1
    filter_upwards [hH.ae_eq _ hp p.1.1.2, hH'.ae_eq _ hp p.1.1.2] with ω h1 h2
    rw [h1, h2]
  filter_upwards [hall] with ω hω r hr z
  let s : Set (ℝ × ℂ) := Subtype.val '' S
  have hEq : EqOn (fun q : ℝ × ℂ => H q.1 q.2 ω) (fun q : ℝ × ℂ => H' q.1 q.2 ω) s := by
    rintro _ ⟨p, hpS, rfl⟩
    exact hω ⟨p, hpS⟩
  have hst : s ⊆ U := by
    rintro _ ⟨p, -, rfl⟩
    exact p.2
  have hcl : U ⊆ closure s := by
    intro q hq
    have : (⟨q, hq⟩ : U) ∈ closure S := by rw [hSd.closure_eq]; trivial
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at this
    exact this
  have := hEq.of_subset_closure (hH.cont ω) (hH'.cont ω) hst hcl
  exact this (show (r, z) ∈ U from ⟨hr, trivial⟩)

/-- **`aux:thickpts-version`** (S1-05). If `H`, `H'` are two circle-average versions of `h`, then almost surely
the `α`-thick point sets coincide for all `α` simultaneously. -/
theorem ae_thickPts_eq_of_isCircleAvgVersion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H H' : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    (hH' : DFGPS.IsCircleAvgVersion h P H') :
    ∀ᵐ ω ∂P, ∀ α : ℝ, LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α =
      LQGMetricKPZ.thickPts (fun ε z => H' ε z ω) α := by
  filter_upwards [ae_eq_of_isCircleAvgVersion hH hH'] with ω hω α
  exact thickPts_congr_of_pos (fun ε hε z => hω ε hε z) α

end Internal

end LQGBallBdyDim

end
