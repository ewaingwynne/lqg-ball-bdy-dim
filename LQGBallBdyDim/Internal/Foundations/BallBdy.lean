import LQGBallBdyDim.Frozen.Defs.BallBdy
import LQGMetric.Metric.LengthSpace
import LQGMetric.Metric.CurveLength
import LQGMetric.Papers.CONF.S3Sec3W1
import LQGMetric.Papers.GM.S1.Eq115
import LQGMetricKPZ.Internal.BaseInputs
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# The boundary `∂𝓑_s` of a metric ball in a length space (S1-01)

For a continuous length metric `D` on `ℂ` and `s > 0`, the Euclidean frontier of the open ball
`{w | D(0,w) < s}` is the metric sphere `{w | D(0,w) = s}` (`ballBdy_eq_sphere`).  For a strong LQG metric this
holds almost surely (`ae_ballBdy_eq_sphere`); for a normalized whole-plane GFF the set is moreover compact
almost surely (`ae_isCompact_ballBdy`), using DFGPS Lemma 3.8 (closed `D_h`-bounded sets are compact).

The only length-space ingredient is the general fact `exists_near_closer`: in a length space, a point at
distance `s` from `x` is a limit of points at distance `< s` from `x`.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace LQGBallBdyDim

namespace Internal

/-- In a length space, for `0 < δ < d(x,y)` there is `z` with `d(x,z) < d(x,y)` and `d(z,y) ≤ δ`
(follow an almost shortest curve from `x` to `y` until it first reaches distance `δ` from `y`). -/
theorem exists_near_closer {X : Type*} [MetricSpace X] (hX : IsLengthSpace X) {x y : X} {δ : ℝ}
    (hδ : 0 < δ) (hδs : δ < dist x y) : ∃ z : X, dist x z < dist x y ∧ dist z y ≤ δ := by
  obtain ⟨P, a, b, hab, hP, rfl, rfl, hlen⟩ := (isLengthSpace_iff_curves.1 hX) x y (δ / 2) (by positivity)
  have hcont : ContinuousOn (fun t => dist (P t) (P b)) (Icc a b) :=
    ((continuous_id.dist continuous_const).comp_continuousOn hP)
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab hcont
    (show δ ∈ Icc (dist (P b) (P b)) (dist (P a) (P b)) from ⟨by simp [hδ.le], hδs.le⟩)
  simp only at hft
  refine ⟨P t, ?_, hft.le⟩
  have h1 : edist (P a) (P t) ≤ curveLength P a t := edist_le_curveLength P ht.1
  have h2 : edist (P t) (P b) ≤ curveLength P t b := edist_le_curveLength P ht.2
  have hadd := curveLength_add P ht.1 ht.2
  rw [edist_dist] at h2
  rw [hft] at h2
  rw [edist_dist] at hlen
  have hsum : curveLength P a t + ENNReal.ofReal δ ≤ ENNReal.ofReal (dist (P a) (P b) + δ / 2) := by
    calc curveLength P a t + ENNReal.ofReal δ ≤ curveLength P a t + curveLength P t b := by gcongr
      _ = curveLength P a b := hadd
      _ ≤ _ := by
        refine hlen.trans ?_
        rw [← ENNReal.ofReal_add dist_nonneg (by positivity)]
  by_contra hcon
  push Not at hcon
  have h3 : ENNReal.ofReal (dist (P a) (P b)) ≤ curveLength P a t :=
    (ENNReal.ofReal_le_ofReal hcon).trans (by rw [← edist_dist]; exact h1)
  have h4 : ENNReal.ofReal (dist (P a) (P b)) + ENNReal.ofReal δ ≤
      ENNReal.ofReal (dist (P a) (P b) + δ / 2) :=
    le_trans (by gcongr) hsum
  rw [← ENNReal.ofReal_add dist_nonneg hδ.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  linarith

/-- The open `D`-ball of radius `s` about `0` is open. -/
theorem isOpen_ball_zero (D : ContMetric) (s : ℝ) : IsOpen {w : ℂ | D.1 (0, w) < s} :=
  isOpen_lt (D.1.continuous.comp (Continuous.prodMk continuous_const continuous_id)) continuous_const

/-- **S1-01** (deterministic). For a continuous length metric `D` on `ℂ` and `s > 0`, the boundary of the
`D`-ball is the metric sphere: `∂𝓑_s = {w | D(0,w) = s}`. -/
theorem ballBdy_eq_sphere {D : ContMetric} (hD : D.IsLength) {s : ℝ} (hs : 0 < s) :
    ballBdy D s = {w : ℂ | D.1 (0, w) = s} := by
  have hU := isOpen_ball_zero D s
  have hcl : closure {w : ℂ | D.1 (0, w) < s} ⊆ {w : ℂ | D.1 (0, w) ≤ s} :=
    closure_minimal (fun w (hw : D.1 (0, w) < s) => le_of_lt hw)
      (isClosed_le (D.1.continuous.comp (Continuous.prodMk continuous_const continuous_id))
        continuous_const)
  unfold ballBdy
  rw [frontier, hU.interior_eq]
  ext w
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (hcl h1) (not_lt.1 h2)
  · intro hw
    refine ⟨?_, not_lt.2 hw.ge⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := D.2.euclidean_of_small w ε hε
    have hδ' : min (δ / 2) (s / 2) < D.1 (0, w) := by
      rw [hw]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨z, hz1, hz2⟩ := exists_near_closer (X := D.Space) hD (x := D.pt 0) (y := D.pt w)
      (δ := min (δ / 2) (s / 2)) (lt_min (by positivity) (by positivity)) hδ'
    refine ⟨show ℂ from z, ?_, ?_⟩
    · have : D.1 (0, z) < s := hw ▸ hz1
      exact this
    · have h3 : D.1 (w, z) < δ := by
        have : D.1 (z, w) ≤ min (δ / 2) (s / 2) := hz2
        rw [D.2.symm w z]
        linarith [min_le_left (δ / 2) (s / 2)]
      have := hδε z h3
      rw [Complex.dist_eq]
      exact this

/-- The boundary of the ball is closed. -/
theorem isClosed_ballBdy (D : ContMetric) (s : ℝ) : IsClosed (ballBdy D s) :=
  isClosed_frontier

/-- If every closed `D`-bounded set is compact, then `∂𝓑_s` is compact for a length metric. -/
theorem isCompact_ballBdy_of {D : ContMetric} (hD : D.IsLength) {s : ℝ} (hs : 0 < s)
    (hc : ∀ A : Set ℂ, IsClosed A → (∃ M : ℝ, ∀ u ∈ A, ∀ v ∈ A, D.1 (u, v) ≤ M) → IsCompact A) :
    IsCompact (ballBdy D s) := by
  refine hc _ (isClosed_ballBdy D s) ⟨2 * s, fun u hu v hv => ?_⟩
  rw [ballBdy_eq_sphere hD hs] at hu hv
  have hu' : D.1 (0, u) = s := hu
  have hv' : D.1 (0, v) = s := hv
  have := D.2.triangle u 0 v
  rw [D.2.symm u 0] at this
  linarith

/-- **S1-01** (a.s. version, simultaneously for all `s > 0`). For a strong LQG metric `D` and `h` a whole-plane
GFF plus a continuous function, a.s. `∂𝓑_s(0; D_h) = {w | D_h(0,w) = s}` for every `s > 0`. -/
theorem ae_ballBdy_eq_sphere {γ : ℝ} {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → ballBdy (D (h ω)) s = {w : ℂ | (D (h ω)).1 (0, w) = s} := by
  filter_upwards [hD.length P h hh] with ω hω s hs
  exact ballBdy_eq_sphere hω hs

/-- **S1-01** (compactness). For a strong LQG metric `D` (`0 < γ < 2`) and `h` a normalized whole-plane GFF,
a.s. `∂𝓑_s(0; D_h)` is compact (closed and bounded) for every `s > 0`.  Uses DFGPS Lemma 3.8
(closed `D_h`-bounded sets are compact), discharged by `CONFW.dfgpsLem3_8_of_DG`. -/
theorem ae_isCompact_ballBdy {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ, 0 < s → IsCompact (ballBdy (D (h ω)) s) := by
  have h38 := CONFW.dfgpsLem3_8_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21
  have hweak := h38 γ hγ0 hγ2 D _ (GM.gm_eq1_15 hγ0 hD) P h hh
  have hgp : IsGFFPlusCont h P := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  filter_upwards [hweak, hD.length P h hgp] with ω h1 h2 s hs
  exact isCompact_ballBdy_of h2 hs h1.2

end Internal

end LQGBallBdyDim

end
