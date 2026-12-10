import LQGMetric.Papers.GM.S2.SpatialIndepShift
import LQGMetric.Papers.GM.S1.Dilate
import LQGMetric.Papers.DFGPS.T12P6B
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetric.Field.CircleAvgAffine
import LQGMetric.Field.CircleAvgRate

/-!
# Lemma 6.3 (general case): circle averages of the normalized, rescaled field

For a whole-plane GFF `h`, `r > 0` and `z`, put
`h̃ = h(r·+z) - h_r(z)` (`rescaledField`).  Then `h̃` is a normalized whole-plane GFF
(`isNormalizedWPGFF_rescaledField`), and a jointly continuous version `H` of the circle averages of `h`
gives the version `H̃ s w = H(r s, r w + z) - H(r, z)` of those of `h̃`
(`isCircleAvgVersion_rescaled`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter
open scoped ENNReal

namespace LQGBallBdyDim

/-- `h(r · + z) - h_r(z)` -/
def rescaledField (r : ℝ) (z : ℂ) (g : DistC) : DistC :=
  addConst (affineComp r z g) (-circleAvg g r z)

theorem ae_circleAvg_affineComp_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) (z : ℂ) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ ω ∂P, circleAvg (affineComp r z (h ω)) s 0 = circleAvg (h ω) (r * s) z := by
  have hg := hh.affineComp hr z
  filter_upwards [CircleAvg.ae_circleAvg_affineComp hg hs 0,
    CircleAvg.ae_circleAvg_affineComp hh (mul_pos hr hs) z] with ω h1 h2
  have e3 : affineComp s 0 (affineComp r z (h ω)) = affineComp (r * s) z (h ω) := by
    rw [GM.affineComp_comp hs.ne' hr.ne']
    simp
  rw [e3, h2] at h1
  exact h1.symm

theorem ae_circleAvg_affineComp_general {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) (z : ℂ) {s : ℝ} (hs : 0 < s)
    (w : ℂ) :
    ∀ᵐ ω ∂P, circleAvg (affineComp r z (h ω)) s w = circleAvg (h ω) (r * s) (r * w + z) := by
  filter_upwards [ae_circleAvg_affineComp_zero hh hr ((r : ℂ) * w + z) hs] with ω h1
  have e1 : circleAvg (affineComp r z (h ω)) s w =
      circleAvg (affineComp 1 w (affineComp r z (h ω))) s 0 := by
    rw [GM.circleAvg_affineComp_one_at, zero_add]
  have e2 : affineComp 1 w (affineComp r z (h ω)) = affineComp r ((r : ℂ) * w + z) (h ω) := by
    rw [GM.affineComp_comp one_ne_zero hr.ne']
    simp
  rw [e1, e2, h1]

theorem measurable_rescaled_const {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (r : ℝ) (z : ℂ) : Measurable fun ω => circleAvg (h ω) r z :=
  (measurable_circleAvg_left r z).comp hh.measurable

theorem isWholePlaneGFF_rescaledField {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    IsWholePlaneGFF (fun ω => rescaledField r z (h ω)) P :=
  (hh.affineComp hr z).addConst (c := fun ω => -circleAvg (h ω) r z)
    (measurable_rescaled_const hh r z).neg

theorem isNormalizedWPGFF_rescaledField {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    IsNormalizedWPGFF (fun ω => rescaledField r z (h ω)) P := by
  refine ⟨isWholePlaneGFF_rescaledField hh hr z, ?_⟩
  filter_upwards [CircleAvg.ae_circleAvg_addConst (hh.affineComp hr z) 0 one_pos,
    CircleAvg.ae_circleAvg_affineComp hh hr z] with ω h1 h2
  show circleAvg (addConst (affineComp r z (h ω)) (-circleAvg (h ω) r z)) 1 0 = 0
  rw [h1, h2]; ring

theorem isCircleAvgVersion_rescaled {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {H : ℝ → ℂ → Ω → ℝ}
    (hH : DFGPS.IsCircleAvgVersion h P H) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    DFGPS.IsCircleAvgVersion (fun ω => rescaledField r z (h ω)) P
      (fun s w ω => H (r * s) (r * w + z) ω - H r z ω) := by
  refine ⟨fun ω => ?_, fun s hs w => ?_⟩
  · have hc := hH.cont ω
    have hmap : ContinuousOn (fun p : ℝ × ℂ => (r * p.1, (r : ℂ) * p.2 + z)) (Ioi 0 ×ˢ univ) :=
      (by fun_prop : Continuous fun p : ℝ × ℂ => (r * p.1, (r : ℂ) * p.2 + z)).continuousOn
    have hmaps : MapsTo (fun p : ℝ × ℂ => (r * p.1, (r : ℂ) * p.2 + z)) (Ioi 0 ×ˢ univ)
        (Ioi 0 ×ˢ univ) := fun p hp => ⟨mul_pos hr hp.1, mem_univ _⟩
    exact (hc.comp hmap hmaps).sub continuousOn_const
  · filter_upwards [hH.ae_eq (r * s) (mul_pos hr hs) (r * w + z), hH.ae_eq r hr z,
      ae_circleAvg_affineComp_general hh hr z hs w,
      CircleAvg.ae_circleAvg_addConst (hh.affineComp hr z) w hs] with ω h1 h2 h3 h4
    show H (r * s) (r * w + z) ω - H r z ω =
      circleAvg (addConst (affineComp r z (h ω)) (-circleAvg (h ω) r z)) s w
    rw [h4, h3, h1, h2]; ring

end LQGBallBdyDim
