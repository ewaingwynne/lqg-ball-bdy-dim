/-
The dimension of the boundary of a Liouville quantum gravity metric ball (Gwynne, arXiv:1909.08588):
a Lean formalization.
-/

import LQGMetric.Statement.LQGMetric
import LQGMetric.Blueprint.M2Defs
import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Topology.MetricSpace.HausdorffDimension
import LQGMetricKPZ.Frozen.Defs.DimQ
import LQGMetricKPZ.Frozen.Defs.ThickPts
import LQGBallBdyDim.Frozen.Defs.BallBdy
import LQGBallBdyDim.Frozen.Defs.EsssupP
import LQGBallBdyDim.Internal.Sec5.Close.Thm12Lower
import LQGBallBdyDim.Internal.Assembly.Thm11OfLower
import LQGBallBdyDim.Internal.Anchors.xi_gamma_mem_interval

/-!
# Provider for `LQGBallBdyDim.thm_1_1_sqrt83_of_dGamma`

Implementation module for the frozen anchor `LQGBallBdyDim/Frozen/Anchors/thm_1_1_sqrt83_of_dGamma.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.
-/

noncomputable section

open MeasureTheory Filter Topology Set LQGMetric
open scoped ENNReal

namespace LQGBallBdyDim.Internal

theorem thm_1_1_sqrt83_of_dGamma (hd : dGamma (Real.sqrt (8 / 3)) = 4) {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric (Real.sqrt (8 / 3)) D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {s : ℝ} (hs : 0 < s) :
    esssupP P (fun ω => dimH (ballBdy (D (h ω)) s)) = ENNReal.ofReal (5 / 4) ∧
      esssupP P (fun ω => LQGMetricKPZ.dimQ (D (h ω)) (ballBdy (D (h ω)) s)) = 3 :=
  by
  have hγ0 : 0 < Real.sqrt (8 / 3) := Real.sqrt_pos.2 (by norm_num)
  have hγ2 : Real.sqrt (8 / 3) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact LQGBallBdyDim.thm_1_1_sqrt83_of hd P
    (LQGBallBdyDim.thm_1_1_euclid_of hγ0 hγ2 hD P hh hs
      (fun hΔ => LQGBallBdyDim.thm_1_2_euclid_metric_lower_proof hγ0 hγ2 hD P hh hs
        (Internal.xi_gamma_mem_interval _ hγ0 hγ2).1 hΔ))
    (LQGBallBdyDim.thm_1_1_quantum_of hγ0 hγ2 hD P hh hs
      (fun hΔ => LQGBallBdyDim.thm_1_2_quantum_metric_lower_proof hγ0 hγ2 hD P hh hs
        (Internal.xi_gamma_mem_interval _ hγ0 hγ2).2 hΔ))

end LQGBallBdyDim.Internal

end
