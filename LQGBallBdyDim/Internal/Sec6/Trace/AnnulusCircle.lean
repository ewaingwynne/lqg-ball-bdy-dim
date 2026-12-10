import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusIdent
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusTestAt
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusSeries

/-!
# Circle averages of the zero-boundary part

Gwynne, arXiv:1909.08588, §4.1.2 (`source/paper.txt` L1520-L1545).  For a Markov decomposition `h = 𝔥 + hz`
on `A_{a,b}(z)`, almost surely for `r ∈ (a, b)`
`h_r(z) = h_b(z) + (h_a(z) - h_b(z)) log(b/r)/log(b/a) + (hz)_r(z)`
(`ae_circleAvg_decomp`): the harmonic part has circle averages given by the logarithmic interpolation
(`circInt_annHarm`, index `0`), and the circle average of `hz` is the limit of its mollified circle pairings,
which for `r` in the open annulus are the pairings of `h - 𝔥` with test functions supported in the annulus.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC}

theorem eventually_restrictTo_cutTest_annAt {z : ℂ} {a b r : ℝ} (har : a < r) (hrb : r < b) (hr : 0 ≤ r)
    (f : DistC) (i : ℕ × Bool) :
    ∀ᶠ n : ℕ in atTop, restrictTo (Blueprint.annulus z a b) f
        (cutTest (Blueprint.annulus z a b) (circW (trW i) n z r)) = circlePairN f z r (trW i) n := by
  have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < min (r - a) (b - r) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (lt_min (by linarith) (by linarith)))
  filter_upwards [hev] with n hn
  have hsub : tsupport (circW (trW i) n z r : ℂ → ℝ) ⊆ ((Blueprint.annulus z a b : Opens ℂ) : Set ℂ) := by
    intro u hu
    obtain ⟨h1, h2⟩ := tsupport_circW_subset_shellAt (continuous_trW i) n z hr hu
    have e1 : (2 : ℝ)⁻¹ ^ n < r - a := lt_of_lt_of_le hn (min_le_left _ _)
    have e2 : (2 : ℝ)⁻¹ ^ n < b - r := lt_of_lt_of_le hn (min_le_right _ _)
    show a < ‖u - z‖ ∧ ‖u - z‖ < b
    constructor <;> linarith
  rw [restrictTo_cutTest hsub, apply_circW (continuous_trW i)]
  rfl

theorem circInt_congr_annulus {g G : ℂ → ℝ} {z : ℂ} {a b r : ℝ} (har : a < r) (hrb : r < b) (hr : 0 ≤ r)
    (hgG : ∀ u : ℂ, a < ‖u - z‖ → ‖u - z‖ < b → g u = G u) (i : ℕ × Bool) :
    circInt (fun w => g (w + z)) r i = circInt (fun w => G (w + z)) r i := by
  unfold circInt
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hn : ‖circleMap 0 r θ + z - z‖ = r := by
    rw [add_sub_cancel_right, norm_circleMap_zero, abs_of_nonneg hr]
  simp only
  rw [hgG _ (by rw [hn]; exact har) (by rw [hn]; exact hrb)]

/-- **Circle averages of the zero-boundary part** -/
theorem ae_circleAvg_decomp [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) {z : ℂ} {a b r : ℝ}
    (hM : ModeVar (fun ω => affineComp 1 z (h ω)) P) (ha : 0 < a) (hab : a < b) (har : a < r) (hrb : r < b)
    (H : IsMarkovDecomp P h (Blueprint.annulus z a b) hhar hz) :
    ∀ᵐ ω ∂P, circleAvg (h ω) r z = circleAvg (h ω) b z +
      (circleAvg (h ω) a z - circleAvg (h ω) b z) * (Real.log (b / r) / Real.log (b / a)) +
        circleAvg (hz ω) r z := by
  have hr0 : 0 < r := ha.trans har
  filter_upwards [ae_harm_eq_annHarm_at_of_modeVar hh hM ha hab H, ae_tendsto_mollAvg hh z hr0,
    ae_mode_growth hh z (ha.trans hab), ae_mode_growth hh z ha]
    with ω ⟨g, hgh, hgf, hgm⟩ ⟨c, hc⟩ ⟨A, hA⟩ ⟨A', hA'⟩
  set V : Opens ℂ := Blueprint.annulus z a b with hV
  set i : ℕ × Bool := (0, true) with hi
  have hi0 : i.1 = 0 := rfl
  have T1 := tendsto_apply_cutTest_circW_annAt z ha hgf hgh har hrb i
  have e : circlePairN (h ω) z r (trW i) = fun n => mollAvg (h ω) n z r := by
    funext n
    rw [trW_of_zero hi0]
    simp [circlePairN, mollAvg, Real.circleAverage_def]
  have T0 : Tendsto (circlePairN (h ω) z r (trW i)) atTop (𝓝 c) := by rw [e]; exact hc
  have hcirc : circleAvg (h ω) r z = c := by
    rw [← circlePair_one]
    have : circlePair (h ω) z r (fun _ => 1) = limUnder atTop (circlePairN (h ω) z r (trW i)) := by
      rw [trW_of_zero hi0]; rfl
    rw [this]; exact T0.limUnder_eq
  have hsplit : restrictTo V (h ω) = restrictTo V (hhar ω) + restrictTo V (hz ω) := by
    rw [H.1 ω, GM.restrictTo_add_gm]
  have T2 : Tendsto (circlePairN (hz ω) z r (trW i)) atTop
      (𝓝 (c - circInt (fun w => g (w + z)) r i)) := by
    refine (T0.sub T1).congr' ?_
    filter_upwards [eventually_restrictTo_cutTest_annAt (z := z) har hrb hr0.le (h ω) i,
      eventually_restrictTo_cutTest_annAt (z := z) har hrb hr0.le (hz ω) i] with n h1 h2
    rw [← h1, ← h2]
    have : restrictTo V (h ω) (cutTest V (circW (trW i) n z r)) =
        restrictTo V (hhar ω) (cutTest V (circW (trW i) n z r)) +
          restrictTo V (hz ω) (cutTest V (circW (trW i) n z r)) := by rw [hsplit]; rfl
    rw [this]; ring
  have hz' : circleAvg (hz ω) r z = c - circInt (fun w => g (w + z)) r i := by
    rw [← circlePair_one]
    have : circlePair (hz ω) z r (fun _ => 1) = limUnder atTop (circlePairN (hz ω) z r (trW i)) := by
      rw [trW_of_zero hi0]; rfl
    rw [this]; exact T2.limUnder_eq
  have hci := circInt_annHarm (f := h ω) (z := z) ha hab hA hA' har hrb i
  simp only [hi0, ite_true] at hci
  rw [circInt_congr_annulus har hrb hr0.le (G := fun u => annHarm (h ω) z a b u) hgm i, hci] at hz'
  rw [hz', hcirc]
  ring

end Trace

end LQGBallBdyDim
