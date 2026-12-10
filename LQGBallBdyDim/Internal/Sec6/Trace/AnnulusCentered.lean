import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusMarkov
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusCondIndep
import LQGBallBdyDim.Internal.Sec4.Lemma43Circle
import LQGBallBdyDim.Internal.Sec4.Lemma43Harm

/-!
# The centred field `f - f_e(z)`: second moments of its modes and the Markov decomposition

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1480-L1600).  For a normalized whole-plane GFF `h`, the
centred field `centerAt e z h` is a whole-plane GFF whose modes of index `k ≥ 1` are those of `h`
(`circlePair_centerAt`) and whose circle averages are a.s. those of `h` minus `h_e(z)`.  Hence it satisfies
`ModeVar` (`modeVar_centerAt`), and it has a Markov decomposition on `A_{e/3,e}(z)` (normalized on `∂B_e(z)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (fieldSigmaClosed)

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem ae_circleAvg_centerAt_self (hh : IsWholePlaneGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) :
    ∀ᵐ ω ∂P, circleAvg (centerAt e z (h ω)) e z = 0 := by
  filter_upwards [ae_circleAvg_centerAt hh z e he] with ω hω
  rw [hω]; ring

/-- the modes of the centred field about `0` after translation by `z` -/
theorem modeVar_centerAt [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) :
    ModeVar (fun ω => affineComp 1 z (centerAt e z (h ω))) P := by
  have key : ∀ (i : ℕ × Bool) {r : ℝ}, 0 < r →
      (fun ω => circlePair (affineComp 1 z (centerAt e z (h ω))) 0 r (trW i)) =ᵐ[P]
        fun ω => circlePair (h ω) z r (trW i) - if i.1 = 0 then circlePair (h ω) z e (trW i) else 0 := by
    intro i r hr
    by_cases hi : i.1 = 0
    · filter_upwards [ae_circleAvg_centerAt hh.1 z e hr] with ω hω
      have e1 : circleAvg (affineComp 1 z (centerAt e z (h ω))) r 0 = circleAvg (centerAt e z (h ω)) r z := by
        rw [← circlePair_one, circlePair_affineComp_one, circlePair_one]
      simp only [hi, ite_true, circlePair_trW_zero_at hi]
      rw [e1, hω]
    · refine Filter.Eventually.of_forall fun ω => ?_
      show circlePair (affineComp 1 z (centerAt e z (h ω))) 0 r (trW i) =
        circlePair (h ω) z r (trW i) - if i.1 = 0 then circlePair (h ω) z e (trW i) else 0
      rw [circlePair_affineComp_one]
      simp only [hi, ite_false, sub_zero]
      have hk : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.2 hi
      have : trW i = modeW i.2 i.1 := by simp [trW, hi]
      rw [this]
      exact circlePair_centerAt e z (h ω) i.2 hk z r
  have hG : ∀ (i : ℕ × Bool) {r : ℝ}, 0 < r →
      MemLp (fun ω => circlePair (h ω) z r (trW i) - if i.1 = 0 then circlePair (h ω) z e (trW i) else 0) 2 P ∧
      ∫ ω, (circlePair (h ω) z r (trW i) - if i.1 = 0 then circlePair (h ω) z e (trW i) else 0) ∂P = 0 := by
    intro i r hr
    have hm := memLp_mode_at hh z i hr
    by_cases hi : i.1 = 0
    · have hm2 := memLp_mode_at hh z i he
      simp only [hi, ite_true]
      refine ⟨hm.1.sub hm2.1, ?_⟩
      rw [integral_sub (hm.1.integrable one_le_two) (hm2.1.integrable one_le_two), hm.2, hm2.2, sub_zero]
    · simp only [hi, ite_false, sub_zero]; exact hm
  refine ⟨fun i r hr => ?_, fun i r ρ hr hrρ => ?_⟩
  · exact ⟨(hG i hr).1.ae_eq (key i hr).symm, by rw [integral_congr_ae (key i hr)]; exact (hG i hr).2⟩
  · have hρ : 0 < ρ := hr.trans hrρ
    have e1 : (fun ω => (ρ / r) ^ i.1 * circlePair (affineComp 1 z (centerAt e z (h ω))) 0 r (trW i) -
        circlePair (affineComp 1 z (centerAt e z (h ω))) 0 ρ (trW i)) =ᵐ[P]
        fun ω => (ρ / r) ^ i.1 * circlePair (h ω) z r (trW i) - circlePair (h ω) z ρ (trW i) := by
      filter_upwards [key i hr, key i hρ] with ω h1 h2
      rw [h1, h2]
      by_cases hi : i.1 = 0
      · simp only [hi, ite_true, pow_zero, one_mul]; ring
      · simp only [hi, ite_false, sub_zero]
    rw [variance_congr e1, variance_mode_sub_at hh z i hr hrρ]
    rfl

end Trace

end LQGBallBdyDim
