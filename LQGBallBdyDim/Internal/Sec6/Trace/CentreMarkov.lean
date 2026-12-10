import LQGBallBdyDim.Internal.Sec6.Trace.HarmBallIdent
import LQGBallBdyDim.Internal.Sec6.Trace.ModeFactsAt
import LQGBallBdyDim.Internal.Sec6.Trace.MarkovAffine
import LQGMetric.Papers.GM.S2.TightLaw

/-!
# The Markov harmonic part on `B_ρ(z)` is `h_ρ(z) + harmBall h z ρ` (arbitrary centre)

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1272-L1290) and Lemma A.1.  For a normalized
whole-plane GFF `h`, `ρ > 0`, `z ∈ ℂ` and a Markov decomposition `h = 𝔥 + h̊` on `B_ρ(z)`
(`IsMarkovDecomp P h (ballO z ρ) 𝔥 h̊`), almost surely the harmonic function representing `𝔥` on `B_ρ(z)` is
`u ↦ circleAvg h ρ z + harmBall h z ρ u` (`ae_harm_eq_harmBall_at`).

Route: translation `u ↦ u + z`.  `g = h(·+z)` is a whole-plane GFF (not normalized) and, by
`IsMarkovDecomp.affineComp`, `g = 𝔥(·+z) + h̊(·+z)` is a Markov decomposition on `B_ρ(0)`.  The centre-0
identification of `MarkovModes.lean` needs only the second moments of the modes (`ModeMoments`), which for
`g` are those of `h` about the centre `z` (`ModeFactsAt.lean`).  No hypothesis on `V ∩ ∂𝔻` is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

namespace Trace

theorem circlePairN_affineComp_one (f : DistC) (z : ℂ) (r : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    circlePairN (affineComp 1 z f) 0 r g n = circlePairN f z r g n := by
  unfold circlePairN
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [GFFInv.affineComp_apply, GM.Tight.testAffinePull_one_bumpTest]
  have : circleMap 0 r θ + z = circleMap z r θ := by
    simp [circleMap]; ring
  rw [this]
  simp

theorem circlePair_affineComp_one (f : DistC) (z : ℂ) (r : ℝ) (g : ℝ → ℝ) :
    circlePair (affineComp 1 z f) 0 r g = circlePair f z r g := by
  unfold circlePair
  congr 1
  funext n
  exact circlePairN_affineComp_one f z r g n

theorem cmode_affineComp_one (f : DistC) (z : ℂ) (r : ℝ) (k : ℕ) :
    cmode (affineComp 1 z f) 0 r k = cmode f z r k := by
  unfold cmode; rw [circlePair_affineComp_one]

theorem smode_affineComp_one (f : DistC) (z : ℂ) (r : ℝ) (k : ℕ) :
    smode (affineComp 1 z f) 0 r k = smode f z r k := by
  unfold smode; rw [circlePair_affineComp_one]

theorem harmBall_affineComp_one (f : DistC) (z : ℂ) (r : ℝ) (u : ℂ) :
    harmBall (affineComp 1 z f) 0 r (u - z) = harmBall f z r u := by
  unfold harmBall
  simp only [sub_zero, cmode_affineComp_one, smode_affineComp_one]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC} {ρ : ℝ}

/-- the translated field has the mode moments (those of `h` about the centre `z`) -/
theorem modeMoments_affineComp_one [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (z : ℂ) :
    ModeMoments (fun ω => affineComp 1 z (h ω)) P := by
  refine ⟨fun i r hr => ?_, fun i ρ hρ => ?_⟩
  · simp only [circlePair_affineComp_one]
    exact memLp_mode_at hh z i hr
  · simp only [circlePair_affineComp_one]
    exact tendsto_variance_mode_at hh z i hρ

/-- **Identification of the harmonic part, centre `0`, from `ModeMoments`.** -/
theorem ae_harm_eq_harmBall_of_moments [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hM : ModeMoments h P) (hρ : 0 < ρ) (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, HarmonicOnNhd g (ball 0 ρ) ∧
      IsFunOn (ballO 0 ρ) (restrictTo (ballO 0 ρ) (hhar ω)) g ∧
      ∀ u ∈ ball (0 : ℂ) ρ, g u = circleAvg (h ω) ρ 0 + harmBall (h ω) 0 ρ u := by
  filter_upwards [ae_harm_data hρ H, ae_traceIn_harm_eq_bdy_of_moments hh hM hρ H] with ω hd he
  obtain ⟨g, y, hg, hfun, hy, hsum⟩ := hd
  have hyb : y = bdyTrace ρ (h ω) := by
    rw [← he, (traceConv_of_harmonic hρ hfun hg hy).traceIn_eq]
  refine ⟨g, hg, hfun, fun u hu => ?_⟩
  have hs := hsum u hu
  rw [hyb] at hs
  rw [harmBall_eq_of_hasSum (h ω) hρ u hs]
  have : bdyTrace ρ (h ω) (0, true) = circleAvg (h ω) ρ 0 := circlePair_trW_zero rfl _ _
  rw [this]
  ring

theorem preOpens_one_ballO (z : ℂ) (ρ : ℝ) :
    DFGPS.preOpens 1 z (ballO z ρ) = ballO 0 ρ := by
  ext y
  show y ∈ DFGPS.preOpens 1 z (ballO z ρ) ↔ y ∈ ballO 0 ρ
  rw [DFGPS.mem_preOpens one_ne_zero]
  simp [ballO, dist_eq_norm]

/-- **Markov identification at an arbitrary centre.**  For a normalized whole-plane GFF `h` and a Markov
decomposition `h = 𝔥 + h̊` on `B_ρ(z)`, almost surely `𝔥` is represented on `B_ρ(z)` by the harmonic function
`u ↦ h_ρ(z) + harmBall h z ρ u`. -/
theorem ae_harm_eq_harmBall_at [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) {z : ℂ}
    (hρ : 0 < ρ) (H : IsMarkovDecomp P h (ballO z ρ) hhar hz) :
    ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, HarmonicOnNhd g (ball z ρ) ∧
      IsFunOn (ballO z ρ) (restrictTo (ballO z ρ) (hhar ω)) g ∧
      ∀ u ∈ ball z ρ, g u = circleAvg (h ω) ρ z + harmBall (h ω) z ρ u := by
  have H' := H.affineComp one_pos z
  rw [preOpens_one_ballO] at H'
  filter_upwards [ae_harm_eq_harmBall_of_moments (hh.1.affineComp one_pos z)
    (modeMoments_affineComp_one hh z) hρ H'] with ω hω
  obtain ⟨g0, hg0h, hg0f, hg0v⟩ := hω
  have hUV : ∀ y : ℂ, y ∈ ballO 0 ρ ↔ (1 : ℝ) • y + z ∈ ballO z ρ := by
    intro y; simp [ballO, dist_eq_norm]
  refine ⟨fun u => g0 (u - z), ?_, ?_, fun u hu => ?_⟩
  · refine harmonicOnNhd_comp_holo (V := ball 0 ρ) isOpen_ball isOpen_ball hg0h ?_ fun x hx => ?_
    · fun_prop
    · simpa [dist_eq_norm] using hx
  · intro φ
    rw [GM.restrictTo_apply_eq_scale one_pos hUV, hg0f]
    simp_rw [GM.testScalePush_apply]
    have e : ∀ x : ℂ, g0 x * φ ((1 : ℝ) • x + z) = (fun u : ℂ => g0 (u - z) * φ u) (x + z) := by
      intro x; simp
    simp_rw [e]
    rw [integral_add_right_eq_self (fun u : ℂ => g0 (u - z) * φ u) z, one_pow, one_mul]
  · have hu' : u - z ∈ ball (0 : ℂ) ρ := by simpa [dist_eq_norm] using hu
    show g0 (u - z) = _
    rw [hg0v _ hu', GM.Tight.circleAvg_affineComp_one, harmBall_affineComp_one]

end Trace

end LQGBallBdyDim
