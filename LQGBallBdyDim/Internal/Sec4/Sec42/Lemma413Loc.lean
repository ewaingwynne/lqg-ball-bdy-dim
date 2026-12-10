import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma412

/-!
# Locality of the events of Section 4 in prescribed regions (inputs of Lemma 4.13)

* `aeEventIn_Ezj_V`: `E_{z,i+1}` is a.s. determined by `h|_V` for any open `V ⊇ A_{ε_{i+1}, 2ε_i}(z)`
  (Lemma 4.3, with the change of centring to the raw field).
* `aeEventIn_Enm_V`: `E^n_{m'}(z)` is a.s. determined by `h|_V` for any open `V ⊇ A_{ε_n, 2ε_{m'-1}}(z)`
  (the explicit hypothesis `Meas410`, i.e. (4.10), plus the change of centring).
* `lemma_4_11_upper_ae`: the upper bound (4.14) for events `G` that are only a.s. in the outside
  σ-algebra.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn fieldSigma annulus ballO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem annulus_mono' (z : ℂ) {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    annulus z a b ≤ annulus z a' b' := by
  intro w hw
  exact ⟨lt_of_le_of_lt ha hw.1, lt_of_lt_of_le hw.2 hb⟩

theorem aeEventIn_Ezj_V {h : Ω → DistC} [IsProbabilityMeasure P] (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (L : ℝ) (z : ℂ)
    (i : ℕ) (V : TopologicalSpace.Opens ℂ) (hV : annulus z (epsJ (i + 1)) (2 * epsJ i) ≤ V) :
    AEEventIn P (fieldSigma h V) (h ⁻¹' Ezj p μ (Trace.c7can p.A L) z (i + 1)) := by
  have h1 := Trace.lemma_4_3 p hD hh μ L z (j := i + 1) (by omega)
  rw [comap_annSigma_eq] at h1
  simp only [Nat.add_sub_cancel] at h1
  have h19 := epsJ_succ_mul_le i
  have hp := epsJ_pos (i + 1)
  have hp' := epsJ_pos i
  refine aeEventIn_of_le_aeSigma ?_ h1
  refine fieldSigma_centre_le_raw hh z (a := epsJ i) (s := epsJ i / 2) (t := 2 * epsJ i)
    (by linarith) (by linarith) (by linarith) _ _ ?_ ?_
  · exact (annulus_mono' z le_rfl (by linarith)).trans hV
  · exact (annulus_mono' z (by linarith) le_rfl).trans hV

theorem aeEventIn_Enm_V {h : Ω → DistC} [IsProbabilityMeasure P] {p : EvPar} {μ : Measure DistC}
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hh : IsWholePlaneGFF h P) (hM : Meas410 p μ c7 P h)
    (z : ℂ) (n i : ℕ) (V : TopologicalSpace.Opens ℂ) (hV : annulus z (epsJ n) (2 * epsJ i) ≤ V) :
    AEEventIn P (fieldSigma h V) (h ⁻¹' Enm p μ c7 n (i + 1) z) := by
  by_cases hn : n < i + 1
  · rw [Enm_of_lt p μ c7 hn z]
    exact aeEventIn_univ
  · push_neg at hn
    have h1 := hM.enm z n (i + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    have h19 := epsJ_succ_mul_le i
    have hp' := epsJ_pos i
    have hn' : epsJ n ≤ epsJ (i + 1) := epsJ_strictAnti.antitone hn
    have hp := epsJ_pos (i + 1)
    refine aeEventIn_of_le_aeSigma ?_ h1
    refine fieldSigma_centre_le_raw hh z (a := epsJ i) (s := epsJ i / 2) (t := 2 * epsJ i)
      (by linarith) (by linarith) (by linarith) _ _ ?_ ?_
    · exact (annulus_mono' z le_rfl (by linarith)).trans hV
    · exact (annulus_mono' z (by linarith) le_rfl).trans hV

/-- (4.14) for events that are only a.s. in the outside σ-algebra -/
theorem lemma_4_11_upper_ae [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3) {m n : ℕ} (hmn : m + 1 ≤ n)
    {G : Set Ω} (hG : AEEventIn P (Trace.outSig h z (epsJ m)) G) :
    P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 1) z) ≤
      ENNReal.ofReal L * P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 2) z) *
        P (G ∩ h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) := by
  obtain ⟨F, hF, e⟩ := hG
  have := lemma_4_11_upper p hD hh μ L hM hz hmn hF
  rwa [measure_congr ((e.inter Filter.EventuallyEq.rfl).inter Filter.EventuallyEq.rfl),
    measure_congr (e.inter Filter.EventuallyEq.rfl)]

end LQGBallBdyDim
