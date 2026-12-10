import LQGBallBdyDim.Internal.Sec5.Lemma55FC
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma412
import LQGMetric.Papers.DFGPS.L3_2Meas

/-!
# §5.1: locality of `F_C`

Gwynne, arXiv:1909.08588, proof of Lemma 5.9/5.10 ("By the locality of the metric (Axiom II), the event `F_C` is a.s.
determined by `h|_{A_{5/6,7/8}(0)}`"), audit S3-07.

`aeEventIn_FC_fieldSigma` : `F_C` is a.s. an event of `σ(h|_V)` for every open `V ⊇ {5/6 ≤ |w| ≤ 7/8}`.  The proof
follows `aeEventIn_cond4`: the distance across the closed annulus is the infimum of the internal distances in `V` over
dense subsets of the two circles (`setDist_eq_iInf_dense`), which the locality axiom expresses through `h|_V`.

`aeEventIn_FC_out` : for `|z| < 1/3`, `F_C` is a.s. an event of `σ(h|_{ℂ∖B_{ε_1}(z)})` (`Trace.outSig h z ε_1`),
because `V = A_{4/5,9/10}(0) ⊆ ℂ ∖ B_{ε_1}(z)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn ballO)
open LQGMetric.DFGPS.L32M (exists_denseSeq setDist_eq_iInf_dense)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} {p : EvPar}

theorem aeEventIn_FC_fieldSigma (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (C : ℝ)
    (V : TopologicalSpace.Opens ℂ) (hV : ∀ w : ℂ, 5 / 6 ≤ ‖w - 0‖ → ‖w - 0‖ ≤ 7 / 8 → w ∈ V) :
    AEEventIn P (fieldSigma h V) (h ⁻¹' FC p C) := by
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh
  obtain ⟨Φ, hΦ, hΦae⟩ := hD.locality P h hgp V
  obtain ⟨b, hbS, hbD⟩ := exists_denseSeq (S := sphere (0 : ℂ) (5 / 6))
    (NormedSpace.sphere_nonempty.2 (by norm_num))
  obtain ⟨c, hcS, hcD⟩ := exists_denseSeq (S := sphere (0 : ℂ) (7 / 8))
    (NormedSpace.sphere_nonempty.2 (by norm_num))
  let R : Ω → (ℕ × ℕ → ℝ≥0∞) := fun ω q => Φ (restrictTo V (h ω)) (b q.1) (c q.2)
  have hR : Measurable[fieldSigma h V] R := by
    have hG : Measurable fun x : DistOn V => fun q : ℕ × ℕ => Φ x (b q.1) (c q.2) :=
      measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hΦ)
    exact hG.comp (Measurable.of_comap_le le_rfl)
  set S : Set (ℕ × ℕ → ℝ≥0∞) := {x | ENNReal.ofReal C ≤ ⨅ q, x q} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (Measurable.iInf fun q => measurable_pi_apply q)
  refine ⟨R ⁻¹' S, hR hS, ?_⟩
  filter_upwards [hΦae, hD.length P h hgp] with ω h1 hl
  have hsd := setDist_eq_iInf_dense (p.D (h ω)) hl V.isOpen (z := (0 : ℂ)) (ρ₁ := 5 / 6) (ρ₂ := 7 / 8)
    (by norm_num) hV hbS hcS hbD hcD
  have hRe : ∀ q : ℕ × ℕ, R ω q = (p.D (h ω)).internal V (b q.1) (c q.2) := fun q => by
    have nb : ‖b q.1‖ = 5 / 6 := by simpa using hbS q.1
    have nc : ‖c q.2‖ = 7 / 8 := by simpa using hcS q.2
    have hb' : b q.1 ∈ (V : Set ℂ) := hV _ (by simp [nb]) (by simp [nb]; norm_num)
    have hc' : c q.2 ∈ (V : Set ℂ) := hV _ (by simp [nc]; norm_num) (by simp [nc])
    exact (h1 _ hb' _ hc').symm
  refine propext ?_
  show ENNReal.ofReal C ≤ Blueprint.setDist (p.D (h ω)) _ _ ↔ ENNReal.ofReal C ≤ ⨅ q, R ω q
  rw [hsd]
  simp only [hRe]

theorem aeEventIn_FC_out (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (C : ℝ) {z : ℂ}
    (hz : ‖z‖ < 1 / 3) :
    AEEventIn P (Trace.outSig h z (epsJ 1)) (h ⁻¹' FC p C) := by
  have hV : ∀ w : ℂ, 5 / 6 ≤ ‖w - 0‖ → ‖w - 0‖ ≤ 7 / 8 → w ∈ (annulus 0 (4 / 5) (9 / 10) : Set ℂ) :=
    fun w h1 h2 => show 4 / 5 < ‖w - 0‖ ∧ ‖w - 0‖ < 9 / 10 from ⟨by linarith, by linarith⟩
  refine aeEventIn_mono (fieldSigma_le_outSig z (annulus 0 (4 / 5) (9 / 10)) ?_)
    (aeEventIn_FC_fieldSigma hD hh C _ hV)
  intro w hw hwb
  have h1 : 4 / 5 < ‖w - 0‖ := hw.1
  have h2 : ‖w - z‖ < epsJ 1 := by
    have : w ∈ Metric.ball z (epsJ 1) := hwb
    simpa [dist_eq_norm] using this
  have h3 : epsJ 1 ≤ 1 / 3 := by
    have := epsJ_succ_mul_le 0; have := epsJ_pos 1; rw [epsJ_zero] at *; linarith
  have h4 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub w z 0
    simpa using this
  rw [sub_zero] at h1
  linarith

end LQGBallBdyDim
