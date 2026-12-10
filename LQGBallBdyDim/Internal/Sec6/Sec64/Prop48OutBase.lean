import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Fi
import LQGBallBdyDim.Internal.Sec4.Lemma43Trace

/-!
# Proposition 4.8: locality of the outer events on `A_{ε_{j-1}/3,ε_{j-1}}(z)`

Gwynne, arXiv:1909.08588, proof of Proposition 4.8.  `outSig h z j = σ((h - h_{ε_{j-1}}(z))|_{A_{ε_{j-1}/3,ε_{j-1}}(z)})`.
The circle average and modes on `∂B_{ε_{j-1}/3}(z)` are a.s. functions of it (collar locality of the closed
annulus), which gives items b, c, d of `E^{out}`; the exact inclusion `outSig ≤ outerFieldSigma g (1/3)`
(pairings with test functions supported in `{1/3 < |w| < 1}`) is in `Prop48OutIncl`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

/-- `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_{j-1}/3,ε_{j-1}}(z)})` -/
@[instance_reducible] def outSig {Ω : Type} (h : Ω → DistC) (z : ℂ) (j : ℕ) : MeasurableSpace Ω :=
  fieldSigma (fun ω => centerAt (epsJ (j - 1)) z (h ω))
    (annulus z (epsJ (j - 1) / 3) (epsJ (j - 1)))

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem outR_lt (j : ℕ) : epsJ (j - 1) / 3 < epsJ (j - 1) := by have := epsJ_pos (j - 1); linarith

theorem exists_measurable_circTrace_out (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    ∃ F : Ω → (ℝ × (ℕ → ℝ)) × (ℕ → ℝ), Measurable[outSig h z j] F ∧
      (fun ω => circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z (h ω))) =ᵐ[P] F := by
  have hR := epsJ_pos (j - 1)
  have hr : epsJ (j - 1) / 3 ∈ Icc (epsJ (j - 1) / 3) (epsJ (j - 1)) := ⟨le_rfl, (outR_lt j).le⟩
  have hg := isWholePlaneGFF_centerAt hh z (epsJ (j - 1))
  have hR3 : 0 < epsJ (j - 1) / 3 := by positivity
  obtain ⟨F0, hF0, e0⟩ := exists_measurable_circleAvg_closed hg z hR3 (outR_lt j) hr
  have hC : ∀ k, ∃ F : Ω → ℝ, Measurable[outSig h z j] F ∧
      (fun ω => cmode (centerAt (epsJ (j - 1)) z (h ω)) z (epsJ (j - 1) / 3) k) =ᵐ[P] F := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := exists_measurable_circlePair_closed hg z hR3 (outR_lt j) hr true hk
      refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
      filter_upwards [e] with ω hω
      rw [circlePair_cos_eq]; simp only [hω]
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨fun ω => 2 * F0 ω, hF0.const_mul 2, ?_⟩
      filter_upwards [e0] with ω h1
      unfold cmode
      have : (fun θ : ℝ => Real.cos (((0 : ℕ) : ℝ) * θ)) = fun _ => 1 := by
        funext θ; simp
      rw [this, circlePair_one, h1]
  have hS : ∀ k, ∃ F : Ω → ℝ, Measurable[outSig h z j] F ∧
      (fun ω => smode (centerAt (epsJ (j - 1)) z (h ω)) z (epsJ (j - 1) / 3) k) =ᵐ[P] F := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := exists_measurable_circlePair_closed hg z hR3 (outR_lt j) hr false hk
      refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
      filter_upwards [e] with ω hω
      rw [circlePair_sin_eq]; simp only [hω]
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨fun _ => 0, @measurable_const ℝ Ω _ (outSig h z j) 0, ?_⟩
      refine Filter.Eventually.of_forall fun ω => ?_
      unfold smode circlePair
      have : (fun θ : ℝ => Real.sin (((0 : ℕ) : ℝ) * θ)) = fun _ => 0 := by
        funext θ; simp
      rw [this]
      have h0 : circlePairN (centerAt (epsJ (j - 1)) z (h ω)) z (epsJ (j - 1) / 3) (fun _ => 0) =
          fun _ => 0 := by
        funext n; simp [circlePairN]
      show 2 * Filter.atTop.limUnder (circlePairN (centerAt (epsJ (j - 1)) z (h ω)) z
        (epsJ (j - 1) / 3) fun _ => 0) = 0
      rw [h0, (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq]
      simp
  choose FC hFC eC using hC
  choose FS hFS eS using hS
  refine ⟨fun ω => ((F0 ω, fun k => FC k ω), fun k => FS k ω), ?_, ?_⟩
  · exact @measurable_trace_mk Ω (outSig h z j) F0 FC FS hF0 hFC hFS
  · have h1 : ∀ᵐ ω ∂P, ∀ k, cmode (centerAt (epsJ (j - 1)) z (h ω)) z (epsJ (j - 1) / 3) k = FC k ω :=
      ae_all_iff.2 eC
    have h2 : ∀ᵐ ω ∂P, ∀ k, smode (centerAt (epsJ (j - 1)) z (h ω)) z (epsJ (j - 1) / 3) k = FS k ω :=
      ae_all_iff.2 eS
    filter_upwards [h1, h2, e0] with ω a1 a2 a3
    unfold circTrace
    rw [a3]
    simp only [Prod.mk.injEq, true_and]
    exact ⟨funext a1, funext a2⟩


theorem measurable_centred_circleAvg_out (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    ∃ F : Ω → ℝ, Measurable[outSig h z j] F ∧
      (fun ω => circleAvg (h ω) (epsJ (j - 1) / 3) z - circleAvg (h ω) (epsJ (j - 1)) z) =ᵐ[P] F := by
  have hR := epsJ_pos (j - 1)
  have hR3 : 0 < epsJ (j - 1) / 3 := by positivity
  obtain ⟨F, hF, hae⟩ := exists_measurable_circleAvg_closed
    (isWholePlaneGFF_centerAt hh z (epsJ (j - 1))) z hR3 (outR_lt j)
    (r := epsJ (j - 1) / 3) ⟨le_rfl, (outR_lt j).le⟩
  refine ⟨F, hF, ?_⟩
  filter_upwards [hae, ae_circleAvg_centerAt hh z (epsJ (j - 1)) hR3] with ω h1 h2
  rw [← h1, h2]

theorem exists_measurable_cmode_out (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[outSig h z j] F ∧
      (fun ω => cmode (h ω) z (epsJ (j - 1) / 3) k) =ᵐ[P] F := by
  have hR := epsJ_pos (j - 1)
  have hR3 : 0 < epsJ (j - 1) / 3 := by positivity
  obtain ⟨F, hF, e⟩ := exists_measurable_circlePair_closed
    (isWholePlaneGFF_centerAt hh z (epsJ (j - 1))) z hR3 (outR_lt j)
    (r := epsJ (j - 1) / 3) ⟨le_rfl, (outR_lt j).le⟩ true hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [e] with ω hω
  rw [circlePair_cos_eq, ← hω, circlePair_centerAt _ z (h ω) true hk]

theorem exists_measurable_smode_out (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[outSig h z j] F ∧
      (fun ω => smode (h ω) z (epsJ (j - 1) / 3) k) =ᵐ[P] F := by
  have hR := epsJ_pos (j - 1)
  have hR3 : 0 < epsJ (j - 1) / 3 := by positivity
  obtain ⟨F, hF, e⟩ := exists_measurable_circlePair_closed
    (isWholePlaneGFF_centerAt hh z (epsJ (j - 1))) z hR3 (outR_lt j)
    (r := epsJ (j - 1) / 3) ⟨le_rfl, (outR_lt j).le⟩ false hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [e] with ω hω
  rw [circlePair_sin_eq, ← hω, circlePair_centerAt _ z (h ω) false hk]

variable (p : EvPar)

theorem aeEventIn_EoutB_out (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    AEEventIn P (outSig h z j) (h ⁻¹' EoutB p z j) := by
  obtain ⟨F, hF, e⟩ := measurable_centred_circleAvg_out hh z j
  refine ⟨{ω | |F ω| ≤ p.A}, ?_, ?_⟩
  · exact (measurableSet_le (continuous_abs.measurable.comp hF) measurable_const :
      MeasurableSet[outSig h z j] {ω | |F ω| ≤ p.A})
  · refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [e] with ω hω
    simp only [mem_preimage, EoutB, mem_ofPred_eq, ← hω]

theorem aeEventIn_cond9In_out (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    AEEventIn P (outSig h z j) (h ⁻¹' cond9In p z j) := by
  have := aeEventIn_modeSum_le (outSig h z j) (P := P)
    (countable_ratPts.mono (inter_subset_left :
      ratPts ∩ (Blueprint.annulus z (epsJ (j - 1) / 2) (epsJ (j - 1)) : Set ℂ) ⊆ ratPts))
    (fun u k => inW (epsJ (j - 1) / 3) (epsJ (j - 1)) ‖u - z‖ k) (fun u => by simp [inW])
    (fun u => Complex.arg (u - z))
    (fun u => Real.log (epsJ (j - 1) / ‖u - z‖) / Real.log (epsJ (j - 1) / (epsJ (j - 1) / 3))) p.A
    (fun ω => circleAvg (h ω) (epsJ (j - 1) / 3) z - circleAvg (h ω) (epsJ (j - 1)) z)
    (fun ω k => cmode (h ω) z (epsJ (j - 1) / 3) k) (fun ω k => smode (h ω) z (epsJ (j - 1) / 3) k)
    (measurable_centred_circleAvg_out hh z j)
    (fun k hk => exists_measurable_cmode_out hh z j hk)
    (fun k hk => exists_measurable_smode_out hh z j hk)
  convert this using 2
  ext ω
  simp [cond9In, harmIn]

/-- item d of `E^{out}` -/
theorem aeEventIn_EoutD_out (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (z : ℂ) (j : ℕ) :
    AEEventIn P (outSig h z j) (h ⁻¹' EoutD p μ z j) := by
  have hS : MeasurableSet[outCircSigma z j] {f : DistC | (7 / 8 : ℝ) ≤
      (μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | outCircSigma z j]) f} :=
    measurableSet_le measurable_const stronglyMeasurable_condExp.measurable
  obtain ⟨F, hF, e⟩ := exists_measurable_circTrace_out hh z j
  obtain ⟨B, hB, hBS⟩ := hS
  refine ⟨F ⁻¹' B, hF hB, ?_⟩
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [e] with ω hω
  have h1 : (h ω ∈ EoutD p μ z j) ↔ (circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z (h ω)) ∈ B) := by
    have := congrArg (fun S : Set DistC => h ω ∈ S) hBS
    simpa [EoutD, circTrace] using this.symm
  simp only [mem_preimage, h1, hω]

end

end LQGBallBdyDim
