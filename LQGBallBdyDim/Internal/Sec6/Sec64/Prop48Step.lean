import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Fo
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48MeasCirc
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Incl

/-!
# Proposition 4.8: the one-scale step (6.34)-(6.36)

Gwynne, arXiv:1909.08588, proof of Proposition 4.8: for `j ≥ 1`,
`P[E_{z,j} ∩ H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}] ≥ P[E^3 ∩ E^{in} ∩ E^{out} ∩ E^†] P[E^∘] ≥ (p₀/2) P[E^∘]`
(independence by Lemma 6.7 for the rescaled field `h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)`, then the inclusion (6.35)).

The locality statements that are *not* proved in the project so far are explicit hypotheses
(`hHH`: Lemma 4.6 for `H^{out} ∩ H^{in}`; `hDag`: `E^†` is a.s. an event of the lateral σ-algebra `latSigma`;
`hC10`: the a.s. inclusion `EinD ∩ EoutD ⊆ cond10`, Lemma 4.5/4.6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set LQGMetric
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn)

namespace LQGBallBdyDim

/-- `P(A) ≤ P(A ∩ B ∩ C ∩ D) + P(Bᶜ) + P(Cᶜ) + P(Dᶜ)` -/
theorem measure_le_inter_add {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A B C D : Set Ω) :
    P A ≤ P (A ∩ B ∩ C ∩ D) + P Bᶜ + P Cᶜ + P Dᶜ := by
  have hsub : A ⊆ (A ∩ B ∩ C ∩ D) ∪ Bᶜ ∪ Cᶜ ∪ Dᶜ := by
    intro ω hω
    by_cases hb : ω ∈ B
    · by_cases hc : ω ∈ C
      · by_cases hd : ω ∈ D
        · exact Or.inl (Or.inl (Or.inl ⟨⟨⟨hω, hb⟩, hc⟩, hd⟩))
        · exact Or.inr hd
      · exact Or.inl (Or.inr hc)
    · exact Or.inl (Or.inl (Or.inr hb))
  refine (measure_mono hsub).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine add_le_add ((measure_union_le _ _).trans ?_) le_rfl
  exact add_le_add ((measure_union_le _ _).trans le_rfl) le_rfl

/-- from `ofReal p0 ≤ P(A)` and three complements `≤ ofReal (p0/100)`: `P(A ∩ B ∩ C ∩ D) ≥ ofReal (p0/2)` -/
theorem ofReal_half_le_inter {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {p0 : ℝ} (hp0 : 0 < p0)
    (A B C D : Set Ω) (hA : ENNReal.ofReal p0 ≤ P A) (hB : P Bᶜ ≤ ENNReal.ofReal (p0 / 100))
    (hC : P Cᶜ ≤ ENNReal.ofReal (p0 / 100)) (hD : P Dᶜ ≤ ENNReal.ofReal (p0 / 100)) :
    ENNReal.ofReal (p0 / 2) ≤ P (A ∩ B ∩ C ∩ D) := by
  have h1 := measure_le_inter_add P A B C D
  have h2 : ENNReal.ofReal p0 ≤ P (A ∩ B ∩ C ∩ D) + ENNReal.ofReal (3 * (p0 / 100)) := by
    refine hA.trans (h1.trans ?_)
    have e : ENNReal.ofReal (3 * (p0 / 100)) = ENNReal.ofReal (p0 / 100) + ENNReal.ofReal (p0 / 100) +
        ENNReal.ofReal (p0 / 100) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    rw [e, add_assoc _ (P Cᶜ) _, add_assoc _ (P Bᶜ) _]
    exact add_le_add le_rfl (add_le_add (add_le_add hB hC) hD |>.trans' (by
      rw [add_assoc]))
  have h3 : ENNReal.ofReal (p0 / 2) + ENNReal.ofReal (3 * (p0 / 100)) ≤ ENNReal.ofReal p0 := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h3.trans h2)

section Step

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- **The one-scale bound (6.34)-(6.36)**: `P[target_j] ≥ (p₀/2) · P[E^∘_{z,j}]`. -/
theorem prop48_step {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) (ps p : EvPar) (hsD : ps.D = Dm) (hsγ : ps.γ = γ)
    (hpD : p.D = Dm) (hpγ : p.γ = γ) (hα : p.α = ps.α) (hA0 : 0 < ps.A) (hξ : 0 < xiGamma γ) {κ : ℝ} (αp : ℝ) (hαp : ps.α ≤ αp) (h0αp : 0 ≤ αp)
    (hκ : xiGamma γ * αp / 2 < κ) (hAA : inclA2 ps.A ps.α ≤ p.A) (hKK : inclA2 ps.A ps.α ≤ p.K)
    {j : ℕ} (hj : 1 ≤ j)
    (hconst : ps.A * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1) + inclA2 ps.A ps.α * logGap j ^ ((3 : ℝ) / 4))) /
      (1 - Real.exp (xiGamma γ * αp / 2 - κ)) ≤ c6 p j)
    {S : Set (ℕ × Bool → ℝ)} (hS : MeasurableSet S) (z : ℂ) {μ : Measure DistC} (hμ : μ = P.map h)
    {p0 : ℝ} (hp0 : 0 < p0)
    (h3 : ENNReal.ofReal p0 ≤ P (h ⁻¹' cond3 ps z j))
    (hIn : P (h ⁻¹' (Ein ps μ z j)ᶜ) ≤ ENNReal.ofReal (p0 / 100))
    (hOut : P (h ⁻¹' (Eout ps μ (Trace.traceIn (1 / 3) ⁻¹' S) z j)ᶜ) ≤ ENNReal.ofReal (p0 / 100))
    (hDagP : 1 - ENNReal.ofReal (p0 / 100) ≤ P (EdagΩ ps κ hH z j))
    (hHH : AEEventIn P (outSig h z j) (h ⁻¹' (Hout ps z (j - 1) ∩ Hin ps z (j - 1))))
    (hDag : AEEventIn P (latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω))) (EdagΩ ps κ hH z j))
    (hC10 : ∀ᵐ f ∂μ, f ∈ EinD ps μ z j → f ∈ EoutD ps μ z j → f ∈ cond10 ps μ z j) :
    ENNReal.ofReal (p0 / 2) * P (h ⁻¹' Ecirc ps z j) ≤
      P (h ⁻¹' (Ezj p μ (Trace.traceIn (1 / 3) ⁻¹' S) z j ∩ Hout p z (j - 1) ∩ Hin p z (j - 1))) := by
  have hR : 0 < epsJ (j - 1) := epsJ_pos _
  have hn := isNormalizedWPGFF_rescaledField hh hR z
  have h19 := epsJ_nineteen hj
  have hεj := epsJ_pos j
  have ha : 0 < 6 * epsJ j / epsJ (j - 1) := by positivity
  have hab : 6 * epsJ j / epsJ (j - 1) < 1 / 3 := by
    rw [div_lt_iff₀ hR]; linarith
  have hD' : IsStrongLQGMetric ps.γ ps.D := by rw [hsD, hsγ]; exact hD
  have hFi := aeEventIn_inner_events ps hD' hh μ z hj
  have hFo := aeEventIn_outer_events ps hh μ z j hS hHH
  have hC := aeEventIn_Ecirc_mid hh ps z j
  have hind := prop48_indep hn ha hab (by norm_num) hC hFi hFo hDag
  -- null-measurability of `E^†` and its complement bound
  have hlat : latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω)) ≤ (inferInstance : MeasurableSpace Ω) := by
    refine iSup_le fun ψ => ?_
    exact ((LQGMetric.GFFInv.measurable_pair ψ.1).comp hn.1.measurable).comap_le
  have hnm : NullMeasurableSet (EdagΩ ps κ hH z j) P := by
    obtain ⟨F, hF, e⟩ := hDag
    exact (hlat _ hF).nullMeasurableSet.congr e.symm
  have hDagC : P (EdagΩ ps κ hH z j)ᶜ ≤ ENNReal.ofReal (p0 / 100) := by
    rw [prob_compl_eq_one_sub₀ hnm]
    calc 1 - P (EdagΩ ps κ hH z j) ≤ 1 - (1 - ENNReal.ofReal (p0 / 100)) := tsub_le_tsub_left hDagP 1
      _ ≤ ENNReal.ofReal (p0 / 100) := tsub_le_iff_right.2 le_add_tsub
  -- the event `F = E^3 ∩ E^{in} ∩ E^{out} ∩ E^†` has probability `≥ p₀/2`
  have hF : ENNReal.ofReal (p0 / 2) ≤
      P (h ⁻¹' cond3 ps z j ∩ h ⁻¹' Ein ps μ z j ∩ h ⁻¹' Eout ps μ (Trace.traceIn (1 / 3) ⁻¹' S) z j ∩
        EdagΩ ps κ hH z j) :=
    ofReal_half_le_inter P hp0 _ _ _ _ h3 (by simpa [preimage_compl] using hIn)
      (by simpa [preimage_compl] using hOut) hDagC
  have e1 : h ⁻¹' cond3 ps z j ∩ h ⁻¹' Ein ps μ z j ∩ h ⁻¹' Eout ps μ (Trace.traceIn (1 / 3) ⁻¹' S) z j ∩
        EdagΩ ps κ hH z j = h ⁻¹' (cond3 ps z j ∩ Ein ps μ z j) ∩
          h ⁻¹' Eout ps μ (Trace.traceIn (1 / 3) ⁻¹' S) z j ∩ EdagΩ ps κ hH z j := by
    rw [preimage_inter]
  rw [e1] at hF
  -- inclusion (6.35)
  have hincl := prop48_incl_ae hγ0 hγ2 hD hh hH ps p hsD hsγ hpD hpγ hα hA0 hξ αp hαp h0αp hκ hAA hKK hj hconst hμ
    (Trace.traceIn (1 / 3) ⁻¹' S) z hC10
  calc ENNReal.ofReal (p0 / 2) * P (h ⁻¹' Ecirc ps z j)
      ≤ P (h ⁻¹' (cond3 ps z j ∩ Ein ps μ z j) ∩ h ⁻¹' Eout ps μ (Trace.traceIn (1 / 3) ⁻¹' S) z j ∩
          EdagΩ ps κ hH z j) * P (h ⁻¹' Ecirc ps z j) := mul_le_mul_left hF _
    _ = _ := hind.symm
    _ ≤ _ := by
      refine measure_mono_ae ?_
      filter_upwards [hincl] with ω hω hmem
      exact hω hmem.1.2 ⟨⟨hmem.1.1.1, hmem.1.1.2⟩, hmem.2⟩

end Step

end LQGBallBdyDim
