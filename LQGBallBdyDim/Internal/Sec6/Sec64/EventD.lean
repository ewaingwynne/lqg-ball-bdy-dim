import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma69

/-!
# §6.4: the conditional conditions `EinD`, `EoutD` have probability close to one (item d of Lemmas 6.10, 6.11)

Gwynne, arXiv:1909.08588, proofs of Lemmas 6.10 and 6.11: "By Lemma 6.9, after possibly increasing `A`, we can arrange
that the probability of condition d is also at least `1 - p₀/200`."  Here this is Lemma 6.9 with a conditioning
level `q = 1 - min (1/8) η ≥ 7/8` close to one (`{condExp ≥ q} ⊆ {condExp ≥ 7/8}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem measure_compl_le_of_ge {μ : Measure DistC} [IsProbabilityMeasure μ] {S E : Set DistC} {q : ℝ}
    (hq0 : 0 ≤ q) (hE : MeasurableSet E) (hsub : S ⊆ E) (hS : ENNReal.ofReal q ≤ μ S) :
    μ Eᶜ ≤ ENNReal.ofReal (1 - q) := by
  rw [prob_compl_eq_one_sub hE]
  have h1 : ENNReal.ofReal q ≤ μ E := hS.trans (measure_mono hsub)
  calc 1 - μ E ≤ 1 - ENNReal.ofReal q := tsub_le_tsub_left h1 1
    _ = ENNReal.ofReal (1 - q) := by
        rw [ENNReal.ofReal_sub _ hq0, ENNReal.ofReal_one]

/-- **Item d of `E^{in}`, uniformly:** `P[h ∉ EinD] ≤ η`. -/
theorem prob_EinD_compl_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, ∀ (p : EvPar), p.D = Dm → p.γ = γ → A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P →
      ∀ {μ : Measure DistC}, μ = P.map h → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' (EinD p μ z j)ᶜ) ≤ ENNReal.ofReal η := by
  set e : ℝ := min (1 / 8) η with he
  have he0 : 0 < e := lt_min (by norm_num) hη
  have he1 : e ≤ 1 / 8 := min_le_left _ _
  have heη : e ≤ η := min_le_right _ _
  obtain ⟨A₀, H⟩ := lemma_6_9 hγ0 hγ2 hD (q := 1 - e) (by linarith) (by linarith)
  refine ⟨A₀, fun p hDp hγp hp Ω _ P _ h hh μ hμ z j => ?_⟩
  have hmeas : Measurable h := hh.measurable
  have hprob : IsProbabilityMeasure μ := by
    subst hμ; exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ]; simp⟩
  have hD6 := (H p hDp hγp hp P hh hμ z j).2.2 (innerAnnSigma z j) (innerAnnSigma_le z j)
  have hsub : {f | 1 - e ≤ (μ[(Hin p z j).indicator (fun _ => (1 : ℝ)) | innerAnnSigma z j]) f} ⊆
      EinD p μ z j := fun f hf => le_trans (b := 1 - e) (by linarith) hf
  have hμE := measure_compl_le_of_ge (μ := μ) (by linarith) (measurableSet_EinD p μ z j) hsub hD6
  have e1 : P (h ⁻¹' (EinD p μ z j)ᶜ) = μ (EinD p μ z j)ᶜ := by
    subst hμ; exact (Measure.map_apply hmeas (measurableSet_EinD p _ z j).compl).symm
  rw [e1]
  refine hμE.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- **Item d of `E^{out}`, uniformly:** `P[h ∉ EoutD] ≤ η`. -/
theorem prob_EoutD_compl_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {η : ℝ} (hη : 0 < η) :
    ∃ A₀ : ℝ, ∀ (p : EvPar), p.D = Dm → p.γ = γ → A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P →
      ∀ {μ : Measure DistC}, μ = P.map h → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' (EoutD p μ z j)ᶜ) ≤ ENNReal.ofReal η := by
  set e : ℝ := min (1 / 8) η with he
  have he0 : 0 < e := lt_min (by norm_num) hη
  have he1 : e ≤ 1 / 8 := min_le_left _ _
  have heη : e ≤ η := min_le_right _ _
  obtain ⟨A₀, H⟩ := lemma_6_9 hγ0 hγ2 hD (q := 1 - e) (by linarith) (by linarith)
  refine ⟨A₀, fun p hDp hγp hp Ω _ P _ h hh μ hμ z j => ?_⟩
  have hmeas : Measurable h := hh.measurable
  have hprob : IsProbabilityMeasure μ := by
    subst hμ; exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ]; simp⟩
  have hD6 := (H p hDp hγp hp P hh hμ z (j - 1)).1.2 (outCircSigma z j) (outCircSigma_le z j)
  have hsub : {f | 1 - e ≤ (μ[(Hout p z (j - 1)).indicator (fun _ => (1 : ℝ)) | outCircSigma z j]) f} ⊆
      EoutD p μ z j := fun f hf => le_trans (b := 1 - e) (by linarith) hf
  have hμE := measure_compl_le_of_ge (μ := μ) (by linarith) (measurableSet_EoutD p μ z j) hsub hD6
  have e1 : P (h ⁻¹' (EoutD p μ z j)ᶜ) = μ (EoutD p μ z j)ᶜ := by
    subst hμ; exact (Measure.map_apply hmeas (measurableSet_EoutD p _ z j).compl).symm
  rw [e1]
  refine hμE.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

end LQGBallBdyDim
