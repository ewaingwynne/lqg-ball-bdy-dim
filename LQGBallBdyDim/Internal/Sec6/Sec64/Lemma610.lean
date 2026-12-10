import LQGBallBdyDim.Internal.Sec6.Sec64.EventD

/-!
# §6.4: Lemma 6.10

Gwynne, arXiv:1909.08588, Lemma 6.10 (`source/paper.txt` L3500-L3520): if `A` is sufficiently large (depending only on
`γ`, through `p₀`) then `P[E^{in}_{z,j}] ≥ 1 - p₀/100` for all `z ∈ ℂ`, `j ∈ ℕ`.

`E^{in}_{z,j} = cond4 ∩ cond5 ∩ cond8 ∩ EinB ∩ cond9Out ∩ EinD` is a six-fold intersection.  Items a, b, c bound a.s.
finite random variables (`Cond45Prob.lean`, `Cond89Prob.lean`); item d is `EventD.lean` (Lemma 6.9).  Each of the six
failure probabilities is made `≤ p₀/600`, and the union bound gives `p₀/100`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem prob_preimage_compl_inter_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistC)
    (A B : Set DistC) : P (h ⁻¹' (A ∩ B)ᶜ) ≤ P (h ⁻¹' Aᶜ) + P (h ⁻¹' Bᶜ) := by
  rw [compl_inter, preimage_union]
  exact measure_union_le _ _

/-- from `P[h ∉ E] ≤ ε` to `P[h ∈ E] ≥ 1 - ε` for a null-measurable preimage -/
theorem ofReal_one_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} {E : Set DistC} (hE : NullMeasurableSet (h ⁻¹' E) P) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : P (h ⁻¹' Eᶜ) ≤ ENNReal.ofReal ε) : ENNReal.ofReal (1 - ε) ≤ P (h ⁻¹' E) := by
  rw [preimage_compl, prob_compl_eq_one_sub₀ hE] at hc
  rw [ENNReal.ofReal_sub _ hε, ENNReal.ofReal_one]
  have hfin : P (h ⁻¹' E) ≠ ∞ := measure_ne_top _ _
  have hle : 1 - ENNReal.ofReal ε ≤ 1 - (1 - P (h ⁻¹' E)) := tsub_le_tsub_left hc 1
  rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at hle

theorem six_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x + ENNReal.ofReal x + ENNReal.ofReal x + ENNReal.ofReal x + ENNReal.ofReal x +
      ENNReal.ofReal x = ENNReal.ofReal (6 * x) := by
  rw [← ENNReal.ofReal_add hx hx, ← ENNReal.ofReal_add (by positivity) hx, ← ENNReal.ofReal_add (by positivity) hx,
    ← ENNReal.ofReal_add (by positivity) hx, ← ENNReal.ofReal_add (by positivity) hx]
  congr 1; ring

/-- **Lemma 6.10.** -/
theorem lemma_6_10 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {p0 : ℝ} (hp0 : 0 < p0) :
    ∃ A₀ : ℝ, ∀ (p : EvPar), p.D = Dm → p.γ = γ → A₀ ≤ p.A → ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P →
      ∀ {μ : Measure DistC}, μ = P.map h → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' (Ein p μ z j)ᶜ) ≤ ENNReal.ofReal (p0 / 100) ∧
        ENNReal.ofReal (1 - p0 / 100) ≤ P (h ⁻¹' Ein p μ z j) := by
  have hη : 0 < p0 / 600 := by positivity
  have hδ : ENNReal.ofReal (p0 / 600) ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨A4, -, H4⟩ := prob_cond4_compl_le hD hδ
  obtain ⟨A5, -, H5⟩ := prob_cond5_compl_le hδ
  obtain ⟨A8, -, H8⟩ := prob_cond8_compl_le hδ
  obtain ⟨AB, -, HB⟩ := prob_EinB_compl_le hδ
  obtain ⟨A9, -, H9⟩ := prob_cond9Out_compl_le hδ
  obtain ⟨AD, HD⟩ := prob_EinD_compl_le hγ0 hγ2 hD hη
  refine ⟨max (max (max (max (max A4 A5) A8) AB) A9) AD, fun p hDp hγp hp Ω _ P _ h hh μ hμ z j => ?_⟩
  have hA4 : A4 ≤ p.A := le_trans (by simp) hp
  have hA5 : A5 ≤ p.A := le_trans (by simp) hp
  have hA8 : A8 ≤ p.A := le_trans (by simp) hp
  have hAB : AB ≤ p.A := le_trans (by simp) hp
  have hA9 : A9 ≤ p.A := le_trans (by simp) hp
  have hAD : AD ≤ p.A := le_trans (by simp) hp
  have hγ0' : 0 < p.γ := hγp ▸ hγ0
  have hγ2' : p.γ < 2 := hγp ▸ hγ2
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hDp, hγp]; exact hD
  have b4 := H4 p hDp hγp hA4 P hh z j
  have b5 := H5 p hA5 P hh z j
  have b8 := H8 p hA8 P hh z j
  have bB := HB p hAB P hh z j
  have b9 := H9 p hA9 P hh z j
  have bD := HD p hDp hγp hAD P hh hμ z j
  have hmain : P (h ⁻¹' (Ein p μ z j)ᶜ) ≤ ENNReal.ofReal (p0 / 100) := by
    have e6 := six_ofReal_eq (x := p0 / 600) hη.le
    rw [show 6 * (p0 / 600) = p0 / 100 by ring] at e6
    rw [← e6]
    unfold Ein
    refine (prob_preimage_compl_inter_le P h _ _).trans ?_
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) bD
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) b9
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) bB
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) b8
    exact add_le_add b4 b5
  refine ⟨hmain, ofReal_one_sub_le_of_compl_le ?_ (by positivity) hmain⟩
  exact nullMeasurableSet_preimage_of_borelOnGood (borelOnGood_Ein p hD'.measurable μ z j) hh.measurable
    (ae_mem_goodSet p hγ0' hγ2' hD' hh z)

end LQGBallBdyDim
