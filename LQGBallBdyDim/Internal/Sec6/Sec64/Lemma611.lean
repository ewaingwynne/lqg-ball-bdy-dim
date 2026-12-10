import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma610
import LQGBallBdyDim.Internal.Sec6.Trace.Canon7

/-!
# §6.4: Lemma 6.11

Gwynne, arXiv:1909.08588, Lemma 6.11 (`source/paper.txt` L3560-L3585): if `A` is chosen sufficiently large (depending only
on `γ`, through `p₀`) and then `L` sufficiently large (depending only on `A`), then `P[E^{out}_{z,j}] ≥ 1 - p₀/100` for
all `z ∈ ℂ`, `j ∈ ℕ`.

`E^{out}_{z,j} = cond7Ev ∩ EoutB ∩ cond9In ∩ EoutD ∩ (H^{out}_{z,j-1} ∩ H^{in}_{z,j-1})` has five items (six
probabilities).  Condition (a) = condition 7 is `Trace.prob_cond7Ev_can` for the canonical event `c7can A L` (its `L₀`
depends only on `A`, not on `p₀`, `j`, `z`); the others are `Cond89Prob`, `Cond45Prob`, `EventD`, `HoutHinProb`.  The
order of constants is `p₀ → A₀ → (A ≥ A₀) → L₀(A) → (L ≥ L₀)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- **Lemma 6.11.** -/
theorem lemma_6_11 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {p0 : ℝ} (hp0 : 0 < p0) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ (p : EvPar), p.D = Dm → p.γ = γ → p.A = A →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC},
      IsWholePlaneGFF h P → ∀ {μ : Measure DistC}, μ = P.map h → ∀ (z : ℂ) (j : ℕ),
      P (h ⁻¹' (Eout p μ (Trace.c7can A L) z j)ᶜ) ≤ ENNReal.ofReal (p0 / 100) ∧
        ENNReal.ofReal (1 - p0 / 100) ≤ P (h ⁻¹' Eout p μ (Trace.c7can A L) z j) := by
  have hη : 0 < p0 / 600 := by positivity
  have hδ : ENNReal.ofReal (p0 / 600) ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨AB, -, HB⟩ := prob_EoutB_compl_le hδ
  obtain ⟨A9, -, H9⟩ := prob_cond9In_compl_le hδ
  obtain ⟨AD, HD⟩ := prob_EoutD_compl_le hγ0 hγ2 hD hη
  obtain ⟨AO, -, HO⟩ := prob_Hout_compl_le hγ0 hγ2 hD hδ
  obtain ⟨AI, -, HI⟩ := prob_Hin_compl_le hγ0 hγ2 hD hδ
  refine ⟨max (max (max (max AB A9) AD) AO) AI, fun A hA => ?_⟩
  obtain ⟨L₀, -, H7⟩ := Trace.prob_cond7Ev_can A hδ
  refine ⟨L₀, fun L hL p hDp hγp hpA Ω _ P _ h hh μ hμ z j => ?_⟩
  have hp : max (max (max (max AB A9) AD) AO) AI ≤ p.A := hpA ▸ hA
  have hAB : AB ≤ p.A := le_trans (by simp) hp
  have hA9 : A9 ≤ p.A := le_trans (by simp) hp
  have hAD : AD ≤ p.A := le_trans (by simp) hp
  have hAO : AO ≤ p.A := le_trans (by simp) hp
  have hAI : AI ≤ p.A := le_trans (by simp) hp
  have hγ0' : 0 < p.γ := hγp ▸ hγ0
  have hγ2' : p.γ < 2 := hγp ▸ hγ2
  have hD' : IsStrongLQGMetric p.γ p.D := by rw [hDp, hγp]; exact hD
  have b7 := (H7 L hL P hh z j).1
  have bB := HB p hAB P hh z j
  have b9 := H9 p hA9 P hh z j
  have bD := HD p hDp hγp hAD P hh hμ z j
  have bO := HO p hDp hγp hAO P hh z (j - 1)
  have bI := HI p hDp hγp hAI P hh z (j - 1)
  have hmain : P (h ⁻¹' (Eout p μ (Trace.c7can A L) z j)ᶜ) ≤ ENNReal.ofReal (p0 / 100) := by
    have e6 := six_ofReal_eq (x := p0 / 600) hη.le
    rw [show 6 * (p0 / 600) = p0 / 100 by ring] at e6
    rw [← e6]
    unfold Eout
    refine (prob_preimage_compl_inter_le P h _ _).trans ?_
    have e : ∀ a : ℝ≥0∞, a + a + a + a + a + a = a + a + a + a + (a + a) := fun a => by
      rw [add_assoc (a + a + a + a) a a]
    rw [e]
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_)
      ((prob_preimage_compl_inter_le P h _ _).trans (add_le_add bO bI))
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) bD
    refine add_le_add ((prob_preimage_compl_inter_le P h _ _).trans ?_) b9
    exact add_le_add b7 bB
  refine ⟨hmain, ofReal_one_sub_le_of_compl_le ?_ (by positivity) hmain⟩
  exact nullMeasurableSet_preimage_of_borelOnGood
    (borelOnGood_Eout p hD'.measurable μ (Trace.measurableSet_c7can A L) z j) hh.measurable
    (ae_mem_goodSet p hγ0' hγ2' hD' hh z)

end LQGBallBdyDim
