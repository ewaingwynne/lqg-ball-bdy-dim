import LQGBallBdyDim.Internal.Sec5.FCLocal
import LQGBallBdyDim.Internal.Sec5.Lemma56Unif
import LQGBallBdyDim.Internal.Sec5.Lemma510Gen
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma410
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma49Lower

/-!
# Lemmas 5.10 and 5.9: `P[E^n(z) ∩ F_C] ≳ P[E^n_2(z)]`, uniformly in `z`

Gwynne, arXiv:1909.08588, Lemmas 5.9 and 5.10 (`source/paper.txt` L2460-L2520), audit S3-07.

* `lemma_5_10` : there is `c > 0` such that `P[E^1(z) ∩ F_C] ≥ c` for all `z ∈ B_{1/3}(0)` (in particular for
  `z ∈ A_{1/4,1/3}(0)`).  Here `E^1(z)` is taken for the parameter set `p` (the paper uses `p.K = A`).  The proof
  is `exists_const_inter_FC_of_loc` (Cameron-Martin shift by a plateau bump, `z`-uniform, replacing the Markov-property
  argument of the paper, see audit S3-07) with `c₀` from `exists_En_lower_const` (`Prop48Lower`) and the locality
  `Meas410.en` of `E^1(z)` in `σ(h|_{A_{ε_1,ε_0}(z)})`.
* `lemma_5_9` : for all `n ≥ 1`: `c P[E^n_2(z)] ≤ P[E^n(z) ∩ F_C]`.  For `n = 1` this is `lemma_5_10`; for `n ≥ 2` it is
  Lemma 4.11 (4.15) (`lemma_4_11_lower_of_markov`, `m = 1`, conditioning on `σ(h|_{ℂ∖B_{ε_1}(z)})`, which contains
  `E^1(z)` by `aeEventIn_En_out` and `F_C` by `aeEventIn_FC_out`) combined with `P[E^1(z) ∩ F_C] ≥ c`.

Conditional on the explicit hypotheses `Prop48Lower` (Prop 4.8), `Meas410` ((4.10)) and `HoutHinMarkov(All)`
((4.18)-(4.22)), exactly those of `lemma_4_9_lower_of_prop48`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn ballO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}

/-- **Lemma 5.10 (uniform in `z`)**, conditional on `Prop48Lower`, `Meas410`, `HoutHinMarkov`. -/
theorem lemma_5_10_of_prop48 (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) (hγ : 0 < p.γ) {L : ℝ}
    (hL : 0 < L) (hP : Prop48Lower p L) (hh : IsNormalizedWPGFF h P)
    (hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h)
    (hHH : ∀ z : ℂ, ‖z‖ < 1 / 3 → ∀ m, HoutHinMarkov p (P.map h) (Trace.c7can p.A L) P h z m (m + 1))
    (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ < 1 / 3 →
      ENNReal.ofReal c ≤ P (h ⁻¹' (En p (P.map h) (Trace.c7can p.A L) 1 z ∩ FC p C)) := by
  obtain ⟨c₀, hc₀, hc₀P⟩ := exists_En_lower_const p hD hL hP 1
  obtain ⟨c, hc, hcP⟩ := exists_const_inter_FC_of_loc (P := P) hh hD hγ C hc₀
  refine ⟨c, hc, fun z hz => ?_⟩
  refine hcP (annulus z (epsJ 1) (epsJ 0)) ?_ _ (hM.en z 1 le_rfl) (hc₀P P h hh hM z hz (hHH z hz))
  intro w hw
  have h1 : ‖w - z‖ < epsJ 0 := hw.2
  rw [epsJ_zero] at h1
  have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub w z 0
    simpa using this
  linarith


/-! ### `K` enters the events `E_{z,j}` only at the scale `j = 1` -/

theorem kA_withK_of_ne (p : EvPar) {j : ℕ} (hj : j ≠ 1) : p.withK.kA j = p.kA j := by
  simp [EvPar.kA, EvPar.withK, hj]

theorem cond2_withK_of_ne (p : EvPar) (z : ℂ) {j : ℕ} (hj : j ≠ 1) : cond2 p.withK z j = cond2 p z j := by
  simp only [cond2, kA_withK_of_ne p hj]; rfl

theorem cond5_withK_of_ne (p : EvPar) (z : ℂ) {j : ℕ} (hj : j ≠ 1) : cond5 p.withK z j = cond5 p z j := by
  simp only [cond5, kA_withK_of_ne p hj]

theorem cond6_withK_of_ne (p : EvPar) (z : ℂ) {j : ℕ} (hj : j ≠ 1) : cond6 p.withK z j = cond6 p z j := by
  simp only [cond6, c6, EvPar.withK, hj, ite_false]

theorem Ezj_withK_of_ne (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {j : ℕ} (hj : j ≠ 1) : Ezj p.withK μ c7 z j = Ezj p μ c7 z j := by
  simp only [Ezj, Ezj16, cond2_withK_of_ne p z hj, cond5_withK_of_ne p z hj, cond6_withK_of_ne p z hj]
  rfl

theorem Enm_withK_two (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    (n : ℕ) : Enm p.withK μ c7 n 2 z = Enm p μ c7 n 2 z := by
  ext f
  simp only [Enm, mem_ofPred_eq]
  refine forall₂_congr fun j hj => ?_
  have hj2 : j ≠ 1 := by have := (Finset.mem_Icc.1 hj).1; omega
  rw [Ezj_withK_of_ne p μ c7 z hj2]
  rfl

/-- **Lemma 5.9** (`n ≥ 1`), conditional on `Prop48Lower`, `Meas410`, `HoutHinMarkovAll`:
`c P[E^n_2(z)] ≤ P[E^n(z) ∩ F_C]`, uniformly in `z ∈ B_{1/3}(0)` and `n ≥ 1`.  (`E^n_2(z) ⊇ E^n(z)`, and `E^n_2(z)`
does not depend on `K`, see `Enm_withK_two`.) -/
theorem lemma_5_9_of_prop48 (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) (hγ : 0 < p.γ) {L : ℝ}
    (hL : 0 < L) (hP : Prop48Lower p L) (hh : IsNormalizedWPGFF h P)
    (hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h)
    (hHH : HoutHinMarkovAll p (P.map h) (Trace.c7can p.A L) P h) (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, ‖z‖ < 1 / 3 → ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal c * P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) ≤
        P (h ⁻¹' (En p (P.map h) (Trace.c7can p.A L) n z ∩ FC p C)) := by
  obtain ⟨c₁, hc₁, hc₁P⟩ := lemma_5_10_of_prop48 p hD hγ hL hP hh hM
    (fun z hz m => hHH z hz m (m + 1) le_rfl) C
  have hLi : 0 < L⁻¹ := inv_pos.2 hL
  refine ⟨min c₁ (c₁ * L⁻¹ / 4), lt_min hc₁ (by positivity), fun z hz n hn => ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [Enm_of_lt p _ _ Nat.one_lt_two z]
    simp only [preimage_univ, measure_univ, mul_one]
    exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) (hc₁P z hz)
  · obtain ⟨G, hG, hGE⟩ := aeEventIn_inter' (aeEventIn_En_out hM z 1) (aeEventIn_FC_out hD hh.1 C hz)
    have key := lemma_4_11_lower_of_markov p hD hh (P.map h) L hM hz (m := 1) (n := n)
      (by omega) (hHH z hz 1 n (by omega)) hG
    have hsub : En p (P.map h) (Trace.c7can p.A L) 1 z ⊆ Ezm p (P.map h) (Trace.c7can p.A L) z 1 :=
      En_subset_Ezm p _ _ z 1
    have e1 : (G ∩ h ⁻¹' Ezm p (P.map h) (Trace.c7can p.A L) z 1) =ᵐ[P]
        h ⁻¹' (En p (P.map h) (Trace.c7can p.A L) 1 z ∩ FC p C) := by
      have e : h ⁻¹' (En p (P.map h) (Trace.c7can p.A L) 1 z ∩ FC p C) =
          (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) 1 z ∩ h ⁻¹' FC p C) ∩
            h ⁻¹' Ezm p (P.map h) (Trace.c7can p.A L) z 1 := by
        ext ω
        simp only [mem_preimage, mem_inter_iff]
        exact ⟨fun ⟨a, b⟩ => ⟨⟨a, b⟩, hsub a⟩, fun ⟨⟨a, b⟩, _⟩ => ⟨a, b⟩⟩
      rw [e]
      exact Filter.EventuallyEqSet.inter hGE.symm (Filter.EventuallyEq.refl _ _)
    have e2 : (G ∩ h ⁻¹' Ezm p (P.map h) (Trace.c7can p.A L) z 1 ∩
        h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (1 + 1) z) =ᵐ[P]
        h ⁻¹' (En p (P.map h) (Trace.c7can p.A L) n z ∩ FC p C) := by
      have e : h ⁻¹' (En p (P.map h) (Trace.c7can p.A L) n z ∩ FC p C) =
          (h ⁻¹' (En p (P.map h) (Trace.c7can p.A L) 1 z ∩ FC p C)) ∩
            h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (1 + 1) z := by
        rw [En_eq_inter p _ _ z hn]
        ext ω
        simp only [mem_preimage, mem_inter_iff]
        tauto
      rw [e]
      exact Filter.EventuallyEqSet.inter e1 (Filter.EventuallyEq.refl _ _)
    rw [measure_congr e1, measure_congr e2] at key
    refine le_trans ?_ key
    have hc : ENNReal.ofReal (min c₁ (c₁ * L⁻¹ / 4)) ≤
        (1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * ENNReal.ofReal c₁ := by
      have : (1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * ENNReal.ofReal c₁ = ENNReal.ofReal (c₁ * L⁻¹ / 4) := by
        have e4 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; simp
        rw [e4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [this]
      exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    calc ENNReal.ofReal (min c₁ (c₁ * L⁻¹ / 4)) * P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z)
        ≤ ((1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * ENNReal.ofReal c₁) *
            P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) := mul_le_mul_left hc _
      _ = (1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ * P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) *
          ENNReal.ofReal c₁ := by ring
      _ ≤ _ := mul_le_mul' le_rfl (hc₁P z hz)
end LQGBallBdyDim
