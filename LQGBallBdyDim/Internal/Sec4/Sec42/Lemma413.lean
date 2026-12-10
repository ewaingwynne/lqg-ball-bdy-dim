import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma413Loc

/-!
# Lemma 4.13 (two-point decoupling), joint form

Gwynne, arXiv:1909.08588, Lemma 4.13 with the repairs S2-G8(i) (joint inequality instead of a
conditional one), S2-T6 and S2-F1.

For `z, w ∈ B_{1/3}(0)` with `|z - w| ≥ ε_{m+1}` (and `|z - w| ≤ ε_m` as soon as `E_3^{m-1}` is
non-trivial, i.e. `m ≥ 4`), and any `n`:
`P[E_3^{m-1}(z) ∩ E_3^{m-1}(w) ∩ E^n_{m+3}(z) ∩ E^n_{m+3}(w)]
   ≤ L² P[E^n_{m+5}(z)] P[E^n_{m+5}(w)] P[E_3^{m-1}(z) ∩ E_3^{m-1}(w)]`.

Proof (avoiding the two-ball Markov property, S2-G8(ii)): apply Lemma 4.11 (upper bound (4.14), the
version `lemma_4_11_upper_ae`) twice in sequence, first at `w` with `G = S ∩ E_{z,m+3} ∩ E^n_{m+4}(z)`
and then at `z` with `G = S ∩ E_{w,m+3}`; each such `G` is a.s. determined by the field outside the
relevant small ball by the locality statements (Lemma 4.3 and (4.10), `Meas410`).
`n ≥ m + 4` is needed for the two steps; for smaller `n` the right side already dominates.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn fieldSigma annulus ballO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem aeEventIn_out_of_V {h : Ω → DistC} {E : Set Ω} {V : TopologicalSpace.Opens ℂ} {b : ℂ} {ε : ℝ}
    (hE : AEEventIn P (fieldSigma h V) E) (hgeo : ∀ x ∈ (V : Set ℂ), ε ≤ ‖x - b‖) :
    AEEventIn P (Trace.outSig h b ε) E := by
  refine aeEventIn_mono (fieldSigma_le_outSig b V ?_) hE
  intro x hx hxb
  have h1 : ‖x - b‖ < ε := mem_ball_iff_norm.1 hxb
  exact absurd (hgeo x hx) (not_le.2 h1)

theorem Enm_split (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {m n : ℕ} (hn : m + 4 ≤ n) {f : DistC} (hf : f ∈ Enm p μ c7 n (m + 3) z) :
    f ∈ Ezm p μ c7 z (m + 3) ∧ f ∈ Enm p μ c7 n (m + 4) z := by
  have := Enm_succ_subset p μ c7 z (m := m + 2) (n := n) (by omega) hf
  exact ⟨this.2, this.1⟩

theorem norm_tri (x a b : ℂ) : ‖a - b‖ ≤ ‖x - a‖ + ‖x - b‖ := by
  calc ‖a - b‖ = ‖(x - b) - (x - a)‖ := by congr 1; ring
    _ ≤ ‖x - b‖ + ‖x - a‖ := norm_sub_le _ _
    _ = _ := add_comm _ _

theorem norm_tri2 (x a b : ℂ) : ‖x - a‖ ≤ ‖x - b‖ + ‖a - b‖ := by
  have := norm_sub_le_norm_sub_add_norm_sub x b a
  rwa [norm_sub_rev b a] at this

section locality

variable {h : Ω → DistC} [IsProbabilityMeasure P] {p : EvPar} {μ : Measure DistC} {L : ℝ}

theorem other_E (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (m : ℕ) (a b : ℂ)
    (hab : epsJ (m + 1) ≤ ‖a - b‖) :
    AEEventIn P (Trace.outSig h b (epsJ (m + 3)))
      (h ⁻¹' Ezj p μ (Trace.c7can p.A L) a (m + 3)) := by
  have p2 := epsJ_pos (m + 2)
  have p3 := epsJ_pos (m + 3)
  have f1 := epsJ_succ_mul_le (m + 1)
  have f2 := epsJ_succ_mul_le (m + 2)
  refine aeEventIn_out_of_V (aeEventIn_Ezj_V p hD hh μ L a (m + 2) _ le_rfl) ?_
  intro x hx
  have h1 : ‖x - a‖ < 2 * epsJ (m + 2) := hx.2
  have := norm_tri2 b a x
  have := norm_tri x a b
  linarith

theorem other_F (hh : IsWholePlaneGFF h P) (hM : Meas410 p μ (Trace.c7can p.A L) P h) (m n : ℕ)
    (a b : ℂ) (hab : epsJ (m + 1) ≤ ‖a - b‖) :
    AEEventIn P (Trace.outSig h b (epsJ (m + 3)))
      (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 4) a) := by
  have p2 := epsJ_pos (m + 2)
  have p3 := epsJ_pos (m + 3)
  have f1 := epsJ_succ_mul_le (m + 1)
  have f2 := epsJ_succ_mul_le (m + 2)
  refine aeEventIn_out_of_V (aeEventIn_Enm_V hh hM a n (m + 3) _ le_rfl) ?_
  intro x hx
  have h1 : ‖x - a‖ < 2 * epsJ (m + 3) := hx.2
  have := norm_tri x a b
  linarith

theorem other_S (hh : IsWholePlaneGFF h P) (hM : Meas410 p μ (Trace.c7can p.A L) P h) (m : ℕ)
    (a b : ℂ) (hab : 4 ≤ m → ‖a - b‖ ≤ epsJ m) :
    AEEventIn P (Trace.outSig h b (epsJ (m + 3)))
      (h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 a) := by
  by_cases hm : m - 1 < 3
  · rw [Enm_of_lt p μ _ hm a]; exact aeEventIn_univ
  · have hab' : ‖a - b‖ ≤ epsJ m := hab (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    refine aeEventIn_out_of_V (aeEventIn_Enm_V hh hM a k 2 _ le_rfl) ?_
    intro x hx
    have h1 : epsJ k < ‖x - a‖ := hx.1
    have := norm_tri2 x a b
    have g1 := epsJ_succ_mul_le k
    have g2 : epsJ (k + 1 + 3) ≤ epsJ (k + 1) := epsJ_strictAnti.antitone (by omega)
    have g3 := epsJ_pos (k + 1 + 3)
    have g4 := epsJ_pos (k + 1)
    linarith

theorem self_S (hh : IsWholePlaneGFF h P) (hM : Meas410 p μ (Trace.c7can p.A L) P h) (m : ℕ)
    (a : ℂ) :
    AEEventIn P (Trace.outSig h a (epsJ (m + 3)))
      (h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 a) := by
  by_cases hm : m - 1 < 3
  · rw [Enm_of_lt p μ _ hm a]; exact aeEventIn_univ
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    refine aeEventIn_out_of_V (aeEventIn_Enm_V hh hM a k 2 _ le_rfl) ?_
    intro x hx
    have h1 : epsJ k < ‖x - a‖ := hx.1
    have g2 : epsJ (k + 1 + 3) ≤ epsJ k := epsJ_strictAnti.antitone (by omega)
    linarith

end locality

theorem lemma_4_13_core [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hL1 : 1 ≤ L) (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z w : ℂ} (hz : ‖z‖ < 1 / 3)
    (hw : ‖w‖ < 1 / 3) {m n : ℕ} (hd1 : epsJ (m + 1) ≤ ‖z - w‖)
    (hd2 : 4 ≤ m → ‖z - w‖ ≤ epsJ m) :
    P ((h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 w) ∩
        (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 3) z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 3) w)) ≤
      ENNReal.ofReal L ^ 2 *
        (P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 5) z) *
          P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 5) w)) *
        P (h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 w) := by
  set c7 := Trace.c7can p.A L with hc7
  have hWP := hh.1
  set S : Set Ω := h ⁻¹' Enm p μ c7 (m - 1) 3 z ∩ h ⁻¹' Enm p μ c7 (m - 1) 3 w with hS
  by_cases hn : m + 4 ≤ n
  swap
  · have e5 : ∀ x, Enm p μ c7 n (m + 5) x = univ := fun x => Enm_of_lt p μ c7 (by omega) x
    rw [e5 z, e5 w, preimage_univ, measure_univ]
    simp only [mul_one]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal L ^ 2 :=
      one_le_pow₀ (ENNReal.one_le_ofReal.2 hL1)
    calc _ ≤ P S := measure_mono inter_subset_left
      _ = 1 * P S := (one_mul _).symm
      _ ≤ _ := mul_le_mul' h1 le_rfl
  have hdw : epsJ (m + 1) ≤ ‖w - z‖ := by rw [norm_sub_rev]; exact hd1
  have hd2' : 4 ≤ m → ‖w - z‖ ≤ epsJ m := fun hm => by rw [norm_sub_rev]; exact hd2 hm
  have hGw : AEEventIn P (Trace.outSig h w (epsJ (m + 3)))
      ((S ∩ h ⁻¹' Ezm p μ c7 z (m + 3)) ∩ h ⁻¹' Enm p μ c7 n (m + 4) z) :=
    aeEventIn_inter' (aeEventIn_inter' (aeEventIn_inter' (other_S hWP hM m z w hd2)
      (self_S hWP hM m w)) (other_E hD hWP m z w hd1)) (other_F hWP hM m n z w hd1)
  have hGz : AEEventIn P (Trace.outSig h z (epsJ (m + 3))) (S ∩ h ⁻¹' Ezm p μ c7 w (m + 3)) :=
    aeEventIn_inter' (aeEventIn_inter' (self_S hWP hM m z) (other_S hWP hM m w z hd2'))
      (other_E hD hWP m w z hdw)
  have hA : P (((S ∩ h ⁻¹' Ezm p μ c7 z (m + 3)) ∩ h ⁻¹' Enm p μ c7 n (m + 4) z) ∩
        h ⁻¹' Ezm p μ c7 w (m + 3) ∩ h ⁻¹' Enm p μ c7 n (m + 4) w) ≤
      ENNReal.ofReal L * P (h ⁻¹' Enm p μ c7 n (m + 5) w) *
        P (((S ∩ h ⁻¹' Ezm p μ c7 z (m + 3)) ∩ h ⁻¹' Enm p μ c7 n (m + 4) z) ∩
          h ⁻¹' Ezm p μ c7 w (m + 3)) :=
    lemma_4_11_upper_ae p hD hh μ L hM hw (m := m + 3) (n := n) (by omega) hGw
  have hB : P ((S ∩ h ⁻¹' Ezm p μ c7 w (m + 3)) ∩ h ⁻¹' Ezm p μ c7 z (m + 3) ∩
        h ⁻¹' Enm p μ c7 n (m + 4) z) ≤
      ENNReal.ofReal L * P (h ⁻¹' Enm p μ c7 n (m + 5) z) *
        P ((S ∩ h ⁻¹' Ezm p μ c7 w (m + 3)) ∩ h ⁻¹' Ezm p μ c7 z (m + 3)) :=
    lemma_4_11_upper_ae p hD hh μ L hM hz (m := m + 3) (n := n) (by omega) hGz
  have s1 : P (S ∩ (h ⁻¹' Enm p μ c7 n (m + 3) z ∩ h ⁻¹' Enm p μ c7 n (m + 3) w)) ≤
      P (((S ∩ h ⁻¹' Ezm p μ c7 z (m + 3)) ∩ h ⁻¹' Enm p μ c7 n (m + 4) z) ∩
        h ⁻¹' Ezm p μ c7 w (m + 3) ∩ h ⁻¹' Enm p μ c7 n (m + 4) w) := by
    refine measure_mono ?_
    intro ω hω
    obtain ⟨hS', hz', hw'⟩ := hω
    have a1 := Enm_split p μ c7 z hn hz'
    have a2 := Enm_split p μ c7 w hn hw'
    exact ⟨⟨⟨⟨hS', a1.1⟩, a1.2⟩, a2.1⟩, a2.2⟩
  have s2 : P (((S ∩ h ⁻¹' Ezm p μ c7 z (m + 3)) ∩ h ⁻¹' Enm p μ c7 n (m + 4) z) ∩
          h ⁻¹' Ezm p μ c7 w (m + 3)) ≤
      P ((S ∩ h ⁻¹' Ezm p μ c7 w (m + 3)) ∩ h ⁻¹' Ezm p μ c7 z (m + 3) ∩
        h ⁻¹' Enm p μ c7 n (m + 4) z) := by
    refine measure_mono ?_
    intro ω hω
    obtain ⟨⟨⟨hS', hz'⟩, hF⟩, hw'⟩ := hω
    exact ⟨⟨⟨hS', hw'⟩, hz'⟩, hF⟩
  have s3 : P ((S ∩ h ⁻¹' Ezm p μ c7 w (m + 3)) ∩ h ⁻¹' Ezm p μ c7 z (m + 3)) ≤ P S :=
    measure_mono (fun ω hω => hω.1.1)
  have s5 := hA.trans (mul_le_mul' (le_refl (ENNReal.ofReal L * P (h ⁻¹' Enm p μ c7 n (m + 5) w)))
    (s2.trans hB))
  refine (s1.trans s5).trans ?_
  refine le_of_le_of_eq (mul_le_mul' le_rfl (mul_le_mul' le_rfl s3)) ?_
  ring

/-- **Lemma 4.13** (printed hypotheses `|z - w| ∈ [ε_{m+1}, ε_m]`), joint form. -/
theorem lemma_4_13 [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (L : ℝ)
    (hL1 : 1 ≤ L) (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z w : ℂ} (hz : ‖z‖ < 1 / 3)
    (hw : ‖w‖ < 1 / 3) {m n : ℕ} (hd1 : epsJ (m + 1) ≤ ‖z - w‖) (hd2 : ‖z - w‖ ≤ epsJ m) :
    P ((h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 w) ∩
        (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 3) z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 3) w)) ≤
      ENNReal.ofReal L ^ 2 *
        (P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 5) z) *
          P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 5) w)) *
        P (h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 w) :=
  lemma_4_13_core p hD hh μ L hL1 hM hz hw hd1 (fun _ => hd2)

end LQGBallBdyDim
