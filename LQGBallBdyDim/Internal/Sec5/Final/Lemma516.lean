import LQGBallBdyDim.Internal.Sec5.Prop51
import LQGBallBdyDim.Internal.Sec5.Lemma514
import LQGBallBdyDim.Internal.Sec5.Final.ReverseShift
import LQGBallBdyDim.Internal.Sec5.Final.RNLower

/-!
# Lemma 5.16: `P[𝒢^n(z)] ≲ ε_n^β P[E^n(z)]`

Gwynne, arXiv:1909.08588, Lemma 5.16 (`source/paper.txt` L2806-L2825), audits S3-08, S3-09, S3-10.

Proof as in the paper, with the measurability and robustness repairs of S3-09/S3-10.  `X` is uniform on `[0, 1]`
(`P ⊗ Leb|_{[0,1]}`) and `h̃ = h + Xφ_{z,1}`.

1. (Radon-Nikodym, `prod_measure_shift_ge`) `P[h ∈ B] ≲ P̃[h̃ ∈ B]` for the Borel version `B` of `𝒢^n(z)` intersected
   with `{|(g, φ_{z,1})_∇| ≤ K}` (`E^n(z) ⊆ cond5`); the constant `e^{K + (φ,φ)_∇/2}` is `z`-independent
   (`gradEnergy_phiZJ_one`).
2. (Lemma 5.14, `lemma_5_14`) for fixed `h`, if `h + x₀φ_{z,1} ∈ E^n(z) ⊆ E^1(z)` for some `x₀ ∈ [0,1]` then the Lebesgue
   measure of `{x ∈ [0,1] : h + xφ_{z,1} ∈ G_{z,n}}` is `≲ ε_n^β` (`ε_1^{-ξ(Q-α) - o(1)}` is a constant).
3. (Replacement of `E^{n,1}(z)`, S3-10) if `h + x₀φ_{z,1} ∈ E^n(z)` then `h ∈ E^n_2(z)` (`enm_two_shift_iff`: `E^n_2(z)`
   is invariant under the shift, deterministically), and `P[E^n_2(z)] ≲ P[E^n(z) ∩ F_C] ≤ P[E^n(z)]` (Lemma 5.9,
   which replaces Lemma 4.12 in the paper's last step).

The result is conditional only on the hypotheses of Lemma 5.9 (`Prop48Lower`, `Meas410`, `HoutHinMarkovAll` for
`p.withK`), discharged in `Prop5153.lean` by Proposition 4.8 and the Section 6.4 results.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

/-- `(φ_{z,1}, φ_{z,1})_∇` does not depend on `z` -/
theorem gradEnergy_phiZJ_one (z : ℂ) : gradEnergy (phiZJ z 1) = gradEnergy (phiZJ 0 1) := by
  rw [phiZJ_one_eq_trans z]
  exact GM.gradEnergy_transTest z (phiZJ 0 1)

theorem En_subset_En_one (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {n : ℕ} (hn : 1 ≤ n) : En p μ c7 n z ⊆ En p μ c7 1 z := by
  intro f hf
  refine ⟨hf.1, fun j hj => hf.2 j ?_⟩
  have := Finset.mem_Icc.1 hj
  exact Finset.mem_Icc.2 ⟨this.1, this.2.trans hn⟩

theorem circleAverage_phiZJ_one (z : ℂ) (hz3 : ‖z‖ < 1 / 3) :
    Real.circleAverage (testCont (phiZJ z 1)) 0 1 = 0 := by
  have hε1 := epsJ_one_le
  exact circleAverage_testCont_eq_zero_of_sphere fun x hx => by
    apply phiZJ_eq_zero_of_ge
    have h1 : ‖x‖ = 1 := by simpa using hx
    have h2 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub x z 0
      simpa using this
    have := epsJ_pos 1
    linarith

/-- the main estimate of Lemma 5.16 for fixed `n`, `z`: `P[𝒢^n(z)] ≲ ε_n^β P[E^n_2(z)]`, with a constant
independent of `n`, `z`, `β` (apart from `ε_n^β`) -/
theorem lemma_5_16_core {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) (hγ0 : 0 < p.γ) (hγ2 : p.γ < 2)
    (hA : 0 < p.A) (hAK : p.A ≤ p.K) {L : ℝ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsNormalizedWPGFF h P) (s β : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℂ, z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) → ∀ n : ℕ, 1 ≤ n →
      P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z) ≤
        ENNReal.ofReal (C₀ * epsJ n ^ β) * P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) := by
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := lemma_5_14 (γ := p.γ) (α := p.α) (A := p.A) (L₀ := 1) hγ0 hA
  have hC514 := C514_pos (A := p.A) (L₀ := 1) hγ0 hA
  set K := p.K with hKdef
  have hK0 : 0 ≤ K := le_trans hA.le hAK
  set E := gradEnergy (phiZJ 0 1) with hEdef
  set Cc : ℝ := C514 p.γ p.A 1 * epsJ 1 ^ (-(xiGamma p.γ * (Q p.γ - p.α)) - xiGamma p.γ * χ 1) with hCc
  have hCc0 : 0 < Cc := mul_pos hC514 (Real.rpow_pos_of_pos (epsJ_pos 1) _)
  have hξ : 0 < xiGamma p.γ := DG.xiGamma_pos hγ0
  have hE0 : 0 ≤ E := gradEnergy_nonneg _
  refine ⟨Real.exp (K + E / 2) * Cc, mul_pos (Real.exp_pos _) hCc0, fun z hz n hn => ?_⟩
  have hz3 : ‖z‖ < 1 / 3 := by simpa using hz.2
  have hzn : 1 / 4 < ‖z‖ := by simpa using hz.1
  have hφ0 := circleAverage_phiZJ_one z hz3
  set μ := P.map h with hμ
  set c7 := Trace.c7can p.A L with hc7def
  have hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' _ := Trace.c7can_eq p.A L
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh.1
  have hgood : ∀ᵐ ω ∂P, h ω ∈ goodSet p z := ae_mem_goodSet p hγ0 hγ2 hD hh.1 z
  have hGm : MeasurableSet (goodSet p z) := measurableSet_goodSet5 p hD.measurable z
  obtain ⟨Bp, hBp, hBpE⟩ := borelOnGood_En p hD.measurable μ (Trace.measurableSet_c7can p.A L) n z
  obtain ⟨Bq, hBq, hBqE⟩ := borelOnGood_Enm p hD.measurable μ (Trace.measurableSet_c7can p.A L) n 2 z
  have hCm : MeasurableSet {g : DistC | |g (cmTest (phiZJ z 1))| ≤ K} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_evalDist _)) measurable_const
  set B₀ : Set DistC := Bp ∩ Gzn p s β z n ∩ {g | |g (cmTest (phiZJ z 1))| ≤ K} with hB₀
  have hB₀m : MeasurableSet B₀ := (hBp.inter (measurableSet_Gzn hD.measurable s β z n)).inter hCm
  -- (1) `h⁻¹ B₀ =ᵐ h⁻¹ 𝒢^n(z)`
  have hB₀ae : h ⁻¹' B₀ =ᵐ[P] h ⁻¹' calGn p μ c7 s β n z := by
    filter_upwards [hgood] with ω hg
    refine propext ⟨fun ⟨⟨a, b⟩, _⟩ => ⟨(hBpE _ hg).2 a, b⟩, fun ⟨a, b⟩ =>
      ⟨⟨(hBpE _ hg).1 a, b⟩, abs_cmTest_le_of_En p _ _ hn a⟩⟩
  have hBqae : h ⁻¹' Bq =ᵐ[P] h ⁻¹' Enm p μ c7 n 2 z := by
    filter_upwards [hgood] with ω hg
    exact propext (hBqE _ hg).symm
  -- (2) the Radon-Nikodym lower bound
  have hRN := prod_measure_shift_ge hh (φ := phiZJ z 1) hφ0 hB₀m (K := K) (B := B₀)
    (fun g hg => hg.2) (R := 1) zero_le_one hK0
  rw [gradEnergy_phiZJ_one z] at hRN
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  set S₀ : Set (Ω × ℝ) := {q | shiftBy (h q.1) (phiZJ z 1) q.2 ∈ B₀} with hS₀
  have hS₀m : MeasurableSet S₀ :=
    ((measurable_shiftBy (phiZJ z 1)).comp ((hh.1.measurable.comp measurable_fst).prodMk measurable_snd)) hB₀m
  have hRN' : P (h ⁻¹' B₀) ≤ ENNReal.ofReal (Real.exp (K + E / 2)) * (P.prod ν) S₀ := by
    have e : ENNReal.ofReal (Real.exp (K + E / 2)) * (ENNReal.ofReal 1 *
        (ENNReal.ofReal (Real.exp (-(1 * K) - 1 ^ 2 * E / 2)) * P (h ⁻¹' B₀))) = P (h ⁻¹' B₀) := by
      rw [ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      have : K + E / 2 + (-(1 * K) - 1 ^ 2 * E / 2) = 0 := by ring
      rw [this, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    rw [← e]
    exact mul_le_mul' le_rfl hRN
  -- (3) the fibre estimate
  have hfib : ∀ᵐ ω ∂P, (ν (Prod.mk ω ⁻¹' S₀)) ≤
      ENNReal.ofReal (Cc * epsJ n ^ β) * (h ⁻¹' Bq).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    have a1 : ∀ᵐ ω ∂P, ∀ᵐ x ∂ν, shiftBy (h ω) (phiZJ z 1) x ∈ goodSet p z := by
      have := ae_prod_shift_mem hh hφ0 hGm hgood 1
      exact Measure.ae_ae_of_ae_prod this
    filter_upwards [hgood, ae_traceRegOn hh.1 z countable_radiusSet,
      ae_weylAt hD P hgp p rfl rfl, hD.length P h hgp, a1] with ω hg hS hW hl ha
    by_cases hy : ν (Prod.mk ω ⁻¹' S₀) = 0
    · rw [hy]; exact zero_le
    · have hae : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1 ∧ shiftBy (h ω) (phiZJ z 1) x ∈ goodSet p z := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ha] with x h1 h2 using ⟨h1, h2⟩
      obtain ⟨x, ⟨hx1, hx2⟩, hxs⟩ : ∃ x, (x ∈ Icc (0 : ℝ) 1 ∧ shiftBy (h ω) (phiZJ z 1) x ∈ goodSet p z) ∧
          x ∈ Prod.mk ω ⁻¹' S₀ := by
        by_contra H
        push Not at H
        exact hy (measure_eq_zero_iff_ae_notMem.2 (by filter_upwards [hae] with x hx using H x hx))
      have hxB : shiftBy (h ω) (phiZJ z 1) x ∈ B₀ := hxs
      have hEn : shiftBy (h ω) (phiZJ z 1) x ∈ En p μ c7 n z := (hBpE _ hx2).2 hxB.1.1
      have hEnm : shiftBy (h ω) (phiZJ z 1) x ∈ Enm p μ c7 n 2 z := En_subset_Enm_two p μ c7 z hn hEn
      have hhE : h ω ∈ Enm p μ c7 n 2 z := (enm_two_shift_iff hc7 hS hW hl).1 hEnm
      have hind : (h ⁻¹' Bq).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
        indicator_of_mem (show ω ∈ h ⁻¹' Bq from (hBqE _ hg).1 hhE) _
      rw [hind, mul_one]
      have hx0 : 0 ≤ x := hx1.1
      have hg₀ : ∀ y, |shiftFun z x y| ≤ 1 := fun y => (abs_shiftFun_le hx0 y).trans hx1.2
      have h514 := hχ p rfl rfl rfl μ c7 (h ω) hW hzn (m := 1) (n := n) le_rfl hn hg₀
        (show addFun (h ω) (shiftFun z x) ∈ En p μ c7 1 z from En_subset_En_one p μ c7 z hn hEn)
        (hS.eps 1).1 s β
      have hsub : Prod.mk ω ⁻¹' S₀ ∩ Icc (0 : ℝ) 1 ⊆ shiftSet (h ω) (phiZJ z 1) 1 (Gzn p s β z n) :=
        fun y hy => ⟨hy.2, hy.1.1.2⟩
      have hsecm : MeasurableSet (Prod.mk ω ⁻¹' S₀) := measurable_prodMk_left hS₀m
      calc ν (Prod.mk ω ⁻¹' S₀) = volume (Prod.mk ω ⁻¹' S₀ ∩ Icc (0 : ℝ) 1) := by
            rw [hν, Measure.restrict_apply hsecm]
        _ ≤ volume (shiftSet (h ω) (phiZJ z 1) 1 (Gzn p s β z n)) := measure_mono hsub
        _ ≤ _ := by
          refine h514.trans (le_of_eq ?_)
          congr 1
          rw [hCc]; ring
  have hS₀le : (P.prod ν) S₀ ≤ ENNReal.ofReal (Cc * epsJ n ^ β) * P (h ⁻¹' Bq) := by
    rw [Measure.prod_apply hS₀m]
    refine (lintegral_mono_ae hfib).trans ?_
    rw [lintegral_const_mul _ (measurable_const.indicator (hh.1.measurable hBq)),
      lintegral_indicator_const (hh.1.measurable hBq), one_mul]
  -- (4) Lemma 5.9 is not used here; assemble
  calc P (h ⁻¹' calGn p μ c7 s β n z) = P (h ⁻¹' B₀) := (measure_congr hB₀ae).symm
    _ ≤ ENNReal.ofReal (Real.exp (K + E / 2)) * (P.prod ν) S₀ := hRN'
    _ ≤ ENNReal.ofReal (Real.exp (K + E / 2)) * (ENNReal.ofReal (Cc * epsJ n ^ β) * P (h ⁻¹' Bq)) :=
        mul_le_mul' le_rfl hS₀le
    _ = ENNReal.ofReal (Real.exp (K + E / 2) * Cc * epsJ n ^ β) * P (h ⁻¹' Enm p μ c7 n 2 z) := by
        rw [measure_congr hBqae, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
        congr 2
        rw [hCc]; ring

/-- `E^n(z)` for `K = A` is contained in `E^n(z)` for `K ≥ A` (almost surely): Lemma 5.6 with `x = 0` -/
theorem ae_En_withK_subset (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) (hγ0 : 0 < p.γ) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) (L : ℝ) (hA : 0 < p.A) (hAK : p.A ≤ p.K) (z : ℂ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, h ω ∈ En p.withK (P.map h) (Trace.c7can p.A L) n z →
      h ω ∈ En p (P.map h) (Trace.c7can p.A L) n z := by
  have hξ : 0 ≤ xiGamma p.γ := (DG.xiGamma_pos hγ0).le
  filter_upwards [ae_lemma_5_6 p hD (P.map h) (Trace.c7can_eq p.A L) hh.1 z (R := 0) hA.le hξ
    (by linarith) (by simpa using hAK) (by simpa using hAK)] with ω hω n hn
  have := hω n 0 ⟨le_rfl, le_rfl⟩ hn
  rwa [shiftBy_zero] at this

/-- **Lemma 5.16**: `P[𝒢^n(z)] ≤ C₁ ε_n^β P[E^n(z)]` for `n ≥ 1`, `z ∈ A_{1/4,1/3}(0)`, in the `hupper` shape of
`prop_5_3_of_prop48`.  Hypotheses: those of Lemma 5.9 for `p.withK` (`Prop48Lower`, `Meas410`, `HoutHinMarkovAll`),
`A ≤ K`; no condition on the size of `K`. -/
theorem lemma_5_16 {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) (hγ0 : 0 < p.γ) (hγ2 : p.γ < 2)
    (hA : 0 < p.A) (hAK : p.A ≤ p.K) {L : ℝ} (hL : 0 < L) (hP : Prop48Lower p.withK L) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsNormalizedWPGFF h P) (hM : Meas410 p.withK (P.map h) (Trace.c7can p.A L) P h)
    (hHH : HoutHinMarkovAll p.withK (P.map h) (Trace.c7can p.A L) P h) (s β : ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ),
      P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z) ≤
        ENNReal.ofReal (C₁ * epsJ n ^ β) * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) := by
  obtain ⟨C₀, hC₀, hcore⟩ := lemma_5_16_core hD hγ0 hγ2 hA hAK (L := L) P h hh s β
  obtain ⟨c₉, hc₉, h9⟩ := lemma_5_9_of_prop48 p.withK hD hγ0 hL hP hh hM hHH 0
  refine ⟨C₀ / c₉, div_pos hC₀ hc₉, fun n hn z hz => ?_⟩
  have hz3 : ‖z‖ < 1 / 3 := by simpa using hz.2
  have h1 := hcore z hz n hn
  have h2 := h9 z hz3 n hn
  rw [Enm_withK_two] at h2
  have h3 : P (h ⁻¹' (En p.withK (P.map h) (Trace.c7can p.A L) n z ∩ FC p.withK 0)) ≤
      P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_En_withK_subset p hD hγ0 hh L hA hAK z] with ω hω hmem
    exact hω n hmem.1
  have h4 : P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) ≤
      ENNReal.ofReal c₉⁻¹ * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) := by
    have e : ENNReal.ofReal c₉⁻¹ * ENNReal.ofReal c₉ = 1 := by
      rw [← ENNReal.ofReal_mul (inv_pos.2 hc₉).le, inv_mul_cancel₀ hc₉.ne', ENNReal.ofReal_one]
    calc P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z)
        = ENNReal.ofReal c₉⁻¹ * (ENNReal.ofReal c₉ * P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z)) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl (h2.trans h3)
  calc P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z)
      ≤ ENNReal.ofReal (C₀ * epsJ n ^ β) * P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) := h1
    _ ≤ ENNReal.ofReal (C₀ * epsJ n ^ β) * (ENNReal.ofReal c₉⁻¹ * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z)) :=
        mul_le_mul' le_rfl h4
    _ = ENNReal.ofReal (C₀ / c₉ * epsJ n ^ β) * P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hC₀.le (epsJ_rpow_pos β n).le)]
        congr 2
        field_simp

end LQGBallBdyDim
