import LQGBallBdyDim.Internal.Sec5.Lemma57
import LQGBallBdyDim.Internal.Sec5.Lemma59
import LQGBallBdyDim.Internal.Sec5.Lemma55RN

/-!
# Lemma 5.5: `P[𝒢^n(z) ∩ F_C] ≳ ε_n^β P[E^n_2(z)]`

Gwynne, arXiv:1909.08588, Lemma 5.5 (`source/paper.txt` L2330-L2358), audit S3-03.

Let `h̃ = h + Xφ_{z,1}` with `X ~ Unif[0, R]` independent of `h`, realised on the product space
`P ⊗ Leb|_{[0,R]}`.  Then

* (Lemma 5.7, `lemma_5_7`, `lintegral_shift_eq`) `P̃[h ∈ E^n(z) ∩ F_C, h̃ ∈ G_{z,n}] ≥ c ε_n^β P[E^n(z) ∩ F_C]`
  (with `E^n(z)` for `K = A`);
* (Lemma 5.6, `ae_lemma_5_6_unif`; `addFun_mem_FC_iff`) on this event `h̃ ∈ 𝒢^n(z) ∩ F_C`
  (`K ≥ kZero A γ R`);
* (Lemma A.2, `prod_measure_shift_le`) `P̃[h̃ ∈ B] ≤ R e^{RK} P[h ∈ B]` for Borel `B ⊆ {|(g, φ_{z,1})_∇| ≤ K}`
  (`E^n(z) ⊆ cond5` at `j = 1`);
* (Lemma 5.9, `lemma_5_9_of_prop48`) `P[E^n(z) ∩ F_C] ≥ c P[E^n_2(z)]`.

Events are Borel only on `goodSet`, which has full probability; Borel representatives are used throughout.
The result is conditional on `Prop48Lower`, `Meas410`, `HoutHinMarkovAll` (for `p.withK`), as in `Lemma59`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

/-- `E^n(z) ⊆ {|(g, φ_{z,1})_∇| ≤ K}` for `n ≥ 1` (condition 5 at `j = 1`) -/
theorem abs_cmTest_le_of_En (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) {n : ℕ}
    (hn : 1 ≤ n) {z : ℂ} {g : DistC} (hg : g ∈ En p μ c7 n z) : |g (cmTest (phiZJ z 1))| ≤ p.K := by
  have h1 : g ∈ Enm p μ c7 n 1 z := hg.2
  have h2 := h1 1 (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
  simp only [Ezj, Ezj16, mem_inter_iff] at h2
  have h3 : g ∈ cond5 p z 1 := h2.1.1.1.1.1.1.1.2
  simpa [cond5, EvPar.kA, GM.dirInner] using h3

theorem goodSet_withK (p : EvPar) (z : ℂ) : goodSet p.withK z = goodSet p z := rfl

theorem epsJ_one_le : epsJ 1 ≤ 1 / 57 := by
  have := epsJ_succ_mul_le 0
  rw [epsJ_zero] at this
  linarith


theorem measurableSet_goodSet5 (p : EvPar) (hD : Measurable p.D) (z : ℂ) : MeasurableSet (goodSet p z) := by
  have h1 : MeasurableSet {g : DistC | p.D g ∈ LocalEvent.lenSet} := LocalEvent.measurableSet_lenSet.preimage hD
  have h2 : ∀ j, MeasurableSet {g : DistC | p.D (fieldOut z j g) ∈ LocalEvent.lenSet} := fun j =>
    LocalEvent.measurableSet_lenSet.preimage (hD.comp (measurable_fieldOut z j))
  have h3 : ∀ j, MeasurableSet {g : DistC | p.D (fieldIn z j g) ∈ LocalEvent.lenSet} := fun j =>
    LocalEvent.measurableSet_lenSet.preimage (hD.comp (measurable_fieldIn z j))
  have : goodSet p z = {g | p.D g ∈ LocalEvent.lenSet} ∩ ⋂ j, ({g | p.D (fieldOut z j g) ∈ LocalEvent.lenSet} ∩
      {g | p.D (fieldIn z j g) ∈ LocalEvent.lenSet}) := by
    ext g; simp [goodSet]
  rw [this]
  exact h1.inter (MeasurableSet.iInter fun j => (h2 j).inter (h3 j))

theorem ae_prod_fst' {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {ν : Measure ℝ} [SFinite ν]
    {Q : Ω → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) : ∀ᵐ q ∂(P.prod ν), Q q.1 :=
  Measure.quasiMeasurePreserving_fst.ae hQ

theorem epsJ_one_mul_le : 7 * epsJ 1 / 2 ≤ 7 / 114 := by
  have := epsJ_one_le; linarith

theorem lemma_5_5_of_prop48 {γ α A β : ℝ} (C : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) (hA : 0 < A) (hα : α < Q γ)
    (hβ : 0 ≤ β) :
    ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s → ∃ R : ℝ, 0 < R ∧
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → kZero A γ R ≤ p.K → IsStrongLQGMetric γ p.D →
      ∀ {L : ℝ}, 0 < L → Prop48Lower p.withK L →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P →
        Meas410 p.withK (P.map h) (Trace.c7can p.A L) P h →
        HoutHinMarkovAll p.withK (P.map h) (Trace.c7can p.A L) P h →
      ∃ c : ℝ, 0 < c ∧ ∀ z : ℂ, z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) → ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (c * epsJ n ^ β) * P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) ≤
          P (h ⁻¹' (calGn p (P.map h) (Trace.c7can p.A L) s β n z ∩ FC p C)) := by
  obtain ⟨S, hS1, hS⟩ := lemma_5_7 hγ0 hA hα hβ
  refine ⟨S, hS1, fun s hs => ?_⟩
  obtain ⟨R, hR, hR7⟩ := hS s hs
  refine ⟨R, hR, fun p hγ hα' hA' hK hD L hL hP Ω _ P _ h hh hM hHH => ?_⟩
  subst hγ hα' hA'
  have hξ : 0 < xiGamma p.γ := DG.xiGamma_pos hγ0
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh.1
  obtain ⟨c₉, hc₉, h9⟩ := lemma_5_9_of_prop48 p.withK hD hγ0 hL hP hh hM hHH C
  have hK0 : 0 ≤ p.K := le_trans (by have := kZero_ge_one p.A p.γ R; linarith) hK
  have hSpos : 0 < S := by linarith
  set N : ℝ := xiGamma p.γ * (S * Real.exp (xiGamma p.γ * R) + 1) with hN
  have hNpos : 0 < N := by positivity
  set M : ℝ := R * Real.exp (R * p.K) with hM0
  have hMpos : 0 < M := by positivity
  refine ⟨c₉ / (N * M), by positivity, fun z hz n hn => ?_⟩
  have hz3 : ‖z‖ < 1 / 3 := by
    have := hz.2
    simpa using this
  have hzn : 1 / 4 < ‖z‖ := by
    have := hz.1
    simpa using this
  have hε1 := epsJ_one_le
  have hφ0 : Real.circleAverage (testCont (phiZJ z 1)) 0 1 = 0 :=
    circleAverage_testCont_eq_zero_of_sphere fun x hx => by
      apply phiZJ_eq_zero_of_ge
      have h1 : ‖x‖ = 1 := by simpa using hx
      have h2 : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub x z 0
        simpa using this
      linarith
  have hgood : ∀ᵐ ω ∂P, h ω ∈ goodSet p z := ae_mem_goodSet p hγ0 hγ2 hD hh.1 z
  have hGm : MeasurableSet (goodSet p z) := measurableSet_goodSet5 p hD.measurable z
  have hFm : MeasurableSet (FC p C) := measurableSet_FC hD.measurable C
  obtain ⟨Bq, hBq, hBqE⟩ := borelOnGood_En p.withK hD.measurable (P.map h)
    (Trace.measurableSet_c7can p.A L) n z
  obtain ⟨Bp, hBp, hBpE⟩ := borelOnGood_En p hD.measurable (P.map h)
    (Trace.measurableSet_c7can p.A L) n z
  have hCm : MeasurableSet {g : DistC | |g (cmTest (phiZJ z 1))| ≤ p.K} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_evalDist _)) measurable_const
  set E₁ : Set DistC := Bq ∩ goodSet p z ∩ FC p C with hE₁
  have hE₁m : MeasurableSet E₁ := (hBq.inter hGm).inter hFm
  set B₀ : Set DistC := Bp ∩ Gzn p s β z n ∩ FC p C ∩ {g | |g (cmTest (phiZJ z 1))| ≤ p.K} with hB₀
  have hB₀m : MeasurableSet B₀ :=
    ((hBp.inter (measurableSet_Gzn hD.measurable s β z n)).inter hFm).inter hCm
  -- (a) `h⁻¹ E₁ =ᵐ h⁻¹ (E^n_q ∩ F_C)`
  have hE₁ae : h ⁻¹' E₁ =ᵐ[P] h ⁻¹' (En p.withK (P.map h) (Trace.c7can p.A L) n z ∩ FC p C) := by
    filter_upwards [hgood] with ω hg
    refine propext ⟨fun ⟨⟨a, _⟩, c⟩ => ⟨(hBqE _ hg).2 a, c⟩, fun ⟨a, c⟩ => ⟨⟨(hBqE _ hg).1 a, hg⟩, c⟩⟩
  -- (e) `h⁻¹ B₀ =ᵐ h⁻¹ (𝒢^n ∩ F_C)`
  have hB₀ae : h ⁻¹' B₀ =ᵐ[P] h ⁻¹' (calGn p (P.map h) (Trace.c7can p.A L) s β n z ∩ FC p C) := by
    filter_upwards [hgood] with ω hg
    refine propext ⟨fun ⟨⟨⟨a, b⟩, c⟩, _⟩ => ⟨⟨(hBpE _ hg).2 a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ =>
      ⟨⟨⟨(hBpE _ hg).1 a, b⟩, c⟩, abs_cmTest_le_of_En p _ _ hn a⟩⟩
  -- (b) lower bound
  have hlow : ENNReal.ofReal (epsJ n ^ β / N) * P (h ⁻¹' E₁) ≤
      (P.prod (volume.restrict (Icc (0 : ℝ) R)))
        {q : Ω × ℝ | h q.1 ∈ E₁ ∧ shiftBy (h q.1) (phiZJ z 1) q.2 ∈ Gzn p s β z n} := by
    rw [lintegral_shift_eq hh.1.measurable hE₁m (measurableSet_Gzn hD.measurable s β z n)]
    have h57 := hR7 p.withK rfl rfl rfl rfl hD (P.map h) (Trace.c7can p.A L) z hz P h hh.1
    calc ENNReal.ofReal (epsJ n ^ β / N) * P (h ⁻¹' E₁)
        = ∫⁻ _ in h ⁻¹' E₁, ENNReal.ofReal (epsJ n ^ β / N) ∂P := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ _ := by
          refine lintegral_mono_ae ((ae_restrict_iff' (hh.1.measurable hE₁m)).2 ?_)
          filter_upwards [h57, hgood] with ω h1 hg hω
          exact h1 n hn ((hBqE _ hg).2 hω.1.1)
  -- (c) comparison with the shifted event
  have hmid : (P.prod (volume.restrict (Icc (0 : ℝ) R)))
        {q : Ω × ℝ | h q.1 ∈ E₁ ∧ shiftBy (h q.1) (phiZJ z 1) q.2 ∈ Gzn p s β z n} ≤
      (P.prod (volume.restrict (Icc (0 : ℝ) R))) {q : Ω × ℝ | shiftBy (h q.1) (phiZJ z 1) q.2 ∈ B₀} := by
    refine measure_mono_ae ?_
    have a1 : ∀ᵐ q ∂(P.prod (volume.restrict (Icc (0 : ℝ) R))), ∀ x ∈ Icc (0 : ℝ) R,
        h q.1 ∈ En p.withK (P.map h) (Trace.c7can p.A L) n z →
          shiftBy (h q.1) (phiZJ z 1) x ∈ En p (P.map h) (Trace.c7can p.A L) n z := by
      have := ae_lemma_5_6_unif p hD (P.map h) (Trace.c7can_eq p.A L) hh.1 z hA.le hξ.le hK
      have this' : ∀ᵐ ω ∂P, ∀ x ∈ Icc (0 : ℝ) R,
          h ω ∈ En p.withK (P.map h) (Trace.c7can p.A L) n z →
            shiftBy (h ω) (phiZJ z 1) x ∈ En p (P.map h) (Trace.c7can p.A L) n z := by
        filter_upwards [this] with ω hω using fun x hx => hω n x hx
      exact ae_prod_fst' (ν := volume.restrict (Icc (0 : ℝ) R)) this'
    have a2 : ∀ᵐ q ∂(P.prod (volume.restrict (Icc (0 : ℝ) R))), q.2 ∈ Icc (0 : ℝ) R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    have a3 := ae_prod_shift_mem hh hφ0 hGm hgood R
    have a4 : ∀ᵐ q ∂(P.prod (volume.restrict (Icc (0 : ℝ) R))), WeylScalingAt p (h q.1) ∧ (p.D (h q.1)).IsLength := by
      have a4' : ∀ᵐ ω ∂P, WeylScalingAt p (h ω) ∧ (p.D (h ω)).IsLength := by
        filter_upwards [ae_weylAt hD P hgp p rfl rfl, hD.length P h hgp] with ω h1 h2 using ⟨h1, h2⟩
      exact ae_prod_fst' (ν := volume.restrict (Icc (0 : ℝ) R)) a4'
    filter_upwards [a1, a2, a3, a4] with q h1 h2 h3 h4 hq
    obtain ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩ := hq
    have hq5 : h q.1 ∈ En p.withK (P.map h) (Trace.c7can p.A L) n z := (hBqE _ hq2).2 hq1
    have hq6 := h1 _ h2 hq5
    have hFC : shiftBy (h q.1) (phiZJ z 1) q.2 ∈ FC p C := by
      unfold shiftBy
      refine (addFun_mem_FC_iff h4.1 h4.2 ?_ C).2 hq3
      intro w hw1 hw2
      have e : (q.2 • testCont (phiZJ z 1) : C(ℂ, ℝ)) w = q.2 * phiZJ z 1 w := rfl
      rw [e, phiZJ_eq_zero_of_ge, mul_zero]
      have h2 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub w z 0
        simpa using this
      have := epsJ_one_mul_le
      linarith
    exact ⟨⟨⟨(hBpE _ h3).1 hq6, hq4⟩, hFC⟩, abs_cmTest_le_of_En p _ _ hn hq6⟩
  have hup := prod_measure_shift_le (P := P) hh hφ0 hB₀m (fun g hg => hg.2) (R := R) hK0
  have h9z := h9 z hz3 n hn
  rw [Enm_withK_two] at h9z
  have hY : P (h ⁻¹' B₀) = P (h ⁻¹' (calGn p (P.map h) (Trace.c7can p.A L) s β n z ∩ FC p C)) :=
    measure_congr hB₀ae
  have hX : P (h ⁻¹' E₁) = P (h ⁻¹' (En p.withK (P.map h) (Trace.c7can p.A L) n z ∩ FC p.withK C)) :=
    measure_congr hE₁ae
  rw [hX] at hlow
  have hch : ENNReal.ofReal (epsJ n ^ β / N) * (ENNReal.ofReal c₉ *
      P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z)) ≤
      ENNReal.ofReal M * P (h ⁻¹' B₀) := by
    refine le_trans (mul_le_mul' le_rfl h9z) (le_trans hlow (le_trans hmid ?_))
    show _ ≤ ENNReal.ofReal (R * Real.exp (R * p.K)) * _
    rw [ENNReal.ofReal_mul hR.le]
    exact hup
  have hMne : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.2 hMpos).ne'
  rw [← hY]
  rw [← ENNReal.mul_le_mul_iff_left hMne ENNReal.ofReal_ne_top]
  rw [mul_comm (ENNReal.ofReal M)] at hch
  refine le_trans (le_of_eq ?_) hch
  have e1 : (0 : ℝ) ≤ epsJ n ^ β := (epsJ_rpow_pos β n).le
  have e2 : (0 : ℝ) ≤ c₉ / (N * M) := (div_pos hc₉ (mul_pos hNpos hMpos)).le
  have e3 : (0 : ℝ) ≤ epsJ n ^ β / N := div_nonneg e1 hNpos.le
  have e4 : ENNReal.ofReal (c₉ / (N * M) * epsJ n ^ β) * ENNReal.ofReal M =
      ENNReal.ofReal (epsJ n ^ β / N) * ENNReal.ofReal c₉ := by
    rw [← ENNReal.ofReal_mul (mul_nonneg e2 e1), ← ENNReal.ofReal_mul e3]
    congr 1
    field_simp
  calc ENNReal.ofReal (c₉ / (N * M) * epsJ n ^ β) *
        P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) * ENNReal.ofReal M
      = (ENNReal.ofReal (c₉ / (N * M) * epsJ n ^ β) * ENNReal.ofReal M) *
        P (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n 2 z) := by ring
    _ = _ := by rw [e4]; ring

end LQGBallBdyDim
