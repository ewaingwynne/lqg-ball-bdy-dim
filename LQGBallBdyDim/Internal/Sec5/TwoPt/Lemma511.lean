import LQGBallBdyDim.Internal.Sec5.TwoPt.RNTwo
import LQGBallBdyDim.Internal.Sec5.TwoPt.Slice
import LQGBallBdyDim.Internal.Sec6.Trace.Canon7

/-!
# §5.2: Lemma 5.11 / 5.13, the core inequality

Gwynne, arXiv:1909.08588, Lemmas 5.11 and 5.13 (`source/paper.txt` L2518-L2760), audit S3-09 to S3-12.

`lemma_5_11_core`: for `z, w ∈ A_{1/4,1/3}(0)` with `ε_{m+1} ≤ |z - w| ≤ ε_m`, `m ≥ 5`, `n ≥ m + 2`,

  `P[𝒢^n(z) ∩ 𝒢^n(w)] ≤ e^{K₁+K₂+2E} · c₁ c₂ · P[E^{m-1}_3(z) ∩ E^{m-1}_3(w) ∩ E^n_{m+3}(z) ∩ E^n_{m+3}(w)]`,

`c₁ = C ε_n^β ε_1^{-ξ(Q-α)-ξχ(1)}`, `c₂ = C ε_n^β ε_{m+2}^{-ξ(Q-α)-ξχ(m+2)}`.  The shift `h + ψ_x`, `x ∈ [0,1]²` of
Lemma 5.13 is realised on `P ⊗ Leb_{[0,1]²}`; the pointwise bound `lemma_5_13_det` is applied for a.e. `ω`
at a good point `x̄`, and a.e. invariance of the annulus events (`ae_prod_shift_iff`) transfers the events
from `h + ψ_{x̄}` back to `h`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]

/-- a.e. invariance of `E^{n'}_{m'}(x)` under the shift `ψ_q` -/
theorem ae_enm_shift_iff (p : EvPar) (hγ0 : 0 < p.γ) (hγ2 : p.γ < 2) (hD : IsStrongLQGMetric p.γ p.D)
    {L : ℝ} (hh : IsNormalizedWPGFF h P) (hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h)
    (ψ : X → TestC) (hψm : Measurable fun x => testCont (ψ x))
    (hψ0 : ∀ x, Real.circleAverage (testCont (ψ x)) 0 1 = 0) (x : ℂ) (n' m' : ℕ) (hm' : 1 ≤ m')
    (hV : ∀ y, ∀ u : ℂ, epsJ n' < ‖u - x‖ → ‖u - x‖ < epsJ (m' - 1) → testCont (ψ y) u = 0)
    (hC : ∀ y, ∀ u : ℂ, ‖u - x‖ = epsJ (m' - 1) → testCont (ψ y) u = 0) :
    ∀ᵐ q ∂(P.prod ν), (addFun (h q.1) (testCont (ψ q.2)) ∈ Enm p (P.map h) (Trace.c7can p.A L) n' m' x ↔
      h q.1 ∈ Enm p (P.map h) (Trace.c7can p.A L) n' m' x) := by
  obtain ⟨B, hB, hBE⟩ := borelOnGood_Enm p hD.measurable (P.map h) (Trace.measurableSet_c7can p.A L) n' m' x
  refine ae_prod_shift_iff hh ψ hψm hψ0 (measurableSet_goodSet5 p hD.measurable x)
    (ae_mem_goodSet p hγ0 hγ2 hD hh.1 x) hB hBE (z := x) (r := epsJ (m' - 1)) (epsJ_pos _)
    (annulus x (epsJ n') (epsJ (m' - 1))) (hM.enm x n' m' hm') ?_ ?_
  · intro y u hu
    exact hV y u hu.1 hu.2
  · intro y u hu
    exact hC y u (by simpa [dist_eq_norm] using hu)

theorem lemma_5_11_core {γ α A : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hA : 0 < A) :
    ∃ χ : ℕ → ℝ, (∀ j, 0 < χ j) ∧ Tendsto χ atTop (𝓝 0) ∧
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → 0 ≤ p.K → IsStrongLQGMetric p.γ p.D → ∀ {L : ℝ}
        {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → Meas410 p (P.map h) (Trace.c7can p.A L) P h →
        ∀ {z w : ℂ} {m n : ℕ}, 5 ≤ m → m + 2 ≤ n → 1 / 4 < ‖z‖ → ‖z‖ < 1 / 3 → 1 / 4 < ‖w‖ → ‖w‖ < 1 / 3 →
        epsJ (m + 1) ≤ ‖z - w‖ → ‖z - w‖ ≤ epsJ m → ∀ s β : ℝ,
        P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n z ∩
            h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L) s β n w) ≤
          ENNReal.ofReal (Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42)) *
            (ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
                epsJ 1 ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)) *
              ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
                epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2)))) *
            P ((h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 z ∩
                  h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 w) ∩
                (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) z ∩
                  h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) w)) := by
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := lemma_5_13_det (α := α) hγ0 hγ2 hA
  refine ⟨χ, hχ0, hχ1, fun p hγ hα hA' hK hD L Ω _ P _ h hh hM z w m n hm hmn hz1 hz3 hw1 hw3 hd1 hd2 s β
    => ?_⟩
  have hγp0 : 0 < p.γ := by rw [hγ]; exact hγ0
  have hγp2 : p.γ < 2 := by rw [hγ]; exact hγ2
  have hDm : Measurable p.D := hD.measurable
  have hhm : Measurable h := hh.1.measurable
  set c7 := Trace.c7can p.A L with hc7
  set μ := P.map h with hμ
  have hc7m : MeasurableSet c7 := Trace.measurableSet_c7can p.A L
  have hgood : ∀ x, ∀ᵐ ω ∂P, h ω ∈ goodSet p x := fun x => ae_mem_goodSet p hγp0 hγp2 hD hh.1 x
  obtain ⟨Bz, hBz, hBzE⟩ := borelOnGood_En p hDm μ hc7m n z
  obtain ⟨Bw, hBw, hBwE⟩ := borelOnGood_En p hDm μ hc7m n w
  have hCz : MeasurableSet {g : DistC | |g (cmTest (phiZJ z 1))| ≤ p.K} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_evalDist _)) measurable_const
  have hCw : MeasurableSet {g : DistC | |g (cmTest (phiZJ w (m + 2)))| ≤ p.A} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_evalDist _)) measurable_const
  set Bset : Set DistC := ((((Bz ∩ goodSet p z) ∩ (Bw ∩ goodSet p w)) ∩ Gzn p s β z n) ∩ Gzn p s β w n) ∩
    ({g | |g (cmTest (phiZJ z 1))| ≤ p.K} ∩ {g | |g (cmTest (phiZJ w (m + 2)))| ≤ p.A}) with hBset
  have hBm : MeasurableSet Bset :=
    ((((hBz.inter (measurableSet_goodSet5 p hDm z)).inter (hBw.inter (measurableSet_goodSet5 p hDm w))).inter
      (measurableSet_Gzn hDm s β z n)).inter (measurableSet_Gzn hDm s β w n)).inter (hCz.inter hCw)
  have hkA : p.kA (m + 2) = p.A := by simp [EvPar.kA]
  have hn1 : 1 ≤ n := by omega
  -- Step B
  have hStepB : P (h ⁻¹' calGn p μ c7 s β n z ∩ h ⁻¹' calGn p μ c7 s β n w) ≤ P (h ⁻¹' Bset) := by
    refine measure_mono_ae ?_
    filter_upwards [hgood z, hgood w] with ω hz' hw' hω
    obtain ⟨⟨hz2, hz3'⟩, ⟨hw2, hw3'⟩⟩ := hω
    refine ⟨⟨⟨⟨⟨(hBzE _ hz').1 hz2, hz'⟩, (hBwE _ hw').1 hw2, hw'⟩, hz3'⟩, hw3'⟩, ?_, ?_⟩
    · exact abs_cmTest_le_of_En p μ c7 hn1 hz2
    · have := abs_cmTest_le_of_En_j p μ c7 (j := m + 2) (by omega) hmn hw2
      rwa [hkA] at this
  -- Step C
  have hK0 : 0 ≤ p.A := hA'.symm ▸ hA.le
  have hStepC := measure_le_prod_shift2 (P := P) (h := h) (m := m) hh (z := z) (w := w) hz3 hw3 hBm
    (K₁ := p.K) (K₂ := p.A) (fun g hg => hg.2.1) (fun g hg => hg.2.2)
  -- the set `Q` and Step E
  set Qs : Set (Ω × (ℝ × ℝ)) := {q | addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ Bset} with hQdef
  have hQ : MeasurableSet Qs := measurable_shift2 hhm z w m hBm
  have hStepE : (P.prod unitSq) Qs = ∫⁻ ω, unitSq (Prod.mk ω ⁻¹' Qs) ∂P := Measure.prod_apply hQ
  -- the slice event, with a measurable superset of the same measure
  set SL : Set Ω := (h ⁻¹' Enm p μ c7 (m - 1) 3 z ∩ h ⁻¹' Enm p μ c7 (m - 1) 3 w) ∩
    (h ⁻¹' Enm p μ c7 n (m + 3) z ∩ h ⁻¹' Enm p μ c7 n (m + 3) w) with hSL
  obtain ⟨SLm, hSLsub, hSLm, hSLeq⟩ := exists_measurable_superset P SL
  -- the joint a.e. properties
  have hψm := measurable_testCont_psi2 z w m
  have hψ0 := psi2_vanish_unit hz3 hw3 (m := m)
  have hd2' : ‖z - w‖ ≤ epsJ m := hd2
  have hm2 : 2 ≤ m := by omega
  have hlt : epsJ (m - 1) < epsJ 2 := epsJ_strictAnti (by omega)
  have j1 := ae_enm_shift_iff p hγp0 hγp2 hD hh hM (ν := unitSq) (psi2 z w m) hψm hψ0 z (m - 1) 3 (by norm_num)
    (fun y u h1 h2 => psi2_vanish_z_outer hm2 hd2' y h1 (le_of_lt h2))
    (fun y u h1 => psi2_vanish_z_outer hm2 hd2' y (by rw [h1]; exact hlt) (le_of_eq h1))
  have j2 := ae_enm_shift_iff p hγp0 hγp2 hD hh hM (ν := unitSq) (psi2 z w m) hψm hψ0 z n (m + 3) (by omega)
    (fun y u h1 h2 => psi2_vanish_z_inner hm2 hd1 y (le_of_lt h2))
    (fun y u h1 => psi2_vanish_z_inner hm2 hd1 y (le_of_eq h1))
  have j3 := ae_enm_shift_iff p hγp0 hγp2 hD hh hM (ν := unitSq) (psi2 z w m) hψm hψ0 w (m - 1) 3 (by norm_num)
    (fun y u h1 h2 => psi2_vanish_w_outer hm2 hd2' y h1 (le_of_lt h2))
    (fun y u h1 => psi2_vanish_w_outer hm2 hd2' y (by rw [h1]; exact hlt) (le_of_eq h1))
  have j4 := ae_enm_shift_iff p hγp0 hγp2 hD hh hM (ν := unitSq) (psi2 z w m) hψm hψ0 w n (m + 3) (by omega)
    (fun y u h1 h2 => psi2_vanish_w_inner hm2 hd2' y (le_of_lt h2))
    (fun y u h1 => psi2_vanish_w_inner hm2 hd2' y (le_of_eq h1))
  have g1 := ae_prod_addFun_mem (ν := unitSq) hh (psi2 z w m) hψm hψ0 (measurableSet_goodSet5 p hDm z) (hgood z)
  have g2 := ae_prod_addFun_mem (ν := unitSq) hh (psi2 z w m) hψm hψ0 (measurableSet_goodSet5 p hDm w) (hgood w)
  have hJ : ∀ᵐ q ∂(P.prod unitSq), (addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ goodSet p z ∧
      addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ goodSet p w) ∧
      ((addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ Enm p μ c7 (m - 1) 3 z ↔ h q.1 ∈ Enm p μ c7 (m - 1) 3 z) ∧
       (addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ Enm p μ c7 n (m + 3) z ↔ h q.1 ∈ Enm p μ c7 n (m + 3) z) ∧
       (addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ Enm p μ c7 (m - 1) 3 w ↔ h q.1 ∈ Enm p μ c7 (m - 1) 3 w) ∧
       (addFun (h q.1) (testCont (psi2 z w m q.2)) ∈ Enm p μ c7 n (m + 3) w ↔ h q.1 ∈ Enm p μ c7 n (m + 3) w)) := by
    filter_upwards [g1, g2, j1, j2, j3, j4] with q a b c d e f using ⟨⟨a, b⟩, c, d, e, f⟩
  have hJ' := Measure.ae_ae_of_ae_prod hJ
  have hWeyl : ∀ᵐ ω ∂P, WeylScalingAt p (h ω) :=
    ae_weylAt hD P (GM.Tight.isGFFPlusCont_of_wp hh.1) p rfl rfl
  have hcz : ∀ᵐ ω ∂P, CircReg (h ω) z (epsJ 1) := ae_circReg hh.1 z (epsJ_pos 1)
  have hcw : ∀ᵐ ω ∂P, CircReg (h ω) w (epsJ (m + 2)) := ae_circReg hh.1 w (epsJ_pos _)
  set c : ℝ≥0∞ := ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
                epsJ 1 ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)) *
              ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
                epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2))) with hc
  have key : ∀ᵐ ω ∂P, unitSq (Prod.mk ω ⁻¹' Qs) ≤ c * SLm.indicator 1 ω := by
    filter_upwards [hJ', hWeyl, hcz, hcw] with ω hωJ hωW hωz hωw
    by_cases h0 : unitSq (Prod.mk ω ⁻¹' Qs) = 0
    · rw [h0]; exact bot_le
    · -- a good point in the section
      set Gset : Set (ℝ × ℝ) := {x | ((addFun (h ω) (testCont (psi2 z w m x)) ∈ goodSet p z ∧
        addFun (h ω) (testCont (psi2 z w m x)) ∈ goodSet p w) ∧
        ((addFun (h ω) (testCont (psi2 z w m x)) ∈ Enm p μ c7 (m - 1) 3 z ↔ h ω ∈ Enm p μ c7 (m - 1) 3 z) ∧
         (addFun (h ω) (testCont (psi2 z w m x)) ∈ Enm p μ c7 n (m + 3) z ↔ h ω ∈ Enm p μ c7 n (m + 3) z) ∧
         (addFun (h ω) (testCont (psi2 z w m x)) ∈ Enm p μ c7 (m - 1) 3 w ↔ h ω ∈ Enm p μ c7 (m - 1) 3 w) ∧
         (addFun (h ω) (testCont (psi2 z w m x)) ∈ Enm p μ c7 n (m + 3) w ↔ h ω ∈ Enm p μ c7 n (m + 3) w))) ∧
        x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1} with hGset
      have hGae : ∀ᵐ x ∂unitSq, x ∈ Gset := by
        filter_upwards [hωJ, ae_unitSq_mem] with x a b using ⟨a, b⟩
      have hne : (Prod.mk ω ⁻¹' Qs ∩ Gset).Nonempty := by
        refine nonempty_of_measure_ne_zero (μ := unitSq) ?_
        intro h00
        apply h0
        refine measure_mono_null (fun x hx => ?_) (measure_union_null h00 (ae_iff.1 hGae))
        by_cases hxG : x ∈ Gset
        · exact Or.inl ⟨hx, hxG⟩
        · exact Or.inr hxG
      obtain ⟨xb, hxbQ, hxbG⟩ := hne
      obtain ⟨⟨hgz, hgw⟩, hi1, hi2, hi3, hi4⟩ := hxbG.1
      have hxb1 := hxbG.2.1
      have hxb2 := hxbG.2.2
      -- `F ∈ Bset`
      obtain ⟨⟨⟨⟨⟨hFz, -⟩, hFw, -⟩, hFGz⟩, hFGw⟩, -, -⟩ := hxbQ
      have hEz : addFun (h ω) (testCont (psi2 z w m xb)) ∈ En p μ c7 n z := (hBzE _ hgz).2 hFz
      have hEw : addFun (h ω) (testCont (psi2 z w m xb)) ∈ En p μ c7 n w := (hBwE _ hgw).2 hFw
      -- the deterministic bound
      have hdet := hχ p hγ hα hA' hDm μ c7 (h ω) hωW (z := z) (w := w) (m := m) (n := n) hm2 hmn hz1 hw1 hd1 hd2'
        hωz hωw s β xb hxb1 hxb2 hEz hEw
      have hsub : Prod.mk ω ⁻¹' Qs ≤ᵐ[unitSq] {x : ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 ∧
            addFun (h ω) (testCont (psi2 z w m x)) ∈ Gzn p s β z n ∧
            addFun (h ω) (testCont (psi2 z w m x)) ∈ Gzn p s β w n} := by
        filter_upwards [ae_unitSq_mem] with x hx hxQ
        obtain ⟨⟨⟨-, hGz⟩, hGw⟩, -⟩ := hxQ
        exact ⟨hx.1, hx.2, hGz, hGw⟩
      -- membership in the slice event
      have hωSL : ω ∈ SL := by
        have p1 := En_subset_pieces p μ c7 z (m := m) (n := n) (by omega) hEz
        have p2 := En_subset_pieces p μ c7 w (m := m) (n := n) (by omega) hEw
        exact ⟨⟨hi1.1 p1.2, hi3.1 p2.2⟩, ⟨hi2.1 p1.1, hi4.1 p2.1⟩⟩
      rw [indicator_of_mem (hSLsub hωSL), Pi.one_apply, mul_one]
      exact (measure_mono_ae hsub).trans hdet
  -- conclusion
  have hfin : ∫⁻ ω, unitSq (Prod.mk ω ⁻¹' Qs) ∂P ≤ c * P SL := by
    calc ∫⁻ ω, unitSq (Prod.mk ω ⁻¹' Qs) ∂P ≤ ∫⁻ ω, c * SLm.indicator 1 ω ∂P := lintegral_mono_ae key
      _ = c * P SLm := by
        rw [lintegral_const_mul' _ _ (by
          simp only [hc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
          lintegral_indicator_one hSLm]
      _ = c * P SL := by rw [hSLeq]
  calc P (h ⁻¹' calGn p μ c7 s β n z ∩ h ⁻¹' calGn p μ c7 s β n w) ≤ P (h ⁻¹' Bset) := hStepB
    _ ≤ ENNReal.ofReal (Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42)) * (P.prod unitSq) Qs := hStepC
    _ ≤ ENNReal.ofReal (Real.exp (p.K + p.A + 2 * gradEnergy bumpPhi42)) * (c * P SL) := by
        rw [hStepE]; exact mul_le_mul' le_rfl hfin
    _ = _ := (mul_assoc _ _ _).symm

end LQGBallBdyDim
