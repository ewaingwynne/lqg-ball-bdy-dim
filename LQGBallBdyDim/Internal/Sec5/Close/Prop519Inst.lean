import LQGBallBdyDim.Internal.Sec5.Final.Lemma518
import LQGBallBdyDim.Internal.Sec5.Close.AeGlue
import LQGBallBdyDim.Internal.Sec5.Close.ScaleBall
import LQGBallBdyDim.Internal.Sec5.Close.Reweight
import LQGBallBdyDim.Internal.Sec5.Close.IntervalBounds

/-!
# Proposition 5.19 instantiated on the Frostman lattice (conditional on the two-point estimate)

Gwynne, arXiv:1909.08588, Proposition 5.19 (`source/paper.txt` L2894-L3010), audits S3-22, S3-23.

`prop_5_19_inst_of_htwo` instantiates `prop_5_19_of_estimates` (`Frostman/Prop519.lean`) with `ε := epsJ`,
`z₀ := frostmanCentre`, `G n z = h ⁻¹' 𝒢^n(z)` (`calGn`), `F = h ⁻¹' F_C`, `C = s`, `β = ξ(Q-α)/2`:

* the one-point estimate (5.1) and the first-moment estimate (5.3) come from `prop_5_1_5_3_frostman`, with the
  quantifier order `A₀, L₀, S` first, then `s > S`, then `K₀` (`S` does not depend on `C`, as in the paper);
* the two-point estimate `htwo` (Proposition 5.2, packet S5b, in the exact `htwo` shape for `G`) is an explicit hypothesis;
* the events `𝒢^n(z)` are Borel only on the a.s. set `goodSet`; Borel representatives (`exists_measurable_rep_calGn`)
  are used in `prop_5_19_of_estimates` and the conclusion is transferred back on an a.s. event.

Conclusion: a measurable event `E ⊆ {D_h(∂B_{5/6}, ∂B_{7/8}) ≥ s}` of positive probability on which the perfect set
`𝒫` of (5.44) has Hausdorff dimension `≥ Δ` for every `Δ < 2 - α²/2 - ξ(Q - α)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

/-- Borel representatives of the events `𝒢^n(z)` (Borel only on the a.s. set `goodSet`). -/
theorem exists_measurable_rep_calGn {p : EvPar} (hD : Measurable p.D) (μ : Measure DistC)
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc : MeasurableSet c7) (s β : ℝ) :
    ∃ B : ℕ → ℂ → Set DistC, (∀ n z, MeasurableSet (B n z)) ∧
      ∀ n z, ∀ g ∈ goodSet p z, (g ∈ B n z ↔ g ∈ calGn p μ c7 s β n z) := by
  have hb : ∀ (n : ℕ) (z : ℂ), BorelOnGood (goodSet p z) (calGn p μ c7 s β n z) := fun n z =>
    (borelOnGood_En p hD μ hc n z).inter (BorelOnGood.of_measurableSet (measurableSet_Gzn hD s β z n))
  choose B hBm hB using hb
  exact ⟨B, hBm, fun n z g hg => (hB n z g hg).symm⟩


theorem frostmanLattice_countable : (⋃ n, ((frostmanLattice epsJ frostmanCentre n : Finset ℂ) : Set ℂ)).Countable :=
  countable_iUnion fun n => Finset.countable_toSet _

/-- **Proposition 5.19, instantiated** (conditional on the two-point estimate `htwo`, an explicit hypothesis in the
shape of `prop_5_19_of_estimates`). -/
theorem prop_5_19_inst_of_htwo {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm)
    (hα : α ∈ Ioo (xiGamma γ - Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))
      (xiGamma γ + Real.sqrt (4 - 2 * xiGamma γ * Q γ + xiGamma γ ^ 2))) :
    ∃ A₀ L₀ S : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧
      (∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → A₀ ≤ p.K → Prop48Lower p L₀) ∧
      1 < S ∧ ∀ s : ℝ, S < s → ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → K₀ ≤ p.K →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P →
        (∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧ (∃ B, ∀ t, |ρ t| ≤ B) ∧
          ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice epsJ frostmanCentre n,
            ∀ w ∈ frostmanLattice epsJ frostmanCentre n, z ≠ w →
              P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n z ∩
                  h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n w) ≤
                ENNReal.ofReal (dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α)) - ρ (dist z w))) *
                  (P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n z) *
                    P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n w))) →
        ∀ {Δ : ℝ}, Δ < 2 - α ^ 2 / 2 - xiGamma γ * (Q γ - α) →
        ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ E ⊆ h ⁻¹' FC p s ∧
          ∀ ω ∈ E, ENNReal.ofReal Δ ≤ dimH (frostmanPerfectPts epsJ frostmanCentre
            (fun n z => h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s (xiGamma γ * (Q γ - α) / 2) n z) ω) := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hαQ : α < Q γ := by
    exact lt_Q_of_mem_Icc hγ0 hγ2 (Ioo_subset_Icc_self hα)
  set β : ℝ := xiGamma γ * (Q γ - α) / 2 with hβdef
  have hβ0 : 0 < β := by have := mul_pos hξ (sub_pos.2 hαQ); positivity
  have hββ : β < xiGamma γ * (Q γ - α) := by have := mul_pos hξ (sub_pos.2 hαQ); linarith
  obtain ⟨A₀, L₀, S, hA₀, hL₀, hpkg, hS, H⟩ := prop_5_1_5_3_frostman (γ := γ) (α := α) (β := β) hγ0 hγ2 hD hαQ hβ0.le
  refine ⟨A₀, L₀, S, hA₀, hL₀, hpkg, hS, fun s hs => ?_⟩
  obtain ⟨K₀, hK₀⟩ := H s s hs
  refine ⟨max K₀ 0, le_max_right _ _, fun p hpγ hpD hpα hpA hKp Ω _ P _ h hh htwo Δ hΔ => ?_⟩
  have hK0 : K₀ ≤ p.K := le_trans (le_max_left _ _) hKp
  have hKnn : 0 ≤ p.K := le_trans (le_max_right _ _) hKp
  have hDp : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
  obtain ⟨hone, hfirst⟩ := hK₀ p hpγ hpD hpα hpA hK0 P h hh
  set μ : Measure DistC := P.map h with hμ
  set c7 := Trace.c7can p.A L₀ with hc7
  obtain ⟨B, hBm, hB⟩ := exists_measurable_rep_calGn (p := p) hDp.measurable μ (Trace.measurableSet_c7can p.A L₀) s β
  set G : ℕ → ℂ → Set Ω := fun n z => h ⁻¹' calGn p μ c7 s β n z with hG
  set Gm : ℕ → ℂ → Set Ω := fun n z => h ⁻¹' B n z with hGm
  have hGmm : ∀ n z, MeasurableSet (Gm n z) := fun n z => hh.1.measurable (hBm n z)
  have hae : ∀ n z, Gm n z =ᵐ[P] G n z := by
    intro n z
    filter_upwards [ae_mem_goodSet p (by rw [hpγ]; exact hγ0) (by rw [hpγ]; exact hγ2) hDp hh.1 z] with ω hω
    exact propext (hB n z _ hω)
  have hFm : MeasurableSet (h ⁻¹' FC p s) := hh.1.measurable (measurableSet_FC hDp.measurable s)
  obtain ⟨r, hr, hone2⟩ := hone
  obtain ⟨ρ, hρ, hρB, htwo2⟩ := htwo
  obtain ⟨c, hc, hfirst2⟩ := hfirst
  have hone' : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice epsJ frostmanCentre n,
      (P (Gm n z))⁻¹ ≤ ENNReal.ofReal (epsJ n ^ (-(α ^ 2 / 2 + β) - r n)) := by
    refine ⟨r, hr, ?_⟩
    filter_upwards [hone2] with n hn z hz
    rw [measure_congr (hae n z)]
    have := hn z hz
    simpa using this
  have htwo' : ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧ (∃ B, ∀ t, |ρ t| ≤ B) ∧
      ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice epsJ frostmanCentre n, ∀ w ∈ frostmanLattice epsJ frostmanCentre n,
        z ≠ w → P (Gm n z ∩ Gm n w) ≤
          ENNReal.ofReal (dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α)) - ρ (dist z w))) *
            (P (Gm n z) * P (Gm n w)) := by
    refine ⟨ρ, hρ, hρB, ?_⟩
    filter_upwards [htwo2] with n hn z hz w hw hzw
    rw [measure_congr ((hae n z).inter (hae n w)), measure_congr (hae n z), measure_congr (hae n w)]
    exact hn z hz w hw hzw
  have hfirst' : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice epsJ frostmanCentre n,
      ENNReal.ofReal c * P (Gm n z) ≤ P (Gm n z ∩ h ⁻¹' FC p s) := by
    refine ⟨c, hc, ?_⟩
    filter_upwards [hfirst2] with n hn z hz
    rw [measure_congr ((hae n z).inter (Filter.EventuallyEq.refl _ _)), measure_congr (hae n z)]
    exact hn z hz
  obtain ⟨E, hEm, hEP, hEF, hE⟩ := prop_5_19_of_estimates P epsJ epsJ_zero epsJ_succ frostmanCentre Gm
    (h ⁻¹' FC p s) hGmm hFm α β (xiGamma γ) (Q γ) hξ hαQ hββ hα hone' htwo' hfirst' hΔ
  set T : Set ℂ := ⋃ n, ((frostmanLattice epsJ frostmanCentre n : Finset ℂ) : Set ℂ) with hT
  have hgoodall : ∀ᵐ ω ∂P, ∀ z ∈ T, h ω ∈ goodSet p z := by
    rw [ae_ball_iff frostmanLattice_countable]
    intro z _
    exact ae_mem_goodSet p (by rw [hpγ]; exact hγ0) (by rw [hpγ]; exact hγ2) hDp hh.1 z
  obtain ⟨E', hE'm, hE'E, hE'P, hE'⟩ := exists_event_inter_ae hEm hEP hgoodall
  refine ⟨E', hE'm, hE'P, hE'E.trans hEF, fun ω hω => ?_⟩
  have hperf : frostmanPerfectPts epsJ frostmanCentre Gm ω = frostmanPerfectPts epsJ frostmanCentre G ω := by
    unfold frostmanPerfectPts perfectSet
    refine iInter_congr fun N => ?_
    congr 1
    refine iUnion₂_congr fun n _ => ?_
    ext z
    simp only [goodPts, mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hzG⟩
      exact ⟨hz, (hB n z _ (hE' ω hω z (mem_iUnion.2 ⟨n, hz⟩))).1 hzG⟩
    · rintro ⟨hz, hzG⟩
      exact ⟨hz, (hB n z _ (hE' ω hω z (mem_iUnion.2 ⟨n, hz⟩))).2 hzG⟩
  rw [← hperf]
  exact hE ω (hE'E hω)

end LQGBallBdyDim
end
