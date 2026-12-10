import LQGBallBdyDim.Internal.Sec5.Final.Lemma518Metric
import LQGBallBdyDim.Internal.Sec5.Final.Prop5153
import LQGBallBdyDim.Internal.Sec4.AeLemmas
import LQGBallBdyDim.Internal.Foundations.BallBdy
import LQGBallBdyDim.Frozen.Defs.BallBdy

/-!
# Lemma 5.18: the perfect points lie in `∂𝓑_s ∩ 𝒯^α ∩ 𝒯̂^α`

Gwynne, arXiv:1909.08588, Lemma 5.18 (`source/paper.txt` L2865-L2880), audits S3-18 .. S3-21.

For `ω` a.s., every point of `frostmanPerfectPts epsJ frostmanCentre G ω`, with
`G n z = h⁻¹' calGn p μ c7 s β n z`, lies in
* `ballBdy (D_h) s` (`ae_perfect_ballBdy_metric`; the argument needs `β > 0`),
* `LQGMetricKPZ.thickPts (fun ε z => H ε z ω) α` for any circle-average version `H`
  (`ae_perfect_thick`), with the repaired exponent in (5.48) (S3-19),
* `metricThickPts γ D_h α` (`ae_perfect_ballBdy_metric`).
`lemma_5_18` is the conjunction; `lemma_5_18_metric` is the version without `thickPts`.
The result holds for every `μ` and `c7`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

theorem En_subset_En_of_le (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {N n : ℕ} (_hN : 1 ≤ N) (hNn : N ≤ n) : En p μ c7 n z ⊆ En p μ c7 N z := by
  intro f hf
  refine ⟨hf.1, fun j hj => hf.2 j ?_⟩
  have := Finset.mem_Icc.1 hj
  exact Finset.mem_Icc.2 ⟨this.1, this.2.trans hNn⟩

theorem norm_le_third_of_perfect {Ω : Type*} {G : ℕ → ℂ → Set Ω} {ω : Ω} {w : ℂ}
    (hw : w ∈ frostmanPerfectPts epsJ frostmanCentre G ω) : ‖w‖ ≤ 1 / 3 := by
  unfold frostmanPerfectPts at hw
  rw [perfectSet_eq_seq] at hw
  obtain ⟨n, z, _, hz, hlim⟩ := hw
  refine le_of_tendsto hlim.norm (Eventually.of_forall fun j => ?_)
  have := frostmanLattice_subset_annulus (n j) _ (hz j).1
  have h2 : ‖z j - 0‖ < 1 / 3 := this.2
  simpa using h2.le

/-- almost surely, the perfect points lie in `∂𝓑_s` and in `metricThickPts` -/
theorem ae_perfect_ballBdy_metric {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) (hγ0 : 0 < p.γ)
    (hA : 0 < p.A) (hK : 0 ≤ p.K) (hα : p.α < Q p.γ) {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) :
    ∀ᵐ ω ∂P, frostmanPerfectPts epsJ frostmanCentre (fun n z => h ⁻¹' calGn p μ c7 s β n z) ω ⊆
      ballBdy (p.D (h ω)) s ∩ metricThickPts p.γ (p.D (h ω)) p.α := by
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh.1
  choose M hM using fun k : ℕ =>
    ae_lemma_4_15 (γ := p.γ) (α := p.α) (A := p.A) (K := p.K) hγ0 hA hK hα
      (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  set T : Set ℂ := ⋃ n, ((frostmanLattice epsJ frostmanCentre n : Finset ℂ) : Set ℂ) with hT
  have hTc : T.Countable := countable_iUnion fun n => Finset.countable_toSet _
  have hF : ∀ᵐ ω ∂P, ∀ z ∈ T, ∀ k : ℕ, ∀ m n : ℕ, M k ≤ m → m < n → h ω ∈ En p μ c7 n z →
      ENNReal.ofReal (epsJ m ^ (xiGamma p.γ * (Q p.γ - p.α) + 1 / ((k : ℝ) + 1))) ≤ annSup (p.D (h ω)) z n m ∧
      annSup (p.D (h ω)) z n m ≤ ENNReal.ofReal (epsJ m ^ (xiGamma p.γ * (Q p.γ - p.α) - 1 / ((k : ℝ) + 1))) := by
    rw [ae_ball_iff hTc]
    intro z _
    rw [ae_all_iff]
    intro k
    exact hM k p rfl rfl rfl rfl hD μ c7 z P h hh.1
  filter_upwards [hF, Internal.ae_ballBdy_eq_sphere hD P hgp] with ω hω hbb w hw
  have hξ : 0 < xiGamma p.γ := DG.xiGamma_pos hγ0
  have ha : 0 < xiGamma p.γ * (Q p.γ - p.α) := mul_pos hξ (by linarith)
  have hmem : ∀ n, ∀ z ∈ frostmanLattice epsJ frostmanCentre n, z ∈ T := fun n z hz =>
    mem_iUnion.2 ⟨n, hz⟩
  refine ⟨?_, ?_⟩
  · rw [hbb s hs]
    refine perfect_dist_zero (p.D (h ω)) hs.le hβ _ _ ω ?_ hw
    intro n z _ hωG
    exact hωG.2
  · refine metric_thick_of_perfect (p.D (h ω)) hw ha fun k => ⟨M k, ?_⟩
    intro n z hz hωG N m hNn hMm hmN
    have hEn : h ω ∈ En p μ c7 N z :=
      En_subset_En_of_le p μ c7 z (by omega) hNn hωG.1
    exact hω z (hmem n z hz) k m N hMm hmN hEn

/-- almost surely, the perfect points are `α`-thick for any circle-average version `H` -/
theorem ae_perfect_thick {p : EvPar} (hA : 0 < p.A) (hK : 0 ≤ p.K) {s β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsNormalizedWPGFF h P) {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) :
    ∀ᵐ ω ∂P, frostmanPerfectPts epsJ frostmanCentre (fun n z => h ⁻¹' calGn p μ c7 s β n z) ω ⊆
      LQGMetricKPZ.thickPts (fun ε z => H ε z ω) p.α := by
  obtain ⟨χ, -, -, -, h414⟩ := ae_lemma_4_14 p.A p.α hA
  obtain ⟨χt, -, hχt, h414'⟩ := h414 p.K hK
  set T : Set ℂ := ⋃ n, ((frostmanLattice epsJ frostmanCentre n : Finset ℂ) : Set ℂ) with hT
  have hTc : T.Countable := countable_iUnion fun n => Finset.countable_toSet _
  have hF : ∀ᵐ ω ∂P, ∀ z ∈ T, (∀ r : ℝ, 0 < r → H r z ω = circleAvg (h ω) r z) ∧
      ∀ n : ℕ, h ω ∈ En p μ c7 n z → ∀ r ∈ Icc (epsJ n) (epsJ 0),
        (p.α - χt r) * Real.log r⁻¹ ≤ circleAvg (h ω) r z ∧
          circleAvg (h ω) r z ≤ (p.α + χt r) * Real.log r⁻¹ := by
    rw [ae_ball_iff hTc]
    intro z _
    filter_upwards [ae_H_eq_circleAvg hh.1 hH z, h414' p rfl rfl rfl μ c7 z P h hh.1] with ω h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hF, LQGMetricKPZ.Internal.circleAvg_modulus_ae (H := H) hh.1 hH (R := 1) one_pos (β := 1 / 4) (by norm_num)
    (by norm_num)] with ω hω ⟨C, hC⟩ w hw
  have hmem : ∀ n, ∀ z ∈ frostmanLattice epsJ frostmanCentre n, z ∈ T := fun n z hz =>
    mem_iUnion.2 ⟨n, hz⟩
  refine thick_of_perfect (Z := frostmanLattice epsJ frostmanCentre) hw
    (by linarith [norm_le_third_of_perfect hw]) (fun ε z => H ε z ω) p.α C χt hχt (fun z z' hz hz' ε ε' h1 h2 h3 h4 h5 =>
      hC z z' hz hz' ε ε' h1 h2 h3 h4 h5) ?_ ?_
  · intro n z hz
    have := frostmanLattice_subset_annulus n z hz
    have h2 : ‖z - 0‖ < 1 / 3 := this.2
    simp at h2
    linarith
  · intro n z hz hωG r hr
    obtain ⟨he, hb⟩ := hω z (hmem n z hz)
    have hr0 : 0 < r := lt_of_lt_of_le (epsJ_pos n) hr.1
    obtain ⟨b1, b2⟩ := hb n hωG.1 r hr
    show |H r z ω - p.α * Real.log r⁻¹| ≤ χt r * Real.log r⁻¹
    rw [he r hr0, abs_le]
    constructor <;> linarith

/-- **Lemma 5.18** (a.s.): `𝒫 ⊆ ∂𝓑_s ∩ 𝒯^α ∩ 𝒯̂^α` -/
theorem lemma_5_18 {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) (hγ0 : 0 < p.γ)
    (hA : 0 < p.A) (hK : 0 ≤ p.K) (hα : p.α < Q p.γ) {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsNormalizedWPGFF h P) {H : ℝ → ℂ → Ω → ℝ} (hH : DFGPS.IsCircleAvgVersion h P H)
    (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) :
    ∀ᵐ ω ∂P, frostmanPerfectPts epsJ frostmanCentre (fun n z => h ⁻¹' calGn p μ c7 s β n z) ω ⊆
      ballBdy (p.D (h ω)) s ∩ LQGMetricKPZ.thickPts (fun ε z => H ε z ω) p.α ∩
        metricThickPts p.γ (p.D (h ω)) p.α := by
  filter_upwards [ae_perfect_ballBdy_metric hD hγ0 hA hK hα hs hβ P h hh μ c7,
    ae_perfect_thick (s := s) (β := β) hA hK P h hh hH μ c7] with ω h1 h2 w hw
  exact ⟨⟨(h1 hw).1, h2 hw⟩, (h1 hw).2⟩

/-- **Lemma 5.18**, version without `thickPts` (used by the `_metric` anchors) -/
theorem lemma_5_18_metric {p : EvPar} (hD : IsStrongLQGMetric p.γ p.D) (hγ0 : 0 < p.γ)
    (hA : 0 < p.A) (hK : 0 ≤ p.K) (hα : p.α < Q p.γ) {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) :
    ∀ᵐ ω ∂P, frostmanPerfectPts epsJ frostmanCentre (fun n z => h ⁻¹' calGn p μ c7 s β n z) ω ⊆
      ballBdy (p.D (h ω)) s ∩ metricThickPts p.γ (p.D (h ω)) p.α :=
  ae_perfect_ballBdy_metric hD hγ0 hA hK hα hs hβ P h hh μ c7

end LQGBallBdyDim
