import LQGBallBdyDim.Internal.Sec4.AeGood
import LQGBallBdyDim.Internal.Sec4.Lemma415
import MatedCRTHarmonic.LQGCoord.ScaleKolm

/-!
# A.s. versions of Lemmas 4.14 and 4.15

Gwynne, arXiv:1909.08588, Lemmas 4.14, 4.15.  The deterministic statements `lemma_4_14`, `lemma_4_15`,
`lemma_4_15_dist0` carry hypotheses that hold almost surely for a whole-plane GFF `h`; here they are
discharged:

* `ae_continuousOn_circleAvg` : a.s. `r ↦ h_r(z)` is continuous on `(0, ∞)` (base
  `MatedCRTHarmonic.LQGCoord.ae_tendsto_mollAvgS_circleAvg`, joint continuity of the circle averages);
* `ae_conv_partOut_partIn` : a.s. the Fourier series of the harmonic parts converge in `C(ℂ, ℝ)` at all
  scales (`exists_tendsto_partOut/partIn` + `ae_mode_growth`);
* `ae_lemma_4_14`, `ae_lemma_4_15`, `ae_lemma_4_15_dist0`: the conclusions hold a.s., the only remaining
  hypotheses being `IsWholePlaneGFF h P`, `IsStrongLQGMetric γ D` and parameter conditions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal Topology
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- a.s. the circle average `r ↦ h_r(z)` is continuous on `(0, ∞)` -/
theorem ae_continuousOn_circleAvg (hh : IsWholePlaneGFF h P) (z : ℂ) :
    ∀ᵐ ω ∂P, ContinuousOn (fun r => circleAvg (h ω) r z) (Ioi 0) := by
  filter_upwards [MatedCRTHarmonic.LQGCoord.ae_tendsto_mollAvgS_circleAvg hh] with ω hω
  have hc : ContinuousOn (fun r : ℝ => (r, z)) (Ioi 0) :=
    continuousOn_id.prodMk continuousOn_const
  exact ContinuousOn.comp (g := fun q : ℝ × ℂ => circleAvg (h ω) q.1 q.2) (f := fun r : ℝ => (r, z)) hω.1 hc
    (fun r hr => ⟨hr, mem_univ _⟩)

/-- a.s. the Fourier series of the harmonic parts `𝔥^{out}_{z,i}`, `𝔥^{in}_{z,i}` converge in `C(ℂ, ℝ)` for
all scales `i` -/
theorem ae_conv_partOut_partIn (hh : IsWholePlaneGFF h P) (z : ℂ) :
    ∀ᵐ ω ∂P, ∀ i : ℕ,
      (∃ g, Tendsto (partOut (h ω) z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) ∧
      ∃ g, Tendsto (partIn (h ω) z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g) := by
  have := hh.gaussian.isProbabilityMeasure
  refine ae_all_iff.2 fun i => ?_
  have hε := epsJ_pos i
  filter_upwards [ae_mode_growth hh z hε, ae_mode_growth hh z (r := epsJ i / 3) (by positivity)]
    with ω ⟨A, hA⟩ ⟨A', hA'⟩
  exact ⟨exists_tendsto_partOut (by positivity) (by linarith) (by linarith) (fun k hk => hA k hk),
    exists_tendsto_partIn (by positivity) (by linarith) (by linarith) (fun k hk => hA' k hk)⟩

/-- **Lemma 4.14 (a.s. form)**: (4.38) holds on `E^n(z)` for all fields; (4.39) holds almost surely on `E^n(z)`
(for all `n`), for a whole-plane GFF `h`. -/
theorem ae_lemma_4_14 (A α : ℝ) (hA : 0 < A) :
    ∃ χ : ℕ → ℝ, (∀ j, 0 < χ j) ∧ Tendsto χ atTop (𝓝 0) ∧
      (∀ (p : EvPar), p.A = A → p.α = α → ∀ (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3))))
        (n : ℕ) (z : ℂ) (f : DistC), f ∈ En p μ c7 n z →
        ∀ j ≤ n, (α - χ j) * Real.log (epsJ j)⁻¹ ≤ circleAvg f (epsJ j) z ∧
          circleAvg f (epsJ j) z ≤ (α + χ j) * Real.log (epsJ j)⁻¹) ∧
      ∀ K : ℝ, 0 ≤ K → ∃ χt : ℝ → ℝ, (∀ r, 0 < χt r) ∧ Tendsto χt (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∀ (p : EvPar), p.A = A → p.α = α → p.K = K → ∀ (μ : Measure DistC)
          (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
          (h : Ω → DistC), IsWholePlaneGFF h P →
          ∀ᵐ ω ∂P, ∀ n : ℕ, h ω ∈ En p μ c7 n z →
            ∀ r ∈ Icc (epsJ n) (epsJ 0), (α - χt r) * Real.log r⁻¹ ≤ circleAvg (h ω) r z ∧
              circleAvg (h ω) r z ≤ (α + χt r) * Real.log r⁻¹ := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := lemma_4_14 A α hA
  refine ⟨χ, h1, h2, h3, fun K hK => ?_⟩
  obtain ⟨χt, g1, g2, g3⟩ := h4 K hK
  refine ⟨χt, g1, g2, fun p hA' hα' hK' μ c7 z Ω _ P h hh => ?_⟩
  filter_upwards [ae_continuousOn_circleAvg hh z] with ω hω n hn
  refine g3 p hA' hα' hK' μ c7 n z (h ω) hn (hω.mono fun r hr => lt_of_lt_of_le (epsJ_pos n) hr.1)

/-- **Lemma 4.15, (4.46) (a.s. form)** -/
theorem ae_lemma_4_15 {γ α A K : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) (hK : 0 ≤ K)
    (hα : α < Q γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → p.K = K → IsStrongLQGMetric γ p.D →
      ∀ (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) {Ω : Type}
        [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsWholePlaneGFF h P → ∀ᵐ ω ∂P, ∀ m n : ℕ, M ≤ m → m < n → h ω ∈ En p μ c7 n z →
          ENNReal.ofReal (epsJ m ^ (xiGamma γ * (Q γ - α) + δ)) ≤ annSup (p.D (h ω)) z n m ∧
          annSup (p.D (h ω)) z n m ≤ ENNReal.ofReal (epsJ m ^ (xiGamma γ * (Q γ - α) - δ)) := by
  obtain ⟨M, hM⟩ := lemma_4_15 (K := K) hγ0 hA hK hα hδ
  refine ⟨M, fun p hγ hα' hA' hK' hD μ c7 z Ω _ P _ h hh => ?_⟩
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh
  filter_upwards [ae_weylAt hD P hgp p hγ rfl, hD.length P h hgp, ae_conv_partOut_partIn hh z]
    with ω hW hlen hconv m n hm hmn hf
  exact hM p hγ hα' hA' hK' μ c7 m n z (h ω) hm hmn hf hW hlen
    fun i _ _ => hconv i

/-- **Lemma 4.15, (4.47) (a.s. form)** -/
theorem ae_lemma_4_15_dist0 {γ α A K : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) (hK : 0 ≤ K)
    (hα : α < Q γ) :
    ∃ S : ℝ, 1 < S ∧ ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → p.K = K → IsStrongLQGMetric γ p.D →
      ∀ (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ),
        z ∈ (Blueprint.annulus 0 (1 / 4) (1 / 3) : Set ℂ) → ∀ {Ω : Type}
        [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsWholePlaneGFF h P → ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → h ω ∈ En p μ c7 n z →
          ENNReal.ofReal S⁻¹ ≤ Blueprint.setDist (p.D (h ω)) {0} (Metric.ball z (epsJ n)) ∧
          Blueprint.setDist (p.D (h ω)) {0} (Metric.ball z (epsJ n)) ≤ ENNReal.ofReal S := by
  obtain ⟨S, hS, hM⟩ := lemma_4_15_dist0 (K := K) hγ0 hA hK hα
  refine ⟨S, hS, fun p hγ hα' hA' hK' hD μ c7 z hz Ω _ P _ h hh => ?_⟩
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh
  filter_upwards [ae_weylAt hD P hgp p hγ rfl, hD.length P h hgp, ae_conv_partOut_partIn hh z]
    with ω hW hlen hconv n hn hf
  exact hM p hγ hα' hA' hK' μ c7 n z (h ω) hn hz hf hW hlen fun i _ _ => hconv i

end LQGBallBdyDim
