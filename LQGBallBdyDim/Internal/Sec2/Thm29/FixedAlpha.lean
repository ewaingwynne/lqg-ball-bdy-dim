import LQGBallBdyDim.Internal.Sec2.Thm29.Prop210
import LQGBallBdyDim.Internal.Sec2.Thm29.CoverGeneric
import LQGBallBdyDim.Internal.Sec2.Thm29.Rational

/-!
# Theorem 2.9 at a fixed `α`: the Euclidean bound on one stratum

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1027-L1072) and "the arguments of the preceding subsections"
(Step 2 and Step 3 of the proof of Theorem 1.2).  For a stratum `𝒴_s^{(k)}` (`genLevel`), a thick-point band
`T̂^α_ζ(δ)` (`thickBand`) and a region `Vr`, a.s. `dim_H(𝒴_s^{(k)} ∩ T̂^α(δ) ∩ Vr)` is bounded by the
Proposition 2.10 exponent: `ae_dimH_genband_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem ae_dimH_genband_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (s : ℝ) {V K Vr : Set ℂ}
    {R δV : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hKV : K ⊆ V)
    (hVR : Vr ⊆ closedBall 0 R) (hδV : 0 < δV) (hVK : ∀ y ∈ Vr, ∀ z : ℂ, dist y z < δV → z ∈ K)
    {α c ζ ζ' δ η : ℝ} (hζ : 0 < ζ) (hζζ' : ζ < ζ') (hδ : 0 < δ) (hη : 0 < η)
    (h1V : ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + ζ')) (ε ^ (xiGamma γ * (Q γ - α) - ζ'))} ≤
        ENNReal.ofReal (ε ^ (c + rε ε)))
    (h2V : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
      Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    (k : ℕ) :
    ∀ᵐ ω ∂P, dimH (genLevel (Dm (h ω)) s F (h ω) k ∩ thickBand γ (Dm (h ω)) α ζ δ ∩ Vr) ≤
      ENNReal.ofReal (max 0 (2 - (xiGamma γ * (Q γ - α) + c - ζ - η) + 2 * η)) := by
  classical
  obtain ⟨ε₁, hε₁, H⟩ := prop_2_10 hγ0 hγ2 hD hh F hFm hK hK0 hKV (α := α) hζ hζζ' h1V h2V s hη
  set a : ℝ := xiGamma γ * (Q γ - α) + c - ζ - η with ha
  set EE : ℝ → ℂ → Set DistC := fun ε z => onePointEvent γ Dm s ζ α z (2 * ε) ∩ F (2 * ε) z with hEE
  have hEEm : ∀ ε : ℝ, 0 < ε → ∀ z, MeasurableSet (EE ε z) := fun ε hε z =>
    (measurableSet_onePointEvent hD.measurable s ζ α z (by positivity)).inter (hFm _ _)
  refine ae_dimH_le_of_active P hh.1.measurable hEEm (K := K) hR (a := a) (C₁ := (2 : ℝ) ^ a) (ε₀ := ε₁ / 2)
    (by positivity) (by positivity) ?_ _ ?_ hη
  · intro ε hε hεlt z hz
    have := H (2 * ε) (by positivity) (by linarith) z hz
    refine this.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) hε.le]
  · refine Filter.Eventually.of_forall fun ω => ?_
    set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
    have hεlim : Tendsto ε atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsm := tendsto_half_pow_nhdsWithin.eventually
      (eventually_small_scale (xiGamma γ * (Q γ - α)) ζ hζ)
    have hlt1 : ∀ᶠ k in atTop, ε k < δV := hεlim.eventually (gt_mem_nhds hδV)
    have hlt2 : ∀ᶠ k in atTop, 4 * ε k ≤ δ := by
      have := hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity))
      filter_upwards [this] with k hk
      linarith
    have hlt3 : ∀ᶠ m in atTop, 2 * ε m < 1 / ((k : ℝ) + 1) := by
      have := hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity))
      filter_upwards [this] with m hm
      have : 2 * ε m < 2 * (1 / (2 * ((k : ℝ) + 1))) := by linarith
      calc 2 * ε m < 2 * (1 / (2 * ((k : ℝ) + 1))) := this
        _ = 1 / ((k : ℝ) + 1) := by field_simp
    filter_upwards [hsm, hlt1, hlt2, hlt3] with m hm1 hm2 hm3 hm4
    have hεm : 0 < ε m := by positivity
    rintro y ⟨⟨hyL, hyT⟩, hyV⟩
    have hyR : ‖y‖ ≤ R := by simpa using hVR hyV
    obtain ⟨x, hxbox, hxd⟩ := exists_latticePt hεm hyR
    have hxK : latticePt (ε m) x ∈ K := hVK y hyV _ (hxd.trans hm2)
    have hev : h ω ∈ onePointEvent γ Dm s ζ α (latticePt (ε m) x) (2 * ε m) :=
      step2_event hεm hm3 hm1 (h ω) ⟨y, ⟨mem_ball.2 hxd, hyL.1⟩, hyT⟩
    have hF : h ω ∈ F (2 * ε m) (latticePt (ε m) x) :=
      mem_F_of_genLevel hyL m x (by rw [dist_comm]; exact hxd) hm4
    simp only [Set.mem_iUnion]
    refine ⟨x, ?_, mem_ball.2 hxd⟩
    simp only [activeSet, Finset.mem_filter]
    exact ⟨hxbox, hxK, hev, hF⟩

end LQGBallBdyDim

end
