import LQGBallBdyDim.Internal.Sec2.OnePointEvent
import LQGBallBdyDim.Internal.Foundations.Params
import LQGMetricKPZ.Internal.KPZ.Lem31
import LQGMetric.Papers.DFGPS.L3_19Fin

/-!
# Lemma 2.3, upper tail (2.3)

Gwynne, arXiv:1909.08588, Lemma 2.3 for `α ∈ [0, 2]` (paper.txt:L544-L556, proof L558-L609; S1-14, S1-15,
S1-18).  Uniform in `z ∈ K` for a compact set `K`, and uniform over the probability space carrying the
normalized whole-plane GFF.  The one-point moment bound is KPZ `lem_3_1` (DFGPS Prop 3.9 with the
normalisation of S1-18, the Hölder step of S1-15 with a fixed conjugate exponent), used with `p = α/ξ`
(`α/ξ < 4 d_γ/γ²` for `α ≤ 2`, `γ < 2`).

* `lemma_2_3_upper`: `P[c ε^{ξ(Q-α)} ≤ S_ε(z)] ≤ ε^{α²/2 - η}` for `ε < ε₀(η)`, `z ∈ K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- `S_ε(z)` is (the real part of) the `ℝ≥0∞` diameter of the `D`-image of `B_ε(z)`. -/
theorem ofReal_supDistBall_eq_ediam (D : ContMetric) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (supDistBall D z ε) = Metric.ediam (D.pt '' Metric.ball z ε) := by
  apply le_antisymm
  · have hfin : Metric.ediam (D.pt '' Metric.ball z ε) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (supDistBall D z ε)) ENNReal.ofReal_ne_top ?_
      refine Metric.ediam_le fun x hx y hy => ?_
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      rw [ContMetric.edist_pt]
      exact ENNReal.ofReal_le_ofReal (le_supDistBall D hu hv)
    have : supDistBall D z ε ≤ (Metric.ediam (D.pt '' Metric.ball z ε)).toReal := by
      refine supDistBall_le_of_forall D hε fun u hu v hv => ?_
      have h1 : ENNReal.ofReal (D.1 (u, v)) ≤ Metric.ediam (D.pt '' Metric.ball z ε) := by
        rw [← ContMetric.edist_pt]
        exact Metric.edist_le_ediam_of_mem ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h1
    calc ENNReal.ofReal (supDistBall D z ε) ≤ ENNReal.ofReal (Metric.ediam (D.pt '' Metric.ball z ε)).toReal :=
          ENNReal.ofReal_le_ofReal this
      _ = _ := ENNReal.ofReal_toReal hfin
  · refine Metric.ediam_le fun x hx y hy => ?_
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    rw [ContMetric.edist_pt]
    exact ENNReal.ofReal_le_ofReal (le_supDistBall D hu hv)


/-- `c⁻¹^p ≤ ε^(-κ)` for small `ε`. -/
theorem exists_small_const {c p κ : ℝ} (hc : 0 < c) (hp : 0 ≤ p) (hκ : 0 < κ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → (c ^ p)⁻¹ ≤ ε ^ (-κ) := by
  set c' := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  refine ⟨c' ^ (p / κ), by positivity, fun ε hε hεle => ?_⟩
  have h1 : (c' ^ (p / κ)) ^ (-κ) ≤ ε ^ (-κ) := Real.rpow_le_rpow_of_nonpos hε hεle (by linarith)
  have h2 : (c' ^ (p / κ)) ^ (-κ) = (c' ^ p)⁻¹ := by
    rw [← Real.rpow_mul hc'0.le, ← Real.rpow_neg hc'0.le]
    congr 1; field_simp
  rw [h2] at h1
  refine le_trans ?_ h1
  have : c' ^ p ≤ c ^ p := Real.rpow_le_rpow hc'0.le (min_le_left _ _) hp
  exact inv_anti₀ (by positivity) this

/-- **Lemma 2.3, upper tail (2.3)** (paper.txt:L544-L556; proof L558-L609).  For `γ ∈ (0,2)`, a strong
`γ`-LQG metric, a compact set `K` (the paper's bounded `V`), `α ∈ [0,2]`, a constant `c > 0` (the paper has
`c = 1`; the constant is needed in Lemma 2.6) and every `η > 0`, there is `ε₀ ≤ 1/4`, depending only on
`γ, Dm, K, α, c, η`, such that for every probability space carrying a normalized whole-plane GFF,
`ε ∈ (0, ε₀)` and `z ∈ K`: `P[c ε^{ξ(Q-α)} ≤ S_ε(z)] ≤ ε^{α²/2 - η}`.  (The paper's `ε^{α²/2 + o_ε(1)}`;
the rate form is `exists_rate_of_forall_eta`.)  Proof: Markov with `p = α/ξ` and the moment bound of
KPZ `lem_3_1` (Hölder step with a fixed conjugate pair). -/
theorem lemma_2_3_upper {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {K : Set ℂ} (hK : IsCompact K) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
        P {ω | c * ε ^ (xiGamma γ * (Q γ - α)) ≤ supDistBall (Dm (h ω)) z ε} ≤
          ENNReal.ofReal (ε ^ (α ^ 2 / 2 - η)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  rcases hα0.eq_or_lt with hα | hα
  · refine ⟨1 / 4, by norm_num, le_rfl, fun {Ω} _ P _ h hh ε hε hε1 z hz => ?_⟩
    refine le_trans prob_le_one ?_
    rw [← hα, ENNReal.one_le_ofReal]
    have : (1 : ℝ) ≤ ε ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε (by linarith) (by linarith)
    simpa using this
  set p := α / xiGamma γ with hp
  have hp0 : 0 < p := div_pos hα hξ
  have hpd : p < 4 * dGamma γ / γ ^ 2 := by
    have hd : 0 < dGamma γ := by linarith [Params.two_lt_d hγ0 hγ2]
    have : p ≤ 2 / xiGamma γ := by rw [hp]; exact div_le_div_of_nonneg_right hα2 hξ.le
    refine this.trans_lt ?_
    have hx : xiGamma γ = γ / dGamma γ := rfl
    rw [hx, div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hd hγ0]
  obtain ⟨r₀, hr₀, hmom⟩ := LQGMetricKPZ.Internal.lem_3_1 hγ0 hγ2 hD hp0 hpd hK (η := η / 2) (by linarith)
  obtain ⟨ε₁, hε₁, hsmall⟩ := exists_small_const (c := c) (p := p) (κ := η / 2) hc hp0.le (by linarith)
  refine ⟨min (min r₀ ε₁) (1 / 4), lt_min (lt_min hr₀ hε₁) (by norm_num), min_le_right _ _,
    fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
  have hεr : ε < r₀ := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have hεe : ε ≤ ε₁ := (lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (by norm_num))
  set t := c * ε ^ (xiGamma γ * (Q γ - α)) with ht
  have ht0 : 0 < t := by positivity
  set f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (supDistBall (Dm (h ω)) z ε) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (((measurable_supDistBall z hε).comp hD.measurable).comp hh.1.measurable)
  have hset : {ω | t ≤ supDistBall (Dm (h ω)) z ε} = {ω | ENNReal.ofReal t ≤ f ω} := by
    ext ω; simp only [mem_ofPred_eq, hf]; exact (ENNReal.ofReal_le_ofReal_iff (supDistBall_nonneg _ hε)).symm
  rw [hset]
  refine (DFGPS.L319.cheb hfm.aemeasurable ht0 hp0).trans ?_
  have hint : ∫⁻ ω, f ω ^ p ∂P ≤ ENNReal.ofReal (ε ^ (xiGamma γ * Q γ * p - xiGamma γ ^ 2 * p ^ 2 / 2 - η / 2)) := by
    simp_rw [hf, ofReal_supDistBall_eq_ediam _ _ hε]
    exact hmom P h hh ε hε hεr z hz
  refine (ENNReal.div_le_div_right hint _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  -- real inequality
  have hxp : xiGamma γ * p = α := by rw [hp]; field_simp
  have e1 : t ^ p = c ^ p * ε ^ (xiGamma γ * (Q γ - α) * p) := by
    rw [ht, Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hε.le]
  rw [e1, div_le_iff₀ (by positivity)]
  have h3 := hsmall ε hε hεe
  have e2 : ε ^ (xiGamma γ * Q γ * p - xiGamma γ ^ 2 * p ^ 2 / 2 - η / 2) =
      ε ^ (α ^ 2 / 2 - η) * ε ^ (xiGamma γ * (Q γ - α) * p) * ε ^ (η / 2) := by
    rw [← Real.rpow_add hε, ← Real.rpow_add hε]
    congr 1
    have : xiGamma γ ^ 2 * p ^ 2 = α ^ 2 := by rw [← hxp]; ring
    have h5 : xiGamma γ * (Q γ - α) * p = xiGamma γ * Q γ * p - α * (xiGamma γ * p) := by ring
    rw [h5, hxp]
    nlinarith [this]
  rw [e2]
  have h4 : 1 ≤ c ^ p * ε ^ (-(η / 2)) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c ^ p)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have h5 : ε ^ (η / 2) * ε ^ (-(η / 2)) = 1 := by
    rw [← Real.rpow_add hε]; simp
  calc ε ^ (α ^ 2 / 2 - η) * ε ^ (xiGamma γ * (Q γ - α) * p) * ε ^ (η / 2)
      = ε ^ (α ^ 2 / 2 - η) * ε ^ (xiGamma γ * (Q γ - α) * p) * ε ^ (η / 2) * 1 := by ring
    _ ≤ ε ^ (α ^ 2 / 2 - η) * ε ^ (xiGamma γ * (Q γ - α) * p) * ε ^ (η / 2) * (c ^ p * ε ^ (-(η / 2))) := by
        gcongr
    _ = ε ^ (α ^ 2 / 2 - η) * (c ^ p * ε ^ (xiGamma γ * (Q γ - α) * p)) * (ε ^ (η / 2) * ε ^ (-(η / 2))) := by ring
    _ = _ := by rw [h5, mul_one]

end LQGBallBdyDim

end
