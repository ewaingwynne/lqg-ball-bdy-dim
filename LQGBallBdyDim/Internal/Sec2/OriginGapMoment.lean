import LQGBallBdyDim.Internal.Sec2.OnePointEvent
import LQGBallBdyDim.Internal.Foundations.Params
import LQGBallBdyDim.Internal.Foundations.BallBdy
import LQGMetricKPZ.Internal.Sec2.Lem27
import LQGMetric.Papers.DFGPS.L3_21Proof2
import LQGMetric.Papers.DFGPS.L3_19Proof
import LQGMetric.Papers.GM.S3.GoodAnnulusMeas4a

/-!
# Negative moments of `D_h(0, ∂B_ρ(0))`

Used in Lemma 2.6 (Hölder step, paper.txt:L754-L762; S1-42): `originGap_inv_moment`, i.e.
`E[(D_h(0, ∂B_ρ(0)))^{-m}] ≤ C` for all `m > 0`, uniformly over probability spaces carrying a normalized
whole-plane GFF.  Source: DFGPS Prop 3.1 through the base lemma `DFGPS.L321.cross_neg_moment`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace LQGBallBdyDim

/-- `setDist` is monotone (antitone in the sets). -/
theorem setDist_anti_left (D : ContMetric) {A A' B : Set ℂ} (h : A ⊆ A') :
    Blueprint.setDist D A' B ≤ Blueprint.setDist D A B := by
  rw [setDist_eq_iInf_ofReal, setDist_eq_iInf_ofReal]
  exact iInf₂_mono' fun x hx => ⟨x, h hx, le_rfl⟩

/-- **Negative moments of `D_h(0, ∂B_ρ(0))`** (paper.txt:L754-L756 via S1-42).  For every `m > 0` there is a
constant `C` (depending only on `γ, Dm, ρ, m`, not on the probability space) with
`E[D_h(0, ∂B_ρ(0))^{-m}] ≤ C`.  Proof: `D_h(0,∂B_ρ(0)) ≥ D_h(B_{ρ/2}(0), ∂B_ρ(0)) = D_h(B_{ρ/2}(0), ∂B_ρ(0); B_{3ρ/2}(0))`
(length space), DFGPS Prop 3.1 in the form of `cross_neg_moment` (moments of order `2m` of the scale-normalised
quantity), and the Gaussian moment `E exp(-2mξ h_{3ρ/2}(0))` by Cauchy-Schwarz (the normalisation `h_1(0) = 0`). -/
theorem originGap_inv_moment {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {ρ : ℝ} (hρ : 0 < ρ) {m : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∫⁻ ω, ENNReal.ofReal ((originGap (Dm (h ω)) ρ)⁻¹) ^ m ∂P ≤ ENNReal.ofReal C := by
  have hweak := GM.gm_eq1_15 hγ0 hD
  obtain ⟨C1, hC1⟩ := DFGPS.L321.cross_neg_moment (DFGPS.prop3_1 LM.lmLem3_1a) hγ0 hγ2 hweak
    (p := 2 * m) (by positivity)
  set ξ := xiGamma γ with hξ
  set r : ℝ := 3 * (ρ / 2) with hr
  have hr0 : 0 < r := by positivity
  set cr : ℝ := r ^ (ξ * Q γ) with hcr
  have hcr0 : 0 < cr := Real.rpow_pos_of_pos hr0 _
  set v : ℝ≥0 := (CircleAvg.incCov 0 r 0 1 0 r 0 1).toNNReal with hv
  refine ⟨((cr ^ (-(2 * m))) * Real.exp (v * (-(2 * m * ξ)) ^ 2 / 2)) ^ (1 / 2 : ℝ) *
    (max C1 0) ^ (1 / 2 : ℝ), by positivity, fun {Ω} _ P _ h hh => ?_⟩
  have hgp : IsGFFPlusCont h P := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  set a : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Blueprint.scaleFac ξ (fun r : ℝ => r ^ (ξ * Q γ)) (h ω) r 0)⁻¹ with ha
  set b : Ω → ℝ≥0∞ := fun ω =>
    (a ω * Blueprint.setDist (Dm (h ω)) (ball 0 (ρ / 2)) (sphere 0 ρ))⁻¹ with hb
  have hsf : ∀ ω, 0 < Blueprint.scaleFac ξ (fun r : ℝ => r ^ (ξ * Q γ)) (h ω) r 0 := fun ω =>
    mul_pos hcr0 (Real.exp_pos _)
  have ha0 : ∀ ω, a ω ≠ 0 := fun ω => by
    simp only [ha, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact inv_pos.2 (hsf ω)
  have hat : ∀ ω, a ω ≠ ⊤ := fun ω => ENNReal.ofReal_ne_top
  -- measurability
  have hAm : Measurable fun ω => circleAvg (h ω) r 0 :=
    (measurable_circleAvg_left r 0).comp hh.1.measurable
  have ham : Measurable a := by
    simp only [ha, Blueprint.scaleFac]
    exact ENNReal.measurable_ofReal.comp (((measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul hAm))).inv))
  have hbm : Measurable b := by
    simp only [hb]
    refine (ham.mul ?_).inv
    exact (GM.measurable_setDist _ _).comp (hD.measurable.comp hh.1.measurable)
  -- pointwise bound
  have hpt : ∀ ω, ENNReal.ofReal ((originGap (Dm (h ω)) ρ)⁻¹) ^ m ≤ (a ω) ^ m * (b ω) ^ m := by
    intro ω
    have hg := originGap_pos (Dm (h ω)) hρ
    have hfin : Blueprint.setDist (Dm (h ω)) {0} (sphere 0 ρ) ≠ ⊤ := by
      rw [setDist_eq_iInf_ofReal]
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((Dm (h ω)).1 (0, ρ))) ENNReal.ofReal_ne_top ?_
      refine (iInf₂_le (0 : ℂ) (mem_singleton _)).trans (iInf₂_le ((ρ : ℝ) : ℂ) ?_)
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have hog : ENNReal.ofReal (originGap (Dm (h ω)) ρ) = Blueprint.setDist (Dm (h ω)) {0} (sphere 0 ρ) :=
      ENNReal.ofReal_toReal hfin
    have h1 : Blueprint.setDist (Dm (h ω)) (ball 0 (ρ / 2)) (sphere 0 ρ) ≤
        ENNReal.ofReal (originGap (Dm (h ω)) ρ) := by
      rw [hog]
      exact setDist_anti_left _ (singleton_subset_iff.2 (mem_ball_self (by positivity)))
    have h2 : ENNReal.ofReal ((originGap (Dm (h ω)) ρ)⁻¹) ≤ a ω * b ω := by
      rw [ENNReal.ofReal_inv_of_pos hg]
      refine (ENNReal.inv_le_inv.2 h1).trans (le_of_eq ?_)
      simp only [hb]
      rw [ENNReal.mul_inv (Or.inl (ha0 ω)) (Or.inl (hat ω)), ← mul_assoc,
        ENNReal.mul_inv_cancel (ha0 ω) (hat ω), one_mul]
    calc ENNReal.ofReal ((originGap (Dm (h ω)) ρ)⁻¹) ^ m ≤ (a ω * b ω) ^ m :=
          ENNReal.rpow_le_rpow h2 hm.le
      _ = _ := ENNReal.mul_rpow_of_nonneg _ _ hm.le
  have hlen := hD.length P h hgp
  have hb_int : ∫⁻ ω, (b ω) ^ (2 * m) ∂P ≤ ENNReal.ofReal C1 := by
    have := hC1 P h hh (ρ / 2) (by positivity) 0
    refine le_trans (le_of_eq ?_) this
    refine lintegral_congr_ae ?_
    filter_upwards [hlen] with ω hl
    have e := DFGPS.L321.setDist_eq_setDistIn (Dm (h ω)) hl (V := ball (0 : ℂ) (3 * (ρ / 2)))
      (A := ball (0 : ℂ) (ρ / 2)) (z := 0) (ρ := 2 * (ρ / 2))
      (ball_subset_ball (by linarith)) (fun w hw => by
        rw [mem_ball_iff_norm]; simp only [sub_zero] at hw ⊢; linarith)
    have e2 : 2 * (ρ / 2) = ρ := by ring
    rw [e2] at e ⊢
    simp only [hb, ha, e]
    rfl
  have ha_int : ∫⁻ ω, (a ω) ^ (2 * m) ∂P =
      ENNReal.ofReal (cr ^ (-(2 * m)) * Real.exp (v * (-(2 * m * ξ)) ^ 2 / 2)) := by
    have hX := CircleAvg.measurable_cInc hh.1 r 0 1 0
    have hmap := (CircleAvg.map_cInc hh.1 hr0 one_pos 0 0).1
    have hlin := DFGPS.L319.lintegral_exp_of_map hX hmap (-(2 * m * ξ))
    have hae : ∀ᵐ ω ∂P, (a ω) ^ (2 * m) = ENNReal.ofReal (cr ^ (-(2 * m))) *
        ENNReal.ofReal (Real.exp (-(2 * m * ξ) * CircleAvg.cInc h r 0 1 0 ω)) := by
      filter_upwards [hh.2] with ω h0
      have hc : CircleAvg.cInc h r 0 1 0 ω = circleAvg (h ω) r 0 := by
        simp only [CircleAvg.cInc, h0, sub_zero]
      rw [hc]
      simp only [ha, Blueprint.scaleFac]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.inv_rpow (by positivity), Real.mul_rpow hcr0.le (Real.exp_pos _).le, ← Real.exp_mul,
        Real.rpow_neg hcr0.le, mul_inv, ← Real.exp_neg]
      congr 2
      ring
    rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlin,
      ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ ω, ENNReal.ofReal ((originGap (Dm (h ω)) ρ)⁻¹) ^ m ∂P
      ≤ ∫⁻ ω, (a ω) ^ m * (b ω) ^ m ∂P := lintegral_mono hpt
    _ ≤ (∫⁻ ω, ((a ω) ^ m) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, ((b ω) ^ m) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
          ((ham.pow_const m).aemeasurable) ((hbm.pow_const m).aemeasurable)
    _ ≤ (ENNReal.ofReal (cr ^ (-(2 * m)) * Real.exp (v * (-(2 * m * ξ)) ^ 2 / 2))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (max C1 0)) ^ (1 / 2 : ℝ) := by
        have e1 : ∀ x : ℝ≥0∞, (x ^ m) ^ (2 : ℝ) = x ^ (2 * m) := fun x => by
          rw [← ENNReal.rpow_mul]; ring_nf
        simp_rw [e1]
        rw [ha_int]
        gcongr
        exact hb_int.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]

end LQGBallBdyDim

end
