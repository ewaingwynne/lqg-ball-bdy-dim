import LQGBallBdyDim.Internal.Sec2.OnePointEvent
import LQGBallBdyDim.Internal.Foundations.BallBdy
import LQGBallBdyDim.Internal.Foundations.Params
import LQGMetricKPZ.Internal.Sec2.Lem27
import LQGMetric.Field.CircleAvgKolm

/-!
# Lemma 2.3, lower tail (2.4)

Gwynne, arXiv:1909.08588, Lemma 2.3 for `α < 0` (paper.txt:L544-L556, L610-L612; S1-14, S1-16, S1-17, S1-42).

* Gaussian tools: `gaussian_lower_tail` (Chernoff), `circleAvg_lower_tail` (lower tail of the circle average
  `h_s(z)` of a normalized whole-plane GFF, `‖z‖ ≤ R`, split into the Brownian increment
  `h_s(z) - h_1(z)` of variance `|log s|` and `h_1(z) - h_1(0)` of variance `≤ 2R`).
* `setDistIn_le_ofReal_supDistBall`: the annulus distance is below `S_ε(z)` for a length metric.
* `lower_tail_decomp`: the probabilistic decomposition (Prop 3.1 via KPZ `lem27`, plus the Gaussian tail).
* `lemma_2_3_lower`: `P[S_ε(z) ≤ c ε^{ξ(Q-α)}] ≤ ε^{α²/2 - η}` for `ε < ε₀(η)`, `z ∈ K`.
The real-analytic parameter bookkeeping is split off (`alg_quadratic`, `hx_lemma`, `lower_params`,
`lower_real_bounds`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace LQGBallBdyDim

/-- Chernoff bound for the lower tail of a centred Gaussian with variance at most `V`. -/
theorem gaussian_lower_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) {V : ℝ} (hV : 0 < V)
    (hvV : (v : ℝ) ≤ V) {u : ℝ} (hu : 0 ≤ u) :
    P {ω | X ω ≤ -u} ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / (2 * V))) := by
  have hint : Integrable (fun ω => Real.exp ((-u / V) * X ω)) P := by
    have := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-u / V))
    rw [← hX.map_eq] at this
    exact (integrable_map_measure this.aestronglyMeasurable hX.aemeasurable).1 this
  have h1 := measure_le_le_exp_mul_mgf (μ := P) (X := X) (-u) (t := -u / V)
    (by have : 0 ≤ u / V := by positivity
        linarith [neg_div V u]) hint
  rw [mgf_gaussianReal hX] at h1
  have h2 : Real.exp (-(-u / V) * -u + (0 * (-u / V) + (v : ℝ) * (-u / V) ^ 2 / 2)) ≤
      Real.exp (-(u ^ 2) / (2 * V)) := by
    apply Real.exp_le_exp.2
    have : (v : ℝ) * (-u / V) ^ 2 / 2 ≤ V * (-u / V) ^ 2 / 2 := by
      gcongr
    have e : -(-u / V) * -u + (0 * (-u / V) + V * (-u / V) ^ 2 / 2) = -(u ^ 2) / (2 * V) := by
      field_simp; ring
    have e2 : -(-u / V) * -u + (0 * (-u / V) + (v : ℝ) * (-u / V) ^ 2 / 2) ≤
        -(-u / V) * -u + (0 * (-u / V) + V * (-u / V) ^ 2 / 2) := by linarith
    linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h1.trans (by rw [← Real.exp_add] at *; exact h2))


theorem hasLaw_cInc {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) :
    HasLaw (CircleAvg.cInc h r z s w) (gaussianReal 0 (CircleAvg.incCov z r w s z r w s).toNNReal) P :=
  ⟨(CircleAvg.measurable_cInc hh r z s w).aemeasurable, (CircleAvg.map_cInc hh hr hs z w).1⟩

/-- Lower tail of the circle average `h_s(z)` of a normalized whole-plane GFF, for `‖z‖ ≤ R`,
`0 < s < 1`: `P[h_s(z) ≤ -(w + M)] ≤ exp(-w²/(2 |log s|)) + exp(-M²/(2(2R+1)))` for `w, M ≥ 0`. -/
theorem circleAvg_lower_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {w M : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M) :
    P {ω | circleAvg (h ω) s z ≤ -(w + M)} ≤
      ENNReal.ofReal (Real.exp (-(w ^ 2) / (2 * |Real.log s|))) +
        ENNReal.ofReal (Real.exp (-(M ^ 2) / (2 * (2 * R + 1)))) := by
  have hlog : 0 < |Real.log s| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hs0 hs1.ne)
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  -- A = h_s(z) - h_1(z), B = h_1(z) - h_1(0)
  have hA := hasLaw_cInc hh.1 hs0 one_pos z z
  have hB := hasLaw_cInc hh.1 one_pos one_pos z 0
  have hvA : ((CircleAvg.incCov z s z 1 z s z 1).toNNReal : ℝ) = |Real.log s| := by
    rw [Real.coe_toNNReal _ ?_]
    · rw [← (CircleAvg.map_cInc hh.1 hs0 one_pos z z).2]; exact CircleAvg.variance_cInc_one hh.1 hs0 z
    · rw [← (CircleAvg.map_cInc hh.1 hs0 one_pos z z).2]; exact variance_nonneg _ _
  have hvB : ((CircleAvg.incCov z 1 0 1 z 1 0 1).toNNReal : ℝ) ≤ 2 * R + 1 := by
    have := CircleAvg.incCov_self_le (r := 1) (s := 1) one_pos one_pos z 0
    simp only [sub_self, abs_zero, zero_add, sub_zero, min_self, div_one] at this
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    nlinarith [norm_nonneg z]
  have tA := gaussian_lower_tail hA hlog (le_of_eq hvA) hw
  have tB := gaussian_lower_tail hB (by positivity : 0 < 2 * R + 1) hvB hM
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add tA tB))
  filter_upwards [hh.2] with ω h0 hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon
  have e : circleAvg (h ω) s z = CircleAvg.cInc h s z 1 z ω + CircleAvg.cInc h 1 z 1 0 ω + circleAvg (h ω) 1 0 := by
    simp only [CircleAvg.cInc]; ring
  rw [e, h0] at hω
  linarith [hcon.1, hcon.2]

/-- Deterministic: for a length metric, the annulus distance is below `S_ε(z)`. -/
theorem setDistIn_le_ofReal_supDistBall (D : ContMetric) (hD : D.IsLength) (z : ℂ) {s ε : ℝ}
    (hs : 0 < s) (hε : 3 / 2 * s < ε) :
    DFGPS.setDistIn D (closedBall z (3 / 4 * s)) (sphere z (3 / 2 * s)) (ball z (2 * s)) ≤
      ENNReal.ofReal (supDistBall D z ε) := by
  have hA : closedBall z (3 / 4 * s) ⊆ ball z (3 / 2 * s) :=
    closedBall_subset_ball (by linarith)
  have hsub : ∀ w : ℂ, ‖w - z‖ ≤ 3 / 2 * s → w ∈ ball z (2 * s) := by
    intro w hw
    rw [mem_ball_iff_norm]; linarith
  refine (DFGPS.L321.setDistIn_le_setDist D hD hA hsub).trans ?_
  set v : ℂ := z + ((3 / 2 * s : ℝ) : ℂ) with hv
  have hvs : v ∈ sphere z (3 / 2 * s) := by
    rw [mem_sphere_iff_norm, hv, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hvb : v ∈ ball z ε := by
    rw [mem_ball_iff_norm, hv, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact hε
  have hz : z ∈ closedBall z (3 / 4 * s) := mem_closedBall_self (by positivity)
  rw [setDist_eq_iInf_ofReal]
  exact (iInf₂_le z hz |>.trans (iInf₂_le v hvs)).trans
    (ENNReal.ofReal_le_ofReal (le_supDistBall D (mem_ball_self (by linarith)) hvb))


theorem lower_tail_decomp {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {p : ℝ} (hp : 0 < p) :
    ∃ C A₀ : ℝ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ {R : ℝ} {z : ℂ}, ‖z‖ ≤ R →
      ∀ {ε : ℝ}, 0 < ε → ε < 2 → ∀ {A : ℝ}, A₀ < A → 0 < A → ∀ {T w M : ℝ}, 0 ≤ w → 0 ≤ M →
      (∀ x : ℝ, A⁻¹ * ((ε / 2) ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * x)) ≤ T →
        x ≤ -(w + M)) →
      P {ω | supDistBall (Dm (h ω)) z ε ≤ T} ≤
        ENNReal.ofReal (C * A ^ (-p)) + ENNReal.ofReal (Real.exp (-(w ^ 2) / (2 * |Real.log (ε / 2)|))) +
          ENNReal.ofReal (Real.exp (-(M ^ 2) / (2 * (2 * R + 1)))) := by
  obtain ⟨C, A₀, H0⟩ := LQGMetricKPZ.Internal.lem27 hγ0 hγ2 hD hp
  refine ⟨C, A₀, fun {Ω} _ P _ h hh R z hz ε hε hε2 A hA hA0 T w M hw hM hx => ?_⟩
  have hgp : IsGFFPlusCont h P := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh.1
  obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hh.1
  set s := ε / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [hs]; linarith
  have h1 := H0 A hA P h hh hH s hs0 z
  have h2 := circleAvg_lower_tail hh hz hs0 hs1 hw hM
  have hsub : {ω | supDistBall (Dm (h ω)) z ε ≤ T} ≤ᵐ[P]
      ({ω | ¬ (ENNReal.ofReal (A⁻¹ * (s ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * H s z ω))) ≤
            DFGPS.setDistIn (Dm (h ω)) (closedBall z (3 / 4 * s)) (sphere z (3 / 2 * s))
              (ball z (2 * s)))} ∪
        {ω | circleAvg (h ω) s z ≤ -(w + M)}) := by
    filter_upwards [hD.length P h hgp, hH.ae_eq s hs0 z] with ω hlen hae hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    obtain ⟨hgood, hnot⟩ := hcon
    have hS : ENNReal.ofReal (A⁻¹ * (s ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * H s z ω))) ≤
        ENNReal.ofReal (supDistBall (Dm (h ω)) z ε) :=
      hgood.trans (setDistIn_le_ofReal_supDistBall _ hlen z hs0 (by rw [hs]; linarith))
    have hpos : 0 ≤ supDistBall (Dm (h ω)) z ε := supDistBall_nonneg _ hε
    have hS' := (ENNReal.ofReal_le_ofReal_iff hpos).1 hS
    have := hx (H s z ω) (hS'.trans hω)
    apply hnot
    rw [← hae]; exact this
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  have h3 : P {ω | circleAvg (h ω) s z ≤ -(w + M)} ≤ _ := h2
  have h4 : P {ω | ¬ (ENNReal.ofReal (A⁻¹ * (s ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * H s z ω))) ≤
            DFGPS.setDistIn (Dm (h ω)) (closedBall z (3 / 4 * s)) (sphere z (3 / 2 * s))
              (ball z (2 * s)))} ≤ ENNReal.ofReal (C * A ^ (-p)) := h1
  calc _ ≤ ENNReal.ofReal (C * A ^ (-p)) + (ENNReal.ofReal (Real.exp (-(w ^ 2) / (2 * |Real.log s|))) +
        ENNReal.ofReal (Real.exp (-(M ^ 2) / (2 * (2 * R + 1))))) := add_le_add h4 h3
    _ = _ := by rw [add_assoc]



theorem alg_quadratic {b δ c₁ lam : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hlam : 0 ≤ lam) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → 0 ≤ b * L - c₁ ∧
      (b ^ 2 / 2 - δ) * L ≤ (b * L - c₁) ^ 2 / (2 * (L + lam)) := by
  set B := 2 * b * |c₁| + b ^ 2 * lam with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 + |c₁| / b + B / (2 * δ), by positivity, fun L hL => ?_⟩
  have h1 : 0 ≤ |c₁| / b := by positivity
  have h2 : 0 ≤ B / (2 * δ) := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hbL : |c₁| ≤ b * L := by
    have : |c₁| / b ≤ L := by linarith
    rwa [div_le_iff₀ hb, mul_comm] at this
  have hBL : B ≤ 2 * δ * L := by
    have : B / (2 * δ) ≤ L := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  refine ⟨by linarith [le_abs_self c₁], ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hc : 2 * b * c₁ ≤ 2 * b * |c₁| := by
    have := le_abs_self c₁
    nlinarith
  have hl : (b ^ 2 - 2 * δ) * lam ≤ b ^ 2 * lam := by nlinarith
  nlinarith [sq_nonneg c₁, mul_nonneg hL0.le (sub_nonneg.2 hBL)]


theorem hx_lemma {ξ Q α c κ ε : ℝ} (hξ : 0 < ξ) (hc : 0 < c) (hε : 0 < ε) (x : ℝ)
    (h : (Real.exp (κ * (-Real.log ε)))⁻¹ * ((ε / 2) ^ (ξ * Q) * Real.exp (ξ * x)) ≤
      c * ε ^ (ξ * (Q - α))) :
    x ≤ -(((-α - (κ / ξ + κ)) * (-Real.log ε) - Real.log (c * 2 ^ (ξ * Q)) / ξ) +
      κ * (-Real.log ε)) := by
  have hpos : 0 < (Real.exp (κ * (-Real.log ε)))⁻¹ * ((ε / 2) ^ (ξ * Q) * Real.exp (ξ * x)) := by
    positivity
  have hl := Real.log_le_log hpos h
  have l1 : Real.log ((Real.exp (κ * (-Real.log ε)))⁻¹ * ((ε / 2) ^ (ξ * Q) * Real.exp (ξ * x))) =
      -(κ * (-Real.log ε)) + (ξ * Q * (Real.log ε - Real.log 2) + ξ * x) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_exp, Real.log_exp, Real.log_rpow (by positivity),
      Real.log_div hε.ne' (by norm_num)]
  have l2 : Real.log (c * ε ^ (ξ * (Q - α))) = Real.log c + ξ * (Q - α) * Real.log ε := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow hε]
  rw [l1, l2] at hl
  have h2 : (ξ * x) ≤ Real.log c + ξ * Q * Real.log 2 - ξ * α * Real.log ε - κ * Real.log ε := by
    nlinarith
  have h3 : x ≤ (Real.log c + ξ * Q * Real.log 2) / ξ - α * Real.log ε - κ / ξ * Real.log ε := by
    have : x * ξ ≤ Real.log c + ξ * Q * Real.log 2 - ξ * α * Real.log ε - κ * Real.log ε := by linarith
    have e : (Real.log c + ξ * Q * Real.log 2) / ξ - α * Real.log ε - κ / ξ * Real.log ε =
        (Real.log c + ξ * Q * Real.log 2 - ξ * α * Real.log ε - κ * Real.log ε) / ξ := by
      field_simp
    rw [e, le_div_iff₀ hξ]; exact this
  have e2 : Real.log (c * 2 ^ (ξ * Q)) = Real.log c + ξ * Q * Real.log 2 := by
    rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow (by norm_num)]
  rw [e2]
  have e3 : -(((-α - (κ / ξ + κ)) * (-Real.log ε) - (Real.log c + ξ * Q * Real.log 2) / ξ) +
      κ * (-Real.log ε)) = (Real.log c + ξ * Q * Real.log 2) / ξ - α * Real.log ε - κ / ξ * Real.log ε := by
    ring
  rw [e3]; exact h3


theorem lower_real_bounds {a η κ p b c₁ C' A₀ R : ℝ} (hη : 0 < η) (hκ : 0 < κ) (hb : 0 < b)
    (hκp : a ^ 2 / 2 ≤ κ * p) (hb2 : a ^ 2 / 2 - η / 3 ≤ b ^ 2 / 2) (hC' : 0 ≤ C') (hR : 0 ≤ R) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ Real.log 4 ≤ L₁ ∧ ∀ L : ℝ, L₁ < L →
      A₀ < Real.exp (κ * L) ∧ 0 ≤ b * L - c₁ ∧
      C' * Real.exp (-(κ * p * L)) ≤ Real.exp (-(a ^ 2 / 2 - η) * L) / 3 ∧
      Real.exp (-((b * L - c₁) ^ 2) / (2 * (L + Real.log 2))) ≤ Real.exp (-(a ^ 2 / 2 - η) * L) / 3 ∧
      Real.exp (-((κ * L) ^ 2) / (2 * (2 * R + 1))) ≤ Real.exp (-(a ^ 2 / 2 - η) * L) / 3 := by
  obtain ⟨L₀, hL₀, hL₀'⟩ := alg_quadratic (b := b) (δ := η / 3) (c₁ := c₁) (lam := Real.log 2) hb
    (by positivity) (Real.log_nonneg (by norm_num))
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨L₀ + |A₀| / κ + 3 * C' / η + 9 / η + a ^ 2 * (2 * R + 1) / κ ^ 2 + 3 / η + Real.log 4,
    by positivity, ?_, fun L hL => ?_⟩
  · have : 0 ≤ L₀ + |A₀| / κ + 3 * C' / η + 9 / η + a ^ 2 * (2 * R + 1) / κ ^ 2 + 3 / η := by positivity
    linarith
  have hx1 : 0 ≤ |A₀| / κ := by positivity
  have hx2 : 0 ≤ 3 * C' / η := by positivity
  have hx3 : 0 ≤ 9 / η := by positivity
  have hx4 : 0 ≤ a ^ 2 * (2 * R + 1) / κ ^ 2 := by positivity
  have hx5 : 0 ≤ 3 / η := by positivity
  have hLL₀ : L₀ ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have e3 : ∀ y : ℝ, Real.exp (-(a ^ 2 / 2 - η) * L - y) = Real.exp (-(a ^ 2 / 2 - η) * L) * Real.exp (-y) :=
    fun y => by rw [← Real.exp_add]; congr 1
  have hsplit : ∀ y : ℝ, 3 ≤ y → Real.exp (-y) ≤ 1 / 3 := fun y hy => by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp y])
  have hEpos : 0 < Real.exp (-(a ^ 2 / 2 - η) * L) := Real.exp_pos _
  refine ⟨?_, (hL₀' L hLL₀).1, ?_, ?_, ?_⟩
  · have h1 : |A₀| ≤ κ * L := by
      have : |A₀| / κ ≤ L := by linarith
      rw [div_le_iff₀ hκ] at this; linarith
    linarith [Real.add_one_le_exp (κ * L), le_abs_self A₀]
  · have h3 : 3 * C' ≤ η * L := by
      have : 3 * C' / η ≤ L := by linarith
      rw [div_le_iff₀ hη] at this; linarith
    have h3' : 3 * C' ≤ Real.exp (η * L) := by linarith [Real.add_one_le_exp (η * L)]
    have h2 : C' * Real.exp (-(κ * p * L)) ≤ C' * Real.exp (-(a ^ 2 / 2 * L)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'
      have : a ^ 2 / 2 * L ≤ κ * p * L := mul_le_mul_of_nonneg_right hκp hL0.le
      linarith
    have h4 : Real.exp (-(a ^ 2 / 2 - η) * L) = Real.exp (-(a ^ 2 / 2 * L)) * Real.exp (η * L) := by
      rw [← Real.exp_add]; congr 1; ring
    refine h2.trans ?_
    rw [h4]
    have := mul_le_mul_of_nonneg_left h3' (Real.exp_pos (-(a ^ 2 / 2 * L))).le
    nlinarith [Real.exp_pos (-(a ^ 2 / 2 * L))]
  · have hw1 := (hL₀' L hLL₀).2
    have h1 : -((b * L - c₁) ^ 2) / (2 * (L + Real.log 2)) ≤ -(b ^ 2 / 2 - η / 3) * L := by
      rw [neg_div, neg_mul, neg_le_neg_iff]
      exact hw1
    have h2 : -(b ^ 2 / 2 - η / 3) * L ≤ -(a ^ 2 / 2 - η) * L - η / 3 * L := by
      nlinarith
    calc Real.exp (-((b * L - c₁) ^ 2) / (2 * (L + Real.log 2)))
        ≤ Real.exp (-(a ^ 2 / 2 - η) * L - η / 3 * L) := Real.exp_le_exp.2 (h1.trans h2)
      _ = Real.exp (-(a ^ 2 / 2 - η) * L) * Real.exp (-(η / 3 * L)) := e3 _
      _ ≤ Real.exp (-(a ^ 2 / 2 - η) * L) * (1 / 3) := mul_le_mul_of_nonneg_left (hsplit _ (by
          have : 9 ≤ η * L := by
            have := (div_le_iff₀ hη).1 (show 9 / η ≤ L by linarith); linarith
          nlinarith)) hEpos.le
      _ = _ := by ring
  · have h1 : -((κ * L) ^ 2) / (2 * (2 * R + 1)) ≤ -(a ^ 2 / 2 * L) := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have : a ^ 2 * (2 * R + 1) ≤ κ ^ 2 * L := by
        have := (div_le_iff₀ (by positivity)).1 (show a ^ 2 * (2 * R + 1) / κ ^ 2 ≤ L by linarith)
        linarith
      nlinarith
    have h2 : -(a ^ 2 / 2 * L) = -(a ^ 2 / 2 - η) * L - η * L := by ring
    calc Real.exp (-((κ * L) ^ 2) / (2 * (2 * R + 1)))
        ≤ Real.exp (-(a ^ 2 / 2 - η) * L - η * L) := Real.exp_le_exp.2 (h1.trans h2.le)
      _ = Real.exp (-(a ^ 2 / 2 - η) * L) * Real.exp (-(η * L)) := e3 _
      _ ≤ Real.exp (-(a ^ 2 / 2 - η) * L) * (1 / 3) := mul_le_mul_of_nonneg_left (hsplit _ (by
          have := (div_le_iff₀ hη).1 (show 3 / η ≤ L by linarith); linarith)) hEpos.le
      _ = _ := by ring

theorem lower_params {a η ξ : ℝ} (ha : 0 < a) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ κ p b : ℝ, 0 < κ ∧ 0 < p ∧ 0 < b ∧ κ / ξ + κ = a - b ∧ a ^ 2 / 2 ≤ κ * p ∧
      a ^ 2 / 2 - η / 3 ≤ b ^ 2 / 2 := by
  set κ' := min (a / 2) (η / (3 * a)) with hκ'
  have hκ'0 : 0 < κ' := lt_min (by positivity) (by positivity)
  set κ := κ' / (1 / ξ + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκκ' : κ / ξ + κ = κ' := by rw [hκ]; field_simp
  refine ⟨κ, a ^ 2 / (2 * κ) + 1, a - κ', hκ0, by positivity, ?_, by rw [hκκ']; ring, ?_, ?_⟩
  · have : κ' ≤ a / 2 := min_le_left _ _
    linarith
  · have : κ * (a ^ 2 / (2 * κ)) = a ^ 2 / 2 := by field_simp
    nlinarith
  · have : κ' ≤ η / (3 * a) := min_le_right _ _
    have h1 : a * κ' ≤ η / 3 := by
      rw [le_div_iff₀ (by positivity)] at this; nlinarith
    nlinarith [sq_nonneg κ']

/-- **Lemma 2.3, lower tail (2.4)** (paper.txt:L544-L556, L610-L612; S1-14, S1-16, S1-42).  For `α < 0`,
a constant `c > 0`, a compact `K` and every `η > 0` there is `ε₀ ≤ 1/4` such that for every probability space
carrying a normalized whole-plane GFF, `ε ∈ (0, ε₀)` and `z ∈ K`:
`P[S_ε(z) ≤ c ε^{ξ(Q-α)}] ≤ ε^{α²/2 - η}`.  Proof (a route different from the paper's negative moments, same
exponent): `S_ε(z) ≥ D_h(B̄_{3ε/8}(z), ∂B_{3ε/4}(z); B_ε(z))` (a length-space fact, `setDistIn_le_ofReal_supDistBall`),
DFGPS Prop 3.1 in the form of KPZ `lem27` (polynomial tail `A^{-p}` for the annulus distance normalised by
`s^{ξQ} e^{ξ h_s(z)}` at `s = ε/2`), `A = ε^{-κ}`, and the Gaussian lower tail of `h_{ε/2}(z)`
(variance `log(2/ε) + O(1)` for `z ∈ K`, split `h_s(z) = (h_s(z)-h_1(z)) + (h_1(z)-h_1(0))`). -/
theorem lemma_2_3_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {K : Set ℂ} (hK : IsCompact K) {α : ℝ} (hα : α < 0)
    {c : ℝ} (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC), IsNormalizedWPGFF h P →
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
        P {ω | supDistBall (Dm (h ω)) z ε ≤ c * ε ^ (xiGamma γ * (Q γ - α))} ≤
          ENNReal.ofReal (ε ^ (α ^ 2 / 2 - η)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hzR : ∀ z ∈ K, ‖z‖ ≤ max R₀ 0 := fun z hz => by
    have := hR₀ hz
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨κ, p, b, hκ0, hp0, hb0, hκb, hκp, hb2⟩ :=
    lower_params (a := -α) (η := η) (ξ := xiGamma γ) (by linarith) hη hξ
  obtain ⟨C, A₀, hdec⟩ := lower_tail_decomp hγ0 hγ2 hD hp0
  obtain ⟨L₁, hL₁0, hL₁4, hL₁⟩ := lower_real_bounds (a := -α) (η := η) (κ := κ) (p := p) (b := b)
    (c₁ := Real.log (c * 2 ^ (xiGamma γ * Q γ)) / xiGamma γ) (C' := max C 0) (A₀ := A₀)
    (R := max R₀ 0) hη hκ0 hb0 hκp hb2 (le_max_right _ _) (le_max_right _ _)
  refine ⟨Real.exp (-L₁), Real.exp_pos _, ?_, fun {Ω} _ P _ h hh ε hε hεlt z hz => ?_⟩
  · calc Real.exp (-L₁) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hLgt : L₁ < -Real.log ε := by
    have : Real.log ε < -L₁ := (Real.log_lt_iff_lt_exp hε).2 hεlt
    linarith
  have hL0 : 0 < -Real.log ε := hL₁0.trans hLgt
  have hε1 : ε < 1 := by
    have : Real.log ε < 0 := by linarith
    exact (Real.log_neg_iff hε).1 this
  obtain ⟨hAA₀, hw0, T1, T2, T3⟩ := hL₁ _ hLgt
  have hxL : ∀ x : ℝ, (Real.exp (κ * -Real.log ε))⁻¹ * ((ε / 2) ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * x)) ≤
      c * ε ^ (xiGamma γ * (Q γ - α)) → x ≤ -((b * -Real.log ε - Real.log (c * 2 ^ (xiGamma γ * Q γ)) / xiGamma γ) + κ * -Real.log ε) := by
    intro x hxx
    have := hx_lemma (ξ := xiGamma γ) (Q := Q γ) (α := α) (c := c) (κ := κ) hξ hc hε x hxx
    have e : (-α - (κ / xiGamma γ + κ)) = b := by linarith
    rwa [e] at this
  have hbound := hdec P h hh (hzR z hz) hε (by linarith) hAA₀ (Real.exp_pos _) hw0
    (by positivity) hxL
  have hEeq : ε ^ (α ^ 2 / 2 - η) = Real.exp (-((-α) ^ 2 / 2 - η) * -Real.log ε) := by
    rw [Real.rpow_def_of_pos hε]
    congr 1
    ring
  have hlogeps : |Real.log (ε / 2)| = -Real.log ε + Real.log 2 := by
    rw [Real.log_div hε.ne' (by norm_num), abs_of_nonpos]
    · ring
    · have : Real.log ε < 0 := by linarith
      linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hT1 : C * Real.exp (κ * -Real.log ε) ^ (-p) ≤ max C 0 * Real.exp (-(κ * p * -Real.log ε)) := by
    have h1 : Real.exp (κ * -Real.log ε) ^ (-p) = Real.exp (-(κ * p * -Real.log ε)) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  rw [hEeq]
  rw [hlogeps] at hbound
  refine hbound.trans ?_
  calc _ ≤ ENNReal.ofReal (Real.exp (-((-α) ^ 2 / 2 - η) * -Real.log ε) / 3) +
        ENNReal.ofReal (Real.exp (-((-α) ^ 2 / 2 - η) * -Real.log ε) / 3) +
        ENNReal.ofReal (Real.exp (-((-α) ^ 2 / 2 - η) * -Real.log ε) / 3) := by
        gcongr
        exact hT1.trans T1
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end LQGBallBdyDim

end
