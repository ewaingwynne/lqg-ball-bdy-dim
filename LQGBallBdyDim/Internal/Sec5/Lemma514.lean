import LQGBallBdyDim.Internal.Sec5.Lemma58
import LQGBallBdyDim.Internal.Sec5.WeylCompare

/-!
# Lemma 5.14: upper bound for `P[G_{z,n}(h + Xφ_{z,m}) | h]`

Gwynne, arXiv:1909.08588, Lemma 5.14 (`source/paper.txt` L2562-L2610), audit S3-08.

For `X` uniform on `[0, 1]` and independent of `h`, `P[G_{z,n}(h + Xφ_{z,m}) | h] = |{x ∈ [0,1] : h + xφ_{z,m} ∈ G_{z,n}}|`
(`Basic.lintegral_shift_eq`), and the explicit Lebesgue-measure-of-a-level-set argument (5.29)-(5.30) is
`volume_sublevel_le` of Lemma 2.5 (`Lemma25Det`).

* `lemma_5_14_core`: `|{x ∈ [0,1] : θ(x) ∈ [s, s + ε_n^β]}| ≤ ε_n^β / (ξ κ)` for any `κ > 0` with
  `κ ≤ D_f(∂B_{2ε_m}(z), ∂B_{3ε_m}(z))`;
* `lemma_5_14_det`: hypothesis "`E_{z,m}(h + f₀)` for some continuous `f₀` with `|f₀| ≤ L₀`" (no support clause,
  S3-08(b), no measurability issue S3-09: the statement is pointwise in the field; `L₀ = 1` for Lemma 5.14, `L₀ = 2`
  in Lemma 5.13): condition 4 for `h + f₀` gives `κ = e^{-2ξ L₀} A⁻¹ ε_m^{ξQ} e^{ξ h_{ε_m}(z)}`
  (S3-08(a): the printed constant misses one factor `e^{-ξ L₀}`);
* `lemma_5_14`: with Lemma 4.14 for `h + f₀ ∈ E^m(z)`: the bound `C ε_n^β ε_m^{-ξ(Q-α) - ξχ(m)}`, and
  `lemma_5_14_rate`: `≤ ε_m^{-ξ(Q-α) - r(m)} ε_n^β` with `r(m) → 0` depending only on `(γ, α, A, L₀)` (the paper's `o_m(1)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar} {μ : Measure DistC} {c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))}

/-- **(5.29)-(5.30)**: the level-set estimate. -/
theorem lemma_5_14_core {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : κ ≤ annulusGap (p.D f) z (2 * epsJ m) (3 * epsJ m)) (s β : ℝ) :
    volume (shiftSet f (phiZJ z m) 1 (Gzn p s β z n)) ≤
      ENNReal.ofReal (epsJ n ^ β / (xiGamma p.γ * κ)) := by
  have hεm := epsJ_pos m
  have hεn := epsJ_pos n
  have hnm : epsJ n ≤ epsJ m := epsJ_strictAnti.antitone hmn
  have hrρ : 2 * epsJ m < 3 * epsJ m := by linarith
  have hφ0 : ∀ w, 0 ≤ (testCont (phiZJ z m)) w := fun w => phiZJ_nonneg z m w
  have hφA : ∀ w, 2 * epsJ m ≤ ‖w - z‖ → ‖w - z‖ ≤ 3 * epsJ m → (testCont (phiZJ z m)) w = 1 :=
    fun w h1 h2 => phiZJ_eq_one h1 h2
  have hK₁ : ∀ u ∈ Metric.ball z (epsJ n), ‖u - z‖ ≤ 2 * epsJ m := fun u hu => by
    have := mem_ball_iff_norm.1 hu; linarith
  have hK₂ : ∀ w ∈ ({0} : Set ℂ), 3 * epsJ m ≤ ‖w - z‖ := fun w hw => by
    rw [mem_singleton_iff.1 hw, zero_sub, norm_neg]; linarith [three_epsJ_lt_quarter hm]
  have h₁ : (Metric.ball z (epsJ n)).Nonempty := ⟨z, mem_ball_self hεn⟩
  have h₂ : ({0} : Set ℂ).Nonempty := singleton_nonempty 0
  have hκ' : ∀ u v : ℂ, ‖u - z‖ = 2 * epsJ m → ‖v - z‖ = 3 * epsJ m → κ ≤ (p.D f).1 (u, v) :=
    fun u v hu hv => hκ.trans (annulusGap_le_dist _ hu hv)
  set η := epsJ n ^ β with hη
  have key := volume_sublevel_le (D := p.D f) (D' := fun g => p.D (addFun f g)) hW hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂
    hκ0 hκ' (s + η / 2) (η / 2)
  have hsub : shiftSet f (phiZJ z m) 1 (Gzn p s β z n) ⊆
      {x : ℝ | 0 ≤ x ∧ weylThetaR (fun g => p.D (addFun f g)) (testCont (phiZJ z m))
        (Metric.ball z (epsJ n)) {0} x ∈ Icc (s + η / 2 - η / 2) (s + η / 2 + η / 2)} := by
    intro x hx
    refine ⟨hx.1.1, ?_⟩
    have := hx.2
    simp only [Gzn, mem_ofPred_eq] at this
    rw [← thetaZ_eq_weylThetaR]
    show thetaZ p f z m n x ∈ _
    have e : thetaZ p f z m n x = distOB p (shiftBy f (phiZJ z m) x) z n := rfl
    rw [e]
    constructor <;> linarith [this.1, this.2]
  refine (measure_mono hsub).trans (key.trans ?_)
  refine le_of_eq ?_
  congr 1
  field_simp

/-- the lower bound `κ` for the annulus gap of `f` from condition 4 of `E_{z,m}(f + f₀)` -/
theorem annulusGap_ge_of_shift_cond4 {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {z : ℂ}
    {m : ℕ} (hA : 0 < p.A) {L₀ : ℝ} {g₀ : C(ℂ, ℝ)} (hg₀ : ∀ x, |g₀ x| ≤ L₀) (h4 : addFun f g₀ ∈ cond4 p z m)
    (hreg : CircReg f z (epsJ m)) :
    Real.exp (-(2 * xiGamma p.γ * L₀)) *
      (p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg f (epsJ m) z)) ≤
      annulusGap (p.D f) z (2 * epsJ m) (3 * epsJ m) := by
  have hεm := epsJ_pos m
  have h1 := le_annulusGap_of_cond4 h4
  obtain ⟨-, havg⟩ := circReg_addFun hreg g₀
  have hav : |Real.circleAverage g₀ z (epsJ m)| ≤ L₀ := abs_circleAverage_le hg₀ z _
  have hdist : ∀ u v, (p.D (addFun f g₀)).1 (u, v) ≤ Real.exp (xiGamma p.γ * L₀) * (p.D f).1 (u, v) :=
    fun u v => dist_shift_le_zero hW (fun w => (abs_le.1 (hg₀ w)).2) hξ.le u v
  have h2 := annulusGap_le_mul (Real.exp_pos (xiGamma p.γ * L₀)) hdist z (r := 2 * epsJ m) (ρ := 3 * epsJ m)
    (by linarith) (by linarith)
  have hc1 : 0 ≤ p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) := by positivity
  have h3 : Real.exp (xiGamma p.γ * (circleAvg f (epsJ m) z - L₀)) ≤
      Real.exp (xiGamma p.γ * circleAvg (addFun f g₀) (epsJ m) z) := by
    apply Real.exp_le_exp.2
    rw [havg]
    nlinarith [(abs_le.1 hav).1]
  have h4' : p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * (circleAvg f (epsJ m) z - L₀)) ≤
      annulusGap (p.D (addFun f g₀)) z (2 * epsJ m) (3 * epsJ m) :=
    le_trans (by gcongr) h1
  have h5 : Real.exp (-(xiGamma p.γ * L₀)) *
      annulusGap (p.D (addFun f g₀)) z (2 * epsJ m) (3 * epsJ m) ≤
      annulusGap (p.D f) z (2 * epsJ m) (3 * epsJ m) := by
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(xiGamma p.γ * L₀))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
    exact this
  refine le_trans ?_ h5
  have e : Real.exp (xiGamma p.γ * (circleAvg f (epsJ m) z - L₀)) =
      Real.exp (xiGamma p.γ * circleAvg f (epsJ m) z) * Real.exp (-(xiGamma p.γ * L₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(2 * xiGamma p.γ * L₀)) = Real.exp (-(xiGamma p.γ * L₀)) * Real.exp (-(xiGamma p.γ * L₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e] at h4'
  have := mul_le_mul_of_nonneg_left h4' (Real.exp_pos (-(xiGamma p.γ * L₀))).le
  calc Real.exp (-(2 * xiGamma p.γ * L₀)) *
      (p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg f (epsJ m) z))
      = Real.exp (-(xiGamma p.γ * L₀)) * (p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) *
        (Real.exp (xiGamma p.γ * circleAvg f (epsJ m) z) * Real.exp (-(xiGamma p.γ * L₀)))) := by
        rw [e2]; ring
    _ ≤ _ := this

/-- **Lemma 5.14, deterministic form** (hypothesis: condition 4 of `E_{z,m}(f + f₀)`). -/
theorem lemma_5_14_det {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hA : 0 < p.A) {L₀ : ℝ} {g₀ : C(ℂ, ℝ)}
    (hg₀ : ∀ x, |g₀ x| ≤ L₀) (h4 : addFun f g₀ ∈ cond4 p z m) (hreg : CircReg f z (epsJ m)) (s β : ℝ) :
    volume (shiftSet f (phiZJ z m) 1 (Gzn p s β z n)) ≤
      ENNReal.ofReal (epsJ n ^ β * (Real.exp (2 * xiGamma p.γ * L₀) * p.A *
        (epsJ m ^ (xiGamma p.γ * Q p.γ))⁻¹ * Real.exp (-(xiGamma p.γ * circleAvg f (epsJ m) z))) /
          xiGamma p.γ) := by
  have hεm := epsJ_pos m
  set κ := Real.exp (-(2 * xiGamma p.γ * L₀)) *
    (p.A⁻¹ * epsJ m ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg f (epsJ m) z)) with hκ
  have hκ0 : 0 < κ := by positivity
  have h := lemma_5_14_core hW hξ hz hm hmn hκ0 (annulusGap_ge_of_shift_cond4 hW hξ hA hg₀ h4 hreg) s β
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [hκ, Real.exp_neg, Real.exp_neg]
  field_simp

/-- the constant of Lemma 5.14 -/
def C514 (γ A L₀ : ℝ) : ℝ := Real.exp (3 * xiGamma γ * L₀) * A / xiGamma γ

theorem C514_pos {γ A L₀ : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) : 0 < C514 γ A L₀ := by
  have := DG.xiGamma_pos hγ0
  unfold C514; positivity

/-- **Lemma 5.14** with the explicit decay of Lemma 4.14: if `E^m(z)` occurs for `f + f₀` (`|f₀| ≤ L₀`) then
`P[G_{z,n}(h + Xφ_{z,m}) | h] ≤ C ε_n^β ε_m^{-ξ(Q-α) - ξχ(m)}`, `χ(m) → 0`, `C = e^{3ξ L₀} A / ξ`. -/
theorem lemma_5_14 {γ α A L₀ : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) :
    ∃ χ : ℕ → ℝ, (∀ j, 0 < χ j) ∧ Tendsto χ atTop (𝓝 0) ∧
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → ∀ (μ : Measure DistC)
        (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) (f : DistC), WeylScalingAt p f → ∀ {z : ℂ},
        1 / 4 < ‖z‖ → ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {g₀ : C(ℂ, ℝ)}, (∀ x, |g₀ x| ≤ L₀) →
        addFun f g₀ ∈ En p μ c7 m z → CircReg f z (epsJ m) → ∀ s β : ℝ,
        volume (shiftSet f (phiZJ z m) 1 (Gzn p s β z n)) ≤
          ENNReal.ofReal (C514 γ A L₀ * epsJ n ^ β *
            epsJ m ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ m)) := by
  obtain ⟨χ, hχ0, hχ1, hχ, -⟩ := ae_lemma_4_14 A α hA
  refine ⟨χ, hχ0, hχ1, fun p hγ hα hA' μ c7 f hW z hz m n hm hmn g₀ hg₀ hE hreg s β => ?_⟩
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hξp : 0 < xiGamma p.γ := by rw [hγ]; exact hξ
  have hεm := epsJ_pos m
  have h4 : addFun f g₀ ∈ cond4 p z m := Ezj_cond4 (mem_Ezj_of_En hE hm le_rfl)
  have h := lemma_5_14_det hW hξp hz hm hmn (by rw [hA']; exact hA) hg₀ h4 hreg s β
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨-, havg⟩ := circReg_addFun hreg g₀
  have hav : |Real.circleAverage g₀ z (epsJ m)| ≤ L₀ := abs_circleAverage_le hg₀ z _
  have hc := (hχ p hA' hα μ c7 m z (addFun f g₀) hE m le_rfl).1
  have hlow : (α - χ m) * Real.log (epsJ m)⁻¹ - L₀ ≤ circleAvg f (epsJ m) z := by
    rw [havg] at hc
    linarith [(abs_le.1 hav).2]
  rw [hγ, hA']
  have hL : Real.log (epsJ m)⁻¹ = Lscale m := by rw [Lscale, one_div]
  rw [hL] at hlow
  have e1 : Real.exp (-(xiGamma γ * circleAvg f (epsJ m) z)) ≤
      Real.exp (xiGamma γ * L₀) * epsJ m ^ (xiGamma γ * (α - χ m)) := by
    rw [epsJ_rpow, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hlow hξ.le]
  have e2 : (epsJ m ^ (xiGamma γ * Q γ))⁻¹ = epsJ m ^ (-(xiGamma γ * Q γ)) := by
    rw [Real.rpow_neg hεm.le]
  have e3 : epsJ m ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ m) =
      epsJ m ^ (-(xiGamma γ * Q γ)) * epsJ m ^ (xiGamma γ * (α - χ m)) := by
    rw [← Real.rpow_add hεm]; congr 1; ring
  have hη := epsJ_rpow_pos β n
  have hpos : 0 < epsJ m ^ (-(xiGamma γ * Q γ)) := Real.rpow_pos_of_pos hεm _
  calc epsJ n ^ β * (Real.exp (2 * xiGamma γ * L₀) * A * (epsJ m ^ (xiGamma γ * Q γ))⁻¹ *
        Real.exp (-(xiGamma γ * circleAvg f (epsJ m) z))) / xiGamma γ
      ≤ epsJ n ^ β * (Real.exp (2 * xiGamma γ * L₀) * A * epsJ m ^ (-(xiGamma γ * Q γ)) *
        (Real.exp (xiGamma γ * L₀) * epsJ m ^ (xiGamma γ * (α - χ m)))) / xiGamma γ := by
        rw [e2]; gcongr
    _ = C514 γ A L₀ * epsJ n ^ β * epsJ m ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ m) := by
        rw [e3, C514, show 3 * xiGamma γ * L₀ = 2 * xiGamma γ * L₀ + xiGamma γ * L₀ by ring, Real.exp_add]
        field_simp

/-- **Lemma 5.14 in the form of the paper**: `P[G_{z,n}(h + Xφ_{z,m}) | h] ≤ ε_m^{-ξ(Q-α) - o_m(1)} ε_n^β`,
with a rate `r(m) → 0` depending only on `(γ, α, A, L₀)` (not on `s`, `K`, `n`, `z`, `β`). -/
theorem lemma_5_14_rate {γ α A L₀ : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → ∀ (μ : Measure DistC)
        (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) (f : DistC), WeylScalingAt p f → ∀ {z : ℂ},
        1 / 4 < ‖z‖ → ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {g₀ : C(ℂ, ℝ)}, (∀ x, |g₀ x| ≤ L₀) →
        addFun f g₀ ∈ En p μ c7 m z → CircReg f z (epsJ m) → ∀ s β : ℝ,
        volume (shiftSet f (phiZJ z m) 1 (Gzn p s β z n)) ≤
          ENNReal.ofReal (epsJ m ^ (-(xiGamma γ * (Q γ - α)) - r m) * epsJ n ^ β) := by
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := lemma_5_14 (α := α) (L₀ := L₀) hγ0 hA
  have hC := C514_pos (A := A) (L₀ := L₀) hγ0 hA
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  refine ⟨fun m => xiGamma γ * χ m + Real.log (C514 γ A L₀) / Lscale m, ?_, ?_⟩
  · have h1 := (hχ1.const_mul (xiGamma γ)).add (isLittleL_const (Real.log (C514 γ A L₀))).tendsto_div
    simpa using h1
  · intro p hγ hα hA' μ c7 f hW z hz m n hm hmn g₀ hg₀ hE hreg s β
    refine (hχ p hγ hα hA' μ c7 f hW hz hm hmn hg₀ hE hreg s β).trans (le_of_eq ?_)
    congr 1
    have hL := Lscale_pos m
    have : epsJ m ^ (-(xiGamma γ * (Q γ - α)) - (xiGamma γ * χ m + Real.log (C514 γ A L₀) / Lscale m)) =
        epsJ m ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ m) * C514 γ A L₀ := by
      have h2 : epsJ m ^ (-(Real.log (C514 γ A L₀) / Lscale m)) = C514 γ A L₀ := by
        rw [epsJ_rpow, neg_neg, div_mul_cancel₀ _ hL.ne']
        exact Real.exp_log hC
      rw [show -(xiGamma γ * (Q γ - α)) - (xiGamma γ * χ m + Real.log (C514 γ A L₀) / Lscale m) =
        (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ m) + (-(Real.log (C514 γ A L₀) / Lscale m)) by ring,
        Real.rpow_add (epsJ_pos m), h2]
    rw [this]; ring

end LQGBallBdyDim
