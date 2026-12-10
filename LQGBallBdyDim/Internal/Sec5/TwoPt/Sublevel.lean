import LQGBallBdyDim.Internal.Sec5.Lemma514
import LQGBallBdyDim.Internal.Sec2.Lemma25Det

/-!
# §5.2: the level-set estimate of Lemma 5.14 with an extra fixed offset

Gwynne, arXiv:1909.08588, proof of Lemma 5.13 (`source/paper.txt` L2700-L2745), audit S3-11, S3-12.

`volume_sublevel_off` is `volume_sublevel_le` for the family `x ↦ D_{f + (a₀ + xφ)}` where `a₀` is a fixed continuous
offset vanishing on the closed round annulus `{r ≤ |· - c| ≤ ρ}`.  Only Weyl scaling at the base field `f` is used (the
two-bump field `f + a₀ + xφ` is never treated as a base field), and the boundary-gap hypothesis is on `D_f`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.MetricGeometry Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

section Off

variable {D : ContMetric} {D' : C(ℂ, ℝ) → ContMetric} {ξ : ℝ}
  (hweyl : ∀ (f : C(ℂ, ℝ)) (z w : ℂ),
    weylScale ξ f D z w = ENNReal.ofReal ((D' f).1 (z, w)))
  {c : ℂ} {r ρ : ℝ} {φ a₀ : C(ℂ, ℝ)} {K₁ K₂ : Set ℂ}

/-- `θ(x) = D_{f + a₀ + xφ}(K₁, K₂)` -/
def thetaOff (D' : C(ℂ, ℝ) → ContMetric) (a₀ φ : C(ℂ, ℝ)) (K₁ K₂ : Set ℂ) (x : ℝ) : ℝ :=
  (Blueprint.setDist (D' (a₀ + x • φ)) K₁ K₂).toReal

include hweyl in
theorem thetaOff_enn_eq (x : ℝ) :
    Blueprint.setDist (D' (a₀ + x • φ)) K₁ K₂ =
      ⨅ z ∈ K₁, ⨅ w ∈ K₂, weylScale ξ (a₀ + x • φ) D z w := by
  rw [setDist_eq_iInf_ofReal]
  simp only [hweyl]

theorem setDist_ne_top_of_nonempty (D'' : ContMetric) (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) :
    Blueprint.setDist D'' K₁ K₂ ≠ ∞ := by
  obtain ⟨z, hz⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  have : Blueprint.setDist D'' K₁ K₂ ≤ ENNReal.ofReal (D''.1 (z, w)) := by
    rw [setDist_eq_iInf_ofReal]
    exact (iInf₂_le z hz).trans (iInf₂_le w hw)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

include hweyl in
theorem thetaOff_add_le (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (ha₀ : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → a₀ w = 0)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) {x y κ : ℝ} (hxy : x ≤ y)
    (hκ : ∀ u v : ℂ, ‖u - c‖ = r → ‖v - c‖ = ρ → κ ≤ D.1 (u, v)) :
    thetaOff D' a₀ φ K₁ K₂ x + (Real.exp (ξ * y) - Real.exp (ξ * x)) * κ ≤
      thetaOff D' a₀ φ K₁ K₂ y := by
  have hE : Blueprint.setDist (D' (a₀ + x • φ)) K₁ K₂ +
      ENNReal.ofReal ((Real.exp (ξ * y) - Real.exp (ξ * x)) * κ) ≤
      Blueprint.setDist (D' (a₀ + y • φ)) K₁ K₂ := by
    rw [thetaOff_enn_eq hweyl y]
    refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => ?_
    have h1 : Blueprint.setDist (D' (a₀ + x • φ)) K₁ K₂ ≤ weylScale ξ (a₀ + x • φ) D z w := by
      rw [thetaOff_enn_eq hweyl x]; exact (iInf₂_le z hz).trans (iInf₂_le w hw)
    refine (add_le_add h1 le_rfl).trans ?_
    refine weylScale_add_le_annulus D hrρ (a := ξ * x) (b := ξ * y) ?_ ?_ ?_ ?_ hκ (hK₁ z hz) (hK₂ w hw)
    · intro w'
      simp only [ContinuousMap.add_apply, smul_apply_eq]
      nlinarith [mul_nonneg (mul_nonneg hξ (sub_nonneg.2 hxy)) (hφ0 w')]
    · intro w' h1 h2
      simp only [ContinuousMap.add_apply, smul_apply_eq, hφA w' h1 h2, ha₀ w' h1 h2, mul_one, zero_add]
    · intro w' h1 h2
      simp only [ContinuousMap.add_apply, smul_apply_eq, hφA w' h1 h2, ha₀ w' h1 h2, mul_one, zero_add]
    · exact mul_le_mul_of_nonneg_left hxy hξ
  have hyt := setDist_ne_top_of_nonempty (D' (a₀ + y • φ)) h₁ h₂
  have hxt := setDist_ne_top_of_nonempty (D' (a₀ + x • φ)) h₁ h₂
  have := ENNReal.toReal_mono hyt hE
  rw [ENNReal.toReal_add hxt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal'] at this
  unfold thetaOff
  have h3 : (Real.exp (ξ * y) - Real.exp (ξ * x)) * κ ≤
      max ((Real.exp (ξ * y) - Real.exp (ξ * x)) * κ) 0 := le_max_left _ _
  linarith

include hweyl in
/-- **Derivative-free level-set estimate with offset.** -/
theorem volume_sublevel_off (hξ : 0 < ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (ha₀ : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → a₀ w = 0)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ u v : ℂ, ‖u - c‖ = r → ‖v - c‖ = ρ → κ ≤ D.1 (u, v)) (s δ : ℝ) :
    volume {x : ℝ | 0 ≤ x ∧ thetaOff D' a₀ φ K₁ K₂ x ∈ Icc (s - δ) (s + δ)} ≤
      ENNReal.ofReal (2 * δ / (ξ * κ)) := by
  have hpair : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, x ≤ y →
      thetaOff D' a₀ φ K₁ K₂ x ∈ Icc (s - δ) (s + δ) →
      thetaOff D' a₀ φ K₁ K₂ y ∈ Icc (s - δ) (s + δ) → y ≤ x + 2 * δ / (ξ * κ) := by
    intro x hx y hxy hθx hθy
    have h := thetaOff_add_le hweyl hξ.le hrρ hφ0 hφA ha₀ hK₁ hK₂ h₁ h₂ hxy hκ
    have hexp : ξ * (y - x) ≤ Real.exp (ξ * x) * (Real.exp (ξ * (y - x)) - 1) := by
      have h1 : 1 ≤ Real.exp (ξ * x) := Real.one_le_exp (mul_nonneg hξ.le hx)
      have h2 : ξ * (y - x) ≤ Real.exp (ξ * (y - x)) - 1 := by
        linarith [Real.add_one_le_exp (ξ * (y - x))]
      have h3 : 0 ≤ ξ * (y - x) := mul_nonneg hξ.le (by linarith)
      nlinarith
    have hdiff : Real.exp (ξ * y) - Real.exp (ξ * x) =
        Real.exp (ξ * x) * (Real.exp (ξ * (y - x)) - 1) := by
      rw [mul_sub, ← Real.exp_add]; simp
      ring_nf
    rw [hdiff] at h
    have h4 : ξ * (y - x) * κ ≤ 2 * δ := by
      have := mul_le_mul_of_nonneg_right hexp hκ0.le
      linarith [hθx.1, hθx.2, hθy.1, hθy.2]
    have hξκ : 0 < ξ * κ := mul_pos hξ hκ0
    have : y - x ≤ 2 * δ / (ξ * κ) := by
      rw [le_div_iff₀ hξκ]; nlinarith
    linarith
  refine volume_le_of_pairwise_le (fun x hx => hx.1) fun x hx y hy => ?_
  rcases le_total x y with hxy | hxy
  · exact hpair x hx.1 y hxy hx.2 hy.2
  · have := hpair y hy.1 x hxy hy.2 hx.2
    have hp : 0 ≤ 2 * δ / (ξ * κ) := by
      have := hpair x hx.1 x le_rfl hx.2 hx.2
      linarith
    linarith

end Off

variable {p : EvPar}

/-- **Lemma 5.14 level-set estimate with offset** (cf. `lemma_5_14_core`): if `a₀` vanishes on the closed annulus
`{2ε_M ≤ |· - c| ≤ 3ε_M}` and `κ ≤ D_f(∂B_{2ε_M}(c), ∂B_{3ε_M}(c))`, then the set of `x ∈ [0,1]` with
`f + a₀ + xφ_{c,M} ∈ G_{c,n}` has measure at most `ε_n^β / (ξ κ)`. -/
theorem lemma_5_14_off {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {c : ℂ}
    (hc : 1 / 4 < ‖c‖) {M n : ℕ} (hM : 1 ≤ M) (hMn : M ≤ n) {a₀ : C(ℂ, ℝ)}
    (ha₀ : ∀ w, 2 * epsJ M ≤ ‖w - c‖ → ‖w - c‖ ≤ 3 * epsJ M → a₀ w = 0) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : κ ≤ annulusGap (p.D f) c (2 * epsJ M) (3 * epsJ M)) (s β : ℝ) :
    volume {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧
      addFun f (a₀ + x • testCont (phiZJ c M)) ∈ Gzn p s β c n} ≤
      ENNReal.ofReal (epsJ n ^ β / (xiGamma p.γ * κ)) := by
  have hεm := epsJ_pos M
  have hεn := epsJ_pos n
  have hnM : epsJ n ≤ epsJ M := epsJ_strictAnti.antitone hMn
  have hrρ : 2 * epsJ M < 3 * epsJ M := by linarith
  have hφ0 : ∀ w, 0 ≤ (testCont (phiZJ c M)) w := fun w => phiZJ_nonneg c M w
  have hφA : ∀ w, 2 * epsJ M ≤ ‖w - c‖ → ‖w - c‖ ≤ 3 * epsJ M → (testCont (phiZJ c M)) w = 1 :=
    fun w h1 h2 => phiZJ_eq_one h1 h2
  have hK₁ : ∀ u ∈ Metric.ball c (epsJ n), ‖u - c‖ ≤ 2 * epsJ M := fun u hu => by
    have := mem_ball_iff_norm.1 hu; linarith
  have hK₂ : ∀ w ∈ ({0} : Set ℂ), 3 * epsJ M ≤ ‖w - c‖ := fun w hw => by
    rw [mem_singleton_iff.1 hw, zero_sub, norm_neg]; linarith [three_epsJ_lt_quarter hM]
  have h₁ : (Metric.ball c (epsJ n)).Nonempty := ⟨c, mem_ball_self hεn⟩
  have h₂ : ({0} : Set ℂ).Nonempty := singleton_nonempty 0
  have hκ' : ∀ u v : ℂ, ‖u - c‖ = 2 * epsJ M → ‖v - c‖ = 3 * epsJ M → κ ≤ (p.D f).1 (u, v) :=
    fun u v hu hv => hκ.trans (annulusGap_le_dist _ hu hv)
  set η := epsJ n ^ β with hη
  have key := volume_sublevel_off (D := p.D f) (D' := fun g => p.D (addFun f g)) hW hξ hrρ hφ0 hφA ha₀
    hK₁ hK₂ h₁ h₂ hκ0 hκ' (s + η / 2) (η / 2)
  have hsub : {x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ addFun f (a₀ + x • testCont (phiZJ c M)) ∈ Gzn p s β c n} ⊆
      {x : ℝ | 0 ≤ x ∧ thetaOff (fun g => p.D (addFun f g)) a₀ (testCont (phiZJ c M))
        (Metric.ball c (epsJ n)) {0} x ∈ Icc (s + η / 2 - η / 2) (s + η / 2 + η / 2)} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have := hx.2.2
    simp only [Gzn, mem_ofPred_eq] at this
    have e : thetaOff (fun g => p.D (addFun f g)) a₀ (testCont (phiZJ c M)) (Metric.ball c (epsJ n)) {0} x =
        distOB p (addFun f (a₀ + x • testCont (phiZJ c M))) c n := by
      unfold thetaOff distOB
      rw [setDist_comm_pair]
    rw [e]
    constructor <;> linarith [this.1, this.2]
  refine (measure_mono hsub).trans (key.trans ?_)
  refine le_of_eq ?_
  congr 1
  field_simp

end LQGBallBdyDim
