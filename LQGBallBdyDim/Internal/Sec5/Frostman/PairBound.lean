import LQGBallBdyDim.Internal.Sec5.Frostman.Moments

/-!
# Frostman glue (packet D1): from the paper's pair estimate to the kernel form

The two-point estimate of (5.45) reads `P[G(z) ∩ G(w)] ≤ |z - w|^{-(b + ρ(|z - w|))} P[G(z)] P[G(w)]`
with `ρ(t) → 0` as `t → 0` (the rate `o_{|z-w|}(1)`), where the exponent is `b = α²/2 + ξ(Q - α)`.
The one-point estimate gives `P[G(z)]⁻¹ ≤ c₁ h^{-κ}` (diagonal).  We show that these imply the kernel form
`PairKernelBound` with `κ = b + η` and a constant `C` depending only on `(b, η, B, δ, R, c₁)` (not on
`h`, `n`, or the events): this is the pointwise form of the lattice-sum estimates (5.57), (5.58), obtained by
comparing `|z - w|` with `|x - y|` for `x, y` in the cells (`dist_le_of_mem_latCell`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace LQGBallBdyDim

open LQGMetricKPZ

/-- the real inequality behind the off-diagonal pairs -/
lemma exists_real_pair_bound {b η δ B R : ℝ} (hb : 0 < b) (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {ρ : ℝ → ℝ} (hρB : ∀ t, |ρ t| ≤ B) (hρδ : ∀ t, 0 < t → t < δ → |ρ t| ≤ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ t s : ℝ, 0 < t → t ≤ 2 * R → 0 < s → s ≤ 5 * t →
      t ^ (-(b + ρ t)) ≤ C * (s ^ (-(b + η)) + 1) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hρB 0)
  set Mx : ℝ := max (2 * R) δ⁻¹ with hMx
  have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hMx1 : 1 ≤ Mx := hδinv.trans (le_max_right _ _)
  have hMx0 : 0 < Mx := by linarith
  set κ := b + η with hκ
  refine ⟨max (5 ^ κ) (Mx ^ (b + B)), lt_max_of_lt_left (by positivity), ?_⟩
  intro t s ht ht2 hs hst
  have hs0 : 0 ≤ s ^ (-κ) := (Real.rpow_pos_of_pos hs _).le
  by_cases htδ : t < δ
  · have h1 : t ≤ 1 := by linarith
    have hρ := abs_le.1 (hρδ t ht htδ)
    have e1 : t ^ (-(b + ρ t)) ≤ t ^ (-κ) :=
      Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith [hρ.2])
    have e2 : (5 * t) ^ (-κ) ≤ s ^ (-κ) :=
      Real.rpow_le_rpow_of_nonpos hs hst (by linarith)
    rw [Real.mul_rpow (by norm_num) ht.le] at e2
    have e3 : t ^ (-κ) ≤ 5 ^ κ * s ^ (-κ) := by
      have h5 : (0 : ℝ) < 5 ^ κ := by positivity
      have : (5 : ℝ) ^ (-κ) * 5 ^ κ = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      calc t ^ (-κ) = (5 ^ κ * 5 ^ (-κ)) * t ^ (-κ) := by
            rw [mul_comm ((5:ℝ) ^ κ), this, one_mul]
        _ = 5 ^ κ * (5 ^ (-κ) * t ^ (-κ)) := by ring
        _ ≤ 5 ^ κ * s ^ (-κ) := by gcongr
    calc t ^ (-(b + ρ t)) ≤ 5 ^ κ * s ^ (-κ) := e1.trans e3
      _ ≤ max (5 ^ κ) (Mx ^ (b + B)) * (s ^ (-κ) + 1) := by
        have : (0 : ℝ) ≤ s ^ (-κ) := hs0
        nlinarith [le_max_left ((5:ℝ) ^ κ) (Mx ^ (b + B)),
          le_max_right ((5:ℝ) ^ κ) (Mx ^ (b + B)), Real.rpow_pos_of_pos hMx0 (b + B),
          Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 5) κ]
  · have htδ := not_lt.1 htδ
    set y : ℝ := -(b + ρ t) with hy
    have hya : |y| ≤ b + B := by
      rw [hy, abs_neg]
      calc |b + ρ t| ≤ |b| + |ρ t| := abs_add_le _ _
        _ ≤ b + B := by rw [abs_of_pos hb]; linarith [hρB t]
    have e1 : t ^ y ≤ Mx ^ |y| := by
      by_cases ht1 : 1 ≤ t
      · calc t ^ y ≤ t ^ |y| := Real.rpow_le_rpow_of_exponent_le ht1 (le_abs_self y)
          _ ≤ Mx ^ |y| := Real.rpow_le_rpow ht.le (ht2.trans (le_max_left _ _)) (abs_nonneg _)
      · have ht1 := not_le.1 ht1
        calc t ^ y ≤ t ^ (-|y|) :=
              Real.rpow_le_rpow_of_exponent_ge ht ht1.le (neg_abs_le y)
          _ = (t⁻¹) ^ |y| := by rw [Real.rpow_neg ht.le, Real.inv_rpow ht.le]
          _ ≤ Mx ^ |y| := by
              refine Real.rpow_le_rpow (inv_nonneg.2 ht.le) ?_ (abs_nonneg _)
              exact (inv_anti₀ hδ htδ).trans (le_max_right _ _)
    have e2 : Mx ^ |y| ≤ Mx ^ (b + B) := Real.rpow_le_rpow_of_exponent_le hMx1 hya
    calc t ^ (-(b + ρ t)) ≤ Mx ^ (b + B) := e1.trans e2
      _ ≤ max (5 ^ κ) (Mx ^ (b + B)) * (s ^ (-κ) + 1) := by
        have hm := le_max_right ((5:ℝ) ^ κ) (Mx ^ (b + B))
        have hm0 : 0 ≤ max ((5:ℝ) ^ κ) (Mx ^ (b + B)) :=
          (Real.rpow_pos_of_pos hMx0 _).le.trans hm
        nlinarith

/-- the real inequality behind the diagonal pairs -/
lemma rpow_neg_le_of_lt_mul {κ h s : ℝ} (hκ : 0 < κ) (hh : 0 < h) (hs : 0 < s) (hsh : s < 4 * h) :
    h ^ (-κ) ≤ 4 ^ κ * s ^ (-κ) := by
  have e2 : (4 * h) ^ (-κ) ≤ s ^ (-κ) := Real.rpow_le_rpow_of_nonpos hs hsh.le (by linarith)
  rw [Real.mul_rpow (by norm_num) hh.le] at e2
  have : (4 : ℝ) ^ (-κ) * 4 ^ κ = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  calc h ^ (-κ) = (4 ^ κ * 4 ^ (-κ)) * h ^ (-κ) := by
        rw [mul_comm ((4:ℝ) ^ κ), this, one_mul]
    _ = 4 ^ κ * (4 ^ (-κ) * h ^ (-κ)) := by ring
    _ ≤ 4 ^ κ * s ^ (-κ) := by gcongr

lemma rieszKernel_eq_ofReal_dist {κ : ℝ} {x y : ℂ} (hxy : x ≠ y) :
    rieszKernel κ (x - y) = ENNReal.ofReal (dist x y ^ (-κ)) := by
  rw [rieszKernel_eq_ofReal κ (sub_ne_zero.2 hxy), dist_eq_norm]

lemma ofReal_mul_add_one {C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) :
    ENNReal.ofReal C * (ENNReal.ofReal u + 1) = ENNReal.ofReal (C * (u + 1)) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add hu zero_le_one, ENNReal.ofReal_one]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Pair bound, kernel form, from the paper form.**  Off-diagonal pairs of lattice points in
`closedBall z₀ R` satisfy the two-point bound; the diagonal is controlled by `P(G z)⁻¹ ≤ c₁ h^{-κ}`. -/
theorem pairKernelBound_of_paper {P : Measure Ω} [IsFiniteMeasure P] {G : ℂ → Set Ω} {h : ℝ}
    (hh : 0 < h)
    {D : Finset ℂ} {z₀ : ℂ} {R : ℝ} (hD : ∀ z ∈ D, IsLatticePt h z ∧ dist z z₀ ≤ R)
    {b η : ℝ} (hb : 0 < b) (hη : 0 < η) {ρ : ℝ → ℝ} {c₁ C : ℝ}
    (hC : ∀ t s : ℝ, 0 < t → t ≤ 2 * R → 0 < s → s ≤ 5 * t →
      t ^ (-(b + ρ t)) ≤ C * (s ^ (-(b + η)) + 1))
    (hC0 : 0 < C) (hc₁ : 0 ≤ c₁) (hCc : c₁ * 4 ^ (b + η) ≤ C)
    (hpair : ∀ z ∈ D, ∀ w ∈ D, z ≠ w → P (G z ∩ G w) ≤
      ENNReal.ofReal (dist z w ^ (-(b + ρ (dist z w)))) * (P (G z) * P (G w)))
    (hdiag : ∀ z ∈ D, P (G z) ≠ 0 ∧ (P (G z))⁻¹ ≤ ENNReal.ofReal (c₁ * h ^ (-(b + η)))) :
    PairKernelBound P G h D (b + η) C := by
  intro z hz w hw x hx y hy
  have hκ : 0 < b + η := by linarith
  by_cases hzw : z = w
  · subst hzw
    obtain ⟨hz0, hzinv⟩ := hdiag z hz
    rw [Set.inter_self]
    have hzt : P (G z) ≠ ⊤ := measure_ne_top _ _
    have hrw : P (G z) = (P (G z))⁻¹ * (P (G z) * P (G z)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hz0 hzt, one_mul]
    by_cases hxy : x = y
    · subst hxy
      have hk : rieszKernel (b + η) (x - x) = ⊤ := by
        unfold rieszKernel
        simp only [sub_self, nnnorm_zero, ENNReal.coe_zero]
        exact ENNReal.zero_rpow_of_neg (by linarith)
      rw [hk, top_add, ENNReal.mul_top (by simpa using hC0)]
      rw [ENNReal.top_mul (mul_ne_zero hz0 hz0)]
      exact le_top
    · have hs : 0 < dist x y := dist_pos.2 hxy
      have hs4 : dist x y < 4 * h := by
        have h1 := dist_lt_of_mem_latCell hh hx
        have h2 := dist_lt_of_mem_latCell hh hy
        linarith [dist_triangle x z y, dist_comm y z]
      have hreal : c₁ * h ^ (-(b + η)) ≤ C * (dist x y ^ (-(b + η)) + 1) := by
        have := rpow_neg_le_of_lt_mul hκ hh hs hs4
        have hs0 : 0 ≤ dist x y ^ (-(b + η)) := (Real.rpow_pos_of_pos hs _).le
        calc c₁ * h ^ (-(b + η)) ≤ c₁ * (4 ^ (b + η) * dist x y ^ (-(b + η))) := by gcongr
          _ = (c₁ * 4 ^ (b + η)) * dist x y ^ (-(b + η)) := by ring
          _ ≤ C * dist x y ^ (-(b + η)) := by gcongr
          _ ≤ C * (dist x y ^ (-(b + η)) + 1) := by nlinarith
      calc P (G z) = (P (G z))⁻¹ * (P (G z) * P (G z)) := hrw
        _ ≤ ENNReal.ofReal (c₁ * h ^ (-(b + η))) * (P (G z) * P (G z)) := by gcongr
        _ ≤ ENNReal.ofReal (C * (dist x y ^ (-(b + η)) + 1)) * (P (G z) * P (G z)) := by
            gcongr
        _ = ENNReal.ofReal C * (rieszKernel (b + η) (x - y) + 1) * (P (G z) * P (G z)) := by
            rw [rieszKernel_eq_ofReal_dist hxy, ofReal_mul_add_one hC0.le
              (Real.rpow_pos_of_pos hs _).le]
  · have hdisj := latCell_disjoint hh (hD z hz).1 (hD w hw).1 hzw
    have hxy : x ≠ y := fun h => Set.disjoint_left.1 hdisj hx (h ▸ hy)
    have hs : 0 < dist x y := dist_pos.2 hxy
    have ht : 0 < dist z w := dist_pos.2 hzw
    have ht2 : dist z w ≤ 2 * R := by
      linarith [dist_triangle z z₀ w, dist_comm w z₀, (hD z hz).2, (hD w hw).2]
    have hs5 := dist_le_of_mem_latCell hh (hD z hz).1 (hD w hw).1 hzw hx hy
    have hreal := hC _ _ ht ht2 hs hs5
    calc P (G z ∩ G w) ≤ ENNReal.ofReal (dist z w ^ (-(b + ρ (dist z w)))) * (P (G z) * P (G w)) :=
          hpair z hz w hw hzw
      _ ≤ ENNReal.ofReal (C * (dist x y ^ (-(b + η)) + 1)) * (P (G z) * P (G w)) := by
          gcongr
      _ = ENNReal.ofReal C * (rieszKernel (b + η) (x - y) + 1) * (P (G z) * P (G w)) := by
          rw [rieszKernel_eq_ofReal_dist hxy, ofReal_mul_add_one hC0.le
            (Real.rpow_pos_of_pos hs _).le]

end LQGBallBdyDim
