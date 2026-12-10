import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusTest

/-!
# Mollified circle modes of a harmonic function on an annulus about `z`

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1272-L1290).  The centre-`z` version of
`tendsto_apply_cutTest_circW_ann`: if the distribution `x` on `A_{a,b}(z)` is given by a function `g`
harmonic on the annulus then `x (cutTest (circW (trW i) n z r))` tends to the circle mode
`circInt (g(· + z)) r i` of `g` about `z` (`tendsto_apply_cutTest_circW_annAt`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

namespace Trace

/-- the support of the weighted circle test function about `z` lies in a thin closed annulus about `z` -/
theorem tsupport_circW_subset_shellAt {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) (z : ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    tsupport (circW g n z r : ℂ → ℝ) ⊆
      {y : ℂ | r - (2 : ℝ)⁻¹ ^ n ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ r + (2 : ℝ)⁻¹ ^ n} := by
  have hcl : IsClosed {y : ℂ | r - (2 : ℝ)⁻¹ ^ n ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ r + (2 : ℝ)⁻¹ ^ n} :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  refine closure_minimal (fun y hy => ?_) hcl
  by_contra hne
  apply hy
  rw [circW_apply hg]
  have hp : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
  have h0 : ∀ θ : ℝ, bumpTest n (circleMap z r θ) y = 0 := by
    intro θ
    apply bumpTest_eq_zero_of_le
    have h2 : ‖circleMap z r θ - z‖ = r := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hr]
    have h3 : |‖y - z‖ - ‖circleMap z r θ - z‖| ≤ ‖(y - z) - (circleMap z r θ - z)‖ :=
      abs_norm_sub_norm_le _ _
    rw [h2, sub_sub_sub_cancel_right] at h3
    rw [dist_eq_norm]
    have : (2 : ℝ)⁻¹ ^ n ≤ |‖y - z‖ - r| := by
      simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hne
      rcases hne with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  simp [h0]

theorem exists_shell_cutoffAt {a b r : ℝ} (z : ℂ) (ha : 0 ≤ a) (har : a < r) (hrb : r < b) :
    ∃ (ψ : ℂ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ 2 ψ ∧
      (∀ u : ℂ, |‖u - z‖ ^ 2 - r ^ 2| ≤ δ → ψ u = 1) ∧
      tsupport ψ ⊆ {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} ∧ HasCompactSupport ψ := by
  set R : ℝ := min (r ^ 2 - a ^ 2) (b ^ 2 - r ^ 2) with hR
  have hRpos : 0 < R := by
    refine lt_min ?_ ?_ <;> nlinarith
  let χ : ContDiffBump (r ^ 2) := ⟨R / 4, R / 2, by linarith, by linarith⟩
  have hnorm : ContDiff ℝ 2 fun u : ℂ => ‖u - z‖ ^ 2 :=
    (contDiff_norm_sq ℝ (E := ℂ)).comp (contDiff_id.sub contDiff_const)
  refine ⟨fun u => χ (‖u - z‖ ^ 2), R / 4, by linarith, ?_, ?_, ?_, ?_⟩
  · exact χ.contDiff.comp hnorm
  · intro u hu
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq]
    exact hu
  · have hsub : ∀ u : ℂ, u ∈ tsupport (fun u : ℂ => χ (‖u - z‖ ^ 2)) → |‖u - z‖ ^ 2 - r ^ 2| ≤ R / 2 := by
      intro u hu
      have hcl : IsClosed {u : ℂ | |‖u - z‖ ^ 2 - r ^ 2| ≤ R / 2} :=
        isClosed_le (by fun_prop) continuous_const
      exact closure_minimal (s := Function.support fun u : ℂ => χ (‖u - z‖ ^ 2))
        (t := {u : ℂ | |‖u - z‖ ^ 2 - r ^ 2| ≤ R / 2}) (fun v hv => by
          have h1 : χ (‖v - z‖ ^ 2) ≠ 0 := hv
          have h2 : ‖v - z‖ ^ 2 ∈ Function.support χ := h1
          rw [χ.support_eq, mem_ball, Real.dist_eq] at h2
          exact h2.le) hcl hu
    intro u hu
    have h := hsub u hu
    rw [abs_le] at h
    have h1 : a ^ 2 < ‖u - z‖ ^ 2 := by
      have : R ≤ r ^ 2 - a ^ 2 := min_le_left _ _
      linarith
    have h2 : ‖u - z‖ ^ 2 < b ^ 2 := by
      have : R ≤ b ^ 2 - r ^ 2 := min_le_right _ _
      linarith
    exact ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1, lt_of_pow_lt_pow_left₀ 2 (by linarith) h2⟩
  · refine HasCompactSupport.intro (isCompact_closedBall z b) fun u hu => ?_
    by_contra hne
    have h1 : ‖u - z‖ ^ 2 ∈ Function.support χ := hne
    rw [χ.support_eq, mem_ball, Real.dist_eq, abs_lt] at h1
    have : R ≤ b ^ 2 - r ^ 2 := min_le_right _ _
    have hu' : b < ‖u - z‖ := by simpa [dist_eq_norm] using hu
    have hro : χ.rOut = R / 2 := rfl
    have hb : 0 < b := by linarith
    have : b ^ 2 < ‖u - z‖ ^ 2 := by nlinarith
    linarith

/-- **Mollified circle modes of a function harmonic on the annulus about `z` converge to its circle
modes about `z`.** -/
theorem tendsto_apply_cutTest_circW_annAt {a b : ℝ} (z : ℂ) (ha : 0 < a)
    {x : DistOn (Blueprint.annulus z a b)} {g : ℂ → ℝ} (hx : IsFunOn (Blueprint.annulus z a b) x g)
    (hg : HarmonicOnNhd g {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b}) {r : ℝ} (har : a < r) (hrb : r < b)
    (i : ℕ × Bool) :
    Tendsto (fun n : ℕ => x (cutTest (Blueprint.annulus z a b) (circW (trW i) n z r))) atTop
      (𝓝 (circInt (fun w => g (w + z)) r i)) := by
  have hr : 0 < r := ha.trans har
  obtain ⟨ψ, δ, hδ, hψc, hψ1, hψs, hψk⟩ := exists_shell_cutoffAt z ha.le har hrb
  set F : ℂ → ℝ := fun u => ψ u * g u with hF
  have hFc : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b}
    · exact hψc.contDiffAt.mul (hg u hu).1
    · have hn : u ∉ tsupport ψ := fun h => hu (hψs h)
      have hz : (fun u => ψ u * g u) =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hn)] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hFs : HasCompactSupport F := hψk.mul_right
  obtain ⟨C, hC⟩ := hFc.lipschitzWith_of_hasCompactSupport hFs (by norm_num)
  have hL : ∀ a b, |F a - F b| ≤ (C : ℝ) * ‖a - b‖ := fun a b => by
    have := hC.dist_le_mul a b
    rwa [Real.dist_eq, dist_eq_norm] at this
  have hw := continuous_trW i
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) * ((C : ℝ) * (2 : ℝ)⁻¹ ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul ((1 : ℝ) * (C : ℝ))
    simpa [mul_assoc] using this
  have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < min r (δ / (3 * r)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (lt_min hr (by positivity)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hev] with n hn
  have hn1 : (2 : ℝ)⁻¹ ^ n < r := lt_of_lt_of_le hn (min_le_left _ _)
  have hn2 : (2 : ℝ)⁻¹ ^ n < δ / (3 * r) := lt_of_lt_of_le hn (min_le_right _ _)
  have hshell : ∀ u ∈ tsupport (circW (trW i) n z r : ℂ → ℝ), |‖u - z‖ ^ 2 - r ^ 2| ≤ δ := by
    intro u hu
    obtain ⟨h1, h2⟩ := tsupport_circW_subset_shellAt hw n z hr.le hu
    have e : ‖u - z‖ ^ 2 - r ^ 2 = (‖u - z‖ - r) * (‖u - z‖ + r) := by ring
    rw [e, abs_mul]
    have h3 : |‖u - z‖ - r| ≤ (2 : ℝ)⁻¹ ^ n := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : |‖u - z‖ + r| ≤ 3 * r := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have h5 : δ / (3 * r) * (3 * r) = δ := by field_simp
    calc |‖u - z‖ - r| * |‖u - z‖ + r| ≤ (δ / (3 * r)) * (3 * r) :=
          mul_le_mul (h3.trans hn2.le) h4 (abs_nonneg _) (by positivity)
      _ = δ := h5
  have hψu : ∀ u ∈ tsupport (circW (trW i) n z r : ℂ → ℝ), ψ u = 1 := fun u hu => hψ1 u (hshell u hu)
  have hsubV : tsupport (circW (trW i) n z r : ℂ → ℝ) ⊆
      ((Blueprint.annulus z a b : Opens ℂ) : Set ℂ) := by
    intro u hu
    have h1 := hψs (subset_tsupport ψ (by rw [Function.mem_support, hψu u hu]; exact one_ne_zero))
    exact h1
  have e1 : x (cutTest (Blueprint.annulus z a b) (circW (trW i) n z r)) =
      ∫ y, circW (trW i) n z r y * F y := by
    rw [hx]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [coe_cutTest hsubV]
    by_cases hu : circW (trW i) n z r u = 0
    · simp [hu]
    · have : ψ u = 1 := hψu u (subset_tsupport _ hu)
      simp only [hF, this, one_mul]; ring
  have e2 : circInt (fun w => g (w + z)) r i =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, trW i θ * F (circleMap z r θ) := by
    unfold circInt
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hc : circleMap 0 r θ + z = circleMap z r θ := by simp [circleMap]; ring
    have : ψ (circleMap z r θ) = 1 := hψ1 _ (by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]; simpa using hδ.le)
    simp only [hF, this, one_mul, hc]
  rw [Real.dist_eq, e1, e2]
  exact abs_integral_circW_mul_sub_le hw (abs_trW_le i) n z r hFc.continuous hL

end Trace

end LQGBallBdyDim
