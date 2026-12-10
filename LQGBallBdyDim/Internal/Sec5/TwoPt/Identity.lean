import LQGBallBdyDim.Internal.Sec5.Lemma515
import LQGBallBdyDim.Internal.Sec5.Lemma514

/-!
# §5.2: the "remove one variable" identity (5.32)

Gwynne, arXiv:1909.08588, proof of Lemma 5.13 (`source/paper.txt` L2672-L2700), audit S3-12.

If `b ≥ 0` vanishes outside `B_{4ε}(w)` and near-minimal paths for `D_{f+a}` cannot enter `B_{4ε}(w)`
(Lemma 5.15, hypothesis `h515`), then `D_{f+(a+b)}(u,v) = D_{f+a}(u,v)` for `u, v ∉ B_{6ε}(w)`.
No geodesics and no internal metric of `ℂ ∖ cl B` are used: both inequalities are read off from the definition of
Weyl scaling by `D_f`-length-parametrized paths (`weylScale`), and `curveLength_le_weylCost`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar}

theorem dist_addFun_add_eq {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 ≤ xiGamma p.γ)
    {a b : C(ℂ, ℝ)} {w : ℂ} {ε : ℝ} (hb0 : ∀ u, 0 ≤ b u) (hbv : ∀ u, 4 * ε ≤ ‖u - w‖ → b u = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (h515 : ∀ {T : ℝ} {P : ℝ → ℂ}, ContinuousOn P (Icc 0 T) → 6 * ε ≤ ‖P 0 - w‖ →
      6 * ε ≤ ‖P T - w‖ → (∃ t ∈ Icc 0 T, ‖P t - w‖ < 4 * ε) →
      ENNReal.ofReal ((p.D (addFun f a)).1 (P 0, P T) + δ) ≤ (p.D (addFun f a)).len P 0 T)
    {u v : ℂ} (hu : 6 * ε ≤ ‖u - w‖) (hv : 6 * ε ≤ ‖v - w‖) :
    (p.D (addFun f (a + b))).1 (u, v) = (p.D (addFun f a)).1 (u, v) := by
  set ξ := xiGamma p.γ with hξdef
  set c := (p.D (addFun f a)).1 (u, v) with hc
  refine le_antisymm ?_ ?_
  · -- `≤`
    have hc0 : 0 ≤ c := contMetric_nonneg _ _ _
    have key : ∀ η : ℝ, 0 < η → η ≤ δ →
        ENNReal.ofReal ((p.D (addFun f (a + b))).1 (u, v)) ≤ ENNReal.ofReal c + ENNReal.ofReal η := by
      intro η hη hηδ
      have h1 : weylScale ξ a (p.D f) u v = ENNReal.ofReal c := hW a u v
      have h2 : weylScale ξ a (p.D f) u v < ENNReal.ofReal c + ENNReal.ofReal η := by
        rw [h1]
        exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (by simpa using hη)
      simp only [weylScale, iInf_lt_iff] at h2
      obtain ⟨L, P, hL, hcont, hunit, h0, h1', hint⟩ := h2
      have hPc : ContinuousOn P (Icc 0 L) := (continuous_weylToC (p.D f)).comp_continuousOn hcont
      have hlen : (p.D (addFun f a)).len P 0 L ≤ ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * a (P t))) :=
        curveLength_le_weylCost (D := p.D f) (p.D (addFun f a)) (fun x y => (hW a x y).symm) hunit
      have hnoenter : ∀ t ∈ Icc 0 L, 4 * ε ≤ ‖P t - w‖ := by
        intro t ht
        by_contra hcon
        have hent : ∃ t ∈ Icc 0 L, ‖P t - w‖ < 4 * ε := ⟨t, ht, not_le.1 hcon⟩
        have := h515 hPc (by rw [h0]; exact hu) (by rw [h1']; exact hv) hent
        rw [h0, h1'] at this
        have h3 : ENNReal.ofReal (c + δ) < ENNReal.ofReal c + ENNReal.ofReal η := by
          refine lt_of_le_of_lt (this.trans hlen) hint
        rw [ENNReal.ofReal_add hc0 hδ.le] at h3
        have : ENNReal.ofReal c + ENNReal.ofReal η ≤ ENNReal.ofReal c + ENNReal.ofReal δ :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hηδ)
        exact absurd h3 (not_lt.2 this)
      have hcongr : ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * (a + b) (P t))) =
          ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * a (P t))) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        simp [hbv _ (hnoenter t ht)]
      have h4 : weylScale ξ (a + b) (p.D f) u v ≤ ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * (a + b) (P t))) :=
        (weylScale_le_weylScaleOn (U := univ)).trans
          (weylScaleOn_le hL hcont hunit h0 h1' (fun _ _ => mem_univ _))
      rw [← hW (a + b) u v] at *
      exact (h4.trans (hcongr.le.trans hint.le)).trans' (by rw [hW (a + b) u v])
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := key (min η δ) (lt_min hη hδ) (min_le_right _ _)
    rw [← ENNReal.ofReal_add hc0 (lt_min hη hδ).le,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hc0 (lt_min hη hδ).le)] at this
    linarith [min_le_left η δ]
  · have := dist_shift_le hW (g := a) (g' := a + b) (k := 0) (fun w' => by
      simp only [ContinuousMap.add_apply]
      nlinarith [mul_nonneg hξ (hb0 w')]) u v
    simpa using this

end LQGBallBdyDim
