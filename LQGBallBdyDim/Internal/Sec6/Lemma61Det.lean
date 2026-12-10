import LQGBallBdyDim.Infrastructure.WeylAnnulus
import LQGBallBdyDim.Internal.Sec2.Lemma25Det
import LQGMetric.Metric.WeylLength
import LQGMetric.Papers.GM.S4.P412eFin
import LQGMetric.Papers.GM.S2.Bilip

/-!
# Lemma 6.1: deterministic parts (S4-G1 finiteness, S4-G2 distance comparison under the shift)

Gwynne, arXiv:1909.08588, Lemma 6.1, AUTO-11 form.

* `exists_pos_setDist`: for a continuous metric `D` and disjoint compact sets `A, B` the distance
  `D(A, B)` is positive.
* `internalDiam_lt_top`: for a length metric, the internal diameter of a compact subset of a
  connected open set `V` in `V` is finite.
* `weylScale_ge_of_crossing`: if `ξ F = 0` on the closed annulus `a ≤ |·| ≤ b` then the Weyl-scaled
  distance between the closed disc of radius `a` and the outside of the open disc of radius `b` is at
  least any lower bound `κ` of `D(∂B_a, ∂B_b)`.
* `shift_event`: under `D' = e^{ξ F} D` with `ξ F = 0` on `closedBall 0 b` and `ξ F ≡ λ` on the open
  annulus `A_{r₁,r₂}`: `D'(∂B_a,∂B_b) ≥ κ` and the internal diameter transforms by `e^λ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.MetricGeometry Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem exists_pos_setDist (D : ContMetric) {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) : ∃ κ : ℝ, 0 < κ ∧ ENNReal.ofReal κ ≤ Blueprint.setDist D A B := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨1, one_pos, by simp [setDist_eq_iInf_ofReal]⟩
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨1, one_pos, by simp [setDist_eq_iInf_ofReal]⟩
  have hc : Continuous fun p : ℂ × ℂ => D.1 p := D.1.continuous
  obtain ⟨p, hp, hmin⟩ := (hA.prod hB).exists_isMinOn (hAne.prod hBne) hc.continuousOn
  have hpos : 0 < D.1 p := by
    rcases (contMetric_nonneg D p.1 p.2).lt_or_eq with h | h
    · exact h
    · exfalso
      have : p.1 = p.2 := D.2.eq_of_eq_zero _ _ h.symm
      exact Set.disjoint_left.1 hAB hp.1 (this ▸ hp.2)
  refine ⟨D.1 p, hpos, ?_⟩
  rw [setDist_eq_iInf_ofReal]
  refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => ?_
  exact ENNReal.ofReal_le_ofReal (hmin (show (z, w) ∈ A ×ˢ B from ⟨hz, hw⟩))

/-- for a length metric the internal diameter of a compact subset of a connected open set, taken in
that set, is finite -/
theorem internalDiam_lt_top {D : ContMetric} (hL : D.IsLength) {V K : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hK : IsCompact K) (hKV : K ⊆ V) :
    Blueprint.internalDiam D K V < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Blueprint.internalDiam]
  have hcont := D.continuousOn_internal hL hV
  obtain ⟨p, hp, hmax⟩ := (hK.prod hK).exists_isMaxOn (hKne.prod hKne)
    (hcont.mono (prod_mono hKV hKV))
  have hfin : D.internal V p.1 p.2 ≠ ⊤ :=
    GM.p412e_internal_ne_top hL hV hVc (hKV hp.1) (hKV hp.2)
  refine lt_of_le_of_lt ?_ hfin.lt_top
  unfold Blueprint.internalDiam
  exact iSup₂_le fun u hu => iSup₂_le fun v hv => hmax (show (u, v) ∈ K ×ˢ K from ⟨hu, hv⟩)

/-- Lower bound for the Weyl-scaled distance across an annulus on which the weight is `1`. -/
theorem weylScale_ge_of_crossing (D : ContMetric) {ξ : ℝ} {F : C(ℂ, ℝ)} {a b κ : ℝ} (hab : a < b)
    (hF0 : ∀ w : ℂ, a ≤ ‖w‖ → ‖w‖ ≤ b → ξ * F w = 0)
    (hκ : ∀ u v : ℂ, ‖u‖ = a → ‖v‖ = b → κ ≤ D.1 (u, v)) {z w : ℂ} (hz : ‖z‖ ≤ a)
    (hw : b ≤ ‖w‖) : ENNReal.ofReal κ ≤ weylScale ξ F D z w := by
  rw [← weylScaleOn_univ]
  refine le_weylScaleOn fun L P hL hc hu h0 h1 _ => ?_
  have hcP : ContinuousOn P (Icc 0 L) := (continuous_weylToC D).comp_continuousOn hc
  obtain ⟨τ, σ, hτ0, hτσ, hσL, hPτ, hPσ, hA⟩ :=
    exists_annulus_crossing (c := 0) hab hL hcP (by simpa [h0] using hz) (by simpa [h1] using hw)
  simp only [sub_zero] at hPτ hPσ hA
  have hκs : κ ≤ σ - τ := by
    have := dist_le_of_unitSpeed hu (s := τ) (t := σ) ⟨hτ0, by linarith⟩ ⟨by linarith, hσL⟩
      hτσ.le
    exact (hκ _ _ hPτ hPσ).trans this
  calc ENNReal.ofReal κ ≤ ENNReal.ofReal (σ - τ) := ENNReal.ofReal_le_ofReal hκs
    _ = ∫⁻ t in Icc τ σ, ENNReal.ofReal (Real.exp (ξ * F (P t))) := by
        rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ≥0∞))
          (fun t ht => by rw [hF0 _ (hA t ht).1 (hA t ht).2]; simp),
          setLIntegral_const, Real.volume_Icc, one_mul]
    _ ≤ ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * F (P t))) :=
        lintegral_mono_set (Icc_subset_Icc hτ0 hσL)

/-- **S4-G2.**  Under `D' = e^{ξ F}·D` with `ξ F = 0` on the closed disc of radius `b` and
`ξ F ≡ lam` on the open annulus `A_{r₁,r₂}` (`A_{r₁,r₂} ⊆ A_{b,c}`): the distance `D'(∂B_a, ∂B_b)`
is bounded below by any lower bound of `D(∂B_a, ∂B_b)`, and the internal diameter of `∂B_r` in `A_{b,c}`
is at most `e^{lam}` times that in `A_{r₁,r₂}` for `D`. -/
theorem shift_event {ξ : ℝ} {D D' : ContMetric} {F : C(ℂ, ℝ)}
    (hD' : ∀ x y : ℂ, ENNReal.ofReal (D'.1 (x, y)) = weylScale ξ F D x y)
    {a b c r r₁ r₂ lam κ : ℝ} (hab : a < b) (hbr1 : b ≤ r₁) (hr2c : r₂ ≤ c)
    (hF0 : ∀ w : ℂ, ‖w‖ ≤ b → ξ * F w = 0)
    (hF1 : ∀ w : ℂ, r₁ < ‖w‖ → ‖w‖ < r₂ → ξ * F w = lam)
    (hκ : ENNReal.ofReal κ ≤ Blueprint.setDist D (sphere 0 a) (sphere 0 b)) :
    ENNReal.ofReal κ ≤ Blueprint.setDist D' (sphere 0 a) (sphere 0 b) ∧
    Blueprint.internalDiam D' (sphere 0 r) (Blueprint.annulus 0 b c : Set ℂ) ≤
      ENNReal.ofReal (Real.exp lam) *
        Blueprint.internalDiam D (sphere 0 r) (Blueprint.annulus 0 r₁ r₂ : Set ℂ) := by
  constructor
  · rw [setDist_eq_iInf_ofReal] at hκ ⊢
    refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
    have hκ' : ∀ u v : ℂ, ‖u‖ = a → ‖v‖ = b → κ ≤ D.1 (u, v) := by
      intro u v hu' hv'
      have := (hκ.trans (iInf₂_le u (by simpa using hu'))).trans
        (iInf₂_le v (by simpa using hv'))
      exact (ENNReal.ofReal_le_ofReal_iff (contMetric_nonneg D _ _)).1 this
    rw [hD']
    refine weylScale_ge_of_crossing D hab (fun w _ hw => hF0 w hw) hκ' ?_ ?_
    · simpa using hu.le
    · simpa using hv.ge
  · unfold Blueprint.internalDiam
    refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
    have hV : IsOpen (Blueprint.annulus 0 r₁ r₂ : Set ℂ) := (Blueprint.annulus 0 r₁ r₂).isOpen
    have hsub : (Blueprint.annulus 0 r₁ r₂ : Set ℂ) ⊆ (Blueprint.annulus 0 b c : Set ℂ) := by
      intro w hw
      simp only [Blueprint.annulus, sub_zero, SetLike.mem_coe] at hw ⊢
      exact ⟨lt_of_le_of_lt hbr1 hw.1, lt_of_lt_of_le hw.2 hr2c⟩
    refine (internalEDist_anti (Set.image_mono hsub) _ _).trans ?_
    show D'.internal (Blueprint.annulus 0 r₁ r₂ : Set ℂ) u v ≤ _
    rw [internal_eq_of_eq_const D' hD' hV
      (fun x hx => hF1 x (by simpa using hx.1) (by simpa using hx.2))]
    exact mul_le_mul' le_rfl (le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl))

end LQGBallBdyDim
