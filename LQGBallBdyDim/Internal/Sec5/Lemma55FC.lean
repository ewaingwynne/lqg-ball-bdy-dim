import LQGBallBdyDim.Internal.Sec5.Lemma58
import LQGBallBdyDim.Internal.Sec5.WeylCompare
import LQGBallBdyDim.Internal.Sec6.Lemma61Bump
import LQGBallBdyDim.Infrastructure.WeylAnnulus

/-!
# §5.1: deterministic facts about `F_C = {D_h(∂B_{5/6}(0), ∂B_{7/8}(0)) ≥ C}`

Gwynne, arXiv:1909.08588, (5.6), Lemma 5.5 (`F_C(h̃) = F_C(h)`, audit S3-06) and Lemma 5.10
(`P[F_C] > 0` by adding a large bump supported in the annulus, audit S3-07).

Let `f : DistC` satisfy Weyl scaling (`WeylScalingAt p f`) and let `D_f` be a length metric.

* `setDist_circles_addFun_eq_of_vanish` : if `g` is continuous, bounded below and vanishes on the open
  annulus `{4/5 < |w| < 9/10}`, then `D_{f+g}(∂B_{5/6}, ∂B_{7/8}) = D_f(∂B_{5/6}, ∂B_{7/8})` (the distance across
  a round annulus is the infimum of internal distances in a neighbourhood of the closed annulus, which `g` does
  not change by Weyl scaling);
* `addFun_mem_FC_iff` : the corresponding statement for `F_C`;
* `plateauPsi` : a smooth bump `ψ ∈ [0,1]` equal to `1` on `{0.84 ≤ |w| ≤ 0.86}` and supported in
  `{0.81 < |w| < 0.9}`;
* `ofReal_le_setDist_plateau` : the growth bound
  `D_{f+tψ}(∂B_{5/6}, ∂B_{7/8}) ≥ (e^{ξ t} - 1) D_f(∂B_{0.84}, ∂B_{0.86})` (Weyl scaling across the plateau,
  `weylScale_add_le_annulus`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar}

/-- `D_{f+g}` and `D_f` have the same internal metric on an open set where `g` vanishes -/
theorem internal_addFun_eq_of_vanish {f : DistC} (hW : WeylScalingAt p f) {g : C(ℂ, ℝ)} {U : Set ℂ}
    (hU : IsOpen U) (hg : ∀ w ∈ U, g w = 0) (x y : ℂ) :
    (p.D (addFun f g)).internal U x y = (p.D f).internal U x y := by
  have h1 := internal_shift_le hW (g := g) (g' := 0) (k := 0) hU (fun w hw => by simp [hg w hw]) x y
  have h2 := internal_shift_le hW (g := 0) (g' := g) (k := 0) hU (fun w hw => by simp [hg w hw]) x y
  rw [addFun_zero_C] at h1 h2
  simp only [Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1 h2
  exact le_antisymm h1 h2

theorem isLength_addFun {f : DistC} (hW : WeylScalingAt p f) (g : C(ℂ, ℝ)) :
    (p.D (addFun f g)).IsLength :=
  isLength_of_eq_weylScale (p.D (addFun f g)) (fun x y => (hW g x y).symm)

/-- the distance between two concentric circles is unchanged by a perturbation vanishing on a neighbourhood
of the closed annulus between them -/
theorem setDist_spheres_addFun_eq_of_vanish {f : DistC} (hW : WeylScalingAt p f)
    (hl : (p.D f).IsLength) {g : C(ℂ, ℝ)} {c : ℂ} {a b a' b' : ℝ} (ha : a' < a) (hab : a < b) (hb : b < b')
    (hg : ∀ w, a' < ‖w - c‖ → ‖w - c‖ < b' → g w = 0) :
    Blueprint.setDist (p.D (addFun f g)) (sphere c a) (sphere c b) =
      Blueprint.setDist (p.D f) (sphere c a) (sphere c b) := by
  have hsub : ∀ w : ℂ, a ≤ ‖w - c‖ → ‖w - c‖ ≤ b → w ∈ (Blueprint.annulus c a' b' : Set ℂ) :=
    fun w h1 h2 => show a' < ‖w - c‖ ∧ ‖w - c‖ < b' from ⟨by linarith, by linarith⟩
  rw [GM.setDist_spheres_eq_internal _ (isLength_addFun hW g) hab hsub,
    GM.setDist_spheres_eq_internal _ hl hab hsub]
  refine iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => ?_
  exact internal_addFun_eq_of_vanish hW (Blueprint.annulus c a' b').isOpen (fun w hw => hg w hw.1 hw.2) x y

/-- **`F_C(f + g) = F_C(f)`** for `g` vanishing on `{4/5 < |w| < 9/10}` (Lemma 5.5, `F_C(h̃) = F_C(h)`) -/
theorem addFun_mem_FC_iff {f : DistC} (hW : WeylScalingAt p f) (hl : (p.D f).IsLength) {g : C(ℂ, ℝ)}
    (hg : ∀ w : ℂ, 4 / 5 < ‖w‖ → ‖w‖ < 9 / 10 → g w = 0) (C : ℝ) :
    addFun f g ∈ FC p C ↔ f ∈ FC p C := by
  have := setDist_spheres_addFun_eq_of_vanish hW hl (c := 0) (a := 5 / 6) (b := 7 / 8) (a' := 4 / 5)
    (b' := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (g := g)
    (fun w h1 h2 => hg w (by simpa using h1) (by simpa using h2))
  simp only [FC, mem_ofPred_eq, this]

/-! ### The plateau bump -/

theorem exists_plateauPsi :
    ∃ ψ : TestC, (∀ w, 0 ≤ ψ w) ∧ (∀ w, ψ w ≤ 1) ∧ (∀ w : ℂ, 21 / 25 ≤ ‖w‖ → ‖w‖ ≤ 43 / 50 → ψ w = 1) ∧
      (∀ w : ℂ, ‖w‖ ≤ 81 / 100 → ψ w = 0) ∧ (∀ w : ℂ, 9 / 10 ≤ ‖w‖ → ψ w = 0) :=
  exists_annulus_bump (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- the plateau bump: `0 ≤ ψ ≤ 1`, `ψ = 1` on `{0.84 ≤ |w| ≤ 0.86}`, `ψ = 0` off `{0.81 < |w| < 0.9}` -/
def plateauPsi : TestC := Classical.choose exists_plateauPsi

theorem plateauPsi_nonneg (w : ℂ) : 0 ≤ plateauPsi w := (Classical.choose_spec exists_plateauPsi).1 w
theorem plateauPsi_le_one (w : ℂ) : plateauPsi w ≤ 1 := (Classical.choose_spec exists_plateauPsi).2.1 w
theorem plateauPsi_eq_one {w : ℂ} (h1 : 21 / 25 ≤ ‖w‖) (h2 : ‖w‖ ≤ 43 / 50) : plateauPsi w = 1 :=
  (Classical.choose_spec exists_plateauPsi).2.2.1 w h1 h2
theorem plateauPsi_eq_zero_inner {w : ℂ} (h : ‖w‖ ≤ 81 / 100) : plateauPsi w = 0 :=
  (Classical.choose_spec exists_plateauPsi).2.2.2.1 w h
theorem plateauPsi_eq_zero_outer {w : ℂ} (h : 9 / 10 ≤ ‖w‖) : plateauPsi w = 0 :=
  (Classical.choose_spec exists_plateauPsi).2.2.2.2 w h

/-- the plateau bump vanishes on the unit circle -/
theorem plateauPsi_sphere : ∀ x ∈ Metric.sphere (0 : ℂ) 1, plateauPsi x = 0 := fun x hx => by
  have : ‖x‖ = 1 := by simpa using hx
  exact plateauPsi_eq_zero_outer (by rw [this]; norm_num)

/-- the growth of the annulus distance under a large plateau: `D_{f+tψ}(∂B_{5/6}, ∂B_{7/8}) ≥
(e^{ξ t} - 1) D_f(∂B_{0.84}, ∂B_{0.86})` -/
theorem ofReal_le_setDist_plateau {f : DistC} (hW : WeylScalingAt p f) {t : ℝ} (ht : 0 ≤ t)
    (hξ : 0 ≤ xiGamma p.γ) :
    ENNReal.ofReal ((Real.exp (xiGamma p.γ * t) - 1) * annulusGap (p.D f) 0 (21 / 25) (43 / 50)) ≤
      Blueprint.setDist (p.D (addFun f (t • testCont plateauPsi))) (sphere (0 : ℂ) (5 / 6))
        (sphere (0 : ℂ) (7 / 8)) := by
  rw [setDist_eq_iInf_ofReal]
  refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
  have hu' : ‖u - 0‖ ≤ 21 / 25 := by
    have : ‖u‖ = 5 / 6 := by simpa using hu
    rw [sub_zero, this]; norm_num
  have hv' : 43 / 50 ≤ ‖v - 0‖ := by
    have : ‖v‖ = 7 / 8 := by simpa using hv
    rw [sub_zero, this]; norm_num
  have key := weylScale_add_le_annulus (p.D f) (ξ := xiGamma p.γ) (f := 0)
    (g := t • testCont plateauPsi) (c := 0) (r := 21 / 25) (ρ := 43 / 50) (a := 0)
    (b := xiGamma p.γ * t) (κ := annulusGap (p.D f) 0 (21 / 25) (43 / 50)) (by norm_num)
    (fun w => by
      have : 0 ≤ t * plateauPsi w := mul_nonneg ht (plateauPsi_nonneg w)
      simp only [ContinuousMap.zero_apply, mul_zero]
      exact mul_nonneg hξ this)
    (fun w _ _ => by simp)
    (fun w h1 h2 => by
      have : plateauPsi w = 1 := plateauPsi_eq_one (by simpa using h1) (by simpa using h2)
      show xiGamma p.γ * (t * plateauPsi w) = _
      rw [this, mul_one])
    (mul_nonneg hξ ht)
    (fun u' v' hu'' hv'' => annulusGap_le_dist (p.D f) hu'' hv'') hu' hv'
  rw [hW (t • testCont plateauPsi)] at key
  refine le_trans ?_ key
  simp only [Real.exp_zero]
  exact le_add_self
