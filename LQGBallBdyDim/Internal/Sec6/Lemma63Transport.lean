import LQGMetric.Metric.WeylLength
import LQGMetric.Metric.InternalOps
import LQGMetric.Blueprint.M2Defs
import Mathlib.Analysis.ConstantSpeed

/-!
# Lemma 6.3 (general case): transport of Weyl scaling and internal metrics along an affine similarity

Deterministic statements: if `ψ : ℂ → ℂ` is a bijection with `D (ψ x, ψ y) = Dh (x, y)` then
* `weylScale ξ F D (ψ u) (ψ v) = weylScale ξ (F ∘ ψ) Dh u v` (`weylScale_pullback_eq`);
* `D'.internal (ψ '' A) (ψ u) (ψ v) = Dh'.internal A u v` if `D'(ψ x, ψ y) = Dh'(x, y)`
  (`internal_image_eq`, from `MetricGeometry.internalEDist_image_of_edist_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace LQGBallBdyDim

theorem eVariationOn_comp_isometry {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {ι : X → Y} (hι : Isometry ι) (f : ℝ → X) (s : Set ℝ) :
    eVariationOn (ι ∘ f) s = eVariationOn f s := by
  unfold eVariationOn
  simp only [Function.comp_apply, hι.edist_eq]

theorem weylScale_le_pullback {ξ : ℝ} (F : C(ℂ, ℝ)) {D Dh : ContMetric} (ψ : C(ℂ, ℂ))
    (hψ : ∀ x y : ℂ, D.1 (ψ x, ψ y) = Dh.1 (x, y)) (u v : ℂ) :
    weylScale ξ F D (ψ u) (ψ v) ≤ weylScale ξ (F.comp ψ) Dh u v := by
  let ι : Dh.Space → D.Space := fun x => ψ x
  have hiso : Isometry ι := by
    refine Isometry.of_dist_eq fun x y => ?_
    show D.1 (ψ x, ψ y) = Dh.1 (x, y)
    exact hψ x y
  refine le_iInf fun L => le_iInf fun P => le_iInf fun hL => le_iInf fun hc => le_iInf fun hu =>
    le_iInf fun h0 => le_iInf fun h1 => ?_
  have hc' : ContinuousOn (D.pt ∘ (ψ ∘ P)) (Icc 0 L) :=
    show ContinuousOn (ι ∘ (Dh.pt ∘ P)) (Icc 0 L) from hiso.continuous.comp_continuousOn hc
  have hu' : HasUnitSpeedOn (D.pt ∘ (ψ ∘ P)) (Icc 0 L) := by
    intro x hx y hy
    have := hu hx hy
    have e : eVariationOn (D.pt ∘ (ψ ∘ P)) (Icc 0 L ∩ Icc x y) =
        eVariationOn (Dh.pt ∘ P) (Icc 0 L ∩ Icc x y) :=
      eVariationOn_comp_isometry (ι := ι) hiso (Dh.pt ∘ P) _
    rw [e]; exact this
  have := weylScaleOn_le (ξ := ξ) (f := F) (D := D) (U := univ) hL hc' hu'
    (show (ψ ∘ P) 0 = ψ u by simp [h0]) (show (ψ ∘ P) L = ψ v by simp [h1]) (fun _ _ => mem_univ _)
  rw [weylScaleOn_univ] at this
  exact this

theorem weylScale_pullback_eq {ξ : ℝ} (F : C(ℂ, ℝ)) {D Dh : ContMetric} (ψ ψ' : C(ℂ, ℂ))
    (hψ : ∀ x y : ℂ, D.1 (ψ x, ψ y) = Dh.1 (x, y))
    (hψ' : ∀ x y : ℂ, Dh.1 (ψ' x, ψ' y) = D.1 (x, y)) (hl : ∀ x, ψ' (ψ x) = x)
    (hr : ∀ x, ψ (ψ' x) = x) (u v : ℂ) :
    weylScale ξ F D (ψ u) (ψ v) = weylScale ξ (F.comp ψ) Dh u v := by
  refine le_antisymm (weylScale_le_pullback F ψ hψ u v) ?_
  have := weylScale_le_pullback (ξ := ξ) (F.comp ψ) ψ' hψ' (ψ u) (ψ v)
  rw [hl, hl] at this
  refine this.trans (le_of_eq ?_)
  have e : (F.comp ψ).comp ψ' = F := by
    ext x; simp [hr]
  rw [e]

theorem internal_image_eq {X Y : ContMetric} (ψ : ℂ ≃ ℂ)
    (hXY : ∀ x y : ℂ, Y.1 (ψ x, ψ y) = X.1 (x, y)) (A : Set ℂ) (u v : ℂ) :
    Y.internal (ψ '' A) (ψ u) (ψ v) = X.internal A u v := by
  let e : X.Space ≃ Y.Space := ψ
  have he : ∀ x y : X.Space, edist (e x) (e y) = (1 : ℝ≥0∞) * edist x y := fun x y => by
    rw [one_mul, edist_dist, edist_dist]
    congr 1
    exact hXY x y
  have h := internalEDist_image_of_edist_eq e one_ne_zero ENNReal.one_ne_top he (X.pt '' A) u v
  unfold ContMetric.internal
  have hs : Y.pt '' (ψ '' A) = e '' (X.pt '' A) := by
    rw [image_image, image_image]
    rfl
  rw [hs, one_mul] at *
  exact h

end LQGBallBdyDim
