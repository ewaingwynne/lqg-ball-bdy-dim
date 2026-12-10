import LQGBallBdyDim.Internal.Sec6.Sec64.Defs
import LQGBallBdyDim.Internal.Sec6.Lemma61
import LQGBallBdyDim.Internal.Sec6.Lemma63

/-!
# §6.4: transport of metric events along `u ↦ ε u + z`

Deterministic and a.s. statements used for the translation and scale invariance of the probabilities of the
events of §6.4 (Lemma 6.8).  With `ψ(u) = ε u + z`, `h̃ = h(ε·+z) - h_ε(z)` (`rescaledField`):

* `affEquiv`, images of spheres and annuli (`affEquiv_image_sphere`, `affEquiv_image_annulus`);
* `setDist_image_eq`, `internalDiam_image_eq`: invariance of `D(·,·)`-set distances / internal diameters
  under an isometric reparametrisation (the latter from `internal_image_eq`);
* `ae_dist_affine`: a.s. `D_h(ψ x, ψ y) = e^{ξ(Q log ε + h_ε(z))} D_{h̃}(x, y)` (Axioms III and IV);
* `ae_cond3_iff`: a.s. `h ∈ E^3_{z,j}` iff `h̃ ∈` the event of Lemma 6.1 with radii `(4, 5, 11/2, 6)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- the similarity `u ↦ r u + z` as an equivalence of `ℂ` -/
def affEquiv (r : ℝ) (hr : 0 < r) (z : ℂ) : ℂ ≃ ℂ where
  toFun x := (r : ℂ) * x + z
  invFun x := (x - z) / r
  left_inv x := by
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    simp only; field_simp; ring
  right_inv x := by
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    simp only; field_simp; ring

theorem affEquiv_apply {r : ℝ} (hr : 0 < r) (z x : ℂ) : affEquiv r hr z x = (r : ℂ) * x + z := rfl

theorem norm_affEquiv_sub {r : ℝ} (hr : 0 < r) (z x : ℂ) : ‖affEquiv r hr z x - z‖ = r * ‖x‖ := by
  rw [affEquiv_apply, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem norm_affEquiv_symm {r : ℝ} (hr : 0 < r) (z x : ℂ) : ‖(affEquiv r hr z).symm x‖ = ‖x - z‖ / r := by
  show ‖(x - z) / (r : ℂ)‖ = _
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem affEquiv_image_sphere {r : ℝ} (hr : 0 < r) (z : ℂ) (s : ℝ) :
    affEquiv r hr z '' sphere (0 : ℂ) s = sphere z (r * s) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_sphere_iff_norm, norm_affEquiv_sub, (mem_sphere_zero_iff_norm.1 hu)]
  · intro hx
    refine ⟨(affEquiv r hr z).symm x, ?_, (affEquiv r hr z).apply_symm_apply x⟩
    rw [mem_sphere_zero_iff_norm, norm_affEquiv_symm, mem_sphere_iff_norm.1 hx]
    field_simp

theorem affEquiv_image_annulus {r : ℝ} (hr : 0 < r) (z : ℂ) (a b : ℝ) :
    affEquiv r hr z '' (Blueprint.annulus 0 a b : Set ℂ) = (Blueprint.annulus z (r * a) (r * b) : Set ℂ) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : a < ‖u - 0‖ ∧ ‖u - 0‖ < b := hu
    rw [sub_zero] at hu'
    show r * a < ‖affEquiv r hr z u - z‖ ∧ ‖affEquiv r hr z u - z‖ < r * b
    rw [norm_affEquiv_sub]
    exact ⟨mul_lt_mul_of_pos_left hu'.1 hr, mul_lt_mul_of_pos_left hu'.2 hr⟩
  · intro hx
    have hx' : r * a < ‖x - z‖ ∧ ‖x - z‖ < r * b := hx
    refine ⟨(affEquiv r hr z).symm x, ?_, (affEquiv r hr z).apply_symm_apply x⟩
    show a < ‖(affEquiv r hr z).symm x - 0‖ ∧ ‖(affEquiv r hr z).symm x - 0‖ < b
    rw [sub_zero, norm_affEquiv_symm, lt_div_iff₀ hr, div_lt_iff₀ hr]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

theorem setDist_image_eq {X Y : ContMetric} (ψ : ℂ ≃ ℂ) (hXY : ∀ x y : ℂ, Y.1 (ψ x, ψ y) = X.1 (x, y))
    (B C : Set ℂ) : Blueprint.setDist Y (ψ '' B) (ψ '' C) = Blueprint.setDist X B C := by
  unfold Blueprint.setDist
  rw [MetricGeometry.setEDist_eq_iInf, MetricGeometry.setEDist_eq_iInf]
  simp only [← image_comp, iInf_image]
  refine iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => ?_
  show edist (Y.pt (ψ x)) (Y.pt (ψ y)) = edist (X.pt x) (X.pt y)
  rw [edist_dist, edist_dist]
  congr 1
  exact hXY x y

theorem internalDiam_image_eq {X Y : ContMetric} (ψ : ℂ ≃ ℂ)
    (hXY : ∀ x y : ℂ, Y.1 (ψ x, ψ y) = X.1 (x, y)) (S W : Set ℂ) :
    Blueprint.internalDiam Y (ψ '' S) (ψ '' W) = Blueprint.internalDiam X S W := by
  unfold Blueprint.internalDiam
  simp only [iSup_image]
  refine iSup_congr fun u => iSup_congr fun _ => iSup_congr fun v => iSup_congr fun _ => ?_
  exact internal_image_eq ψ hXY W u v


/-- Axioms III and IV: a.s. `D_h(ψ x, ψ y) = D_{ĥ}(x, y)` with `ĥ = h(ε·+z) + Q log ε`, and
`D_ĥ = e^{ξ(Q log ε + h_ε(z))} D_{h̃}` for `ψ = u ↦ ε u + z`, `h̃ = h(ε·+z) - h_ε(z)`. -/
theorem ae_dist_affine {γ : ℝ} {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ∀ᵐ ω ∂P, (∀ x y : ℂ, (D (h ω)).1 (affEquiv ε hε z x, affEquiv ε hε z y) =
      (D (addConst (affineComp ε z (h ω)) (Q γ * Real.log ε))).1 (x, y)) ∧
      ∀ x y : ℂ, (D (addConst (affineComp ε z (h ω)) (Q γ * Real.log ε))).1 (x, y) =
        Real.exp (xiGamma γ * (Q γ * Real.log ε + circleAvg (h ω) ε z)) *
          (D (rescaledField ε z (h ω))).1 (x, y) := by
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh
  have hres := isWholePlaneGFF_rescaledField hh hε z
  filter_upwards [hD.coord P h hgp ε hε z,
    hD.ae_dist_addConst (GM.Tight.isGFFPlusCont_of_wp hres)] with ω hco hsc
  refine ⟨fun x y => hco x y, fun x y => ?_⟩
  have e : addConst (affineComp ε z (h ω)) (Q γ * Real.log ε) =
      addConst (rescaledField ε z (h ω)) (Q γ * Real.log ε + circleAvg (h ω) ε z) := by
    unfold rescaledField
    rw [GFFLaw.addConst_addConst]
    congr 1; ring
  rw [e]
  exact hsc _ x y

/-- the event of Lemma 6.1 with radii `(4, 5, 11/2, 6)` and `δ = 1/100` (condition 3 in unit scale) -/
def cond3Unit (Dm : DistC → ContMetric) : Set DistC := lem61Event Dm 4 5 6 (11 / 2) (1 / 100)

/-- a.s. the field `h` has the event `E^3_{z,j}` iff `h̃ = h(ε_j·+z) - h_{ε_j}(z)` has the unit event
(translation and scale invariance of condition 3). -/
theorem ae_cond3_iff {γ : ℝ} (p : EvPar) (hD : IsStrongLQGMetric γ p.D) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    ∀ᵐ ω ∂P, (h ω ∈ cond3 p z j ↔ rescaledField (epsJ j) z (h ω) ∈ cond3Unit p.D) := by
  have hε := epsJ_pos j
  filter_upwards [ae_dist_affine hD hh hε z] with ω ⟨hco, hsc⟩
  set ε := epsJ j with hεdef
  set e := Real.exp (xiGamma γ * (Q γ * Real.log ε + circleAvg (h ω) ε z)) with he
  have hepos : 0 < e := Real.exp_pos _
  set ψ := affEquiv ε hε z with hψ
  have h1 : (sphere z (11 * ε / 2)) = ψ '' sphere (0 : ℂ) (11 / 2) := by
    rw [hψ, affEquiv_image_sphere]; congr 1; ring
  have h2 : (Blueprint.annulus z (5 * ε) (6 * ε) : Set ℂ) = ψ '' (Blueprint.annulus 0 5 6 : Set ℂ) := by
    rw [hψ, affEquiv_image_annulus, mul_comm ε 5, mul_comm ε 6]
  have h3 : sphere z (4 * ε) = ψ '' sphere (0 : ℂ) 4 := by
    rw [hψ, affEquiv_image_sphere]; congr 1; ring
  have h4 : sphere z (5 * ε) = ψ '' sphere (0 : ℂ) 5 := by
    rw [hψ, affEquiv_image_sphere]; congr 1; ring
  have key := diam_le_setDist_iff_of_scale (Dh := p.D (rescaledField ε z (h ω)))
    (Dg := p.D (addConst (affineComp ε z (h ω)) (Q γ * Real.log ε))) hepos hsc
    (sphere (0 : ℂ) (11 / 2)) (Blueprint.annulus 0 5 6 : Set ℂ) (sphere (0 : ℂ) 4) (sphere (0 : ℂ) 5)
    (ENNReal.ofReal (1 / 100))
  show Blueprint.internalDiam (p.D (h ω)) (sphere z (11 * ε / 2))
      (Blueprint.annulus z (5 * ε) (6 * ε) : Set ℂ) ≤ _ * Blueprint.setDist (p.D (h ω))
        (sphere z (4 * ε)) (sphere z (5 * ε)) ↔ _
  rw [h1, h2, h3, h4, internalDiam_image_eq ψ hco, setDist_image_eq ψ hco]
  exact key

end LQGBallBdyDim
