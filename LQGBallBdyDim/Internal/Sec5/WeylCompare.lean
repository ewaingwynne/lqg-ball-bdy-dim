import LQGBallBdyDim.Internal.Sec5.Basic

/-!
# §5: deterministic comparison tools (Weyl scaling at a fixed field, circle averages of shifts)

Used by Lemmas 5.6, 5.14, 5.15.

* `dist_shift_le`: if `g ≤ k + g'` pointwise and Weyl scaling holds at `f` then
  `D_{f+g}(u, v) ≤ e^{ξ k} D_{f+g'}(u, v)`; `internal_shift_le` is the same for the internal metrics of an open set;
  `setDist_le_mul` passes from pointwise to set distances.
* `CircReg f z r`: the mollified circle averages of `f` converge (a.s. true for a GFF, `ae_circReg`); then
  `circleAvg (f + g)_r(z) = f_r(z) + (classical circle average of g)` for continuous `g`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar}

/-! ### Weyl comparison of the metrics `D_{f+g}` -/

theorem ofReal_dist_shift_le {f : DistC} (hW : WeylScalingAt p f) {g g' : C(ℂ, ℝ)} {k : ℝ}
    (h : ∀ w, xiGamma p.γ * g w ≤ k + xiGamma p.γ * g' w) (u v : ℂ) :
    ENNReal.ofReal ((p.D (addFun f g)).1 (u, v)) ≤
      ENNReal.ofReal (Real.exp k) * ENNReal.ofReal ((p.D (addFun f g')).1 (u, v)) := by
  rw [← hW g u v, ← hW g' u v]
  exact weylScale_le_mul_of_le _ h u v

/-- `D_{f+g}(u,v) ≤ e^{ξ k} D_{f+g'}(u,v)` when `g ≤ k + g'` and `ξ ≥ 0` -/
theorem dist_shift_le {f : DistC} (hW : WeylScalingAt p f) {g g' : C(ℂ, ℝ)} {k : ℝ}
    (h : ∀ w, xiGamma p.γ * g w ≤ k + xiGamma p.γ * g' w) (u v : ℂ) :
    (p.D (addFun f g)).1 (u, v) ≤ Real.exp k * (p.D (addFun f g')).1 (u, v) := by
  have := ofReal_dist_shift_le hW h u v
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at this
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (contMetric_nonneg _ _ _))).1 this

theorem addFun_zero_C (f : DistC) : addFun f (0 : C(ℂ, ℝ)) = f := GM.addFun_zero_eq f

/-- `D_{f+g}(u,v) ≤ e^{ξ L} D_f(u,v)` when `g ≤ L` -/
theorem dist_shift_le_zero {f : DistC} (hW : WeylScalingAt p f) {g : C(ℂ, ℝ)} {L : ℝ}
    (h : ∀ w, g w ≤ L) (hξ : 0 ≤ xiGamma p.γ) (u v : ℂ) :
    (p.D (addFun f g)).1 (u, v) ≤ Real.exp (xiGamma p.γ * L) * (p.D f).1 (u, v) := by
  have := dist_shift_le hW (g := g) (g' := 0) (k := xiGamma p.γ * L) (fun w => by
    simp only [ContinuousMap.zero_apply, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (h w) hξ) u v
  rwa [addFun_zero_C] at this

/-- `D_f(u,v) ≤ e^{ξ L} D_{f+g}(u,v)` when `-L ≤ g` -/
theorem dist_le_shift {f : DistC} (hW : WeylScalingAt p f) {g : C(ℂ, ℝ)} {L : ℝ}
    (h : ∀ w, -L ≤ g w) (hξ : 0 ≤ xiGamma p.γ) (u v : ℂ) :
    (p.D f).1 (u, v) ≤ Real.exp (xiGamma p.γ * L) * (p.D (addFun f g)).1 (u, v) := by
  have := dist_shift_le hW (g := 0) (g' := g) (k := xiGamma p.γ * L) (fun w => by
    simp only [ContinuousMap.zero_apply, mul_zero]
    nlinarith [mul_le_mul_of_nonneg_left (h w) hξ]) u v
  rwa [addFun_zero_C] at this

/-- `weylScaleOn` version of `weylScale_le_mul_of_le`: if `ξ g ≤ k + ξ f` on `U` then
`(e^{ξ g}·D)_U ≤ e^k (e^{ξ f}·D)_U`. -/
theorem weylScaleOn_le_mul_of_le (D : ContMetric) {ξ : ℝ} {f g : C(ℂ, ℝ)} {k : ℝ} {U : Set ℂ}
    (hfg : ∀ w ∈ U, ξ * g w ≤ k + ξ * f w) (z w : ℂ) :
    weylScaleOn ξ g D U z w ≤ ENNReal.ofReal (Real.exp k) * weylScaleOn ξ f D U z w := by
  have hK0 : ENNReal.ofReal (Real.exp k) ≠ 0 := by
    simpa using Real.exp_pos k
  have hKt : ENNReal.ofReal (Real.exp k) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hK0 hKt]
  refine le_weylScaleOn fun L P hL hc hu h0 h1 hUP => ?_
  have hWg : weylScaleOn ξ g D U z w ≤
      ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * g (P t))) :=
    weylScaleOn_le hL hc hu h0 h1 hUP
  have hint : ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * g (P t))) ≤
      ENNReal.ofReal (Real.exp k) * ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * f (P t))) := by
    rw [← lintegral_const_mul' _ _ hKt]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hfg _ (hUP t ht))
  calc (ENNReal.ofReal (Real.exp k))⁻¹ * weylScaleOn ξ g D U z w
      ≤ (ENNReal.ofReal (Real.exp k))⁻¹ *
        (ENNReal.ofReal (Real.exp k) * ∫⁻ t in Icc 0 L,
          ENNReal.ofReal (Real.exp (ξ * f (P t)))) := by gcongr; exact hWg.trans hint
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul]

/-- internal metrics of `D_{f+g}` and `D_{f+g'}` on an open set -/
theorem internal_shift_le {f : DistC} (hW : WeylScalingAt p f) {g g' : C(ℂ, ℝ)} {k : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (h : ∀ w ∈ U, xiGamma p.γ * g w ≤ k + xiGamma p.γ * g' w) (x y : ℂ) :
    (p.D (addFun f g)).internal U x y ≤
      ENNReal.ofReal (Real.exp k) * (p.D (addFun f g')).internal U x y := by
  rw [← weylScaleOn_eq_internal (p.D (addFun f g)) (fun a b => (hW g a b).symm) hU,
    ← weylScaleOn_eq_internal (p.D (addFun f g')) (fun a b => (hW g' a b).symm) hU]
  exact weylScaleOn_le_mul_of_le _ h x y

/-- from a pointwise comparison of metrics to one of set distances -/
theorem setDist_le_mul (D₁ D₂ : ContMetric) {c : ℝ} (hc0 : 0 < c)
    (h : ∀ u v, D₁.1 (u, v) ≤ c * D₂.1 (u, v)) (A B : Set ℂ) :
    Blueprint.setDist D₁ A B ≤ ENNReal.ofReal c * Blueprint.setDist D₂ A B := by
  rw [setDist_eq_iInf_ofReal, setDist_eq_iInf_ofReal]
  have hc0' : ENNReal.ofReal c ≠ 0 := by simpa using hc0
  rw [ENNReal.mul_iInf_of_ne hc0' ENNReal.ofReal_ne_top]
  refine le_iInf fun u => ?_
  rw [ENNReal.mul_iInf_of_ne hc0' ENNReal.ofReal_ne_top]
  refine le_iInf fun hu => ?_
  refine iInf₂_le_of_le u hu ?_
  rw [ENNReal.mul_iInf_of_ne hc0' ENNReal.ofReal_ne_top]
  refine le_iInf fun v => ?_
  rw [ENNReal.mul_iInf_of_ne hc0' ENNReal.ofReal_ne_top]
  refine le_iInf fun hv => ?_
  refine iInf₂_le_of_le v hv ?_
  rw [← ENNReal.ofReal_mul hc0.le]
  exact ENNReal.ofReal_le_ofReal (h u v)

theorem setDist_sphere_ne_top (D : ContMetric) {z : ℂ} {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    Blueprint.setDist D (sphere z r) (sphere z ρ) ≠ ⊤ := by
  obtain ⟨u, hu⟩ : (sphere z r).Nonempty := NormedSpace.sphere_nonempty.2 hr
  obtain ⟨v, hv⟩ : (sphere z ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (D.1 (u, v))) ENNReal.ofReal_ne_top ?_
  rw [setDist_eq_iInf_ofReal]
  exact (iInf₂_le u hu).trans (iInf₂_le v hv)

/-- `annulusGap` version -/
theorem annulusGap_le_mul {D₁ D₂ : ContMetric} {c : ℝ} (hc : 0 < c)
    (h : ∀ u v, D₁.1 (u, v) ≤ c * D₂.1 (u, v)) (z : ℂ) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    annulusGap D₁ z r ρ ≤ c * annulusGap D₂ z r ρ := by
  unfold annulusGap
  have h1 := setDist_le_mul D₁ D₂ hc h (sphere z r) (sphere z ρ)
  have h2 := setDist_sphere_ne_top D₂ (z := z) hr hρ
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h3

/-! ### Circle averages of shifted fields -/

/-- the defining limit of the circle average of `f` over `∂B_r(z)` exists -/
def CircReg (f : DistC) (z : ℂ) (r : ℝ) : Prop :=
  ∃ a : ℝ, Tendsto (fun n => CircleAvg.mollAvg f n z r) atTop (𝓝 a)

theorem circReg_addFun {f : DistC} {z : ℂ} {r : ℝ} (hf : CircReg f z r) (g : C(ℂ, ℝ)) :
    CircReg (addFun f g) z r ∧
      circleAvg (addFun f g) r z = circleAvg f r z + Real.circleAverage g z r := by
  obtain ⟨a, ha⟩ := hf
  have e : addFun f g - ofCont g = f := by simp [addFun]
  have ha' : Tendsto (fun n => CircleAvg.mollAvg (addFun f g - ofCont g) n z r) atTop (𝓝 a) := by
    rw [e]; exact ha
  obtain ⟨h1, h2⟩ := CircleAvg.circleAvg_eq_sub_ofCont_add ha'
  refine ⟨⟨_, h1⟩, ?_⟩
  rw [h2, e]

theorem abs_circleAverage_le {g : C(ℂ, ℝ)} {L : ℝ} (hg : ∀ x, |g x| ≤ L) (z : ℂ) (r : ℝ) :
    |Real.circleAverage g z r| ≤ L := by
  have hi : CircleIntegrable g z r := (g.continuous.comp (continuous_circleMap z r)).intervalIntegrable _ _
  have hc : CircleIntegrable (fun _ : ℂ => (L : ℝ)) z r :=
    (continuous_const.comp (continuous_circleMap z r)).intervalIntegrable _ _
  have hc' : CircleIntegrable (fun _ : ℂ => (-L : ℝ)) z r :=
    (continuous_const.comp (continuous_circleMap z r)).intervalIntegrable _ _
  have h1 := Real.circleAverage_mono hi hc (fun x _ => (abs_le.1 (hg x)).2)
  have h2 := Real.circleAverage_mono hc' hi (fun x _ => (abs_le.1 (hg x)).1)
  rw [Real.circleAverage_const] at h1 h2
  exact abs_le.2 ⟨h2, h1⟩

theorem ae_circReg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, CircReg (h ω) z r :=
  CircleAvg.ae_tendsto_mollAvg hh z hr

end LQGBallBdyDim
