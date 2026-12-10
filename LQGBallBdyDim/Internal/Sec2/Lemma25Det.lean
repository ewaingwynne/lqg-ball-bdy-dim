import LQGBallBdyDim.Infrastructure.WeylAnnulus

/-!
# Lemma 2.5 (deterministic core): the `θ`-derivative bound across a round annulus

Gwynne, arXiv:1909.08588, Lemma 2.5, proved by near-minimizing paths and weighted lengths
(AUTO-5, S1-20), see `Infrastructure/WeylAnnulus.lean`.

Setting.  `D` is a continuous metric on `ℂ`; `D' : C(ℂ, ℝ) → ContMetric` is a family of continuous
metrics ("`D_{h+f}`") satisfying the Weyl-scaling identity `e^{ξ f}·D = D' f`, written
`hweyl : ∀ f z w, weylScale ξ f D z w = ENNReal.ofReal ((D' f).1 (z, w))`.  For a probabilistic
`D_h` this is exactly Axiom III (`IsStrongLQGMetric.weyl`) at the sample point `ω`, with
`D = D (h ω)` and `D' f = D (addFun (h ω) f)`.

For a bump `φ` (`0 ≤ φ ≤ 1`, `φ = 1` on the closed round annulus `{r ≤ |w - c| ≤ ρ}`, `r < ρ`) and
sets `K₁ ⊆ {|· - c| ≤ r}`, `K₂ ⊆ {|· - c| ≥ ρ}` we put `θ(x) := D'(x φ)(K₁, K₂)`
(`weylTheta`, `[0, ∞]`-valued; `weylThetaR` its real version, finite for nonempty `K₁, K₂`).
`K₁` (resp. `K₂`) lies in the bounded (resp. unbounded) component of the complement of the
annulus when `K₁ ⊆ {|· - c| < r}` (resp. `K₂ ⊆ {|· - c| > ρ}`), so this is the paper's setting
(S1-19: the annulus is round).  Compactness of `K₁, K₂` is not needed.

Results (`ξ ≥ 0`, `x ≤ y`, `κ` a lower bound of `D` between the two boundary circles):
* `weylTheta_add_le`: `θ x + (e^{ξ y} - e^{ξ x}) κ ≤ θ y`  (paper (2.12));
* `weylTheta_le_mul`: `θ y ≤ e^{ξ (y - x)} θ x`;
* `weylThetaR_strictMono`, `weylThetaR_locallyLipschitz`, `weylThetaR_ae_deriv_ge`:
  strict monotonicity, local Lipschitz continuity, and `θ' x ≥ ξ e^{ξ x} D(∂_in A, ∂_out A)` a.e.;
* `volume_sublevel_le`: `|{x ≥ 0 : θ x ∈ [s - δ, s + δ]}| ≤ 2 δ / (ξ κ)`, the derivative-free form
  used for Lemma 2.4 (it needs only `θ y - θ x ≥ ξ (y - x) κ`, and every consumer in §2 uses this
  form; the a.e. derivative form is provided for §5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.MetricGeometry Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- `D(A, B) = inf_{u ∈ A, v ∈ B} D(u, v)` as an infimum of real distances. -/
theorem setDist_eq_iInf_ofReal (D : ContMetric) (A B : Set ℂ) :
    Blueprint.setDist D A B = ⨅ z ∈ A, ⨅ w ∈ B, ENNReal.ofReal (D.1 (z, w)) := by
  unfold Blueprint.setDist
  rw [setEDist_eq_iInf]
  simp only [iInf_image, edist_dist]
  rfl

/-- `θ(x) = D_{h + x φ}(K₁, K₂)`, with `D_{h+f}` given by the family `D'`; values in `[0, ∞]`. -/
def weylTheta (D' : C(ℂ, ℝ) → ContMetric) (φ : C(ℂ, ℝ)) (K₁ K₂ : Set ℂ) (x : ℝ) : ℝ≥0∞ :=
  Blueprint.setDist (D' (x • φ)) K₁ K₂

/-- The real-valued `θ` (finite as soon as `K₁, K₂` are nonempty, `weylTheta_ne_top`). -/
def weylThetaR (D' : C(ℂ, ℝ) → ContMetric) (φ : C(ℂ, ℝ)) (K₁ K₂ : Set ℂ) (x : ℝ) : ℝ :=
  (weylTheta D' φ K₁ K₂ x).toReal

theorem contMetric_nonneg (D : ContMetric) (z w : ℂ) : 0 ≤ D.1 (z, w) :=
  dist_nonneg (x := D.pt z) (y := D.pt w)

theorem smul_apply_eq (x : ℝ) (φ : C(ℂ, ℝ)) (w : ℂ) : (x • φ) w = x * φ w := rfl

section Core

variable {D : ContMetric} {D' : C(ℂ, ℝ) → ContMetric} {ξ : ℝ}
  (hweyl : ∀ (f : C(ℂ, ℝ)) (z w : ℂ),
    weylScale ξ f D z w = ENNReal.ofReal ((D' f).1 (z, w)))
  {c : ℂ} {r ρ : ℝ} {φ : C(ℂ, ℝ)} {K₁ K₂ : Set ℂ}

include hweyl in
theorem weylTheta_eq_iInf (x : ℝ) :
    weylTheta D' φ K₁ K₂ x = ⨅ z ∈ K₁, ⨅ w ∈ K₂, weylScale ξ (x • φ) D z w := by
  unfold weylTheta
  rw [setDist_eq_iInf_ofReal]
  simp only [hweyl]

theorem weylTheta_ne_top (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) (x : ℝ) :
    weylTheta D' φ K₁ K₂ x ≠ ∞ := by
  obtain ⟨z, hz⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  have : weylTheta D' φ K₁ K₂ x ≤ ENNReal.ofReal ((D' (x • φ)).1 (z, w)) := by
    unfold weylTheta
    rw [setDist_eq_iInf_ofReal]
    exact (iInf₂_le z hz).trans (iInf₂_le w hw)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

include hweyl in
/-- **Paper (2.12)**, in the form `θ x + (e^{ξ y} - e^{ξ x}) κ ≤ θ y` (AUTO-5 route). -/
theorem weylTheta_add_le (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖) {x y κ : ℝ} (hxy : x ≤ y)
    (hκ : ∀ u v : ℂ, ‖u - c‖ = r → ‖v - c‖ = ρ → κ ≤ D.1 (u, v)) :
    weylTheta D' φ K₁ K₂ x + ENNReal.ofReal ((Real.exp (ξ * y) - Real.exp (ξ * x)) * κ) ≤
      weylTheta D' φ K₁ K₂ y := by
  rw [weylTheta_eq_iInf hweyl y]
  refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => ?_
  have h1 : weylTheta D' φ K₁ K₂ x ≤ weylScale ξ (x • φ) D z w := by
    rw [weylTheta_eq_iInf hweyl x]; exact (iInf₂_le z hz).trans (iInf₂_le w hw)
  refine (add_le_add h1 le_rfl).trans ?_
  refine weylScale_add_le_annulus D hrρ (a := ξ * x) (b := ξ * y) ?_ ?_ ?_ ?_ hκ (hK₁ z hz)
    (hK₂ w hw)
  · intro w'
    simp only [smul_apply_eq]
    nlinarith [mul_nonneg (mul_nonneg hξ (sub_nonneg.2 hxy)) (hφ0 w')]
  · intro w' h1 h2; simp only [smul_apply_eq, hφA w' h1 h2, mul_one]
  · intro w' h1 h2; simp only [smul_apply_eq, hφA w' h1 h2, mul_one]
  · exact mul_le_mul_of_nonneg_left hxy hξ

include hweyl in
/-- `θ y ≤ e^{ξ (y - x)} θ x` for `x ≤ y` (`0 ≤ φ ≤ 1`). -/
theorem weylTheta_le_mul (hξ : 0 ≤ ξ) (hφ1 : ∀ w, φ w ≤ 1) {x y : ℝ}
    (hxy : x ≤ y) :
    weylTheta D' φ K₁ K₂ y ≤
      ENNReal.ofReal (Real.exp (ξ * (y - x))) * weylTheta D' φ K₁ K₂ x := by
  have hK0 : ENNReal.ofReal (Real.exp (ξ * (y - x))) ≠ 0 := by simpa using Real.exp_pos _
  have hKt : ENNReal.ofReal (Real.exp (ξ * (y - x))) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hK0 hKt, weylTheta_eq_iInf hweyl x]
  refine le_iInf₂ fun z hz => le_iInf₂ fun w hw => ?_
  rw [ENNReal.inv_mul_le_iff hK0 hKt]
  have h1 : weylTheta D' φ K₁ K₂ y ≤ weylScale ξ (y • φ) D z w := by
    rw [weylTheta_eq_iInf hweyl y]; exact (iInf₂_le z hz).trans (iInf₂_le w hw)
  refine h1.trans (weylScale_le_mul_of_le D (k := ξ * (y - x)) ?_ z w)
  intro w'
  simp only [smul_apply_eq]
  have : ξ * (y - x) * (φ w' - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hξ (sub_nonneg.2 hxy)) (by linarith [hφ1 w'])
  nlinarith


include hweyl in
/-- Real form of `weylTheta_add_le` (nonempty `K₁, K₂`). -/
theorem weylThetaR_add_le (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) {x y κ : ℝ} (hxy : x ≤ y)
    (hκ : ∀ u v : ℂ, ‖u - c‖ = r → ‖v - c‖ = ρ → κ ≤ D.1 (u, v)) :
    weylThetaR D' φ K₁ K₂ x + (Real.exp (ξ * y) - Real.exp (ξ * x)) * κ ≤
      weylThetaR D' φ K₁ K₂ y := by
  have hE := weylTheta_add_le hweyl hξ hrρ hφ0 hφA hK₁ hK₂ hxy hκ
  have hyt := weylTheta_ne_top (D' := D') (φ := φ) h₁ h₂ y
  have hxt := weylTheta_ne_top (D' := D') (φ := φ) h₁ h₂ x
  have := ENNReal.toReal_mono hyt hE
  rw [ENNReal.toReal_add hxt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal'] at this
  unfold weylThetaR
  have h3 : (Real.exp (ξ * y) - Real.exp (ξ * x)) * κ ≤
      max ((Real.exp (ξ * y) - Real.exp (ξ * x)) * κ) 0 := le_max_left _ _
  linarith

include hweyl in
/-- Real form of `weylTheta_le_mul`. -/
theorem weylThetaR_le_mul (hξ : 0 ≤ ξ) (hφ1 : ∀ w, φ w ≤ 1)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) {x y : ℝ} (hxy : x ≤ y) :
    weylThetaR D' φ K₁ K₂ y ≤
      Real.exp (ξ * (y - x)) * weylThetaR D' φ K₁ K₂ x := by
  have hE := weylTheta_le_mul hweyl hξ hφ1 (K₁ := K₁) (K₂ := K₂) hxy
  have hxt := weylTheta_ne_top (D' := D') (φ := φ) h₁ h₂ x
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hxt) hE
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

include hweyl in
/-- `θ` is monotone for `ξ ≥ 0`, `φ ≥ 0`. -/
theorem weylThetaR_monotone (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : Monotone (weylThetaR D' φ K₁ K₂) := by
  intro x y hxy
  have := weylThetaR_add_le hweyl hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂ hxy
    (κ := 0) (fun u v _ _ => contMetric_nonneg D u v)
  simpa using this

end Core

/-! ### The boundary gap `D(∂_in A, ∂_out A)` -/

/-- `D_h(∂_in A, ∂_out A)` for the round annulus `A = {r ≤ |· - c| ≤ ρ}`, as a real number. -/
def annulusGap (D : ContMetric) (c : ℂ) (r ρ : ℝ) : ℝ :=
  (Blueprint.setDist D (Metric.sphere c r) (Metric.sphere c ρ)).toReal

theorem annulusGap_le_dist (D : ContMetric) {c : ℂ} {r ρ : ℝ} {u v : ℂ} (hu : ‖u - c‖ = r)
    (hv : ‖v - c‖ = ρ) : annulusGap D c r ρ ≤ D.1 (u, v) := by
  unfold annulusGap
  have hu' : u ∈ Metric.sphere c r := by simpa [mem_sphere_iff_norm] using hu
  have hv' : v ∈ Metric.sphere c ρ := by simpa [mem_sphere_iff_norm] using hv
  have h : Blueprint.setDist D (Metric.sphere c r) (Metric.sphere c ρ) ≤
      ENNReal.ofReal (D.1 (u, v)) := by
    rw [setDist_eq_iInf_ofReal]; exact (iInf₂_le u hu').trans (iInf₂_le v hv')
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (contMetric_nonneg D u v))

/-- The boundary gap is positive: two disjoint compact circles at positive `D`-distance. -/
theorem annulusGap_pos (D : ContMetric) {c : ℂ} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) :
    0 < annulusGap D c r ρ := by
  have hA : (Metric.sphere c r).Nonempty := NormedSpace.sphere_nonempty.2 hr
  have hB : (Metric.sphere c ρ).Nonempty := NormedSpace.sphere_nonempty.2 (hr.trans hrρ.le)
  obtain ⟨x, hx, y, hy, hxy⟩ := IsCompact.exists_setEDist_eq_edist
    ((isCompact_sphere c r).image D.continuous_pt) ((isCompact_sphere c ρ).image D.continuous_pt)
    (hA.image _) (hB.image _)
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have hset : Blueprint.setDist D (Metric.sphere c r) (Metric.sphere c ρ) =
      ENNReal.ofReal (D.1 (u, v)) := by
    unfold Blueprint.setDist; rw [hxy, edist_dist]; rfl
  unfold annulusGap
  rw [hset, ENNReal.toReal_ofReal (contMetric_nonneg D u v)]
  refine lt_of_le_of_ne (contMetric_nonneg D u v) fun h0 => ?_
  have := D.2.eq_of_eq_zero u v h0.symm
  rw [mem_sphere_iff_norm] at hu hv
  subst this
  linarith

section Consequences

variable {D : ContMetric} {D' : C(ℂ, ℝ) → ContMetric} {ξ : ℝ}
  (hweyl : ∀ (f : C(ℂ, ℝ)) (z w : ℂ),
    weylScale ξ f D z w = ENNReal.ofReal ((D' f).1 (z, w)))
  {c : ℂ} {r ρ : ℝ} {φ : C(ℂ, ℝ)} {K₁ K₂ : Set ℂ}

include hweyl in
/-- **Lemma 2.5, strict monotonicity**: `θ(y) - θ(x) ≥ (e^{ξ y} - e^{ξ x}) D(∂_in A, ∂_out A) > 0`. -/
theorem weylThetaR_sub_ge (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) {x y : ℝ} (hxy : x ≤ y) :
    (Real.exp (ξ * y) - Real.exp (ξ * x)) * annulusGap D c r ρ ≤
      weylThetaR D' φ K₁ K₂ y - weylThetaR D' φ K₁ K₂ x := by
  have := weylThetaR_add_le hweyl hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂ hxy
    (κ := annulusGap D c r ρ) (fun u v hu hv => annulusGap_le_dist D hu hv)
  linarith

include hweyl in
theorem weylThetaR_strictMono (hξ : 0 < ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : StrictMono (weylThetaR D' φ K₁ K₂) := by
  have hr : 0 ≤ r := by
    obtain ⟨z, hz⟩ := h₁; exact (norm_nonneg _).trans (hK₁ z hz)
  intro x y hxy
  have h := weylThetaR_sub_ge hweyl hξ.le hrρ hφ0 hφA hK₁ hK₂ h₁ h₂ hxy.le
  have hpos : 0 < (Real.exp (ξ * y) - Real.exp (ξ * x)) * annulusGap D c r ρ :=
    mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith))) (annulusGap_pos D hr hrρ)
  linarith

include hweyl in
/-- **Lemma 2.5, Lipschitz bound** on `[a, b]`. -/
theorem weylThetaR_lipschitzOn (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφ1 : ∀ w, φ w ≤ 1)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) (a b : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (weylThetaR D' φ K₁ K₂) (Icc a b) := by
  have hmono := weylThetaR_monotone hweyl hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂
  have hnn : ∀ x, 0 ≤ weylThetaR D' φ K₁ K₂ x := fun x => ENNReal.toReal_nonneg
  refine ⟨⟨ξ * Real.exp (ξ * (b - a)) * weylThetaR D' φ K₁ K₂ b, by
    have := hnn b; positivity⟩, ?_⟩
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      dist (weylThetaR D' φ K₁ K₂ x) (weylThetaR D' φ K₁ K₂ y) ≤
        ξ * Real.exp (ξ * (b - a)) * weylThetaR D' φ K₁ K₂ b * dist x y := by
    intro x hx y hy hxy
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hmono hxy]),
      abs_of_nonpos (by linarith)]
    have h1 := weylThetaR_le_mul hweyl hξ hφ1 h₁ h₂ hxy
    have hxb := hmono hx.2
    have ht : Real.exp (ξ * (y - x)) - 1 ≤ ξ * (y - x) * Real.exp (ξ * (y - x)) := by
      have := Real.add_one_le_exp (-(ξ * (y - x)))
      have h2 := Real.exp_pos (ξ * (y - x))
      have h3 : Real.exp (-(ξ * (y - x))) * Real.exp (ξ * (y - x)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hexp : Real.exp (ξ * (y - x)) ≤ Real.exp (ξ * (b - a)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.1, hy.2]) hξ)
    have hnx := hnn x
    have hyx : 0 ≤ ξ * (y - x) := mul_nonneg hξ (by linarith)
    have hb := hmono hx.2
    have hb' := hnn b
    have hstep1 : weylThetaR D' φ K₁ K₂ y - weylThetaR D' φ K₁ K₂ x ≤
        (Real.exp (ξ * (y - x)) - 1) * weylThetaR D' φ K₁ K₂ x := by nlinarith
    have hstep2 : (Real.exp (ξ * (y - x)) - 1) * weylThetaR D' φ K₁ K₂ x ≤
        (ξ * (y - x) * Real.exp (ξ * (y - x))) * weylThetaR D' φ K₁ K₂ x :=
      mul_le_mul_of_nonneg_right ht hnx
    have hstep3 : (ξ * (y - x) * Real.exp (ξ * (y - x))) * weylThetaR D' φ K₁ K₂ x ≤
        (ξ * (y - x) * Real.exp (ξ * (b - a))) * weylThetaR D' φ K₁ K₂ b :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp hyx) hb hnx
        (mul_nonneg hyx (Real.exp_pos _).le)
    have : -(weylThetaR D' φ K₁ K₂ x - weylThetaR D' φ K₁ K₂ y) ≤
        ξ * Real.exp (ξ * (b - a)) * weylThetaR D' φ K₁ K₂ b * -(x - y) := by
      nlinarith
    exact this
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [dist_comm, dist_comm x y]; exact key y hy x hx hxy


include hweyl in
/-- **Lemma 2.5, local Lipschitz continuity** of `θ`. -/
theorem weylThetaR_locallyLipschitz (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφ1 : ∀ w, φ w ≤ 1)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) : LocallyLipschitz (weylThetaR D' φ K₁ K₂) := by
  intro x
  obtain ⟨K, hK⟩ := weylThetaR_lipschitzOn hweyl hξ hrρ hφ0 hφ1 hφA hK₁ hK₂ h₁ h₂ (x - 1) (x + 1)
  exact ⟨K, Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), hK⟩

include hweyl in
/-- **Lemma 2.5, (2.10)**: for Lebesgue-a.e. `x`, `θ` is differentiable at `x` and
`θ'(x) ≥ ξ e^{ξ x} D(∂_in A, ∂_out A)`. -/
theorem weylThetaR_ae_deriv_ge (hξ : 0 ≤ ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ (weylThetaR D' φ K₁ K₂) x ∧
      ξ * Real.exp (ξ * x) * annulusGap D c r ρ ≤ deriv (weylThetaR D' φ K₁ K₂) x := by
  have hmono := weylThetaR_monotone hweyl hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂
  filter_upwards [hmono.ae_differentiableAt] with x hx
  refine ⟨hx, ?_⟩
  set θ := weylThetaR D' φ K₁ K₂ with hθ
  set κ := annulusGap D c r ρ with hκ
  have hd : HasDerivAt θ (deriv θ x) x := hx.hasDerivAt
  have hg : HasDerivAt (fun y => Real.exp (ξ * y) * κ) (ξ * Real.exp (ξ * x) * κ) x := by
    have := ((hasDerivAt_id x).const_mul ξ).exp.mul_const κ
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  have t1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono x (fun y (hy : y ∈ Ioi x) => ne_of_gt hy))
  have t2 := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left
    (nhdsWithin_mono x (fun y (hy : y ∈ Ioi x) => ne_of_gt hy))
  refine le_of_tendsto_of_tendsto t2 t1 ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : x < y := hy
  have := weylThetaR_sub_ge hweyl hξ hrρ hφ0 hφA hK₁ hK₂ h₁ h₂ hy'.le
  simp only [slope_def_field, hθ, hκ]
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hy').le

end Consequences

/-! ### A derivative-free form: measure of a sublevel slab -/

/-- A set `E ⊆ [0, ∞)` of pairwise distance at most `C` has measure at most `C`. -/
theorem volume_le_of_pairwise_le {E : Set ℝ} (hE : E ⊆ Ici 0) {C : ℝ}
    (h : ∀ x ∈ E, ∀ y ∈ E, y ≤ x + C) : volume E ≤ ENNReal.ofReal C := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  set a := sInf E with ha
  have hbdd : BddBelow E := ⟨0, fun x hx => hE hx⟩
  have hsub : E ⊆ Icc a (a + C) := by
    intro y hy
    refine ⟨csInf_le hbdd hy, ?_⟩
    have : y - C ≤ a := le_csInf hne fun x hx => by linarith [h x hx y hy]
    linarith
  calc volume E ≤ volume (Icc a (a + C)) := measure_mono hsub
    _ = ENNReal.ofReal C := by rw [Real.volume_Icc]; congr 1; ring

section Slab

variable {D : ContMetric} {D' : C(ℂ, ℝ) → ContMetric} {ξ : ℝ}
  (hweyl : ∀ (f : C(ℂ, ℝ)) (z w : ℂ),
    weylScale ξ f D z w = ENNReal.ofReal ((D' f).1 (z, w)))
  {c : ℂ} {r ρ : ℝ} {φ : C(ℂ, ℝ)} {K₁ K₂ : Set ℂ}

include hweyl in
/-- **Derivative-free form of (2.10)** (consumer: Lemma 2.4).  For `κ > 0` a lower bound of
`D` between the two boundary circles, `ξ > 0`, and `s, δ`:
`|{x ≥ 0 : θ(x) ∈ [s - δ, s + δ]}| ≤ 2 δ / (ξ κ)`. -/
theorem volume_sublevel_le (hξ : 0 < ξ) (hrρ : r < ρ) (hφ0 : ∀ w, 0 ≤ φ w)
    (hφA : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → φ w = 1)
    (hK₁ : ∀ z ∈ K₁, ‖z - c‖ ≤ r) (hK₂ : ∀ w ∈ K₂, ρ ≤ ‖w - c‖)
    (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ u v : ℂ, ‖u - c‖ = r → ‖v - c‖ = ρ → κ ≤ D.1 (u, v)) (s δ : ℝ) :
    volume {x : ℝ | 0 ≤ x ∧ weylThetaR D' φ K₁ K₂ x ∈ Icc (s - δ) (s + δ)} ≤
      ENNReal.ofReal (2 * δ / (ξ * κ)) := by
  have hpair : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, x ≤ y →
      weylThetaR D' φ K₁ K₂ x ∈ Icc (s - δ) (s + δ) →
      weylThetaR D' φ K₁ K₂ y ∈ Icc (s - δ) (s + δ) → y ≤ x + 2 * δ / (ξ * κ) := by
    intro x hx y hxy hθx hθy
    have h := weylThetaR_add_le hweyl hξ.le hrρ hφ0 hφA hK₁ hK₂ h₁ h₂ hxy hκ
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

end Slab

end LQGBallBdyDim
