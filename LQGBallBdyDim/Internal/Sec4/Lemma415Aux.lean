import LQGBallBdyDim.Internal.Sec4.Lemma414
import LQGMetric.Metric.WeylLength
import LQGMetric.Papers.LM.L4_Meas

/-!
# §4.3: deterministic tools for Lemma 4.15

* `cband z a b = {w | a ≤ ‖w - z‖ ≤ b}`, `bandDiam D S = sup_{x,y ∈ S} D(x,y)`;
  `bandDiam_union_le` (triangle inequality through a common point), `bandDiam_cband_le_internalDiam`
  (the closed band is bounded by the internal diameter of the open annulus: continuity of `D`),
  `bandDiam_layers_le` (chain over the layers `[ε_{j+1}, ε_j] = [ε_{j+1}, ε_j/3] ∪ [ε_j/3, ε_j/2] ∪ [ε_j/2, ε_j]`,
  audit S2-G9);
* `setDist_sphere_le_dist`: crossing of concentric circles (length metrics);
* `abs_harmInExt_le`, `abs_harmOutExt_le`: the bounds of condition 9 (rational points) extend to the whole
  open annulus for the continuous extensions (given convergence of the Fourier series);
* `internalDiam_le_of_weyl`: Weyl scaling comparison of internal diameters (Axiom III, pointwise form).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology MetricGeometry
open scoped ENNReal

namespace LQGBallBdyDim

/-! ### Closed bands and their diameters -/

/-- the closed band `{a ≤ ‖w - z‖ ≤ b}` -/
def cband (z : ℂ) (a b : ℝ) : Set ℂ := {w | a ≤ ‖w - z‖ ∧ ‖w - z‖ ≤ b}

/-- `sup_{x,y ∈ S} D(x, y)` -/
def bandDiam (D : ContMetric) (S : Set ℂ) : ℝ≥0∞ := ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal (D.1 (x, y))

theorem ofReal_le_bandDiam (D : ContMetric) {S : Set ℂ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ENNReal.ofReal (D.1 (x, y)) ≤ bandDiam D S :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

theorem bandDiam_mono (D : ContMetric) {S T : Set ℂ} (h : S ⊆ T) : bandDiam D S ≤ bandDiam D T :=
  iSup₂_le fun _ hx => iSup₂_le fun _ hy => ofReal_le_bandDiam D (h hx) (h hy)

theorem ofReal_dist_triangle (D : ContMetric) (x w y : ℂ) :
    ENNReal.ofReal (D.1 (x, y)) ≤ ENNReal.ofReal (D.1 (x, w)) + ENNReal.ofReal (D.1 (w, y)) := by
  rw [← ENNReal.ofReal_add (D.nonneg _ _) (D.nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (D.2.triangle x w y)

theorem ofReal_dist_comm (D : ContMetric) (x y : ℂ) :
    ENNReal.ofReal (D.1 (x, y)) = ENNReal.ofReal (D.1 (y, x)) := by
  rw [D.2.symm x y]

theorem bandDiam_union_le (D : ContMetric) {S T : Set ℂ} {w : ℂ} (hS : w ∈ S) (hT : w ∈ T) :
    bandDiam D (S ∪ T) ≤ bandDiam D S + bandDiam D T := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (ofReal_le_bandDiam D hx hy).trans le_self_add
  · refine (ofReal_dist_triangle D x w y).trans (add_le_add (ofReal_le_bandDiam D hx hS)
      (ofReal_le_bandDiam D hT hy))
  · rw [ofReal_dist_comm D x y]
    refine (ofReal_dist_triangle D y w x).trans (add_le_add (ofReal_le_bandDiam D hy hS)
      (ofReal_le_bandDiam D hT hx))
  · exact (ofReal_le_bandDiam D hx hy).trans le_add_self

theorem cband_union {z : ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    cband z a c = cband z a b ∪ cband z b c := by
  ext w
  simp only [cband, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total ‖w - z‖ b with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hbc⟩
    · exact ⟨hab.trans h1, h2⟩

theorem mem_cband_point (z : ℂ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hb : 0 ≤ b) :
    z + (b : ℂ) ∈ cband z a c := by
  have : ‖z + (b : ℂ) - z‖ = b := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hb]
  exact ⟨by rw [this]; exact hab, by rw [this]; exact hbc⟩

theorem bandDiam_cband_union_le (D : ContMetric) {z : ℂ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hb : 0 ≤ b) : bandDiam D (cband z a c) ≤ bandDiam D (cband z a b) + bandDiam D (cband z b c) := by
  rw [cband_union hab hbc]
  exact bandDiam_union_le D (w := z + (b : ℂ)) (mem_cband_point z hab le_rfl hb)
    (mem_cband_point z le_rfl hbc hb)

/-- a closed band is in the closure of the open annulus -/
theorem cband_subset_closure_annulus (z : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    cband z a b ⊆ closure (Blueprint.annulus z a b : Set ℂ) := by
  intro w hw
  rw [Metric.mem_closure_iff]
  intro ε hε
  set r := ‖w - z‖ with hr
  have hr0 : 0 < r := lt_of_lt_of_le ha hw.1
  set m := (a + b) / 2 with hm
  set t := min 1 (ε / (2 * b)) with ht
  have hb0 : 0 < b := by linarith
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hε' : t * b ≤ ε / 2 := by
    calc t * b ≤ ε / (2 * b) * b := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  set r' := (1 - t) * r + t * m with hr'
  have hr'a : a < r' := by
    have : (1 - t) * a ≤ (1 - t) * r := mul_le_mul_of_nonneg_left hw.1 (sub_nonneg.2 ht1)
    nlinarith [hw.1, hab, ht0]
  have hr'b : r' < b := by
    have : (1 - t) * r ≤ (1 - t) * b := mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.2 ht1)
    nlinarith [hab, ht0]
  refine ⟨z + (w - z) * ((r' / r : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · show a < ‖z + (w - z) * ((r' / r : ℝ) : ℂ) - z‖
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hr]
    rw [mul_div_cancel₀ _ hr0.ne']; exact hr'a
  · show ‖z + (w - z) * ((r' / r : ℝ) : ℂ) - z‖ < b
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hr]
    rw [mul_div_cancel₀ _ hr0.ne']; exact hr'b
  · rw [dist_eq_norm]
    have : w - (z + (w - z) * ((r' / r : ℝ) : ℂ)) = (w - z) * ((1 - r' / r : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_real, ← hr, Real.norm_eq_abs]
    have h1 : r * |1 - r' / r| = |r - r'| := by
      rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0]; congr 1; field_simp
    rw [h1]
    have : r - r' = t * (r - m) := by rw [hr']; ring
    rw [this, abs_mul, abs_of_pos ht0]
    have : |r - m| ≤ b := by
      rw [abs_le]; constructor <;> nlinarith [hw.1, hw.2, hab]
    calc t * |r - m| ≤ t * b := by gcongr
      _ ≤ ε / 2 := hε'
      _ < ε := by linarith

theorem bandDiam_cband_le_internalDiam (D : ContMetric) (z : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    bandDiam D (cband z a b) ≤
      Blueprint.internalDiam D (Blueprint.annulus z a b : Set ℂ) (Blueprint.annulus z a b : Set ℂ) := by
  set V : Set ℂ := (Blueprint.annulus z a b : Set ℂ) with hV
  set I := Blueprint.internalDiam D V V with hI
  have hT : IsClosed {q : ℂ × ℂ | ENNReal.ofReal (D.1 q) ≤ I} :=
    isClosed_le (ENNReal.continuous_ofReal.comp D.1.continuous) continuous_const
  have hsub : V ×ˢ V ⊆ {q : ℂ × ℂ | ENNReal.ofReal (D.1 q) ≤ I} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    show ENNReal.ofReal (D.1 (x, y)) ≤ I
    have h1 : ENNReal.ofReal (D.1 (x, y)) ≤ D.internal V x y := by
      rw [← ContMetric.edist_pt]
      exact edist_le_internalEDist _ _ _
    refine h1.trans ?_
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  have hcl : closure (V ×ˢ V) ⊆ {q : ℂ × ℂ | ENNReal.ofReal (D.1 q) ≤ I} := closure_minimal hsub hT
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  have hx' := cband_subset_closure_annulus z ha hab hx
  have hy' := cband_subset_closure_annulus z ha hab hy
  have : (x, y) ∈ closure (V ×ˢ V) := by
    rw [closure_prod_eq]; exact ⟨hx', hy'⟩
  exact hcl this

/-- the layer `[ε_{j+1}, ε_j]` is covered by the three annuli of (4.49) -/
theorem bandDiam_layer_le (D : ContMetric) (z : ℂ) (j : ℕ) :
    bandDiam D (cband z (epsJ (j + 1)) (epsJ j)) ≤
      Blueprint.internalDiam D (Blueprint.annulus z (epsJ (j + 1)) (epsJ j / 3) : Set ℂ)
        (Blueprint.annulus z (epsJ (j + 1)) (epsJ j / 3) : Set ℂ) +
      Blueprint.internalDiam D (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ)
        (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ) +
      Blueprint.internalDiam D (Blueprint.annulus z (epsJ j / 2) (epsJ j) : Set ℂ)
        (Blueprint.annulus z (epsJ j / 2) (epsJ j) : Set ℂ) := by
  have h1 := epsJ_pos (j + 1)
  have h0 := epsJ_pos j
  have h6 := six_epsJ_lt j
  have e1 : epsJ (j + 1) ≤ epsJ j / 3 := by linarith
  have e2 : epsJ j / 3 ≤ epsJ j / 2 := by linarith
  have e3 : epsJ j / 2 ≤ epsJ j := by linarith
  calc bandDiam D (cband z (epsJ (j + 1)) (epsJ j))
      ≤ bandDiam D (cband z (epsJ (j + 1)) (epsJ j / 2)) + bandDiam D (cband z (epsJ j / 2) (epsJ j)) :=
        bandDiam_cband_union_le D (e1.trans e2) e3 (by linarith)
    _ ≤ (bandDiam D (cband z (epsJ (j + 1)) (epsJ j / 3)) + bandDiam D (cband z (epsJ j / 3) (epsJ j / 2))) +
          bandDiam D (cband z (epsJ j / 2) (epsJ j)) := by
        gcongr
        exact bandDiam_cband_union_le D e1 e2 (by linarith)
    _ ≤ _ := by
        gcongr
        · exact bandDiam_cband_le_internalDiam D z h1 (by linarith)
        · exact bandDiam_cband_le_internalDiam D z (by linarith) (by linarith)
        · exact bandDiam_cband_le_internalDiam D z (by linarith) (by linarith)

/-- chain over layers: for `m < n`, the band `[ε_n, ε_m]` has `D`-diameter at most the sum over layers
`m ≤ j < n` of the three internal diameters -/
theorem bandDiam_layers_le (D : ContMetric) (z : ℂ) (m n : ℕ) (hmn : m < n) :
    bandDiam D (cband z (epsJ n) (epsJ m)) ≤ ∑ j ∈ Finset.Ico m n,
      (Blueprint.internalDiam D (Blueprint.annulus z (epsJ (j + 1)) (epsJ j / 3) : Set ℂ)
        (Blueprint.annulus z (epsJ (j + 1)) (epsJ j / 3) : Set ℂ) +
      Blueprint.internalDiam D (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ)
        (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ) +
      Blueprint.internalDiam D (Blueprint.annulus z (epsJ j / 2) (epsJ j) : Set ℂ)
        (Blueprint.annulus z (epsJ j / 2) (epsJ j) : Set ℂ)) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
    exact bandDiam_layer_le D z m
  | succ n hmn ih =>
    have h1 := bandDiam_cband_union_le D (z := z) (a := epsJ (n + 1)) (b := epsJ n) (c := epsJ m)
      (epsJ_succ_lt n).le (epsJ_strictAnti.antitone (by omega)) (epsJ_pos n).le
    have h2 := add_le_add (bandDiam_layer_le D z n) ih
    rw [Finset.sum_Ico_succ_top (by omega : m ≤ n)]
    exact h1.trans (h2.trans_eq (add_comm _ _))

/-! ### Crossing of concentric circles -/

/-- for a length metric, `D(x, y) ≥ D(∂B_ρ(z), ∂B_R(z))` if `x ∈ cl B_ρ(z)` and `y ∉ B_R(z)`, `ρ ≤ R`. -/
theorem setDist_sphere_le_dist (D : ContMetric) (hD : D.IsLength) {z x y : ℂ} {ρ R : ℝ}
    (hx : ‖x - z‖ ≤ ρ) (hρR : ρ ≤ R) (hy : R ≤ ‖y - z‖) :
    Blueprint.setDist D (Metric.sphere z ρ) (Metric.sphere z R) ≤ ENNReal.ofReal (D.1 (x, y)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨P, a, b, hab, hPc, hPa, hPb, hlen⟩ :=
    isLengthSpace_iff_curves.1 hD (D.pt x) (D.pt y) ε (by exact_mod_cast hε)
  set g : ℝ → ℝ := fun t => ‖D.unpt (P t) - z‖ with hg
  have hgc : ContinuousOn g (Icc a b) :=
    (continuous_norm.comp (D.continuous_unpt.sub continuous_const)).comp_continuousOn hPc
  have hga : g a ≤ ρ := by simp only [hg, hPa]; exact hx
  have hgb : R ≤ g b := by simp only [hg, hPb]; exact hy
  obtain ⟨t₁, ht₁, e₁⟩ := intermediate_value_Icc hab hgc ⟨hga, hρR.trans hgb⟩
  obtain ⟨t₂, ht₂, e₂⟩ := intermediate_value_Icc ht₁.2 (hgc.mono (Icc_subset_Icc ht₁.1 le_rfl))
    (show R ∈ Icc (g t₁) (g b) from ⟨by rw [e₁]; exact hρR, hgb⟩)
  have h1 : D.unpt (P t₁) ∈ Metric.sphere z ρ := mem_sphere_iff_norm.2 e₁
  have h2 : D.unpt (P t₂) ∈ Metric.sphere z R := mem_sphere_iff_norm.2 e₂
  calc Blueprint.setDist D (Metric.sphere z ρ) (Metric.sphere z R)
      ≤ ENNReal.ofReal (D.1 (D.unpt (P t₁), D.unpt (P t₂))) := by
        rw [GM.setDist_eq_iInf]; exact iInf₂_le_of_le _ h1 (iInf₂_le _ h2)
    _ = edist (P t₁) (P t₂) := (ContMetric.edist_pt D _ _).symm
    _ ≤ curveLength P t₁ t₂ := edist_le_curveLength P ht₂.1
    _ ≤ curveLength P a b := eVariationOn.mono _ (Icc_subset_Icc ht₁.1 ht₂.2)
    _ ≤ edist (D.pt x) (D.pt y) + ENNReal.ofReal ε := hlen
    _ = ENNReal.ofReal (D.1 (x, y)) + ε := by
        rw [ContMetric.edist_pt, ENNReal.ofReal_coe_nnreal]

/-! ### Harmonic parts: rational points to the whole annulus -/

theorem abs_ext_le_of_ratPts {F : C(ℂ, ℝ)} {z : ℂ} {a b : ℝ} {A₀ : ℝ}
    (h : ∀ u ∈ ratPts ∩ (Blueprint.annulus z a b : Set ℂ), |F u| ≤ A₀) :
    ∀ u ∈ (Blueprint.annulus z a b : Set ℂ), |F u| ≤ A₀ := by
  have hT : IsClosed {u : ℂ | |F u| ≤ A₀} :=
    isClosed_le (continuous_abs.comp F.continuous) continuous_const
  have hsub : (Blueprint.annulus z a b : Set ℂ) ∩ ratPts ⊆ {u : ℂ | |F u| ≤ A₀} :=
    fun u hu => h u ⟨hu.2, hu.1⟩
  intro u hu
  have := dense_ratPts.open_subset_closure_inter (Blueprint.annulus z a b).isOpen hu
  exact closure_minimal hsub hT this

/-- the bound `|𝔥^{in}| ≤ A` of condition 9 (rational points) holds on the whole annulus
`A_{m,b}(z)` for the continuous extension `harmInExt` (if the Fourier series converges). -/
theorem abs_harmInExt_le {f : DistC} {z : ℂ} {a b m A₀ : ℝ} (hm : 0 < m)
    (hconv : ∃ g, Tendsto (partIn f z a b m) atTop (𝓝 g))
    (h : ∀ u ∈ ratPts ∩ (Blueprint.annulus z m b : Set ℂ), |harmIn f z a b u| ≤ A₀) :
    ∀ u ∈ (Blueprint.annulus z m b : Set ℂ), |harmInExt f z a b m u| ≤ A₀ := by
  obtain ⟨g, hg⟩ := hconv
  refine abs_ext_le_of_ratPts fun u hu => ?_
  have hu' : m < ‖u - z‖ ∧ ‖u - z‖ < b := hu.2
  rw [harmInExt_apply_of_tendsto hm hg hu'.1.le hu'.2.le]
  exact h u hu

theorem abs_harmOutExt_le {f : DistC} {z : ℂ} {a b m A₀ : ℝ} (ha : 0 < a)
    (hconv : ∃ g, Tendsto (partOut f z a b m) atTop (𝓝 g))
    (h : ∀ u ∈ ratPts ∩ (Blueprint.annulus z a m : Set ℂ), |harmOut f z a b u| ≤ A₀) :
    ∀ u ∈ (Blueprint.annulus z a m : Set ℂ), |harmOutExt f z a b m u| ≤ A₀ := by
  obtain ⟨g, hg⟩ := hconv
  refine abs_ext_le_of_ratPts fun u hu => ?_
  have hu' : a < ‖u - z‖ ∧ ‖u - z‖ < m := hu.2
  rw [harmOutExt_apply_of_tendsto ha hg hu'.1.le hu'.2.le]
  exact h u hu

/-! ### Weyl scaling comparison of internal diameters -/

/-- If `D' = D_{f + φ}` with `-b ≤ ξ φ` on the open set `U`, then `D_f` has internal diameter on `U` at most
`e^b` times that of `D_{f+φ}` (Axiom III in pointwise form; the field `f` is a hypothesis). -/
theorem internalDiam_le_of_weyl {D : DistC → ContMetric} {ξ : ℝ} {f : DistC}
    (hW : ∀ (g : C(ℂ, ℝ)) (x y : ℂ), weylScale ξ g (D f) x y = ENNReal.ofReal ((D (addFun f g)).1 (x, y)))
    {U : Set ℂ} (hU : IsOpen U) (φ : C(ℂ, ℝ)) {b : ℝ} (hb : ∀ x ∈ U, -b ≤ ξ * φ x) :
    Blueprint.internalDiam (D f) U U ≤
      ENNReal.ofReal (Real.exp b) * Blueprint.internalDiam (D (addFun f φ)) U U := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  have h1 := le_weylScaleOn_of_le (ξ := ξ) (f := φ) (D := D f) (U := U) (z := x) (w := y) hb
  have h2 := weylScaleOn_eq_internal (ξ := ξ) (f := φ) (D := D f) (U := U) (D' := D (addFun f φ))
    (fun x y => (hW φ x y).symm) hU x y
  rw [h2] at h1
  have h3 : ENNReal.ofReal (Real.exp (-b)) * (D f).internal U x y ≤ (D (addFun f φ)).internal U x y := h1
  have h4 : (D f).internal U x y ≤ ENNReal.ofReal (Real.exp b) * (D (addFun f φ)).internal U x y := by
    have hpos : ENNReal.ofReal (Real.exp (-b)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
    have hmul : ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp (-b)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    calc (D f).internal U x y
        = ENNReal.ofReal (Real.exp b) * (ENNReal.ofReal (Real.exp (-b)) * (D f).internal U x y) := by
          rw [← mul_assoc, hmul, one_mul]
      _ ≤ _ := by gcongr
  refine h4.trans ?_
  gcongr
  exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

end LQGBallBdyDim
