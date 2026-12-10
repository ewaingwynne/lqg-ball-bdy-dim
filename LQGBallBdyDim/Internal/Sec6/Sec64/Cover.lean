import LQGBallBdyDim.Internal.Sec6.Sec64.Edag
import LQGBallBdyDim.Internal.Sec4.MetricConds
import LQGBallBdyDim.Internal.Sec6.Lemma63Unit

/-!
# §6.4: covering `A_{ε_j,ε_{j-1}/3}(z)` by the annuli `A^k` (S2-G9) and Weyl scaling on them

* `internalDiam_le_sum_cover`: for open-set cover chains with overlapping consecutive members,
  `sup_{u,v ∈ V} D(u,v;V) ≤ Σ_k sup_{u,v ∈ A^k} D(u,v;A^k)` (triangle inequality along a chain);
* `dagAnn_subset`, `annJ_subset_cover`, `dagAnn_overlap`: the annuli `A^k = A_{a_k,b_k}(z)`, `k < M_j`, lie in
  `A_{ε_j,ε_{j-1}/3}(z)`, cover it, and consecutive ones overlap (`dagB`, `dagA`, `dagM`);
* `internalDiam_ge_addFun`: Weyl lower bound `e^a D_h-diam ≤ D_{h+F}-diam` when `a ≤ ξ F` on the open set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem internal_triangle' (D : ContMetric) (V : Set ℂ) (x y z : ℂ) :
    D.internal V x z ≤ D.internal V x y + D.internal V y z :=
  MetricGeometry.internalEDist_triangle _ _ _ _

theorem internal_anti' (D : ContMetric) {W V : Set ℂ} (h : W ⊆ V) (x y : ℂ) :
    D.internal V x y ≤ D.internal W x y :=
  MetricGeometry.internalEDist_anti (image_mono h) _ _

theorem internal_comm' (D : ContMetric) (V : Set ℂ) (x y : ℂ) : D.internal V x y = D.internal V y x :=
  MetricGeometry.internalEDist_comm _ _ _

theorem le_internalDiam (D : ContMetric) {A : Set ℂ} {W : Set ℂ} {u v : ℂ} (hu : u ∈ A) (hv : v ∈ A) :
    D.internal W u v ≤ Blueprint.internalDiam D A W :=
  le_iSup₂_of_le u hu (le_iSup₂_of_le v hv le_rfl)

/-- a chain of overlapping pieces: the internal diameter of `V` is at most the sum of the internal
diameters of the pieces `A k ⊆ V` (`k < M`), provided the pieces cover `V` and consecutive ones meet. -/
theorem internalDiam_le_sum_cover (D : ContMetric) {V : Set ℂ} (A : ℕ → Set ℂ) (M : ℕ)
    (hsub : ∀ k < M, A k ⊆ V) (hcov : ∀ u ∈ V, ∃ k < M, u ∈ A k)
    (hov : ∀ k, k + 1 < M → ∃ w, w ∈ A k ∧ w ∈ A (k + 1)) :
    Blueprint.internalDiam D V V ≤ ∑ k ∈ Finset.range M, Blueprint.internalDiam D (A k) (A k) := by
  set S : ℕ → ℝ≥0∞ := fun k => Blueprint.internalDiam D (A k) (A k) with hS
  have base : ∀ k < M, ∀ u ∈ A k, ∀ x ∈ A k, D.internal V u x ≤ S k := fun k hk u hu x hx =>
    (internal_anti' D (hsub k hk) u x).trans (le_internalDiam D hu hx)
  have claim : ∀ n k1 : ℕ, k1 + n < M → ∀ u ∈ A k1, ∀ x ∈ A (k1 + n),
      D.internal V u x ≤ ∑ k ∈ Finset.Icc k1 (k1 + n), S k := by
    intro n
    induction n with
    | zero =>
      intro k1 hk u hu x hx
      simpa using base k1 (by omega) u hu x hx
    | succ n ih =>
      intro k1 hk u hu x hx
      obtain ⟨w, hw1, hw2⟩ := hov (k1 + n) (by omega)
      have h1 := ih k1 (by omega) u hu w hw1
      have h2 := base (k1 + (n + 1)) hk w (by simpa [add_assoc] using hw2) x hx
      calc D.internal V u x ≤ D.internal V u w + D.internal V w x := internal_triangle' D V u w x
        _ ≤ ∑ k ∈ Finset.Icc k1 (k1 + n), S k + S (k1 + (n + 1)) := add_le_add h1 h2
        _ = ∑ k ∈ Finset.Icc k1 (k1 + (n + 1)), S k := by
            rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
  refine iSup₂_le fun u hu => iSup₂_le fun v hv => ?_
  obtain ⟨k1, hk1, hu1⟩ := hcov u hu
  obtain ⟨k2, hk2, hv2⟩ := hcov v hv
  have hsubset : ∀ a b : ℕ, b < M → Finset.Icc a b ⊆ Finset.range M := fun a b hb i hi => by
    rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  rcases le_total k1 k2 with h | h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (claim n k1 hk2 u hu1 v hv2).trans
      (Finset.sum_le_sum_of_subset (hsubset _ _ hk2))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [internal_comm']
    exact (claim n k2 hk1 v hv2 u hu1).trans
      (Finset.sum_le_sum_of_subset (hsubset _ _ hk1))

/-- Weyl lower bound for internal diameters: `a ≤ ξ F` on the open set `A` and `D' = e^{ξF} D` give
`e^a · diam_A(D) ≤ diam_A(D')`. -/
theorem internalDiam_ge_addFun {ξ : ℝ} {D D' : ContMetric} {F : C(ℂ, ℝ)} {A : Set ℂ} (hA : IsOpen A)
    (hD' : ∀ x y : ℂ, ENNReal.ofReal (D'.1 (x, y)) = weylScale ξ F D x y) {a : ℝ}
    (ha : ∀ x ∈ A, a ≤ ξ * F x) :
    ENNReal.ofReal (Real.exp a) * Blueprint.internalDiam D A A ≤ Blueprint.internalDiam D' A A := by
  unfold Blueprint.internalDiam
  simp only [ENNReal.mul_iSup]
  refine iSup₂_mono fun u hu => iSup₂_mono fun v hv => ?_
  rw [← weylScaleOn_eq_internal D' hD' hA u v]
  exact le_weylScaleOn_of_le ha


/-! ### The annuli of the cover -/

/-- the `k`-th annulus `A^k = A_{a_k,b_k}(z)` of the cover (6.26) -/
def dagAnn (z : ℂ) (j k : ℕ) : Set ℂ :=
  (Blueprint.annulus z (Real.exp (-1) * dagB j k) (dagB j k) : Set ℂ)

theorem mem_dagAnn {z w : ℂ} {j k : ℕ} : w ∈ dagAnn z j k ↔ dagA j k < ‖w - z‖ ∧ ‖w - z‖ < dagB j k := by
  unfold dagAnn
  rw [← dagA_eq]; exact Iff.rfl

theorem dagAnn_subset {z : ℂ} {j : ℕ} (hj : 1 ≤ j) (k : ℕ) : dagAnn z j k ⊆ annJ z j := by
  intro w hw
  obtain ⟨h1, h2⟩ := mem_dagAnn.1 hw
  show epsJ j < ‖w - z‖ ∧ ‖w - z‖ < epsJ (j - 1) / 3
  exact ⟨lt_of_le_of_lt (epsJ_le_dagA j k) h1, lt_of_lt_of_le h2 (dagB_le hj k)⟩

theorem dagB_succ_le (j k : ℕ) : dagB j (k + 1) ≤ dagB j k := by
  unfold dagB
  refine max_le_max (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by
    have := epsJ_pos (j - 1); positivity)) le_rfl
  push_cast; linarith

theorem dagA_succ_le (j k : ℕ) : dagA j (k + 1) ≤ dagA j k := by
  unfold dagA
  exact div_le_div_of_nonneg_right (dagB_succ_le j k) (Real.exp_pos _).le

theorem dagA_lt_dagB_succ (j k : ℕ) : dagA j k < dagB j (k + 1) := by
  have he : 1 < Real.exp 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have hB : 0 < epsJ (j - 1) / 3 := by have := epsJ_pos (j - 1); positivity
  have hε := epsJ_pos j
  set Xk : ℝ := epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)) with hXk
  set Xk1 : ℝ := epsJ (j - 1) / 3 * Real.exp (-(((k + 1 : ℕ) : ℝ) / 2)) with hXk1
  set Y : ℝ := Real.exp 1 * epsJ j with hY
  have hXk1pos : 0 < Xk1 := by rw [hXk1]; positivity
  have hYpos : 0 < Y := by rw [hY]; positivity
  have h1 : Real.exp (-((k : ℝ) / 2)) = Real.exp (-(((k + 1 : ℕ) : ℝ) / 2)) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  have hXlt : Xk < Real.exp 1 * Xk1 := by
    rw [hXk, h1, hXk1]
    have hp : 0 < epsJ (j - 1) / 3 * Real.exp (-(((k + 1 : ℕ) : ℝ) / 2)) := by positivity
    nlinarith
  have hdk : dagB j k = max Xk Y := rfl
  have hdk1 : dagB j (k + 1) = max Xk1 Y := rfl
  unfold dagA
  rw [div_lt_iff₀ (Real.exp_pos _), hdk]
  have hm : 0 < dagB j (k + 1) := dagB_pos j (k + 1)
  refine max_lt ?_ ?_
  · have : Xk1 ≤ dagB j (k + 1) := by rw [hdk1]; exact le_max_left _ _
    nlinarith
  · have : Y ≤ dagB j (k + 1) := by rw [hdk1]; exact le_max_right _ _
    nlinarith

theorem dagAnn_overlap {z : ℂ} {j : ℕ} (k : ℕ) : ∃ w, w ∈ dagAnn z j k ∧ w ∈ dagAnn z j (k + 1) := by
  set ρ : ℝ := (dagA j k + dagB j (k + 1)) / 2 with hρ
  have h1 := dagA_lt_dagB_succ j k
  have h2 := dagA_succ_le j k
  have h3 := dagB_succ_le j k
  have hA0 := dagA_pos j k
  have hB0 := dagB_pos j (k + 1)
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hn : ‖z + (ρ : ℂ) - z‖ = ρ := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
  refine ⟨z + (ρ : ℂ), ?_, ?_⟩
  · rw [mem_dagAnn, hn]
    constructor <;> rw [hρ] <;> linarith
  · rw [mem_dagAnn, hn]
    constructor <;> rw [hρ] <;> linarith

theorem logGap_sub_log3 {j : ℕ} (hj : 1 ≤ j) :
    logGap j - Real.log 3 = Real.log (epsJ (j - 1) / 3 / epsJ j) := by
  have hε := epsJ_pos j
  have hε' := epsJ_pos (j - 1)
  unfold logGap
  rw [Real.log_div hε'.ne' hε.ne', Real.log_div (by positivity) hε.ne',
    Real.log_div hε'.ne' (by norm_num)]
  ring

theorem annJ_subset_cover {z : ℂ} {j : ℕ} (hj : 1 ≤ j) :
    ∀ u ∈ annJ z j, ∃ k < dagM j, u ∈ dagAnn z j k := by
  intro u hu
  obtain ⟨hu1, hu2⟩ : epsJ j < ‖u - z‖ ∧ ‖u - z‖ < epsJ (j - 1) / 3 := hu
  have hε := epsJ_pos j
  set B : ℝ := epsJ (j - 1) / 3 with hB
  have hB0 : 0 < B := by have := epsJ_pos (j - 1); positivity
  set ρ : ℝ := ‖u - z‖ with hρ
  have hρ0 : 0 < ρ := hε.trans hu1
  set x : ℝ := Real.log (B / ρ) with hx
  have hx0 : 0 < x := Real.log_pos ((one_lt_div hρ0).2 hu2)
  have hxT : x < logGap j - Real.log 3 := by
    rw [logGap_sub_log3 hj, hx]
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hB0 hε hu1)
  have hexp : Real.exp (-x) = ρ / B := by
    rw [Real.exp_neg, hx, Real.exp_log (by positivity), inv_div]
  have hρB : ρ = B * Real.exp (-x) := by rw [hexp]; field_simp
  set n : ℕ := ⌈2 * x⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.ceil_pos.2 (by linarith)
  have hnle : 2 * x ≤ n := Nat.le_ceil _
  have hnlt : (n : ℝ) < 2 * x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnM : n ≤ dagM j := Nat.ceil_mono (by linarith)
  refine ⟨n - 1, by omega, ?_⟩
  have hk : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1]; simp
  rw [mem_dagAnn]
  constructor
  · -- dagA < ρ
    unfold dagA
    rw [div_lt_iff₀ (Real.exp_pos _)]
    refine max_lt ?_ ?_
    · have hρB' : ‖u - z‖ = B * Real.exp (-x) := hρB
      rw [hρB', hk]
      have : Real.exp (-(((n : ℝ) - 1) / 2)) < Real.exp 1 * Real.exp (-x) := by
        rw [← Real.exp_add]; apply Real.exp_lt_exp.2; linarith
      calc B * Real.exp (-(((n : ℝ) - 1) / 2)) < B * (Real.exp 1 * Real.exp (-x)) :=
            mul_lt_mul_of_pos_left this hB0
        _ = B * Real.exp (-x) * Real.exp 1 := by ring
    · have : epsJ j * Real.exp 1 < ρ * Real.exp 1 := mul_lt_mul_of_pos_right hu1 (Real.exp_pos _)
      linarith
  · -- ρ < dagB
    calc ρ = B * Real.exp (-x) := hρB
      _ < B * Real.exp (-(((n - 1 : ℕ) : ℝ) / 2)) := by
          apply mul_lt_mul_of_pos_left _ hB0
          apply Real.exp_lt_exp.2
          rw [hk]; linarith
      _ ≤ dagB j (n - 1) := le_max_left _ _

end LQGBallBdyDim
