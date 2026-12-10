import LQGBallBdyDim.Internal.Sec6.Trace.HarmSeries
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Laurent form of the circle modes of a harmonic function on an annulus

Gwynne, arXiv:1909.08588, §4.1.1 and Lemma A.1 (`source/paper.txt` L1272-L1290, L3866-L3882): deterministic
input for the identification of the Markov harmonic part on an annulus `A_{a,b}(z)`.

For `g` harmonic on `{a < ‖u‖ < b}` (`0 ≤ a`), every circle mode `circInt g r i` (`r ∈ (a, b)`) is
`α r^k + β r^{-k}` (`k ≥ 1`) resp. `α + β log r` (`k = 0`) (`exists_laurent_circInt`).

Route: `dFp g = ∂g/∂1 - I ∂g/∂I` is complex differentiable (Mathlib, `HarmonicAt.differentiableAt_complex_partial`),
so the integrals `Jint g n r = ∫ dFp g (re^{iθ}) (re^{iθ})^n dθ` do not depend on `r` (Cauchy-Goursat on the
annulus), while `d/dθ g(re^{iθ}) = Re (dFp g w · i w)` and one integration by parts give
`k · ∫ g e^{-ikθ} = ½ (r^k J_{1-k} - r^{-k} conj J_{1+k})`; for `k = 0`, `r d/dr ∫ g(re^{iθ}) dθ = Re J_1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology Complex InnerProductSpace
open scoped Real

noncomputable section
namespace LQGBallBdyDim
namespace Trace

/-- the open annulus `{a < ‖u‖ < b}` -/
def ringSet (a b : ℝ) : Set ℂ := {u | a < ‖u‖ ∧ ‖u‖ < b}

/-- `∂g/∂1 - I ∂g/∂I = 2 ∂g/∂z` -/
def dFp (g : ℂ → ℝ) (w : ℂ) : ℂ := (fderiv ℝ g w 1 : ℝ) - I * (fderiv ℝ g w I : ℝ)

theorem fderiv_eq_re_dFp (g : ℂ → ℝ) (w v : ℂ) : fderiv ℝ g w v = (dFp g w * v).re := by
  have hv : v = v.re • (1 : ℂ) + v.im • (I : ℂ) := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp [dFp, Complex.mul_re, Complex.mul_im]
  ring

theorem differentiableAt_dFp {g : ℂ → ℝ} {w : ℂ} (hg : HarmonicAt g w) :
    DifferentiableAt ℂ (dFp g) w := HarmonicAt.differentiableAt_complex_partial hg

theorem hasDerivAt_circle_theta {g : ℂ → ℝ} {r θ : ℝ} (hg : HarmonicAt g (circleMap 0 r θ)) :
    HasDerivAt (fun θ => g (circleMap 0 r θ))
      ((dFp g (circleMap 0 r θ) * (circleMap 0 r θ * I)).re) θ := by
  have h1 : HasFDerivAt g (fderiv ℝ g (circleMap 0 r θ)) (circleMap 0 r θ) :=
    (hg.1.differentiableAt two_ne_zero).hasFDerivAt
  have := h1.comp_hasDerivAt θ (hasDerivAt_circleMap 0 r θ)
  rw [fderiv_eq_re_dFp] at this
  exact this

theorem hasDerivAt_circle_radial {g : ℂ → ℝ} {r θ : ℝ} (hg : HarmonicAt g (circleMap 0 r θ)) :
    HasDerivAt (fun s => g (circleMap 0 s θ))
      ((dFp g (circleMap 0 r θ) * Complex.exp (θ * I)).re) r := by
  have h1 : HasFDerivAt g (fderiv ℝ g (circleMap 0 r θ)) (circleMap 0 r θ) :=
    (hg.1.differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (Complex.exp (θ * I)) r := by
    have : (fun s : ℝ => circleMap 0 s θ) = fun s : ℝ => (s : ℂ) * Complex.exp (θ * I) := by
      funext s; simp [circleMap]
    rw [this]
    simpa using (hasDerivAt_id r).ofReal_comp.mul_const (Complex.exp (θ * I))
  have := h1.comp_hasDerivAt r h2
  rw [fderiv_eq_re_dFp] at this
  exact this


theorem circleIntegral_inv_smul_eq (f : ℂ → ℂ) {R : ℝ} (hR : R ≠ 0) :
    (∮ z in C(0, R), (z - 0)⁻¹ • f z) = I * ∫ θ in (0:ℝ)..2 * π, f (circleMap 0 R θ) := by
  unfold circleIntegral
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [deriv_circleMap, sub_zero, smul_eq_mul]
  have : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR
  field_simp

theorem differentiableAt_dFp_zpow {g : ℂ → ℝ} {w : ℂ} (hg : HarmonicAt g w) (hw : w ≠ 0) (n : ℤ) :
    DifferentiableAt ℂ (fun w => dFp g w * w ^ n) w :=
  (differentiableAt_dFp hg).mul ((differentiableAt_id.zpow (Or.inl hw)))

theorem integral_dFp_zpow_eq {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b))
    (n : ℤ) {r1 r2 : ℝ} (h1 : a < r1) (h12 : r1 ≤ r2) (h2 : r2 < b) :
    ∫ θ in (0:ℝ)..2 * π, dFp g (circleMap 0 r2 θ) * circleMap 0 r2 θ ^ n =
      ∫ θ in (0:ℝ)..2 * π, dFp g (circleMap 0 r1 θ) * circleMap 0 r1 θ ^ n := by
  have hr1 : 0 < r1 := ha.trans_lt h1
  have hmem : ∀ w : ℂ, r1 ≤ ‖w‖ → ‖w‖ ≤ r2 → w ∈ ringSet a b := fun w hw1 hw2 =>
    ⟨lt_of_lt_of_le h1 hw1, lt_of_le_of_lt hw2 h2⟩
  have hw0 : ∀ w : ℂ, r1 ≤ ‖w‖ → w ≠ 0 := fun w hw hz => by
    rw [hz, norm_zero] at hw; linarith
  have key := circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := 0) (f := fun w => dFp g w * w ^ n) (s := ∅) hr1 h12 countable_empty
    (fun w hw => by
      have hw1 : r1 ≤ ‖w‖ := by
        have := hw.2; simp only [mem_ball, dist_zero_right, not_lt] at this; exact this
      have hw2 : ‖w‖ ≤ r2 := by simpa using hw.1
      exact (differentiableAt_dFp_zpow (hg w (hmem w hw1 hw2)) (hw0 w hw1) n).continuousAt.continuousWithinAt)
    (fun w hw => by
      have hw1 : r1 < ‖w‖ := by
        have := hw.1.2; simpa using this
      have hw2 : ‖w‖ < r2 := by simpa using hw.1.1
      exact differentiableAt_dFp_zpow (hg w (hmem w hw1.le hw2.le)) (hw0 w hw1.le) n)
  rw [circleIntegral_inv_smul_eq _ hr1.ne', circleIntegral_inv_smul_eq _ (hr1.trans_le h12).ne'] at key
  exact mul_left_cancel₀ I_ne_zero key

theorem circleMap_zero_pow (r θ : ℝ) (k : ℕ) :
    circleMap 0 r θ ^ k = (r : ℂ) ^ k * Complex.exp ((k * θ : ℝ) * I) := by
  rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring

theorem circle_mul_exp_neg {r : ℝ} (hr : r ≠ 0) (θ : ℝ) (k : ℕ) :
    circleMap 0 r θ * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      (r : ℂ) ^ k * circleMap 0 r θ ^ ((1 : ℤ) - k) := by
  have hw : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr
  rw [zpow_sub₀ hw, zpow_one, zpow_natCast, circleMap_zero_pow, Complex.exp_neg]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h2 : Complex.exp ((k * θ : ℝ) * I) ≠ 0 := Complex.exp_ne_zero _
  field_simp

theorem circle_mul_exp_pos {r : ℝ} (hr : r ≠ 0) (θ : ℝ) (k : ℕ) :
    circleMap 0 r θ * Complex.exp (((k * θ : ℝ) : ℂ) * I) =
      ((r : ℂ) ^ k)⁻¹ * circleMap 0 r θ ^ ((1 : ℤ) + k) := by
  have hw : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr
  rw [zpow_add₀ hw, zpow_one, zpow_natCast, circleMap_zero_pow]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp


theorem continuous_dFp_circle {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b))
    {r : ℝ} (h1 : a < r) (h2 : r < b) : Continuous fun θ : ℝ => dFp g (circleMap 0 r θ) := by
  rw [continuous_iff_continuousAt]
  intro θ
  have hm : circleMap 0 r θ ∈ ringSet a b := by
    refine ⟨?_, ?_⟩ <;> simp only [norm_circleMap_zero] <;> rw [abs_of_nonneg (ha.trans h1.le)] <;> assumption
  exact (differentiableAt_dFp (hg _ hm)).continuousAt.comp (continuous_circleMap 0 r).continuousAt

theorem harmonicAt_circle {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b))
    {r : ℝ} (h1 : a < r) (h2 : r < b) (θ : ℝ) : HarmonicAt g (circleMap 0 r θ) := by
  refine hg _ ⟨?_, ?_⟩ <;> simp only [norm_circleMap_zero] <;> rw [abs_of_nonneg (ha.trans h1.le)] <;> assumption

theorem ibp_mode {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b)) {r : ℝ}
    (h1 : a < r) (h2 : r < b) (k : ℕ) :
    (I * k) * ∫ θ in (0:ℝ)..2 * π, ((g (circleMap 0 r θ) : ℝ) : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      ∫ θ in (0:ℝ)..2 * π, (((dFp g (circleMap 0 r θ) * (circleMap 0 r θ * I)).re : ℝ) : ℂ) *
        Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) := by
  have hu : ∀ θ ∈ uIcc (0:ℝ) (2 * π), HasDerivAt (fun θ : ℝ => ((g (circleMap 0 r θ) : ℝ) : ℂ))
      (((dFp g (circleMap 0 r θ) * (circleMap 0 r θ * I)).re : ℝ) : ℂ) θ := fun θ _ =>
    (hasDerivAt_circle_theta (harmonicAt_circle ha hg h1 h2 θ)).ofReal_comp
  have hv : ∀ θ ∈ uIcc (0:ℝ) (2 * π), HasDerivAt (fun θ : ℝ => Complex.exp (-(((k * θ : ℝ) : ℂ) * I)))
      (Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) * (-((k : ℂ) * I))) θ := by
    intro θ _
    have h0 : HasDerivAt (fun θ : ℝ => (k * θ : ℝ)) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h3 := ((h0.ofReal_comp.mul_const I).neg).cexp
    simp only [Pi.neg_apply, Complex.ofReal_natCast] at h3
    exact h3
  have hcont : Continuous fun θ : ℝ => ((((dFp g (circleMap 0 r θ) * (circleMap 0 r θ * I)).re : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      ((continuous_dFp_circle ha hg h1 h2).mul ((continuous_circleMap 0 r).mul continuous_const)))
  have hcont2 : Continuous fun θ : ℝ => Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) * (-((k : ℂ) * I)) := by
    fun_prop
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hcont.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
  have hper : g (circleMap 0 r (2 * π)) = g (circleMap 0 r 0) := by
    have := periodic_circleMap 0 r 0
    rw [zero_add] at this
    rw [this]
  have hv0 : Complex.exp (-(((k * (0:ℝ) : ℝ) : ℂ) * I)) = 1 := by simp
  have hv2 : Complex.exp (-(((k * (2 * π) : ℝ) : ℂ) * I)) = 1 := by
    have : -(((k * (2 * π) : ℝ) : ℂ) * I) = ((-(k:ℤ) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  simp only [hper, hv0, hv2, mul_one, sub_self, zero_sub] at this
  have e : ∀ θ : ℝ, ((g (circleMap 0 r θ) : ℝ) : ℂ) * (Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) * (-((k : ℂ) * I))) =
      (-((k : ℂ) * I)) * (((g (circleMap 0 r θ) : ℝ) : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I))) := fun θ => by ring
  simp only [e, intervalIntegral.integral_const_mul] at this
  linear_combination -this
  

theorem intervalIntegral_conj' (f : ℝ → ℂ) (a b : ℝ) :
    ∫ θ in a..b, (starRingEnd ℂ) (f θ) = (starRingEnd ℂ) (∫ θ in a..b, f θ) := by
  simp only [intervalIntegral, integral_conj, map_sub]

/-- `J_n(r) = ∫_0^{2π} 2∂g(re^{iθ}) (re^{iθ})^n dθ` -/
def Jint (g : ℂ → ℝ) (n : ℤ) (r : ℝ) : ℂ :=
  ∫ θ in (0:ℝ)..2 * π, dFp g (circleMap 0 r θ) * circleMap 0 r θ ^ n

theorem continuous_dFp_zpow_circle {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b))
    {r : ℝ} (h1 : a < r) (h2 : r < b) (n : ℤ) :
    Continuous fun θ : ℝ => dFp g (circleMap 0 r θ) * circleMap 0 r θ ^ n := by
  have hr : r ≠ 0 := (ha.trans_lt h1).ne'
  refine (continuous_dFp_circle ha hg h1 h2).mul ?_
  exact (continuous_circleMap 0 r).zpow₀ n fun θ => Or.inl (circleMap_ne_center hr)

theorem mode_relation {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b)) {r : ℝ}
    (h1 : a < r) (h2 : r < b) (k : ℕ) :
    (I * k) * ∫ θ in (0:ℝ)..2 * π, ((g (circleMap 0 r θ) : ℝ) : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      (1 / 2) * (I * (r : ℂ) ^ k * Jint g (1 - k) r +
        (starRingEnd ℂ) (I * ((r : ℂ) ^ k)⁻¹ * Jint g (1 + k) r)) := by
  have hr : r ≠ 0 := (ha.trans_lt h1).ne'
  rw [ibp_mode ha hg h1 h2 k]
  set X : ℝ → ℂ := fun θ => dFp g (circleMap 0 r θ) * (circleMap 0 r θ * I) with hX
  set e : ℝ → ℂ := fun θ => Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) with he
  have hXc : Continuous X := (continuous_dFp_circle ha hg h1 h2).mul ((continuous_circleMap 0 r).mul continuous_const)
  have hec : Continuous e := by simp only [he]; fun_prop
  have step1 : ∀ θ : ℝ, (((X θ).re : ℝ) : ℂ) * e θ = (1 / 2) * (X θ * e θ + (starRingEnd ℂ) (X θ * (starRingEnd ℂ) (e θ))) := by
    intro θ
    rw [Complex.re_eq_add_conj]
    simp only [map_mul, Complex.conj_conj]
    ring
  have hconj_e : ∀ θ : ℝ, (starRingEnd ℂ) (e θ) = Complex.exp (((k * θ : ℝ) : ℂ) * I) := by
    intro θ
    simp only [he]
    rw [← Complex.exp_conj]
    congr 1
    simp [map_neg, map_mul, Complex.conj_ofReal]
  have hA : ∀ θ : ℝ, X θ * e θ = I * (r : ℂ) ^ k * (dFp g (circleMap 0 r θ) * circleMap 0 r θ ^ ((1 : ℤ) - k)) := by
    intro θ
    have := circle_mul_exp_neg hr θ k
    simp only [hX, he]
    linear_combination (dFp g (circleMap 0 r θ) * I) * this
  have hB : ∀ θ : ℝ, X θ * (starRingEnd ℂ) (e θ) =
      I * ((r : ℂ) ^ k)⁻¹ * (dFp g (circleMap 0 r θ) * circleMap 0 r θ ^ ((1 : ℤ) + k)) := by
    intro θ
    have := circle_mul_exp_pos hr θ k
    rw [hconj_e]
    simp only [hX]
    linear_combination (dFp g (circleMap 0 r θ) * I) * this
  have hint1 : IntervalIntegrable (fun θ => X θ * e θ) volume 0 (2 * π) := (hXc.mul hec).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => (starRingEnd ℂ) (X θ * (starRingEnd ℂ) (e θ))) volume 0 (2 * π) :=
    (Complex.continuous_conj.comp (hXc.mul (Complex.continuous_conj.comp hec))).intervalIntegrable _ _
  have e1 : ∫ θ in (0:ℝ)..2 * π, X θ * e θ = I * (r : ℂ) ^ k * Jint g (1 - k) r := by
    simp_rw [hA]; rw [intervalIntegral.integral_const_mul]; rfl
  have e2 : ∫ θ in (0:ℝ)..2 * π, (starRingEnd ℂ) (X θ * (starRingEnd ℂ) (e θ)) =
      (starRingEnd ℂ) (I * ((r : ℂ) ^ k)⁻¹ * Jint g (1 + k) r) := by
    rw [intervalIntegral_conj']
    congr 1
    simp_rw [hB]; rw [intervalIntegral.integral_const_mul]; rfl
  show ∫ θ in (0:ℝ)..2 * π, (((X θ).re : ℝ) : ℂ) * e θ = _
  simp_rw [step1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2, e1, e2]

theorem Jint_const {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b)) (n : ℤ) {r r' : ℝ}
    (h1 : a < r) (h2 : r < b) (h1' : a < r') (h2' : r' < b) : Jint g n r = Jint g n r' := by
  rcases le_total r r' with h | h
  · exact (integral_dFp_zpow_eq ha hg n h1 h h2').symm
  · exact integral_dFp_zpow_eq ha hg n h1' h h2

theorem complex_mode_eq {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b)) {r r0 : ℝ}
    (h1 : a < r) (h2 : r < b) (h01 : a < r0) (h02 : r0 < b) {k : ℕ} :
    (k : ℂ) * ∫ θ in (0:ℝ)..2 * π, ((g (circleMap 0 r θ) : ℝ) : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      (1 / 2) * ((r : ℂ) ^ k * Jint g (1 - k) r0 - ((r : ℂ) ^ k)⁻¹ * (starRingEnd ℂ) (Jint g (1 + k) r0)) := by
  have hr : r ≠ 0 := (ha.trans_lt h1).ne'
  have := mode_relation ha hg h1 h2 k
  rw [Jint_const ha hg _ h1 h2 h01 h02, Jint_const ha hg _ h1 h2 h01 h02] at this
  have hc : (starRingEnd ℂ) (I * ((r : ℂ) ^ k)⁻¹ * Jint g (1 + k) r0) =
      -I * ((r : ℂ) ^ k)⁻¹ * (starRingEnd ℂ) (Jint g (1 + k) r0) := by
    simp [map_mul, map_inv₀, map_pow, Complex.conj_ofReal]
  rw [hc] at this
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  apply mul_left_cancel₀ hI
  linear_combination this

theorem integral_mode_cos_sin {g : ℂ → ℝ} (r : ℝ) (k : ℕ) (hc : Continuous fun θ : ℝ => g (circleMap 0 r θ)) :
    ∫ θ in (0:ℝ)..2 * π, ((g (circleMap 0 r θ) : ℝ) : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      ((∫ θ in (0:ℝ)..2 * π, Real.cos (k * θ) * g (circleMap 0 r θ) : ℝ) : ℂ) -
        I * ((∫ θ in (0:ℝ)..2 * π, Real.sin (k * θ) * g (circleMap 0 r θ) : ℝ) : ℂ) := by
  have e : ∀ θ : ℝ, ((g (circleMap 0 r θ) : ℝ) : ℂ) * Complex.exp (-(((k * θ : ℝ) : ℂ) * I)) =
      ((Real.cos (k * θ) * g (circleMap 0 r θ) : ℝ) : ℂ) - I * ((Real.sin (k * θ) * g (circleMap 0 r θ) : ℝ) : ℂ) := by
    intro θ
    have h1 : -(((k * θ : ℝ) : ℂ) * I) = (((-(k * θ) : ℝ)) : ℂ) * I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc1 : Continuous fun θ : ℝ => Real.cos (k * θ) * g (circleMap 0 r θ) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos (k * θ)).mul hc
  have hc2 : Continuous fun θ : ℝ => Real.sin (k * θ) * g (circleMap 0 r θ) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.sin (k * θ)).mul hc
  have i1 : IntervalIntegrable (fun θ : ℝ => ((Real.cos (k * θ) * g (circleMap 0 r θ) : ℝ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => I * ((Real.sin (k * θ) * g (circleMap 0 r θ) : ℝ) : ℂ)) volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

theorem continuous_circle_of_harmonic {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b))
    {r : ℝ} (h1 : a < r) (h2 : r < b) : Continuous fun θ : ℝ => g (circleMap 0 r θ) := by
  rw [continuous_iff_continuousAt]
  intro θ
  exact ((harmonicAt_circle ha hg h1 h2 θ).1.continuousAt).comp (continuous_circleMap 0 r).continuousAt

theorem cos_sin_mode_form {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hg : HarmonicOnNhd g (ringSet a b)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ α β α' β' : ℝ, ∀ r : ℝ, a < r → r < b →
      (∫ θ in (0:ℝ)..2 * π, Real.cos (k * θ) * g (circleMap 0 r θ) = α * r ^ k + β * (r ^ k)⁻¹) ∧
      (∫ θ in (0:ℝ)..2 * π, Real.sin (k * θ) * g (circleMap 0 r θ) = α' * r ^ k + β' * (r ^ k)⁻¹) := by
  set r0 : ℝ := (a + b) / 2 with hr0
  have h01 : a < r0 := by rw [hr0]; linarith
  have h02 : r0 < b := by rw [hr0]; linarith
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)
  refine ⟨(Jint g (1 - k) r0).re / (2 * k), -(Jint g (1 + k) r0).re / (2 * k),
    -(Jint g (1 - k) r0).im / (2 * k), -(Jint g (1 + k) r0).im / (2 * k), fun r h1 h2 => ?_⟩
  have hcm := complex_mode_eq ha hg h1 h2 h01 h02 (k := k)
  rw [integral_mode_cos_sin r k (continuous_circle_of_harmonic ha hg h1 h2)] at hcm
  have hre := congrArg Complex.re hcm
  have him := congrArg Complex.im hcm
  have hrk : (r : ℝ) ^ k ≠ 0 := pow_ne_zero _ (ha.trans_lt h1).ne'
  simp [Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im, ← Complex.ofReal_pow] at hre him
  generalize (∫ θ in (0:ℝ)..2 * π, Real.cos (k * θ) * g (circleMap 0 r θ)) = C at hre ⊢
  generalize (∫ θ in (0:ℝ)..2 * π, Real.sin (k * θ) * g (circleMap 0 r θ)) = S at him ⊢
  constructor
  · apply mul_left_cancel₀ hk0
    rw [hre]; field_simp; ring
  · apply mul_left_cancel₀ hk0
    have : (k : ℝ) * S = -(2⁻¹ * (r ^ k * (Jint g (1 - ↑k) r0).im + (r ^ k)⁻¹ * (Jint g (1 + ↑k) r0).im)) := by
      linarith
    rw [this]; field_simp; ring

theorem hasDerivAt_mean {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : HarmonicOnNhd g (ringSet a b))
    {r : ℝ} (h1 : a < r) (h2 : r < b) :
    HasDerivAt (fun s : ℝ => ∫ θ in (0:ℝ)..2 * π, g (circleMap 0 s θ)) ((Jint g 1 r).re / r) r := by
  have hr : 0 < r := ha.trans_lt h1
  set ε : ℝ := min (r - a) (b - r) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; have := lt_min (sub_pos.2 h1) (sub_pos.2 h2); linarith
  have hε1 : ε < r - a := by rw [hε]; have := min_le_left (r - a) (b - r); have := lt_min (sub_pos.2 h1) (sub_pos.2 h2); linarith
  have hε2 : ε < b - r := by rw [hε]; have := min_le_right (r - a) (b - r); have := lt_min (sub_pos.2 h1) (sub_pos.2 h2); linarith
  -- compact annulus
  set K : Set ℂ := closedBall 0 (r + ε) \ ball 0 (r - ε) with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 (r + ε)).diff isOpen_ball
  have hKsub : ∀ w ∈ K, w ∈ ringSet a b := by
    intro w hw
    have h3 : ‖w‖ ≤ r + ε := by simpa using hw.1
    have h4 : r - ε ≤ ‖w‖ := by
      have := hw.2; simp only [mem_ball, dist_zero_right, not_lt] at this; exact this
    exact ⟨by linarith, by linarith⟩
  have hcontK : ContinuousOn (dFp g) K := fun w hw =>
    (differentiableAt_dFp (hg w (hKsub w hw))).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcontK
  have hmemK : ∀ x ∈ Ioo (r - ε) (r + ε), ∀ θ : ℝ, circleMap 0 x θ ∈ K := by
    intro x hx θ
    have hx0 : 0 < x := by linarith [hx.1]
    refine ⟨?_, ?_⟩
    · simp only [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hx0]; linarith [hx.2]
    · simp only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hx0, not_lt]; linarith [hx.1]
  have hs : Ioo (r - ε) (r + ε) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hFc : ∀ x ∈ Ioo (r - ε) (r + ε), Continuous fun θ : ℝ => g (circleMap 0 x θ) := fun x hx =>
    continuous_circle_of_harmonic ha hg (by linarith [hx.1]) (by linarith [hx.2])
  have hF'c : Continuous fun θ : ℝ => (dFp g (circleMap 0 r θ) * Complex.exp (θ * I)).re :=
    Complex.continuous_re.comp ((continuous_dFp_circle ha hg h1 h2).mul (by fun_prop))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 2 * π) (x₀ := r) (s := Ioo (r - ε) (r + ε))
    (F := fun s θ => g (circleMap 0 s θ)) (F' := fun s θ => (dFp g (circleMap 0 s θ) * Complex.exp (θ * I)).re)
    (bound := fun _ => B) hs
    (Filter.eventually_of_mem hs fun x hx => (hFc x hx).aestronglyMeasurable)
    ((hFc r ⟨by linarith, by linarith⟩).intervalIntegrable (μ := volume) 0 (2 * π))
    (hF'c.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ x hx => by
      calc ‖(dFp g (circleMap 0 x θ) * Complex.exp (θ * I)).re‖ ≤ ‖dFp g (circleMap 0 x θ) * Complex.exp (θ * I)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖dFp g (circleMap 0 x θ)‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        _ ≤ B := hB _ (hmemK x hx θ))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ x hx =>
      hasDerivAt_circle_radial (harmonicAt_circle ha hg (by linarith [hx.1]) (by linarith [hx.2]) θ))
  have hval : ∫ θ in (0:ℝ)..2 * π, (dFp g (circleMap 0 r θ) * Complex.exp (θ * I)).re = (Jint g 1 r).re / r := by
    have e : ∀ θ : ℝ, dFp g (circleMap 0 r θ) * Complex.exp (θ * I) =
        ((r : ℂ))⁻¹ * (dFp g (circleMap 0 r θ) * circleMap 0 r θ ^ (1 : ℤ)) := by
      intro θ
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [zpow_one, circleMap_zero]
      field_simp
    have hc : Continuous fun θ : ℝ => dFp g (circleMap 0 r θ) * Complex.exp (θ * I) :=
      (continuous_dFp_circle ha hg h1 h2).mul (by fun_prop)
    have := (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 (2 * π)))
    simp only [Complex.reCLM_apply] at this
    rw [this]
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul]
    unfold Jint
    simp [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
    rw [inv_mul_eq_div]
  rw [← hval]
  exact key.2

theorem mean_mode_form {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hg : HarmonicOnNhd g (ringSet a b)) :
    ∃ α β : ℝ, ∀ r : ℝ, a < r → r < b →
      ∫ θ in (0:ℝ)..2 * π, g (circleMap 0 r θ) = α + β * Real.log r := by
  set r0 : ℝ := (a + b) / 2 with hr0
  have h01 : a < r0 := by rw [hr0]; linarith
  have h02 : r0 < b := by rw [hr0]; linarith
  set c : ℝ := (Jint g 1 r0).re with hc
  set m : ℝ → ℝ := fun s => ∫ θ in (0:ℝ)..2 * π, g (circleMap 0 s θ) with hm
  have hder : ∀ r ∈ Ioo a b, HasDerivAt (fun s => m s - c * Real.log s) 0 r := by
    intro r hr
    have hr0' : 0 < r := ha.trans_lt hr.1
    have h1 := hasDerivAt_mean ha hg hr.1 hr.2
    rw [Jint_const ha hg _ hr.1 hr.2 h01 h02] at h1
    have h2 := (Real.hasDerivAt_log hr0'.ne').const_mul c
    have := h1.sub h2
    have e : (Jint g 1 r0).re / r - c * r⁻¹ = 0 := by rw [hc]; field_simp; ring
    exact this.congr_deriv e
  have hconst : ∀ r ∈ Ioo a b, m r - c * Real.log r = m r0 - c * Real.log r0 := by
    intro r hr
    refine IsOpen.is_const_of_deriv_eq_zero (f := fun s => m s - c * Real.log s) (s := Ioo a b) isOpen_Ioo
      isPreconnected_Ioo (fun x hx => (hder x hx).differentiableAt.differentiableWithinAt) (fun x hx => ?_) hr ⟨h01, h02⟩
    simpa using (hder x hx).deriv
  refine ⟨m r0 - c * Real.log r0, c, fun r h1 h2 => ?_⟩
  have := hconst r ⟨h1, h2⟩
  simp only [hm] at this ⊢
  linarith

/-- the two Laurent basis functions of the `k`-th mode: `r^k, r^{-k}` (`k ≥ 1`), `1, log r` (`k = 0`) -/
def lauA (k : ℕ) (r : ℝ) : ℝ := if k = 0 then 1 else r ^ k

def lauB (k : ℕ) (r : ℝ) : ℝ := if k = 0 then Real.log r else (r ^ k)⁻¹

/-- **Laurent form of the circle modes of a harmonic function on an annulus.** -/
theorem exists_laurent_circInt {g : ℂ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hg : HarmonicOnNhd g (ringSet a b)) (i : ℕ × Bool) :
    ∃ α β : ℝ, ∀ r : ℝ, a < r → r < b → circInt g r i = α * lauA i.1 r + β * lauB i.1 r := by
  by_cases hk : i.1 = 0
  · obtain ⟨α, β, h⟩ := mean_mode_form ha hab hg
    refine ⟨(2 * π)⁻¹ * α, (2 * π)⁻¹ * β, fun r h1 h2 => ?_⟩
    unfold circInt
    simp only [trW, hk, ↓reduceIte, one_mul, lauA, lauB]
    rw [h r h1 h2]; ring
  · have hk1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.2 hk
    obtain ⟨α, β, α', β', h⟩ := cos_sin_mode_form ha hab hg hk1
    cases hb : i.2
    · refine ⟨(2 * π)⁻¹ * α', (2 * π)⁻¹ * β', fun r h1 h2 => ?_⟩
      unfold circInt
      simp only [trW, hk, ↓reduceIte, hb, modeW, lauA, lauB, Bool.false_eq_true]
      rw [(h r h1 h2).2]; ring
    · refine ⟨(2 * π)⁻¹ * α, (2 * π)⁻¹ * β, fun r h1 h2 => ?_⟩
      unfold circInt
      simp only [trW, hk, ↓reduceIte, hb, modeW, lauA, lauB]
      rw [(h r h1 h2).1]; ring

end Trace
end LQGBallBdyDim









