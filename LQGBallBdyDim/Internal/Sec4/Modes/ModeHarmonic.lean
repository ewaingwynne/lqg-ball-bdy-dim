import LQGBallBdyDim.Internal.Sec4.Modes.HarmonicSeries
import LQGBallBdyDim.Internal.Sec4.Modes.ModeSeries

/-!
# Harmonicity of `harmBall`, `harmOut`, `harmIn`

Gwynne, arXiv:1909.08588, §4.1.1 (S2-G1).  Each harmonic part is `Re` of a Laurent-type series
`Σ_k α_k (C_k - i S_k) (u - z)^k + γ_k (C_k + i S_k) (u - z)^{-k}` (`laurentTerm`), with `C_k = cmode`, `S_k = smode`
the modes on the data circle.  Under linear growth of the modes (`ModeGrowth`, a.s. true by `ae_mode_growth`)
the series converges normally locally uniformly on the disc, resp. the annulus, so that `harmonicOnNhd_modeSum`
shows that `harmBall f z r` is harmonic on `B_r(z)`, `harmOut f z a b` and `harmIn f z a b` on the annulus
`A_{a,b}(z)` (`harmonicOnNhd_harmBall`, `harmonicOnNhd_harmOut`, `harmonicOnNhd_harmIn`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology Metric Set Complex LQGMetric
open InnerProductSpace (HarmonicOnNhd HarmonicAt)

namespace LQGBallBdyDim

theorem summable_mul_geom_aux {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (K : ℝ) :
    Summable fun k : ℕ => K * (k * q ^ k) := summable_mul_geom h0 h1 K

/-- Laurent-type term `α (C - iS) (u - z)^k + γ (C + iS) (u - z)^{-k}` -/
def laurentTerm (z : ℂ) (α γ C S : ℕ → ℝ) (k : ℕ) (u : ℂ) : ℂ :=
  (α k : ℂ) * ((C k : ℂ) - (S k : ℂ) * I) * (u - z) ^ k +
    (γ k : ℂ) * ((C k : ℂ) + (S k : ℂ) * I) * ((u - z) ^ k)⁻¹

theorem re_laurentTerm {z u : ℂ} (hu : u ≠ z) (α γ C S : ℕ → ℝ) (k : ℕ) :
    (laurentTerm z α γ C S k u).re =
      (α k * ‖u - z‖ ^ k + γ k * (‖u - z‖ ^ k)⁻¹) *
        (C k * Real.cos (k * Complex.arg (u - z)) + S k * Real.sin (k * Complex.arg (u - z))) := by
  have hw : u - z ≠ 0 := sub_ne_zero.2 hu
  set ρ := ‖u - z‖ with hρ
  set c := Real.cos (k * Complex.arg (u - z)) with hc
  set s := Real.sin (k * Complex.arg (u - z)) with hs
  have hρ0 : 0 < ρ := norm_pos_iff.2 hw
  have hpow : (u - z) ^ k = ((ρ : ℂ) ^ k) * ((c : ℂ) + (s : ℂ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (u - z)]
    rw [mul_pow, ← Complex.exp_nat_mul, ← hρ]
    have : (k : ℂ) * (↑(Complex.arg (u - z)) * I) = ((k * Complex.arg (u - z) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hinv : ((u - z) ^ k)⁻¹ = (((ρ : ℂ) ^ k)⁻¹) * ((c : ℂ) - (s : ℂ) * I) := by
    rw [hpow, mul_inv]
    congr 1
    refine inv_eq_of_mul_eq_one_right ?_
    have : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast hcs
    linear_combination this - (s : ℂ) ^ 2 * Complex.I_sq
  rw [laurentTerm, hinv, hpow]
  have e1 : (((ρ : ℂ) ^ k)⁻¹) = (((ρ ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have e2 : ((ρ : ℂ) ^ k) = ((ρ ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  ring


theorem norm_laurentTerm_le (z u : ℂ) (α γ C S : ℕ → ℝ) (k : ℕ) :
    ‖laurentTerm z α γ C S k u‖ ≤
      (|α k| * ‖u - z‖ ^ k + |γ k| * (‖u - z‖ ^ k)⁻¹) * (|C k| + |S k|) := by
  have h1 : ‖(C k : ℂ) - (S k : ℂ) * I‖ ≤ |C k| + |S k| := by
    refine (norm_sub_le _ _).trans ?_
    simp
  have h2 : ‖(C k : ℂ) + (S k : ℂ) * I‖ ≤ |C k| + |S k| := by
    refine (norm_add_le _ _).trans ?_
    simp
  unfold laurentTerm
  refine (norm_add_le _ _).trans ?_
  have e1 : ‖(α k : ℂ) * ((C k : ℂ) - (S k : ℂ) * I) * (u - z) ^ k‖ ≤
      |α k| * ‖u - z‖ ^ k * (|C k| + |S k|) := by
    rw [norm_mul, norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs]
    nlinarith [abs_nonneg (α k), pow_nonneg (norm_nonneg (u - z)) k, norm_nonneg ((C k : ℂ) - (S k : ℂ) * I),
      mul_nonneg (abs_nonneg (α k)) (pow_nonneg (norm_nonneg (u - z)) k)]
  have e2 : ‖(γ k : ℂ) * ((C k : ℂ) + (S k : ℂ) * I) * ((u - z) ^ k)⁻¹‖ ≤
      |γ k| * (‖u - z‖ ^ k)⁻¹ * (|C k| + |S k|) := by
    rw [norm_mul, norm_mul, Complex.norm_real, norm_inv, norm_pow, Real.norm_eq_abs]
    nlinarith [abs_nonneg (γ k), inv_nonneg.2 (pow_nonneg (norm_nonneg (u - z)) k),
      norm_nonneg ((C k : ℂ) + (S k : ℂ) * I),
      mul_nonneg (abs_nonneg (γ k)) (inv_nonneg.2 (pow_nonneg (norm_nonneg (u - z)) k))]
  linarith


theorem harmonicOnNhd_harmBall {f : DistC} {z : ℂ} {r A : ℝ} (hr : 0 < r) (hG : ModeGrowth f z r A) :
    HarmonicOnNhd (harmBall f z r) (ball z r) := by
  have hA := hG.nonneg
  set α : ℕ → ℝ := fun k => if k = 0 then 0 else (r ^ k)⁻¹ with hα
  set γ : ℕ → ℝ := fun _ => 0 with hγ
  set T : ℕ → ℂ → ℂ := laurentTerm z α γ (fun k => cmode f z r k) (fun k => smode f z r k) with hT
  have hTd : ∀ k, DifferentiableOn ℂ (T k) (ball z r) := by
    intro k
    have : T k = fun u => (α k : ℂ) * ((cmode f z r k : ℂ) - (smode f z r k : ℂ) * I) * (u - z) ^ k := by
      funext u; simp [hT, laurentTerm, hγ]
    rw [this]
    exact (by fun_prop : Differentiable ℂ _).differentiableOn
  have key := harmonicOnNhd_modeSum (U := ball z r) isOpen_ball z T hTd ?_
    (fun u k => if k = 0 then 0 else (‖u - z‖ / r) ^ k) (fun k => cmode f z r k) (fun k => smode f z r k) ?_
  · exact key
  · intro x hx
    have hx' : ‖x - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
    set ρ' : ℝ := (‖x - z‖ + r) / 2 with hρ'
    have hρ'r : ρ' < r := by rw [hρ']; linarith
    have hxρ : ‖x - z‖ < ρ' := by rw [hρ']; linarith
    have hρ0 : 0 ≤ ρ' := (norm_nonneg _).trans hxρ.le
    clear_value ρ'
    refine ⟨ρ' - ‖x - z‖, by linarith, fun y hy => ?_, fun k => 2 * A * (k * (ρ' / r) ^ k),
      summable_mul_geom_aux (by positivity) ((div_lt_one hr).2 hρ'r) _, fun k y hy => ?_⟩
    · have : ‖y - x‖ < ρ' - ‖x - z‖ := by simpa [mem_ball, dist_eq_norm] using hy
      have h2 : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by
        have := norm_add_le (y - x) (x - z); simpa using this
      simp only [mem_ball, dist_eq_norm]; linarith
    · have hyρ : ‖y - z‖ ≤ ρ' := by
        have : ‖y - x‖ < ρ' - ‖x - z‖ := by simpa [mem_ball, dist_eq_norm] using hy
        have h2 : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by
          have := norm_add_le (y - x) (x - z); simpa using this
        linarith
      refine (norm_laurentTerm_le z y α γ _ _ k).trans ?_
      by_cases hk : k = 0
      · subst hk; simp [hα, hγ]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      obtain ⟨g1, g2⟩ := hG k hk1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      simp only [hα, hγ, hk, ↓reduceIte, abs_zero, zero_mul, add_zero, abs_inv, abs_pow, abs_of_pos hr]
      calc (r ^ k)⁻¹ * ‖y - z‖ ^ k * (|cmode f z r k| + |smode f z r k|)
          ≤ (r ^ k)⁻¹ * ρ' ^ k * (2 * A * k) := by
            have h3 : ‖y - z‖ ^ k ≤ ρ' ^ k := pow_le_pow_left₀ (norm_nonneg _) hyρ k
            have h4 : |cmode f z r k| + |smode f z r k| ≤ 2 * A * k := by linarith
            have h5 : (0 : ℝ) ≤ (r ^ k)⁻¹ := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left h3 h5) h4 (by positivity) (by positivity)
        _ = _ := by rw [div_pow]; ring
  · intro u hu k
    by_cases huz : u = z
    · subst huz
      by_cases hk : k = 0
      · simp [hT, laurentTerm, hα, hk, hγ]
      · simp [hT, laurentTerm, hα, hk, hγ, zero_pow hk]
    · rw [hT, re_laurentTerm huz]
      by_cases hk : k = 0
      · simp [hα, hγ, hk]
      · simp only [hα, hγ, hk, ↓reduceIte, zero_mul, add_zero, div_pow]
        field_simp

/-- the reciprocal of the denominator of the radial weights -/
def betaK (a b : ℝ) (k : ℕ) : ℝ := ((b / a) ^ k - (a / b) ^ k)⁻¹

theorem betaK_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) {k : ℕ} (hk : 1 ≤ k) : 0 < betaK a b k := by
  have := den_ge ha hab hk
  have hc := one_sub_sq_pos ha hab
  have : 0 < (b / a) ^ k * (1 - (a / b) ^ 2) := by
    have : 0 < b := ha.trans hab
    positivity
  exact inv_pos.2 (by linarith)

theorem betaK_le {a b : ℝ} (ha : 0 < a) (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    betaK a b k ≤ (a / b) ^ k / (1 - (a / b) ^ 2) := by
  have hb : 0 < b := ha.trans hab
  have hc := one_sub_sq_pos ha hab
  have hd := den_ge ha hab hk
  have hpos : 0 < (b / a) ^ k * (1 - (a / b) ^ 2) := by positivity
  unfold betaK
  calc ((b / a) ^ k - (a / b) ^ k)⁻¹ ≤ ((b / a) ^ k * (1 - (a / b) ^ 2))⁻¹ := inv_anti₀ hpos hd
    _ = (a / b) ^ k / (1 - (a / b) ^ 2) := by
        rw [mul_inv, ← inv_pow, inv_div]; ring

theorem outW_eq {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (k : ℕ) :
    outW a b ρ k = (if k = 0 then 0 else betaK a b k * (a ^ k)⁻¹) * ρ ^ k +
      (if k = 0 then 0 else -(betaK a b k * a ^ k)) * (ρ ^ k)⁻¹ := by
  by_cases hk : k = 0
  · simp [outW, hk]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  have hD : 0 < betaK a b k := betaK_pos ha hab hk1
  have hD' : (b / a) ^ k - (a / b) ^ k ≠ 0 := by
    intro h; unfold betaK at hD; rw [h] at hD; simp at hD
  simp only [outW, betaK, hk, ↓reduceIte, div_pow]
  field_simp
  ring

theorem inW_eq {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 0 < ρ) (k : ℕ) :
    inW a b ρ k = (if k = 0 then 0 else -(betaK a b k * (b ^ k)⁻¹)) * ρ ^ k +
      (if k = 0 then 0 else betaK a b k * b ^ k) * (ρ ^ k)⁻¹ := by
  by_cases hk : k = 0
  · simp [inW, hk]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  have hD : 0 < betaK a b k := betaK_pos ha hab hk1
  have hD' : (b / a) ^ k - (a / b) ^ k ≠ 0 := by
    intro h; unfold betaK at hD; rw [h] at hD; simp at hD
  simp only [inW, betaK, hk, ↓reduceIte, div_pow]
  field_simp
  ring

theorem differentiableOn_laurentTerm {z : ℂ} {U : Set ℂ} (hU : ∀ u ∈ U, u ≠ z) (α γ C S : ℕ → ℝ) (k : ℕ) :
    DifferentiableOn ℂ (laurentTerm z α γ C S k) U := by
  unfold laurentTerm
  refine DifferentiableOn.add (by fun_prop) (DifferentiableOn.mul (differentiableOn_const _) ?_)
  exact ((differentiableOn_id.sub_const z).pow k).inv fun u hu => pow_ne_zero k (sub_ne_zero.2 (hU u hu))

theorem isOpen_annulusSet (z : ℂ) (a b : ℝ) : IsOpen {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- a neighbourhood ball of a point of the annulus, inside a thinner closed annulus -/
theorem exists_ball_annulus {z x : ℂ} {a b : ℝ} (hx : a < ‖x - z‖ ∧ ‖x - z‖ < b) :
    ∃ ε > 0, a < ‖x - z‖ - ε ∧ ‖x - z‖ + ε < b ∧
      ∀ y ∈ ball x ε, ‖x - z‖ - ε ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ‖x - z‖ + ε := by
  refine ⟨min (‖x - z‖ - a) (b - ‖x - z‖) / 2, by have := hx.1; have := hx.2; positivity, ?_, ?_, fun y hy => ?_⟩
  · have := min_le_left (‖x - z‖ - a) (b - ‖x - z‖); linarith [hx.1, hx.2,
      lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)]
  · have := min_le_right (‖x - z‖ - a) (b - ‖x - z‖); linarith [hx.1, hx.2,
      lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)]
  · have h1 : ‖y - x‖ < min (‖x - z‖ - a) (b - ‖x - z‖) / 2 := by simpa [mem_ball, dist_eq_norm] using hy
    have h2 : ‖y - z‖ ≤ ‖y - x‖ + ‖x - z‖ := by
      have := norm_add_le (y - x) (x - z); simpa using this
    have h3 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      have := norm_add_le (x - y) (y - z); simpa using this
    rw [norm_sub_rev x y] at h3
    constructor <;> linarith

theorem harmonicOnNhd_harmOut {f : DistC} {z : ℂ} {a b A : ℝ} (ha : 0 < a) (hab : a < b)
    (hG : ModeGrowth f z b A) :
    HarmonicOnNhd (harmOut f z a b) {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := by
  have hA := hG.nonneg
  have hb : 0 < b := ha.trans hab
  have hc := one_sub_sq_pos ha hab
  set α : ℕ → ℝ := fun k => if k = 0 then 0 else betaK a b k * (a ^ k)⁻¹ with hα
  set γ : ℕ → ℝ := fun k => if k = 0 then 0 else -(betaK a b k * a ^ k) with hγ
  set T : ℕ → ℂ → ℂ := laurentTerm z α γ (fun k => cmode f z b k) (fun k => smode f z b k) with hT
  have hne : ∀ u ∈ {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b}, u ≠ z := by
    intro u hu huz; subst huz; simp at hu; linarith [hu.1]
  refine harmonicOnNhd_modeSum (isOpen_annulusSet z a b) z T
    (fun k => differentiableOn_laurentTerm hne _ _ _ _ k) ?_
    (fun u k => outW a b ‖u - z‖ k) (fun k => cmode f z b k) (fun k => smode f z b k) ?_
  · intro x hx
    obtain ⟨ε, hε, hlo, hhi, hball⟩ := exists_ball_annulus hx
    have hbpos : 0 < ‖x - z‖ + ε := by linarith
    refine ⟨ε, hε, fun y hy => ?_, fun k => 4 * A / (1 - (a / b) ^ 2) * (k * ((‖x - z‖ + ε) / b) ^ k),
      summable_mul_geom_aux (by positivity) ((div_lt_one hb).2 hhi) _, fun k y hy => ?_⟩
    · have := hball y hy
      show _ ∧ _; constructor <;> linarith [this.1, this.2]
    · obtain ⟨h1, h2⟩ := hball y hy
      refine (norm_laurentTerm_le z y α γ _ _ k).trans ?_
      by_cases hk : k = 0
      · subst hk; simp [hα, hγ]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      obtain ⟨g1, g2⟩ := hG k hk1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hβ := betaK_pos ha hab hk1
      have hβle := betaK_le ha hab hk1
      have hρ : 0 < ‖y - z‖ := by linarith
      set ρ := ‖y - z‖ with hρdef
      have hρb : ρ < b := by linarith
      have t1 : |α k| * ρ ^ k ≤ ((‖x - z‖ + ε) / b) ^ k / (1 - (a / b) ^ 2) := by
        simp only [hα, hk, ↓reduceIte]
        rw [abs_of_nonneg (by positivity)]
        calc betaK a b k * (a ^ k)⁻¹ * ρ ^ k = betaK a b k * (ρ / a) ^ k := by rw [div_pow]; ring
          _ ≤ (a / b) ^ k / (1 - (a / b) ^ 2) * (ρ / a) ^ k := by gcongr
          _ = (ρ / b) ^ k / (1 - (a / b) ^ 2) := by
              rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; field_simp
          _ ≤ _ := by gcongr
      have t2 : |γ k| * (ρ ^ k)⁻¹ ≤ ((‖x - z‖ + ε) / b) ^ k / (1 - (a / b) ^ 2) := by
        simp only [hγ, hk, ↓reduceIte]
        rw [abs_neg, abs_of_nonneg (by positivity)]
        calc betaK a b k * a ^ k * (ρ ^ k)⁻¹ = betaK a b k * (a / ρ) ^ k := by rw [div_pow]; ring
          _ ≤ (a / b) ^ k / (1 - (a / b) ^ 2) * 1 := by
              gcongr
              exact pow_le_one₀ (by positivity) ((div_le_one hρ).2 (by linarith))
          _ ≤ _ := by
              rw [mul_one]; gcongr; linarith
      have h4 : |cmode f z b k| + |smode f z b k| ≤ 2 * A * k := by linarith
      calc (|α k| * ρ ^ k + |γ k| * (ρ ^ k)⁻¹) * (|cmode f z b k| + |smode f z b k|)
          ≤ (2 * (((‖x - z‖ + ε) / b) ^ k / (1 - (a / b) ^ 2))) * (2 * A * k) :=
            mul_le_mul (by linarith) h4 (by positivity) (by positivity)
        _ = _ := by ring
  · intro u hu k
    have hu0 : u ≠ z := hne u hu
    rw [hT, re_laurentTerm hu0]
    have hρ : 0 < ‖u - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hu0)
    rw [outW_eq ha hab hρ k]

theorem harmonicOnNhd_logPart {z : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (K : ℝ) :
    HarmonicOnNhd (fun u : ℂ => K * (Real.log (b / ‖u - z‖) / Real.log (b / a)))
      {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := by
  intro x hx
  have hxz : x ≠ z := by
    intro h; subst h; simp at hx; linarith [hx.1, hx.2]
  have hlog : HarmonicAt (fun u : ℂ => Real.log ‖u - z‖) x :=
    AnalyticAt.harmonicAt_log_norm (f := fun u => u - z) (by fun_prop) (sub_ne_zero.2 hxz)
  have hh : HarmonicAt (fun u : ℂ => (K / Real.log (b / a)) • (Real.log b - Real.log ‖u - z‖)) x :=
    ((InnerProductSpace.harmonicAt_const (Real.log b)).sub hlog).const_smul (c := K / Real.log (b / a))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hh
  have hU : IsOpen {u : ℂ | ‖u - z‖ ≠ 0} := isOpen_ne_fun (continuous_id.sub continuous_const).norm
    continuous_const
  filter_upwards [hU.mem_nhds (show ‖x - z‖ ≠ 0 from norm_ne_zero_iff.2 (sub_ne_zero.2 hxz))] with u hu
  have hu' : ‖u - z‖ ≠ 0 := hu
  simp only [smul_eq_mul]
  rw [Real.log_div hb.ne' hu']
  ring

theorem harmonicOnNhd_harmIn {f : DistC} {z : ℂ} {a b A : ℝ} (ha : 0 < a) (hab : a < b)
    (hG : ModeGrowth f z a A) :
    HarmonicOnNhd (harmIn f z a b) {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := by
  have hA := hG.nonneg
  have hb : 0 < b := ha.trans hab
  have hc := one_sub_sq_pos ha hab
  set α : ℕ → ℝ := fun k => if k = 0 then 0 else -(betaK a b k * (b ^ k)⁻¹) with hα
  set γ : ℕ → ℝ := fun k => if k = 0 then 0 else betaK a b k * b ^ k with hγ
  set T : ℕ → ℂ → ℂ := laurentTerm z α γ (fun k => cmode f z a k) (fun k => smode f z a k) with hT
  have hne : ∀ u ∈ {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b}, u ≠ z := by
    intro u hu huz; subst huz; simp at hu; linarith [hu.1]
  have hmode : HarmonicOnNhd (fun u => modeSum (inW a b ‖u - z‖) (Complex.arg (u - z))
      (fun k => cmode f z a k) (fun k => smode f z a k)) {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := by
    refine harmonicOnNhd_modeSum (isOpen_annulusSet z a b) z T
      (fun k => differentiableOn_laurentTerm hne _ _ _ _ k) ?_
      (fun u k => inW a b ‖u - z‖ k) (fun k => cmode f z a k) (fun k => smode f z a k) ?_
    · intro x hx
      obtain ⟨ε, hε, hlo, hhi, hball⟩ := exists_ball_annulus hx
      have hlo0 : 0 < ‖x - z‖ - ε := by linarith
      refine ⟨ε, hε, fun y hy => ?_, fun k => 4 * A / (1 - (a / b) ^ 2) * (k * (a / (‖x - z‖ - ε)) ^ k),
        summable_mul_geom_aux (by positivity) ((div_lt_one hlo0).2 hlo) _, fun k y hy => ?_⟩
      · have := hball y hy
        show _ ∧ _; constructor <;> linarith [this.1, this.2]
      · obtain ⟨h1, h2⟩ := hball y hy
        refine (norm_laurentTerm_le z y α γ _ _ k).trans ?_
        by_cases hk : k = 0
        · subst hk; simp [hα, hγ]
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
        obtain ⟨g1, g2⟩ := hG k hk1
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
        have hβ := betaK_pos ha hab hk1
        have hβle := betaK_le ha hab hk1
        have hρ : 0 < ‖y - z‖ := by linarith
        set ρ := ‖y - z‖ with hρdef
        have hρb : ρ < b := by linarith
        have hab' : a / b ≤ a / (‖x - z‖ - ε) := by
          apply div_le_div_of_nonneg_left ha.le hlo0; linarith
        have t1 : |α k| * ρ ^ k ≤ (a / (‖x - z‖ - ε)) ^ k / (1 - (a / b) ^ 2) := by
          simp only [hα, hk, ↓reduceIte]
          rw [abs_neg, abs_of_nonneg (by positivity)]
          calc betaK a b k * (b ^ k)⁻¹ * ρ ^ k = betaK a b k * (ρ / b) ^ k := by rw [div_pow]; ring
            _ ≤ (a / b) ^ k / (1 - (a / b) ^ 2) * 1 := by
                gcongr
                exact pow_le_one₀ (by positivity) ((div_le_one hb).2 hρb.le)
            _ ≤ _ := by
                rw [mul_one]; gcongr
        have t2 : |γ k| * (ρ ^ k)⁻¹ ≤ (a / (‖x - z‖ - ε)) ^ k / (1 - (a / b) ^ 2) := by
          simp only [hγ, hk, ↓reduceIte]
          rw [abs_of_nonneg (by positivity)]
          calc betaK a b k * b ^ k * (ρ ^ k)⁻¹ = betaK a b k * (b / ρ) ^ k := by rw [div_pow]; ring
            _ ≤ (a / b) ^ k / (1 - (a / b) ^ 2) * (b / ρ) ^ k := by gcongr
            _ = (a / ρ) ^ k / (1 - (a / b) ^ 2) := by
                rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; field_simp
            _ ≤ _ := by
                gcongr
        have h4 : |cmode f z a k| + |smode f z a k| ≤ 2 * A * k := by linarith
        calc (|α k| * ρ ^ k + |γ k| * (ρ ^ k)⁻¹) * (|cmode f z a k| + |smode f z a k|)
            ≤ (2 * ((a / (‖x - z‖ - ε)) ^ k / (1 - (a / b) ^ 2))) * (2 * A * k) :=
              mul_le_mul (by linarith) h4 (by positivity) (by positivity)
          _ = _ := by ring
    · intro u hu k
      have hu0 : u ≠ z := hne u hu
      rw [hT, re_laurentTerm hu0]
      have hρ : 0 < ‖u - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hu0)
      rw [inW_eq ha hab hρ k]
  have hlog := harmonicOnNhd_logPart (z := z) (a := a) ha.le hb (circleAvg f a z - circleAvg f b z)
  exact hlog.add hmode

section AlmostSure

variable {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {h : Ω → DistC}

/-- almost surely `harmBall` is harmonic on the ball -/
theorem ae_harmonicOnNhd_harmBall (hh : IsWholePlaneGFF h P) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, HarmonicOnNhd (harmBall (h ω) z r) (ball z r) := by
  filter_upwards [ae_mode_growth hh z hr] with ω ⟨A, hA⟩
  exact harmonicOnNhd_harmBall hr hA

/-- almost surely `harmOut` is harmonic on the annulus -/
theorem ae_harmonicOnNhd_harmOut (hh : IsWholePlaneGFF h P) (z : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ ω ∂P, HarmonicOnNhd (harmOut (h ω) z a b) {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := by
  filter_upwards [ae_mode_growth hh z (ha.trans hab)] with ω ⟨A, hA⟩
  exact harmonicOnNhd_harmOut ha hab hA

/-- almost surely `harmIn` is harmonic on the annulus -/
theorem ae_harmonicOnNhd_harmIn (hh : IsWholePlaneGFF h P) (z : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ ω ∂P, HarmonicOnNhd (harmIn (h ω) z a b) {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := by
  filter_upwards [ae_mode_growth hh z ha] with ω ⟨A, hA⟩
  exact harmonicOnNhd_harmIn ha hab hA

end AlmostSure

end LQGBallBdyDim
