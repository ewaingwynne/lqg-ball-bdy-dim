import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusFourier
import LQGBallBdyDim.Internal.Sec4.Modes.ModeSeries
import LQGBallBdyDim.Internal.Sec6.Trace.ModeFacts

/-!
# Modes of the annulus harmonic function

Series side of the annulus identification: the circle modes of
`annHarm f z a b = circleAvg f b z + harmOut + harmIn` at every radius in `(a,b)`
are the interpolations of the modes of `f` at the two boundary circles.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology Complex LQGMetric
open scoped Real

noncomputable section
namespace LQGBallBdyDim
namespace Trace

theorem cos_sin_arg_circle {r : ℝ} (hr : 0 < r) (θ : ℝ) (k : ℕ) :
    Real.cos (k * Complex.arg (circleMap 0 r θ)) = Real.cos (k * θ) ∧
    Real.sin (k * Complex.arg (circleMap 0 r θ)) = Real.sin (k * θ) := by
  have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  have h1 : circleMap 0 r θ = r * Complex.exp (Complex.arg (circleMap 0 r θ) * I) := by
    have := Complex.norm_mul_exp_arg_mul_I (circleMap 0 r θ)
    rw [hn] at this; exact this.symm
  have h2 : circleMap 0 r θ = r * Complex.exp (θ * I) := by rw [circleMap_zero]
  have h3 : Complex.exp (Complex.arg (circleMap 0 r θ) * I) = Complex.exp (θ * I) := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    exact mul_left_cancel₀ hr' (h1.symm.trans h2)
  have h4 : Complex.exp (((k * Complex.arg (circleMap 0 r θ) : ℝ) : ℂ) * I) =
      Complex.exp (((k * θ : ℝ) : ℂ) * I) := by
    have e1 : (((k * Complex.arg (circleMap 0 r θ) : ℝ) : ℂ) * I) = k * (Complex.arg (circleMap 0 r θ) * I) := by
      push_cast; ring
    have e2 : (((k * θ : ℝ) : ℂ) * I) = k * (θ * I) := by push_cast; ring
    rw [e1, e2, Complex.exp_nat_mul, Complex.exp_nat_mul, h3]
  have hre := congrArg Complex.re h4
  have him := congrArg Complex.im h4
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at him
  exact ⟨hre, him⟩

theorem modeSum_arg_circle {r : ℝ} (hr : 0 < r) (θ : ℝ) (W C S : ℕ → ℝ) :
    modeSum W (Complex.arg (circleMap 0 r θ)) C S = modeSum W θ C S := by
  unfold modeSum
  congr 1
  funext N
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(cos_sin_arg_circle hr θ k).1, (cos_sin_arg_circle hr θ k).2]

theorem hasSum_modeSum {W C S : ℕ → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k (φ : ℝ), |W k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))| ≤ M k) (φ : ℝ) :
    HasSum (fun k : ℕ => W k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))) (modeSum W φ C S) := by
  have hs : Summable fun k : ℕ => W k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ)) :=
    Summable.of_norm_bounded hM (fun k => by simpa using hb k φ)
  have := hs.hasSum.tendsto_sum_nat
  unfold modeSum
  rw [this.limUnder_eq]
  exact hs.hasSum

theorem circInt_modeSum {W C S : ℕ → ℝ} {M : ℕ → ℝ} (hM : Summable M) (hW0 : W 0 = 0)
    (hb : ∀ k (φ : ℝ), |W k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))| ≤ M k) (i : ℕ × Bool) :
    (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, trW i θ * modeSum W θ C S =
      if i.1 = 0 then 0 else W i.1 * (if i.2 then C i.1 else S i.1) / 2 := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have hcont : ∀ k : ℕ, Continuous fun θ : ℝ => trW i θ *
      (W k * (C k * Real.cos (k * θ) + S k * Real.sin (k * θ))) := fun k => by
    have := continuous_trW i
    fun_prop
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0:ℝ)) (b := 2 * π)
    (F := fun (k : ℕ) (θ : ℝ) => trW i θ * (W k * (C k * Real.cos (k * θ) + S k * Real.sin (k * θ))))
    (f := fun θ => trW i θ * modeSum W θ C S) (fun k _ => M k)
    (fun k => (hcont k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc |trW i θ| * |W k * (C k * Real.cos (k * θ) + S k * Real.sin (k * θ))|
          ≤ 1 * M k := mul_le_mul (abs_trW_le i θ) (hb k θ) (abs_nonneg _) zero_le_one
        _ = M k := one_mul _)
    (ae_of_all _ fun θ _ => hM) intervalIntegrable_const
    (ae_of_all _ fun θ _ => (hasSum_modeSum hM hb θ).mul_left _)
  have hterm : ∀ k : ℕ, ∫ θ in (0:ℝ)..2 * π, trW i θ *
      (W k * (C k * Real.cos (k * θ) + S k * Real.sin (k * θ))) =
      W k * (C k * (if i.1 = 0 then (if k = 0 then 2 * π else 0) else (if i.2 = true ∧ i.1 = k then π else 0)) +
        S k * (if i.1 = 0 then 0 else (if i.2 = false ∧ i.1 = k then π else 0))) := by
    intro k
    have e : ∀ θ : ℝ, trW i θ * (W k * (C k * Real.cos (k * θ) + S k * Real.sin (k * θ))) =
        W k * C k * (trW i θ * Real.cos (k * θ)) + W k * S k * (trW i θ * Real.sin (k * θ)) := fun θ => by ring
    simp_rw [e]
    have i1 : IntervalIntegrable (fun θ : ℝ => W k * C k * (trW i θ * Real.cos (k * θ))) volume 0 (2 * π) :=
      (((continuous_trW i).mul (by fun_prop : Continuous fun θ : ℝ => Real.cos (k * θ))).const_mul _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => W k * S k * (trW i θ * Real.sin (k * θ))) volume 0 (2 * π) :=
      (((continuous_trW i).mul (by fun_prop : Continuous fun θ : ℝ => Real.sin (k * θ))).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_trW_mul_cos, integral_trW_mul_sin]
    ring
  simp_rw [hterm] at key
  by_cases hi : i.1 = 0
  · have : ∀ k : ℕ, W k * (C k * (if i.1 = 0 then (if k = 0 then 2 * π else 0) else
        (if i.2 = true ∧ i.1 = k then π else 0)) + S k * (if i.1 = 0 then 0 else
        (if i.2 = false ∧ i.1 = k then π else 0))) = 0 := by
      intro k
      simp only [hi, ite_true]
      by_cases hk : k = 0
      · subst hk; simp [hW0]
      · simp [hk]
    simp only [this] at key
    have := key.unique hasSum_zero
    simp [hi, this]
  · have : ∀ k : ℕ, W k * (C k * (if i.1 = 0 then (if k = 0 then 2 * π else 0) else
        (if i.2 = true ∧ i.1 = k then π else 0)) + S k * (if i.1 = 0 then 0 else
        (if i.2 = false ∧ i.1 = k then π else 0))) =
        if k = i.1 then W i.1 * (if i.2 then C i.1 else S i.1) * π else 0 := by
      intro k
      simp only [hi, ite_false]
      by_cases hk : k = i.1
      · subst hk
        cases hb : i.2 <;> simp
        · ring
        · ring
      · have hk' : ¬ i.1 = k := fun h => hk h.symm
        simp [hk, hk']
    simp only [this] at key
    have := key.unique (hasSum_ite_eq i.1 (W i.1 * (if i.2 then C i.1 else S i.1) * π))
    simp only [hi, ite_false]
    rw [this]
    field_simp

theorem continuous_modeSum {W C S : ℕ → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (hb : ∀ k (φ : ℝ), |W k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))| ≤ M k) :
    Continuous fun φ : ℝ => modeSum W φ C S := by
  have h1 : (fun φ : ℝ => modeSum W φ C S) = fun φ => ∑' k : ℕ,
      W k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ)) := by
    funext φ; exact (hasSum_modeSum hM hb φ).tsum_eq.symm
  rw [h1]
  exact continuous_tsum (fun k => by fun_prop) hM (fun k φ => by simpa using hb k φ)

/-- the circle mode of a function on the circle -/
def circIntφ (φ : ℝ → ℝ) (i : ℕ × Bool) : ℝ := (2 * π)⁻¹ * ∫ θ in (0:ℝ)..2 * π, trW i θ * φ θ

theorem circInt_eq_circIntφ (g : ℂ → ℝ) (r : ℝ) (i : ℕ × Bool) :
    circInt g r i = circIntφ (fun θ => g (circleMap 0 r θ)) i := rfl

theorem circIntφ_add {φ ψ : ℝ → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (i : ℕ × Bool) :
    circIntφ (fun θ => φ θ + ψ θ) i = circIntφ φ i + circIntφ ψ i := by
  unfold circIntφ
  have i1 : IntervalIntegrable (fun θ : ℝ => trW i θ * φ θ) volume 0 (2 * π) :=
    ((continuous_trW i).mul hφ).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => trW i θ * ψ θ) volume 0 (2 * π) :=
    ((continuous_trW i).mul hψ).intervalIntegrable _ _
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add i1 i2, mul_add]

theorem circIntφ_const (c : ℝ) (i : ℕ × Bool) :
    circIntφ (fun _ => c) i = if i.1 = 0 then c else 0 := by
  unfold circIntφ
  have hpi : (2 * π) ≠ 0 := by positivity
  by_cases hi : i.1 = 0
  · simp only [trW, hi, ite_true, one_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  · simp only [trW, hi, ite_false]
    rw [show (fun θ : ℝ => modeW i.2 i.1 θ * c) = fun θ => c * modeW i.2 i.1 θ from funext fun θ => mul_comm _ _,
      intervalIntegral.integral_const_mul, integral_modeW _ (Nat.one_le_iff_ne_zero.2 hi)]
    simp

theorem circIntφ_modeSum {W C S : ℕ → ℝ} {M : ℕ → ℝ} (hM : Summable M) (hW0 : W 0 = 0)
    (hb : ∀ k (φ : ℝ), |W k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))| ≤ M k) (i : ℕ × Bool) :
    circIntφ (fun θ => modeSum W θ C S) i =
      if i.1 = 0 then 0 else W i.1 * (if i.2 then C i.1 else S i.1) / 2 :=
  circInt_modeSum hM hW0 hb i

/-- `h_b(z) + 𝔥^{out} + 𝔥^{in}` on the annulus `A_{a,b}(z)` -/
def annHarm (f : DistC) (z : ℂ) (a b : ℝ) (u : ℂ) : ℝ :=
  circleAvg f b z + harmOut f z a b u + harmIn f z a b u

theorem cmode_smode_trW {f : DistC} {z : ℂ} {ρ : ℝ} (i : ℕ × Bool) (hi : i.1 ≠ 0) :
    (if i.2 then cmode f z ρ i.1 else smode f z ρ i.1) = 2 * circlePair f z ρ (trW i) := by
  rw [trW_of_pos hi]
  cases hb : i.2
  · simp only [Bool.false_eq_true, ite_false]; exact circlePair_sin_eq f z ρ i.1
  · simp only [ite_true]; exact circlePair_cos_eq f z ρ i.1

theorem bound_outW {a b r A : ℝ} (ha : 0 < a) (hab : a < b) (h1 : a ≤ r) (h2 : r < b) 
    {C S : ℕ → ℝ} (hC : ∀ k : ℕ, 1 ≤ k → |C k| ≤ A * k ∧ |S k| ≤ A * k) (k : ℕ) (φ : ℝ) :
    |outW a b r k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))| ≤
      (2 * A / (1 - (a / b) ^ 2)) * (k * (r / b) ^ k) := by
  have hc := one_sub_sq_pos ha hab
  have hb : 0 < b := ha.trans hab
  by_cases hk : k = 0
  · subst hk; simp [outW]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  obtain ⟨g1, g2⟩ := hC k hk1
  have hW := abs_outW_le ha hab h1 le_rfl h2 k
  have hcs : |C k * Real.cos (k * φ) + S k * Real.sin (k * φ)| ≤ 2 * (A * k) := by
    calc _ ≤ |C k * Real.cos (k * φ)| + |S k * Real.sin (k * φ)| := abs_add_le _ _
      _ ≤ A * k + A * k := by
        refine add_le_add ?_ ?_
        · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans g1
        · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans g2
      _ = 2 * (A * k) := by ring
  rw [abs_mul]
  calc |outW a b r k| * |C k * Real.cos (k * φ) + S k * Real.sin (k * φ)|
      ≤ ((r / b) ^ k / (1 - (a / b) ^ 2)) * (2 * (A * k)) :=
        mul_le_mul hW hcs (abs_nonneg _) (div_nonneg (by have := ha.trans_le h1; positivity) hc.le)
    _ = _ := by field_simp

theorem bound_inW {a b r A : ℝ} (ha : 0 < a) (hab : a < b) (h1 : a < r) (h2 : r ≤ b) 
    {C S : ℕ → ℝ} (hC : ∀ k : ℕ, 1 ≤ k → |C k| ≤ A * k ∧ |S k| ≤ A * k) (k : ℕ) (φ : ℝ) :
    |inW a b r k * (C k * Real.cos (k * φ) + S k * Real.sin (k * φ))| ≤
      (2 * A / (1 - (a / b) ^ 2)) * (k * (a / r) ^ k) := by
  have hc := one_sub_sq_pos ha hab
  by_cases hk : k = 0
  · subst hk; simp [inW]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
  obtain ⟨g1, g2⟩ := hC k hk1
  have hW := abs_inW_le ha hab le_rfl h2 h1 k
  have hcs : |C k * Real.cos (k * φ) + S k * Real.sin (k * φ)| ≤ 2 * (A * k) := by
    calc _ ≤ |C k * Real.cos (k * φ)| + |S k * Real.sin (k * φ)| := abs_add_le _ _
      _ ≤ A * k + A * k := by
        refine add_le_add ?_ ?_
        · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans g1
        · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans g2
      _ = 2 * (A * k) := by ring
  rw [abs_mul]
  calc |inW a b r k| * |C k * Real.cos (k * φ) + S k * Real.sin (k * φ)|
      ≤ ((a / r) ^ k / (1 - (a / b) ^ 2)) * (2 * (A * k)) :=
        mul_le_mul hW hcs (abs_nonneg _) (div_nonneg (by have := ha.trans h1; positivity) hc.le)
    _ = _ := by field_simp

/-- **Circle modes of `h_b(z) + 𝔥^{out} + 𝔥^{in}`**: on the circle of radius `r ∈ (a, b)` about `z` they are
`outW · (mode at b) + inW · (mode at a)` (and the log interpolation of the circle averages for `k = 0`). -/
theorem circInt_annHarm {f : DistC} {z : ℂ} {a b A A' : ℝ} (ha : 0 < a) (hab : a < b)
    (hGb : ModeGrowth f z b A) (hGa : ModeGrowth f z a A') {r : ℝ} (h1 : a < r) (h2 : r < b)
    (i : ℕ × Bool) :
    circInt (fun w => annHarm f z a b (w + z)) r i =
      if i.1 = 0 then circleAvg f b z + (circleAvg f a z - circleAvg f b z) * (Real.log (b / r) / Real.log (b / a))
      else outW a b r i.1 * circlePair f z b (trW i) + inW a b r i.1 * circlePair f z a (trW i) := by
  have hr : 0 < r := ha.trans h1
  have hb : 0 < b := ha.trans hab
  set K : ℝ := (circleAvg f a z - circleAvg f b z) * (Real.log (b / r) / Real.log (b / a)) with hK
  have hq1 : r / b < 1 := (div_lt_one hb).2 h2
  have hq2 : a / r < 1 := (div_lt_one hr).2 h1
  have hMo : Summable fun k : ℕ => (2 * A / (1 - (a / b) ^ 2)) * (k * (r / b) ^ k) :=
    summable_mul_geom (by positivity) hq1 _
  have hMi : Summable fun k : ℕ => (2 * A' / (1 - (a / b) ^ 2)) * (k * (a / r) ^ k) :=
    summable_mul_geom (by positivity) hq2 _
  have hbo := bound_outW ha hab h1.le h2 (C := fun k => cmode f z b k) (S := fun k => smode f z b k) hGb
  have hbi := bound_inW ha hab h1 h2.le (C := fun k => cmode f z a k) (S := fun k => smode f z a k) hGa
  have hco := continuous_modeSum hMo (W := outW a b r) (C := fun k => cmode f z b k) (S := fun k => smode f z b k) (hbo)
  have hci := continuous_modeSum hMi (W := inW a b r) (C := fun k => cmode f z a k) (S := fun k => smode f z a k) hbi
  have e : ∀ θ : ℝ, annHarm f z a b (circleMap 0 r θ + z) =
      ((circleAvg f b z + K) + modeSum (outW a b r) θ (fun k => cmode f z b k) (fun k => smode f z b k)) +
        modeSum (inW a b r) θ (fun k => cmode f z a k) (fun k => smode f z a k) := by
    intro θ
    have hn : ‖circleMap 0 r θ + z - z‖ = r := by
      rw [add_sub_cancel_right, norm_circleMap_zero, abs_of_pos hr]
    unfold annHarm harmOut harmIn
    rw [add_sub_cancel_right] at *
    simp only [hn, modeSum_arg_circle hr θ, hK]
    ring
  rw [circInt_eq_circIntφ]
  simp_rw [e]
  have hc0 : Continuous fun θ : ℝ => (circleAvg f b z + K) +
      modeSum (outW a b r) θ (fun k => cmode f z b k) (fun k => smode f z b k) := continuous_const.add hco
  rw [circIntφ_add (φ := fun θ : ℝ => (circleAvg f b z + K) +
      modeSum (outW a b r) θ (fun k => cmode f z b k) (fun k => smode f z b k))
      (ψ := fun θ : ℝ => modeSum (inW a b r) θ (fun k => cmode f z a k) (fun k => smode f z a k)) hc0 hci,
    circIntφ_add (φ := fun _ : ℝ => circleAvg f b z + K)
      (ψ := fun θ : ℝ => modeSum (outW a b r) θ (fun k => cmode f z b k) (fun k => smode f z b k))
      continuous_const hco, circIntφ_const,
    circIntφ_modeSum hMo (by simp [outW]) hbo, circIntφ_modeSum hMi (by simp [inW]) hbi]
  by_cases hi : i.1 = 0
  · simp [hi, hK]
  · simp only [hi, ite_false, zero_add]
    rw [cmode_smode_trW i hi, cmode_smode_trW i hi]
    ring

end Trace
end LQGBallBdyDim
end




