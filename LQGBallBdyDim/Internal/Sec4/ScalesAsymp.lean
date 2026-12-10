import LQGBallBdyDim.Internal.Sec4.Scales
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# §4.3: asymptotics of the scales `ε_j` (used by Lemmas 4.14 and 4.15)

`Lscale j = log (1/ε_j)`, `Ssum j = Σ_{k=1}^j (log (ε_{k-1}/ε_k))^{3/4}`.

* `Lscale_succ : L_{j+1} = L_j + logGap (j+1)`, `L_{j+1} ≥ L_j + log 19`;
* `logGap_add_two : logGap (j+2) = log (j + 20)`;
* `exists_mul_le_Lscale : ∀ b, ∃ N, ∀ i ≥ N, b * i ≤ L_i` (`L_i` grows faster than linearly);
* `IsLittleL X`: `X = o(L)`; closed under sums, constant multiples, bounded sequences, shifts;
  `Ssum` and `logGap (i+1)^{3/4}` are `o(L)` (the content of `χ(j) → 0` in Lemma 4.14);
* `sum_exp_tail_le`, `sum_exp_le`: tail bounds for `Σ_{i ∈ [m,n)} exp (W_i - θ L_i)` with `W = o(L)`, `θ > 0`
  (the geometric-sum core of Lemma 4.15).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Topology

namespace LQGBallBdyDim

/-- `L_j = log (1 / ε_j)` -/
def Lscale (j : ℕ) : ℝ := Real.log (1 / epsJ j)

theorem Lscale_eq (j : ℕ) : Lscale j = -Real.log (epsJ j) := by
  simp [Lscale, Real.log_inv]

theorem Lscale_zero : Lscale 0 = Real.log 3 := by
  rw [Lscale_eq, epsJ_zero, one_div, Real.log_inv, neg_neg]

theorem Lscale_succ (j : ℕ) : Lscale (j + 1) = Lscale j + logGap (j + 1) := by
  unfold logGap
  rw [Nat.add_sub_cancel, Real.log_div (epsJ_pos j).ne' (epsJ_pos (j + 1)).ne', Lscale_eq, Lscale_eq]
  ring

theorem Lscale_succ_ge (j : ℕ) : Lscale j + Real.log 19 ≤ Lscale (j + 1) := by
  rw [Lscale_succ]
  have := logGap_ge (j + 1) (by omega)
  linarith

theorem Lscale_pos (j : ℕ) : 0 < Lscale j := by
  induction j with
  | zero =>
    rw [Lscale_zero]; exact Real.log_pos (by norm_num)
  | succ j ih =>
    have := Lscale_succ_ge j
    have : 0 < Real.log 19 := Real.log_pos (by norm_num)
    linarith

theorem Lscale_mono_add (m i : ℕ) : Lscale m + i * Real.log 19 ≤ Lscale (m + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := Lscale_succ_ge (m + i)
    rw [← add_assoc]
    push_cast
    linarith

theorem exp_neg_Lscale (j : ℕ) : Real.exp (-Lscale j) = epsJ j := by
  rw [Lscale_eq, neg_neg, Real.exp_log (epsJ_pos j)]

theorem epsJ_rpow (j : ℕ) (s : ℝ) : epsJ j ^ s = Real.exp (-s * Lscale j) := by
  rw [Real.rpow_def_of_pos (epsJ_pos j), Lscale_eq]
  congr 1; ring

/-- `Σ_{k=1}^j (log (ε_{k-1}/ε_k))^{3/4}` -/
def Ssum (j : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 j, logGap k ^ ((3 : ℝ) / 4)

theorem Ssum_zero : Ssum 0 = 0 := by simp [Ssum]

theorem Ssum_succ (j : ℕ) : Ssum (j + 1) = Ssum j + logGap (j + 1) ^ ((3 : ℝ) / 4) := by
  unfold Ssum
  rw [Finset.sum_Icc_succ_top (by omega)]

theorem Ssum_nonneg (j : ℕ) : 0 ≤ Ssum j := by
  unfold Ssum
  exact Finset.sum_nonneg fun k hk => Real.rpow_nonneg (logGap_pos k (Finset.mem_Icc.1 hk).1).le _

theorem sum_logGap (j : ℕ) : ∑ k ∈ Finset.Icc 1 j, logGap k = Lscale j - Lscale 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Lscale_succ]; ring

theorem logGap_add_two (j : ℕ) : logGap (j + 2) = Real.log ((j : ℝ) + 20) := by
  unfold logGap
  show Real.log (epsJ (j + 1) / epsJ (j + 2)) = _
  rw [epsJ_succ, epsJ_succ]
  congr 1
  have h1 : ((j + 1 + 19).factorial : ℝ) = ((j + 20 : ℕ) : ℝ) * ((j + 19).factorial : ℝ) := by
    rw [show j + 1 + 19 = (j + 19) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have hf : (0 : ℝ) < ((j + 19).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [h1]
  field_simp
  push_cast; ring

/-- `L_i` grows faster than linearly -/
theorem exists_mul_le_Lscale (b : ℝ) : ∃ N : ℕ, ∀ i ≥ N, b * i ≤ Lscale i := by
  rcases le_or_gt b 0 with hb | hb
  · exact ⟨0, fun i _ => by nlinarith [Lscale_pos i, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]⟩
  -- steps of size ≥ 2b beyond `N₁`
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.exp (2 * b))
  have step : ∀ i ≥ N₁ + 1, Lscale i + 2 * b ≤ Lscale (i + 1) := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hg : logGap (k + 1 + 1) = Real.log ((k : ℝ) + 20) := logGap_add_two k
    rw [Lscale_succ (k + 1), hg]
    have : 2 * b ≤ Real.log ((k : ℝ) + 20) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : (N₁ : ℝ) ≤ k := by exact_mod_cast (by omega : N₁ ≤ k)
      linarith
    linarith
  have key : ∀ t : ℕ, Lscale (N₁ + 1) + t * (2 * b) ≤ Lscale (N₁ + 1 + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := step (N₁ + 1 + t) (by omega)
      rw [← add_assoc]; push_cast
      linarith
  refine ⟨2 * (N₁ + 1), fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, i = N₁ + 1 + t := ⟨i - (N₁ + 1), by omega⟩
  have h1 := key t
  have h2 := Lscale_pos (N₁ + 1)
  have ht : (N₁ + 1 : ℝ) ≤ t := by exact_mod_cast (by omega : N₁ + 1 ≤ t)
  push_cast
  nlinarith

/-! ### `o(L)` sequences -/

/-- `X = o(L)`: for all `δ > 0`, eventually `|X i| ≤ δ L_i`. -/
def IsLittleL (X : ℕ → ℝ) : Prop := ∀ δ > 0, ∃ M : ℕ, ∀ i ≥ M, |X i| ≤ δ * Lscale i

theorem IsLittleL.add {X Y : ℕ → ℝ} (hX : IsLittleL X) (hY : IsLittleL Y) :
    IsLittleL fun i => X i + Y i := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := hX (δ / 2) (by positivity)
  obtain ⟨M₂, h₂⟩ := hY (δ / 2) (by positivity)
  refine ⟨max M₁ M₂, fun i hi => ?_⟩
  have := h₁ i (le_trans (le_max_left _ _) hi)
  have := h₂ i (le_trans (le_max_right _ _) hi)
  calc |X i + Y i| ≤ |X i| + |Y i| := abs_add_le _ _
    _ ≤ δ * Lscale i := by linarith

theorem IsLittleL.const_mul {X : ℕ → ℝ} (hX : IsLittleL X) (c : ℝ) :
    IsLittleL fun i => c * X i := by
  intro δ hδ
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, fun i _ => by simp; positivity [Lscale_pos i]⟩
  obtain ⟨M, h⟩ := hX (δ / |c|) (by positivity)
  refine ⟨M, fun i hi => ?_⟩
  have := h i hi
  rw [abs_mul]
  calc |c| * |X i| ≤ |c| * (δ / |c| * Lscale i) := by gcongr
    _ = δ * Lscale i := by field_simp

theorem isLittleL_const (c : ℝ) : IsLittleL fun _ => c := by
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_mul_le_Lscale (|c| / δ)
  refine ⟨N + 1, fun i hi => ?_⟩
  have h1 := hN i (by omega)
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have h2 : |c| ≤ δ * Lscale i := by
    have : |c| / δ * 1 ≤ |c| / δ * i := by gcongr
    have h3 : |c| / δ ≤ Lscale i := by linarith
    rwa [div_le_iff₀ hδ, mul_comm] at h3
  exact h2

theorem IsLittleL.of_abs_le {X Y : ℕ → ℝ} (hY : IsLittleL Y) (h : ∃ M, ∀ i ≥ M, |X i| ≤ |Y i|) :
    IsLittleL X := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := h
  obtain ⟨M₂, h₂⟩ := hY δ hδ
  exact ⟨max M₁ M₂, fun i hi => (h₁ i (le_trans (le_max_left _ _) hi)).trans
    (h₂ i (le_trans (le_max_right _ _) hi))⟩

/-- `log (i + 19) = o(L_i)` (this is `logGap (i+1)` for `i ≥ 1`) -/
theorem isLittleL_log_add : IsLittleL fun i : ℕ => Real.log ((i : ℝ) + 19) := by
  intro δ hδ
  set c := δ / 2 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨N, hN⟩ := exists_mul_le_Lscale (1 + (19 * c + |Real.log c|) / c)
  refine ⟨N + 1, fun i hi => ?_⟩
  have h1 := hN i (by omega)
  have hpos : 0 < Real.log ((i : ℝ) + 19) := Real.log_pos (by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith)
  rw [abs_of_pos hpos]
  have hlog : Real.log ((i : ℝ) + 19) ≤ c * ((i : ℝ) + 19) - 1 - Real.log c := by
    have := Real.log_le_sub_one_of_pos (show 0 < c * ((i : ℝ) + 19) by positivity)
    rw [Real.log_mul hc0.ne' (by positivity)] at this
    linarith
  have hab : -Real.log c ≤ |Real.log c| := neg_le_abs _
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have hK : 0 ≤ 19 * c + |Real.log c| := by positivity
  have h2 : c * ((1 + (19 * c + |Real.log c|) / c) * i) ≤ c * Lscale i := by gcongr
  have h3 : c * ((1 + (19 * c + |Real.log c|) / c) * i) = c * i + (19 * c + |Real.log c|) * i := by
    field_simp
  have h4 : 19 * c + |Real.log c| ≤ (19 * c + |Real.log c|) * i := by nlinarith
  have := Lscale_pos i
  rw [hc] at *
  nlinarith

theorem isLittleL_logGap_succ : IsLittleL fun i : ℕ => logGap (i + 1) := by
  refine isLittleL_log_add.of_abs_le ⟨1, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [logGap_add_two j]
  have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hp : 0 < Real.log ((j : ℝ) + 20) := Real.log_pos (by linarith)
  have hp' : 0 < Real.log (((j + 1 : ℕ) : ℝ) + 19) := Real.log_pos (by push_cast; linarith)
  rw [abs_of_pos hp, abs_of_pos hp']
  have : ((j + 1 : ℕ) : ℝ) + 19 = (j : ℝ) + 20 := by push_cast; ring
  rw [this]

theorem exists_Lscale_succ_le : ∃ M : ℕ, ∀ i ≥ M, Lscale (i + 1) ≤ 2 * Lscale i := by
  obtain ⟨M, h⟩ := isLittleL_logGap_succ 1 one_pos
  refine ⟨M, fun i hi => ?_⟩
  have := h i hi
  rw [Lscale_succ, abs_of_pos (logGap_pos _ (by omega))] at *
  linarith

theorem IsLittleL.shift {X : ℕ → ℝ} (hX : IsLittleL X) : IsLittleL fun i => X (i + 1) := by
  intro δ hδ
  obtain ⟨M₁, h₁⟩ := hX (δ / 2) (by positivity)
  obtain ⟨M₂, h₂⟩ := exists_Lscale_succ_le
  refine ⟨max M₁ M₂, fun i hi => ?_⟩
  have a1 := h₁ (i + 1) (by have := le_max_left M₁ M₂; omega)
  have a2 := h₂ i (le_trans (le_max_right _ _) hi)
  calc |X (i + 1)| ≤ δ / 2 * Lscale (i + 1) := a1
    _ ≤ δ / 2 * (2 * Lscale i) := by gcongr
    _ = δ * Lscale i := by ring

theorem rpow_three_quarter_le {x : ℝ} (hx : 0 ≤ x) {δ : ℝ} (hδ : 0 < δ) :
    x ^ ((3 : ℝ) / 4) ≤ δ * x + (δ ^ 3)⁻¹ := by
  set t := x ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx _
  have h4 : t ^ 4 = x := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have h3 : t ^ 3 = x ^ ((3 : ℝ) / 4) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [← h3, ← h4]
  by_cases hc : δ⁻¹ ≤ t
  · have : t ^ 3 ≤ δ * t ^ 4 := by
      have : 1 ≤ δ * t := by
        have := mul_le_mul_of_nonneg_left hc hδ.le
        rwa [mul_inv_cancel₀ hδ.ne'] at this
      nlinarith [pow_nonneg ht0 3]
    have : 0 ≤ (δ ^ 3)⁻¹ := by positivity
    linarith
  · push Not at hc
    have : t ^ 3 ≤ (δ⁻¹) ^ 3 := pow_le_pow_left₀ ht0 hc.le 3
    rw [inv_pow] at this
    have : 0 ≤ δ * t ^ 4 := by positivity
    linarith

theorem isLittleL_logGap_rpow_succ : IsLittleL fun i : ℕ => logGap (i + 1) ^ ((3 : ℝ) / 4) := by
  refine isLittleL_logGap_succ.of_abs_le ⟨0, fun i _ => ?_⟩
  have h1 : 1 ≤ logGap (i + 1) := by
    have := logGap_ge (i + 1) (by omega)
    have : (1 : ℝ) ≤ Real.log 19 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have : logGap (i + 1) ^ ((3 : ℝ) / 4) ≤ logGap (i + 1) := by
    calc logGap (i + 1) ^ ((3 : ℝ) / 4) ≤ logGap (i + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = _ := Real.rpow_one _
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_nonneg (by linarith)]
  exact this

theorem isLittleL_Ssum : IsLittleL Ssum := by
  intro δ hδ
  set d := δ / 2 with hd
  have hd0 : 0 < d := by positivity
  obtain ⟨N, hN⟩ := exists_mul_le_Lscale (((d ^ 3)⁻¹) / d)
  refine ⟨N, fun j hj => ?_⟩
  have hS : Ssum j ≤ d * (Lscale j - Lscale 0) + j * (d ^ 3)⁻¹ := by
    calc Ssum j ≤ ∑ k ∈ Finset.Icc 1 j, (d * logGap k + (d ^ 3)⁻¹) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact rpow_three_quarter_le (logGap_pos k (Finset.mem_Icc.1 hk).1).le hd0
      _ = d * (Lscale j - Lscale 0) + j * (d ^ 3)⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_logGap]; simp
  have h1 := hN j hj
  have h2 : (j : ℝ) * (d ^ 3)⁻¹ ≤ d * Lscale j := by
    have : (d ^ 3)⁻¹ / d * j ≤ Lscale j := h1
    have h3 : (j : ℝ) * (d ^ 3)⁻¹ = d * ((d ^ 3)⁻¹ / d * j) := by field_simp
    rw [h3]; gcongr
  have := mul_pos hd0 (Lscale_pos 0)
  rw [abs_of_nonneg (Ssum_nonneg j)]
  have hδd : δ = 2 * d := by rw [hd]; ring
  rw [hδd]
  nlinarith

theorem isLittleL_Ssum_succ : IsLittleL fun i => Ssum (i + 1) := isLittleL_Ssum.shift

/-! ### Geometric tail sums -/

/-- If `W_i ≤ δ₁ L_i` for `i ≥ M₀` and `m ≥ M₀`, `0 < δ₁ < θ`, the tail sum is bounded by a constant times
`exp (-(θ - δ₁) L_m)`. -/
theorem sum_exp_tail_le {W : ℕ → ℝ} {θ δ₁ : ℝ} (hθ : δ₁ < θ) {M₀ : ℕ}
    (hW : ∀ i ≥ M₀, W i ≤ δ₁ * Lscale i) {m : ℕ} (hm : M₀ ≤ m) (n : ℕ) :
    ∑ i ∈ Finset.Ico m n, Real.exp (W i - θ * Lscale i) ≤
      (1 - Real.exp (-((θ - δ₁) * Real.log 19)))⁻¹ * Real.exp (-((θ - δ₁) * Lscale m)) := by
  set q := Real.exp (-((θ - δ₁) * Real.log 19)) with hq
  have hl19 : 0 < Real.log 19 := Real.log_pos (by norm_num)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    have : 0 < (θ - δ₁) * Real.log 19 := mul_pos (by linarith) hl19
    linarith
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ k ∈ Finset.range (n - m), Real.exp (W (m + k) - θ * Lscale (m + k)) ≤
      Real.exp (-((θ - δ₁) * Lscale m)) * q ^ k := by
    intro k _
    have h1 := hW (m + k) (by omega)
    have h2 := Lscale_mono_add m k
    have hqk : q ^ k = Real.exp (-((θ - δ₁) * (k * Real.log 19))) := by
      rw [hq, ← Real.exp_nat_mul]; congr 1; ring
    rw [hqk, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 0 < θ - δ₁ := by linarith
    nlinarith
  calc ∑ k ∈ Finset.range (n - m), Real.exp (W (m + k) - θ * Lscale (m + k))
      ≤ ∑ k ∈ Finset.range (n - m), Real.exp (-((θ - δ₁) * Lscale m)) * q ^ k :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-((θ - δ₁) * Lscale m)) * ∑ k ∈ Finset.range (n - m), q ^ k := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-((θ - δ₁) * Lscale m)) * (1 - q)⁻¹ := by
        gcongr
        calc ∑ k ∈ Finset.range (n - m), q ^ k ≤ ∑' k, q ^ k :=
              (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ (fun k _ => pow_nonneg hq0 k)
          _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
    _ = _ := by ring

/-- tail bound with a clean exponent: for `W = o(L)`, `θ > 0`, `δ > 0` and `m` large, for all `n`,
`Σ_{i ∈ [m,n)} exp (W_i - θ L_i) ≤ exp (-(θ - δ) L_m)`. -/
theorem sum_exp_tail_le' {W : ℕ → ℝ} (hW : IsLittleL W) {θ : ℝ} (hθ : 0 < θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ,
      ∑ i ∈ Finset.Ico m n, Real.exp (W i - θ * Lscale i) ≤ Real.exp (-((θ - δ) * Lscale m)) := by
  set δ₁ := min δ (θ / 2) / 2 with hδ₁
  have hmin : 0 < min δ (θ / 2) := lt_min hδ (by positivity)
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁δ : 2 * δ₁ ≤ δ := by rw [hδ₁]; linarith [min_le_left δ (θ / 2)]
  have hδ₁θ : 2 * δ₁ ≤ θ / 2 := by rw [hδ₁]; linarith [min_le_right δ (θ / 2)]
  obtain ⟨M₀, hM₀⟩ := hW δ₁ hδ₁0
  set c := (1 - Real.exp (-((θ - δ₁) * Real.log 19)))⁻¹ with hc
  have hc0 : 0 < c := by
    have hl19 : 0 < Real.log 19 := Real.log_pos (by norm_num)
    have : Real.exp (-((θ - δ₁) * Real.log 19)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < (θ - δ₁) * Real.log 19 := mul_pos (by linarith) hl19
      linarith
    exact inv_pos.2 (by linarith)
  -- `log c ≤ δ₁ L_m` for large `m`
  obtain ⟨N, hN⟩ := exists_mul_le_Lscale (|Real.log c| / δ₁)
  refine ⟨max M₀ (N + 1), fun m hm n => ?_⟩
  have hm0 : M₀ ≤ m := le_trans (le_max_left _ _) hm
  have hmN : N + 1 ≤ m := le_trans (le_max_right _ _) hm
  have h1 := sum_exp_tail_le (by linarith : δ₁ < θ) (fun i hi => (le_abs_self _).trans (hM₀ i hi)) hm0 n
  refine h1.trans ?_
  rw [← hc]
  have hlogc : Real.log c ≤ δ₁ * Lscale m := by
    have := hN m (by omega)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have h2 : |Real.log c| / δ₁ ≤ Lscale m := by
      have : |Real.log c| / δ₁ * 1 ≤ |Real.log c| / δ₁ * m := by gcongr
      linarith
    rw [div_le_iff₀ hδ₁0] at h2
    linarith [le_abs_self (Real.log c)]
  calc c * Real.exp (-((θ - δ₁) * Lscale m)) = Real.exp (Real.log c + -((θ - δ₁) * Lscale m)) := by
        rw [Real.exp_add, Real.exp_log hc0]
    _ ≤ Real.exp (-((θ - δ) * Lscale m)) := by
        apply Real.exp_le_exp.2
        have := Lscale_pos m
        nlinarith

/-- a uniform bound for all partial sums `Σ_{i < n}` (`m = 0`) -/
theorem sum_exp_le {W : ℕ → ℝ} (hW : IsLittleL W) {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ, ∀ n : ℕ, ∑ i ∈ Finset.range n, Real.exp (W i - θ * Lscale i) ≤ B := by
  obtain ⟨M, hM⟩ := sum_exp_tail_le' hW hθ (half_pos hθ)
  refine ⟨∑ i ∈ Finset.range M, Real.exp (W i) + 1, fun n => ?_⟩
  by_cases hn : n ≤ M
  · have : ∑ i ∈ Finset.range n, Real.exp (W i - θ * Lscale i) ≤ ∑ i ∈ Finset.range M, Real.exp (W i) := by
      calc _ ≤ ∑ i ∈ Finset.range n, Real.exp (W i) := by
            refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 ?_
            have := Lscale_pos i
            nlinarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            (fun i _ _ => (Real.exp_pos _).le)
    linarith
  · push Not at hn
    rw [← Finset.sum_range_add_sum_Ico _ hn.le]
    have h1 : ∑ i ∈ Finset.range M, Real.exp (W i - θ * Lscale i) ≤
        ∑ i ∈ Finset.range M, Real.exp (W i) := by
      refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 ?_
      have := Lscale_pos i
      nlinarith
    have h2 := hM M le_rfl n
    have h3 : Real.exp (-((θ - θ / 2) * Lscale M)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := Lscale_pos M
      nlinarith
    linarith

/-- `X = o(L)` implies `X_i / L_i → 0`. -/
theorem IsLittleL.tendsto_div {X : ℕ → ℝ} (hX : IsLittleL X) :
    Tendsto (fun i => X i / Lscale i) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := hX (ε / 2) (by positivity)
  refine ⟨M, fun i hi => ?_⟩
  have hL := Lscale_pos i
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL, div_lt_iff₀ hL]
  have := hM i hi
  nlinarith

/-- `ε_i → 0` quantitatively: `ε_i ≤ r` for large `i` when `r > 0`. -/
theorem exists_epsJ_le {r : ℝ} (hr : 0 < r) : ∃ i : ℕ, epsJ i ≤ r := by
  obtain ⟨N, hN⟩ := exists_mul_le_Lscale 1
  obtain ⟨k, hk⟩ := exists_nat_ge (Real.log r⁻¹)
  refine ⟨max N k, ?_⟩
  have h1 := hN (max N k) (le_max_left _ _)
  have h2 : (k : ℝ) ≤ (max N k : ℕ) := by exact_mod_cast le_max_right N k
  have h3 : Real.log r⁻¹ ≤ Lscale (max N k) := by linarith
  rw [← exp_neg_Lscale]
  calc Real.exp (-Lscale (max N k)) ≤ Real.exp (-Real.log r⁻¹) := Real.exp_le_exp.2 (by linarith)
    _ = r := by rw [Real.exp_neg, Real.exp_log (inv_pos.2 hr), inv_inv]

end LQGBallBdyDim
