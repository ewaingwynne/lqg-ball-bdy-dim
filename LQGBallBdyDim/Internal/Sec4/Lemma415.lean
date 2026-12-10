import LQGBallBdyDim.Internal.Sec4.Lemma415Upper

/-!
# §4.3: Lemma 4.15 (circle-annulus distances are `ε^{ξ(Q-α)+o(1)}` on `E^n(z)`)

Gwynne, arXiv:1909.08588, Lemma 4.15 (`source/paper.txt` L2103-L2192).  Pointwise statements about a field
`f ∈ E^n(z)`; the `o_m(1)` of (4.46) is stated as: for every `δ > 0` there is `M` (depending only on
`γ, α, A, K`) such that for `m ≥ M` the two bounds `ε_m^{ξ(Q-α)+δ} ≤ sup ≤ ε_m^{ξ(Q-α)-δ}` hold, for all
`n > m`, all `D`, all `z`, all `f ∈ E^n(z)`.

Hypotheses beyond membership in `E^n(z)` (see also `Lemma414`, `Lemma415Upper`):
* `0 < A`, `0 ≤ K`, `0 < γ < 2` (only `0 < γ`) and `α < Q γ` (the audit notes `α < Q` is used by 4.15);
* `|h_{ε_0}(z)| ≤ A` (the missing condition 1 of `E_{z,0}`, see `Lemma414`);
* `WeylScalingAt p f` (Axiom III at `f`), `(p.D f).IsLength` (Axiom I at `f`: used only for the lower bound), and
  the convergence of the Fourier series of the harmonic parts at the scales used (a.s. properties).

`lemma_4_15_dist0` is (4.47): there is a constant `S > 1` (depending only on `γ, α, A, K`) with
`D_h(0, B_{ε_n}(z)) ∈ [S⁻¹, S]` for `z ∈ A_{1/4,1/3}(0)`, `n ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable {p : EvPar} {μ : Measure DistC} {c7 : Set (DistOn (ballO 0 (1 / 3)))} {n : ℕ} {z : ℂ} {f : DistC}

/-- `sup_{u,v ∈ A_{ε_n,ε_m}(z)} D_h(u,v)` -/
def annSup (D : ContMetric) (z : ℂ) (n m : ℕ) : ℝ≥0∞ :=
  ⨆ u ∈ (Blueprint.annulus z (epsJ n) (epsJ m) : Set ℂ), ⨆ v ∈ (Blueprint.annulus z (epsJ n) (epsJ m) : Set ℂ),
    ENNReal.ofReal (D.1 (u, v))

theorem annSup_le_bandDiam (D : ContMetric) (z : ℂ) (n m : ℕ) :
    annSup D z n m ≤ bandDiam D (cband z (epsJ n) (epsJ m)) :=
  iSup₂_le fun _ hu => iSup₂_le fun _ hv =>
    ofReal_le_bandDiam D (annulus_subset_cband z n m hu) (annulus_subset_cband z n m hv)

/-- upper bound of (4.46): for `m` large -/
theorem lemma_4_15_upper_aux {γ α A K : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) (hK : 0 ≤ K) (hα : α < Q γ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → p.K = K → ∀ (μ : Measure DistC)
      (c7 : Set (DistOn (ballO 0 (1 / 3)))) (m n : ℕ) (z : ℂ) (f : DistC), M ≤ m → m < n →
      f ∈ En p μ c7 n z → |circleAvg f (epsJ 0) z| ≤ A → WeylScalingAt p f →
      (∀ i, m ≤ i → i < n →
        (∃ g, Tendsto (partOut f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) ∧
        ∃ g, Tendsto (partIn f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) →
      annSup (p.D f) z n m ≤ ENNReal.ofReal (epsJ m ^ (xiGamma γ * (Q γ - α) - δ)) := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hθ : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (by linarith)
  obtain ⟨M, hM⟩ := sum_exp_tail_le' (isLittleL_W415par (γ := γ) (α := α) (A := A) (K := K) hA hξ) hθ hδ
  refine ⟨M, fun p hγ hα' hA' hK' μ c7 m n z f hm hmn hf h0 hW hconv => ?_⟩
  subst hγ; subst hα'; subst hA'; subst hK'
  have h1 := (annSup_le_bandDiam (p.D f) z n m).trans
    (bandDiam_le_exp hf hA hK hξ h0 hW hmn hconv)
  refine h1.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (hM m hm n).trans ?_
  rw [epsJ_rpow]
  apply le_of_eq
  congr 1
  ring

/-- the lower bound of (4.46) in terms of `cond4`: `sup ≥ D(∂B_{2ε_{m+1}}, ∂B_{3ε_{m+1}})` (length metric) -/
theorem setDist_le_annSup (D : ContMetric) (hD : D.IsLength) (z : ℂ) {m n : ℕ} (hmn : m < n) :
    Blueprint.setDist D (Metric.sphere z (2 * epsJ (m + 1))) (Metric.sphere z (3 * epsJ (m + 1))) ≤
      annSup D z n m := by
  have hε := epsJ_pos (m + 1)
  have hn : epsJ n ≤ epsJ (m + 1) := epsJ_strictAnti.antitone hmn
  have hm := epsJ_succ_mul_le m
  set u : ℂ := z + ((3 * epsJ (m + 1) / 2 : ℝ) : ℂ) with hu
  set v : ℂ := z + ((4 * epsJ (m + 1) : ℝ) : ℂ) with hv
  have hnu : ‖u - z‖ = 3 * epsJ (m + 1) / 2 := by
    rw [hu, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnv : ‖v - z‖ = 4 * epsJ (m + 1) := by
    rw [hv, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hu' : u ∈ (Blueprint.annulus z (epsJ n) (epsJ m) : Set ℂ) :=
    ⟨by show epsJ n < ‖u - z‖; rw [hnu]; linarith, by show ‖u - z‖ < epsJ m; rw [hnu]; linarith⟩
  have hv' : v ∈ (Blueprint.annulus z (epsJ n) (epsJ m) : Set ℂ) :=
    ⟨by show epsJ n < ‖v - z‖; rw [hnv]; linarith, by show ‖v - z‖ < epsJ m; rw [hnv]; linarith⟩
  refine (setDist_sphere_le_dist D hD (x := u) (y := v) (by rw [hnu]; linarith) (by linarith)
    (by rw [hnv]; linarith)).trans ?_
  exact le_iSup₂_of_le u hu' (le_iSup₂_of_le v hv' le_rfl)

/-- the lower bound of (4.46) in real form -/
theorem lower_real {γ α A : ℝ} (hA : 0 < A) (hξ : 0 < xiGamma γ) {m : ℕ} {a : ℝ}
    (ha : α * Lscale (m + 1) - G415par A α (m + 1) ≤ a) :
    Real.exp (-(xiGamma γ * (Q γ - α) * Lscale m + (xiGamma γ * (Q γ - α) * logGap (m + 1) + Real.log A +
        xiGamma γ * G415par A α (m + 1)))) ≤
      A⁻¹ * epsJ (m + 1) ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * a) := by
  have hAinv : A⁻¹ = Real.exp (-Real.log A) := by rw [Real.exp_neg, Real.exp_log hA]
  rw [hAinv, epsJ_rpow, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hL := Lscale_succ m
  have h1 : xiGamma γ * (α * Lscale (m + 1) - G415par A α (m + 1)) ≤ xiGamma γ * a :=
    mul_le_mul_of_nonneg_left ha hξ.le
  rw [hL] at h1 ⊢
  nlinarith [h1]

theorem isLittleL_lowerY {γ α A : ℝ} :
    IsLittleL fun m : ℕ => xiGamma γ * (Q γ - α) * logGap (m + 1) + Real.log A +
      xiGamma γ * G415par A α (m + 1) := by
  have h := (isLittleL_logGap_succ.const_mul (xiGamma γ * (Q γ - α))).add
    ((isLittleL_const (Real.log A + xiGamma γ * (A + |α| * Real.log 3))).add
      (isLittleL_Ssum_succ.const_mul (xiGamma γ * A)))
  have e : (fun m : ℕ => xiGamma γ * (Q γ - α) * logGap (m + 1) + Real.log A +
      xiGamma γ * G415par A α (m + 1)) = fun m : ℕ => xiGamma γ * (Q γ - α) * logGap (m + 1) +
      (Real.log A + xiGamma γ * (A + |α| * Real.log 3) + xiGamma γ * A * Ssum (m + 1)) := by
    funext m; unfold G415par; ring
  rw [e]
  exact h

/-- lower bound of (4.46) for `m` large -/
theorem lemma_4_15_lower_aux {γ α A K : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) (hK : 0 ≤ K) (hα : α < Q γ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → p.K = K → ∀ (μ : Measure DistC)
      (c7 : Set (DistOn (ballO 0 (1 / 3)))) (m n : ℕ) (z : ℂ) (f : DistC), M ≤ m → m < n →
      f ∈ En p μ c7 n z → |circleAvg f (epsJ 0) z| ≤ A → (p.D f).IsLength →
      ENNReal.ofReal (epsJ m ^ (xiGamma γ * (Q γ - α) + δ)) ≤ annSup (p.D f) z n m := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  obtain ⟨M, hM⟩ := isLittleL_lowerY (γ := γ) (α := α) (A := A) δ hδ
  refine ⟨M, fun p hγ hα' hA' hK' μ c7 m n z f hm hmn hf h0 hlen => ?_⟩
  subst hγ; subst hα'; subst hA'; subst hK'
  have h4 : f ∈ cond4 p z (m + 1) := Ezj_cond4 (mem_Ezj_of_En hf (by omega) (by omega))
  have h4' : ENNReal.ofReal (p.A⁻¹ * epsJ (m + 1) ^ (xiGamma p.γ * Q p.γ) *
      Real.exp (xiGamma p.γ * circleAvg f (epsJ (m + 1)) z)) ≤
      Blueprint.setDist (p.D f) (Metric.sphere z (2 * epsJ (m + 1))) (Metric.sphere z (3 * epsJ (m + 1))) := h4
  have hb : |circleAvg f (epsJ (m + 1)) z - p.α * Lscale (m + 1)| ≤ G415par p.A p.α (m + 1) :=
    circleAvg_scale_bound hf h0 (m + 1) (by omega)
  have hlow := lower_real (γ := p.γ) (α := p.α) (A := p.A) (m := m) hA hξ
    (a := circleAvg f (epsJ (m + 1)) z) (by linarith [(abs_le.1 hb).1])
  have hY := (le_abs_self _).trans (hM m hm)
  have hsd := setDist_le_annSup (p.D f) hlen z hmn
  calc ENNReal.ofReal (epsJ m ^ (xiGamma p.γ * (Q p.γ - p.α) + δ))
      ≤ ENNReal.ofReal (p.A⁻¹ * epsJ (m + 1) ^ (xiGamma p.γ * Q p.γ) *
        Real.exp (xiGamma p.γ * circleAvg f (epsJ (m + 1)) z)) := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlow)
        rw [epsJ_rpow]
        refine Real.exp_le_exp.2 ?_
        simp only at hY
        nlinarith
    _ ≤ _ := h4'
    _ ≤ _ := hsd

/-- **Lemma 4.15, (4.46)**: `sup_{u,v ∈ A_{ε_n,ε_m}(z)} D_h(u,v) = ε_m^{ξ(Q-α)+o_m(1)}` on `E^n(z)`,
`n ≥ m + 1`, with the `o_m(1)` depending only on `γ, α, A, K`. -/
theorem lemma_4_15 {γ α A K : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) (hK : 0 ≤ K) (hα : α < Q γ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → p.K = K → ∀ (μ : Measure DistC)
      (c7 : Set (DistOn (ballO 0 (1 / 3)))) (m n : ℕ) (z : ℂ) (f : DistC), M ≤ m → m < n →
      f ∈ En p μ c7 n z → |circleAvg f (epsJ 0) z| ≤ A → WeylScalingAt p f → (p.D f).IsLength →
      (∀ i, m ≤ i → i < n →
        (∃ g, Tendsto (partOut f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) ∧
        ∃ g, Tendsto (partIn f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) →
      ENNReal.ofReal (epsJ m ^ (xiGamma γ * (Q γ - α) + δ)) ≤ annSup (p.D f) z n m ∧
      annSup (p.D f) z n m ≤ ENNReal.ofReal (epsJ m ^ (xiGamma γ * (Q γ - α) - δ)) := by
  obtain ⟨M₁, h₁⟩ := lemma_4_15_lower_aux (K := K) hγ0 hA hK hα hδ
  obtain ⟨M₂, h₂⟩ := lemma_4_15_upper_aux (K := K) hγ0 hA hK hα hδ
  refine ⟨max M₁ M₂, fun p hγ hα' hA' hK' μ c7 m n z f hm hmn hf h0 hW hlen hconv => ⟨?_, ?_⟩⟩
  · exact h₁ p hγ hα' hA' hK' μ c7 m n z f (le_trans (le_max_left _ _) hm) hmn hf h0 hlen
  · exact h₂ p hγ hα' hA' hK' μ c7 m n z f (le_trans (le_max_right _ _) hm) hmn hf h0 hW hconv

theorem setDist_comm_pair (D : ContMetric) (A B : Set ℂ) :
    Blueprint.setDist D A B = Blueprint.setDist D B A := by
  rw [GM.setDist_eq_iInf D A B, GM.setDist_eq_iInf D B A]
  apply le_antisymm
  · refine le_iInf₂ fun y hy => le_iInf₂ fun x hx => ?_
    refine iInf₂_le_of_le x hx (iInf₂_le_of_le y hy ?_)
    rw [D.2.symm x y]
  · refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    refine iInf₂_le_of_le y hy (iInf₂_le_of_le x hx ?_)
    rw [D.2.symm x y]

/-- **Lemma 4.15, (4.47)**: there is `S > 1`, depending only on `γ, α, A, K`, with
`D_h(0, B_{ε_n}(z)) ∈ [S⁻¹, S]` on `E^n(z)`, for `z ∈ A_{1/4,1/3}(0)` and `n ≥ 1`. -/
theorem lemma_4_15_dist0 {γ α A K : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) (hK : 0 ≤ K) (hα : α < Q γ) :
    ∃ S : ℝ, 1 < S ∧ ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → p.K = K → ∀ (μ : Measure DistC)
      (c7 : Set (DistOn (ballO 0 (1 / 3)))) (n : ℕ) (z : ℂ) (f : DistC), 1 ≤ n →
      z ∈ (Blueprint.annulus 0 (1 / 4) (1 / 3) : Set ℂ) →
      f ∈ En p μ c7 n z → |circleAvg f (epsJ 0) z| ≤ A → WeylScalingAt p f → (p.D f).IsLength →
      (∀ i, 0 ≤ i → i < n →
        (∃ g, Tendsto (partOut f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) ∧
        ∃ g, Tendsto (partIn f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) →
      ENNReal.ofReal S⁻¹ ≤ Blueprint.setDist (p.D f) {0} (Metric.ball z (epsJ n)) ∧
      Blueprint.setDist (p.D f) {0} (Metric.ball z (epsJ n)) ≤ ENNReal.ofReal S := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hθ : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (by linarith)
  obtain ⟨B, hB⟩ := sum_exp_le (isLittleL_W415par (γ := γ) (α := α) (A := A) (K := K) hA hξ) hθ
  -- the lower constant
  set c₁ : ℝ := A⁻¹ * epsJ 1 ^ (xiGamma γ * Q γ) *
    Real.exp (xiGamma γ * (α * Lscale 1 - G415par A α 1)) with hc₁
  have hc₁0 : 0 < c₁ := by
    have := epsJ_pos 1
    positivity
  refine ⟨max 2 (max B c₁⁻¹), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro p hγ hα' hA' hK' μ c7 n z f hn hz hf h0 hW hlen hconv
  subst hγ; subst hα'; subst hA'; subst hK'
  have hzn : 1 / 4 < ‖z‖ ∧ ‖z‖ < 1 / 3 := by
    have := hz
    simpa [Blueprint.annulus] using this
  have hε1 := epsJ_pos 1
  have hε1' : 19 * epsJ 1 ≤ epsJ 0 := epsJ_succ_mul_le 0
  rw [epsJ_zero] at hε1'
  have hεn : epsJ n ≤ epsJ 1 := epsJ_strictAnti.antitone hn
  have hεn0 : 0 < epsJ n := epsJ_pos n
  constructor
  · -- lower bound
    have hS : c₁⁻¹ ≤ max 2 (max B c₁⁻¹) := (le_max_right _ _).trans (le_max_right _ _)
    have hSp : 0 < max 2 (max B c₁⁻¹) := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    have hSinv : (max 2 (max B c₁⁻¹))⁻¹ ≤ c₁ := by
      rw [inv_le_comm₀ hSp hc₁0]; exact hS
    refine le_trans (ENNReal.ofReal_le_ofReal hSinv) ?_
    rw [GM.setDist_eq_iInf]
    refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
    have hx0 : x = 0 := hx
    subst hx0
    have hy' : ‖y - z‖ < epsJ n := by
      have := hy; rw [mem_ball, dist_eq_norm] at this; exact this
    have h4 : f ∈ cond4 p z 1 := Ezj_cond4 (mem_Ezj_of_En hf le_rfl hn)
    have h4' : ENNReal.ofReal (p.A⁻¹ * epsJ 1 ^ (xiGamma p.γ * Q p.γ) *
        Real.exp (xiGamma p.γ * circleAvg f (epsJ 1) z)) ≤
        Blueprint.setDist (p.D f) (Metric.sphere z (2 * epsJ 1)) (Metric.sphere z (3 * epsJ 1)) := h4
    have hb : |circleAvg f (epsJ 1) z - p.α * Lscale 1| ≤ G415par p.A p.α 1 :=
      circleAvg_scale_bound hf h0 1 hn
    have hc : c₁ ≤ p.A⁻¹ * epsJ 1 ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg f (epsJ 1) z) := by
      rw [hc₁]
      gcongr
      have := (abs_le.1 hb).1
      have h2 : p.α * Lscale 1 - G415par p.A p.α 1 ≤ circleAvg f (epsJ 1) z := by linarith
      exact h2
    refine (ENNReal.ofReal_le_ofReal hc).trans (h4'.trans ?_)
    rw [ofReal_dist_comm (p.D f) 0 y]
    exact setDist_sphere_le_dist (p.D f) hlen (x := y) (y := 0) (by linarith) (by linarith)
      (by rw [zero_sub, norm_neg]; linarith)
  · -- upper bound
    have hSB : B ≤ max 2 (max B c₁⁻¹) := (le_max_left _ _).trans (le_max_right _ _)
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hSB)
    rw [setDist_comm_pair]
    set y : ℂ := z + ((epsJ n : ℝ) : ℂ) with hy
    have hny : ‖y - z‖ = epsJ n := by
      rw [hy, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hεn0.le]
    have hycl : y ∈ closure (Metric.ball z (epsJ n)) := by
      rw [closure_ball _ hεn0.ne']
      exact mem_closedBall_iff_norm.2 (by rw [hny])
    refine (GM.setDist_le_singleton_of_mem_closure (p.D f) hycl).trans ?_
    rw [GM.setDist_eq_iInf]
    refine iInf₂_le_of_le y (mem_singleton y) (iInf₂_le_of_le 0 (mem_singleton 0) ?_)
    have hy_mem : y ∈ cband z (epsJ n) (epsJ 0) :=
      ⟨by rw [hny], by rw [hny]; exact epsJ_strictAnti.antitone (Nat.zero_le n)⟩
    have h0_mem : (0 : ℂ) ∈ cband z (epsJ n) (epsJ 0) :=
      ⟨by rw [zero_sub, norm_neg]; linarith, by rw [zero_sub, norm_neg, epsJ_zero]; linarith⟩
    have hbd := ofReal_le_bandDiam (p.D f) hy_mem h0_mem
    have hsum := bandDiam_le_exp hf hA hK hξ h0 hW (m := 0) (by omega) hconv
    refine hbd.trans (hsum.trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.range_eq_Ico]
    exact hB n

end LQGBallBdyDim
