import LQGBallBdyDim.Internal.Sec5.Lemma58

/-!
# Lemma 5.7: the conditional probability of `G_{z,n}(h + Xφ_{z,1})` given `h` (lower bound)

Gwynne, arXiv:1909.08588, Lemma 5.7 (`source/paper.txt` L2360-L2368, proof L2370-L2440), audit S3-05.

For `X` uniform on `[0, R]` and independent of `h`, the conditional probability `P[G_{z,n}(h + Xφ_{z,1}) | h]`
equals `|{x ∈ [0, R] : h + xφ_{z,1} ∈ G_{z,n}}| / R` (`Basic.lintegral_shift_eq`).  The estimate (5.10) is therefore
the deterministic statement `lemma_5_7_det` on the Lebesgue measure of the level set of `θ`, together with the
a.s. input of Lemma 4.15 (`S`), Lemma 4.14 (`χ`) and condition 4:

* `measure_ge_of_theta`: the (5.16) step; instead of the derivative bound (5.15) and the fundamental theorem of
  calculus it uses `θ(y) ≤ e^{ξ (y - x)} θ(x)` directly, which gives the same bound up to the constant;
* `lemma_5_7_det`: if `θ(0) ∈ [S⁻¹, S]`, `s ≥ S` and `S⁻¹ + (e^{ξR} - 1) g₀ ≥ s + 1`
  (`g₀ ≤ D_f(∂B_{2ε_1}(z), ∂B_{3ε_1}(z))`, from (5.17)), then
  `|{x ∈ [0,R] : θ(x) ∈ [s, s + ε_n^β]}| ≥ ε_n^β / (ξ (S e^{ξR} + 1))`;
* `lemma_5_7`: the a.s. form on `E^n(z)` (with `K = A`) with `R = R(s, α, γ)` independent of `K`, `β`, `n`, `z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- the level-set estimate (5.16), from monotonicity, continuity and `θ(y) ≤ e^{ξ(y-x)}θ(x)` -/
theorem measure_ge_of_theta {θ : ℝ → ℝ} (hmono : StrictMono θ) (hcont : Continuous θ) {ξ T R η s : ℝ}
    (hξ : 0 < ξ) (hη : 0 < η) (hs0 : 0 < s) (hsT : s ≤ T) (hR : 0 ≤ R)
    (hgrowth : ∀ x y : ℝ, x ≤ y → θ y ≤ Real.exp (ξ * (y - x)) * θ x)
    (h0 : θ 0 ≤ s) (hR' : s + η ≤ θ R) :
    ENNReal.ofReal (η / (ξ * (T + η))) ≤
      volume {x : ℝ | x ∈ Icc 0 R ∧ θ x ∈ Icc s (s + η)} := by
  have hcm : ContinuousOn θ (Icc 0 R) := hcont.continuousOn
  have hivt := intermediate_value_Icc hR hcm
  obtain ⟨x₁, hx₁, e₁⟩ := hivt ⟨h0, by linarith⟩
  obtain ⟨x₂, hx₂, e₂⟩ := hivt (show s + η ∈ Icc (θ 0) (θ R) from ⟨by linarith, hR'⟩)
  have h12 : x₁ < x₂ := hmono.lt_iff_lt.1 (by rw [e₁, e₂]; linarith)
  have hsub : Icc x₁ x₂ ⊆ {x : ℝ | x ∈ Icc 0 R ∧ θ x ∈ Icc s (s + η)} := by
    intro x hx
    refine ⟨⟨hx₁.1.trans hx.1, hx.2.trans hx₂.2⟩, ?_, ?_⟩
    · rw [← e₁]; exact hmono.monotone hx.1
    · rw [← e₂]; exact hmono.monotone hx.2
  have hd : η / (ξ * (T + η)) ≤ x₂ - x₁ := by
    have hg := hgrowth x₁ x₂ h12.le
    rw [e₁, e₂] at hg
    set t := ξ * (x₂ - x₁) with ht
    have ht0 : 0 ≤ t := mul_nonneg hξ.le (by linarith)
    have hTη : 0 < T + η := by linarith
    have key : η / (T + η) ≤ t := by
      by_cases h1 : 1 ≤ t
      · refine le_trans ?_ h1
        rw [div_le_one hTη]; linarith
      · push Not at h1
        have hexp : Real.exp t * (1 - t) ≤ 1 := by
          have := Real.add_one_le_exp (-t)
          have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos t]
        have h3 : (s + η) * (1 - t) ≤ s := by
          have : 0 ≤ 1 - t := by linarith
          calc (s + η) * (1 - t) ≤ (Real.exp t * s) * (1 - t) := by gcongr
            _ = s * (Real.exp t * (1 - t)) := by ring
            _ ≤ s * 1 := by gcongr
            _ = s := mul_one s
        have h4 : η ≤ t * (s + η) := by nlinarith
        rw [div_le_iff₀ hTη]
        nlinarith
    rw [div_le_iff₀ (mul_pos hξ hTη), show ξ * (T + η) = (T + η) * ξ by ring]
    have : η / (T + η) * ((T + η) * ξ) = η * ξ := by field_simp
    have h5 : η ≤ (x₂ - x₁) * (ξ * (T + η)) := by
      have := mul_le_mul_of_nonneg_right key hTη.le
      rw [div_mul_cancel₀ _ hTη.ne'] at this
      calc η ≤ t * (T + η) := this
        _ = (x₂ - x₁) * (ξ * (T + η)) := by rw [ht]; ring
    nlinarith
  calc ENNReal.ofReal (η / (ξ * (T + η))) ≤ ENNReal.ofReal (x₂ - x₁) := ENNReal.ofReal_le_ofReal hd
    _ = volume (Icc x₁ x₂) := by rw [Real.volume_Icc]
    _ ≤ _ := measure_mono hsub

variable {p : EvPar} {μ : Measure DistC} {c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))}

/-- **Lemma 5.7, deterministic form.** -/
theorem lemma_5_7_det {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) {n : ℕ} (hn : 1 ≤ n) {S g₀ s R β : ℝ} (hS0 : 0 < S) (hβ : 0 ≤ β)
    (hSlo : S⁻¹ ≤ distOB p f z n) (hShi : distOB p f z n ≤ S)
    (hgap : g₀ ≤ annulusGap (p.D f) z (2 * epsJ 1) (3 * epsJ 1)) (hsS : S ≤ s) (hR0 : 0 ≤ R)
    (hRs : s + 1 ≤ S⁻¹ + (Real.exp (xiGamma p.γ * R) - 1) * g₀) :
    ENNReal.ofReal (epsJ n ^ β / (xiGamma p.γ * (S * Real.exp (xiGamma p.γ * R) + 1))) ≤
      volume (shiftSet f (phiZJ z 1) R (Gzn p s β z n)) := by
  obtain ⟨hgap0, hmono, hlip, hgrowth, hsub, -⟩ := lemma_5_8_det hW hξ hz le_rfl hn
  set θ := thetaZ p f z 1 n with hθ
  have hcont : Continuous θ := hlip.continuous
  have hθ0 : θ 0 = distOB p f z n := thetaZ_zero p f z 1 n
  have hS : 0 < S⁻¹ := inv_pos.2 hS0
  have hs0 : 0 < s := lt_of_lt_of_le hS0 hsS
  have hθ0S : θ 0 ≤ S := hθ0 ▸ hShi
  set T := S * Real.exp (xiGamma p.γ * R) with hT
  have hexp1 : 1 ≤ Real.exp (xiGamma p.γ * R) := Real.one_le_exp (mul_nonneg hξ.le hR0)
  have hθRup : θ R ≤ T := by
    have := hgrowth 0 R hR0
    rw [sub_zero] at this
    calc θ R ≤ Real.exp (xiGamma p.γ * R) * θ 0 := this
      _ ≤ Real.exp (xiGamma p.γ * R) * S := by gcongr
      _ = T := by rw [hT]; ring
  have hθRlo : S⁻¹ + (Real.exp (xiGamma p.γ * R) - 1) * g₀ ≤ θ R := by
    have h1 := hsub 0 R hR0
    rw [mul_zero, Real.exp_zero] at h1
    have h2 : (Real.exp (xiGamma p.γ * R) - 1) * g₀ ≤ (Real.exp (xiGamma p.γ * R) - 1) * annulusGap (p.D f) z (2 * epsJ 1) (3 * epsJ 1) :=
      mul_le_mul_of_nonneg_left hgap (by linarith)
    have h3 : S⁻¹ ≤ θ 0 := hθ0 ▸ hSlo
    linarith
  have hη0 := epsJ_rpow_pos β n
  have hη1 := epsJ_rpow_le_one hβ n
  have hsR : s + epsJ n ^ β ≤ θ R := by linarith
  have hsT : s ≤ T := by linarith
  have key := measure_ge_of_theta hmono hcont hξ hη0 hs0 hsT hR0 hgrowth (by linarith) hsR
  have hset : {x : ℝ | x ∈ Icc 0 R ∧ θ x ∈ Icc s (s + epsJ n ^ β)} = shiftSet f (phiZJ z 1) R (Gzn p s β z n) := by
    ext x; simp [shiftSet, Gzn, thetaZ, hθ]
  rw [hset] at key
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) key
  have hT0 : 0 ≤ T := by positivity
  apply div_le_div_of_nonneg_left hη0.le (by positivity)
  gcongr

/-- the constant `g₀ = A⁻¹ ε_1^{ξQ} exp(ξ (α - χ(1)) log ε_1⁻¹)` of Lemma 5.7 -/
def g57 (γ α A χ1 : ℝ) : ℝ :=
  A⁻¹ * epsJ 1 ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * ((α - χ1) * Real.log (epsJ 1)⁻¹))

theorem g57_pos (γ α A χ1 : ℝ) (hA : 0 < A) : 0 < g57 γ α A χ1 := by
  unfold g57
  have := epsJ_pos 1
  positivity

/-- **Lemma 5.7** (a.s. form).  There are `S > 1` (the constant `S_A` of Lemma 4.15 for `K = A`), and for every
`s > S` a number `R = R(s, α, γ) > 0` (independent of `K`, `β`, `n`, `z`) such that for a whole-plane GFF `h`,
almost surely, for all `n ≥ 1`, on `E^n(z)` (with `K = A`)
`|{x ∈ [0, R] : h + xφ_{z,1} ∈ G_{z,n}}| / R ≥ ε_n^β / (ξ S R e^{ξ R} + …)`, i.e.
`|{x ∈ [0,R] : D_{h + xφ_{z,1}}(0, B_{ε_n}(z)) ∈ [s, s + ε_n^β]}| ≥ ε_n^β / (ξ (S e^{ξR} + 1))`. -/
theorem lemma_5_7 {γ α A β : ℝ} (hγ0 : 0 < γ) (hA : 0 < A) (hα : α < Q γ) (hβ : 0 ≤ β) :
    ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s → ∃ R : ℝ, 0 < R ∧
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → p.K = A → IsStrongLQGMetric γ p.D →
      ∀ (μ : Measure DistC) (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) (z : ℂ),
        z ∈ (Blueprint.annulus 0 (1 / 4) (1 / 3) : Set ℂ) → ∀ {Ω : Type} [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC), IsWholePlaneGFF h P →
        ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → h ω ∈ En p μ c7 n z →
          ENNReal.ofReal (epsJ n ^ β / (xiGamma γ * (S * Real.exp (xiGamma γ * R) + 1))) ≤
            volume (shiftSet (h ω) (phiZJ z 1) R (Gzn p s β z n)) := by
  obtain ⟨S, hS1, hS⟩ := ae_lemma_4_15_dist0 (K := A) hγ0 hA hA.le hα
  obtain ⟨χ, hχ0, -, hχ, -⟩ := ae_lemma_4_14 A α hA
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  set g₀ := g57 γ α A (χ 1) with hg₀def
  have hg₀ : 0 < g₀ := g57_pos γ α A (χ 1) hA
  refine ⟨S, hS1, fun s hs => ?_⟩
  set R := Real.log (1 + (s + 1) / g₀) / xiGamma γ with hRdef
  have hs1 : 0 < s + 1 := by linarith
  have hpos : 0 < (s + 1) / g₀ := by positivity
  have hlog : 0 < Real.log (1 + (s + 1) / g₀) := Real.log_pos (by linarith)
  have hR : 0 < R := div_pos hlog hξ
  refine ⟨R, hR, fun p hγ hα' hA' hK' hD μ c7 z hz Ω _ P _ h hh => ?_⟩
  have hzn : 1 / 4 < ‖z‖ := by
    have := hz
    simp only [Blueprint.annulus, sub_zero] at this
    exact this.1
  have hexpR : Real.exp (xiGamma γ * R) = 1 + (s + 1) / g₀ := by
    rw [hRdef, mul_div_cancel₀ _ hξ.ne', Real.exp_log (by linarith)]
  have hgp := GM.Tight.isGFFPlusCont_of_wp hh
  filter_upwards [hS p hγ hα' hA' hK' hD μ c7 z hz P h hh, ae_weylAt hD P hgp p hγ rfl] with ω hSω hW n hn hf
  obtain ⟨hlo, hhi⟩ := hSω n hn hf
  have hfin : Blueprint.setDist (p.D (h ω)) {0} (Metric.ball z (epsJ n)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  have hSlo : S⁻¹ ≤ distOB p (h ω) z n := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hlo
  have hShi : distOB p (h ω) z n ≤ S := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hξp : 0 < xiGamma p.γ := by rw [hγ]; exact hξ
  have hgap : g₀ ≤ annulusGap (p.D (h ω)) z (2 * epsJ 1) (3 * epsJ 1) := by
    have h4 : h ω ∈ cond4 p z 1 := Ezj_cond4 (mem_Ezj_of_En hf le_rfl hn)
    refine le_trans ?_ (le_annulusGap_of_cond4 h4)
    have hc := (hχ p hA' hα' μ c7 n z (h ω) hf 1 hn).1
    rw [hg₀def, g57, hγ, hA']
    have := epsJ_pos 1
    gcongr
  have := lemma_5_7_det hW hξp hzn hn (S := S) (s := s) (R := R) (β := β) (by linarith) hβ hSlo hShi hgap hs.le
    hR.le (by rw [hγ, hexpR]; field_simp; linarith)
  rw [hγ] at this
  exact this

end LQGBallBdyDim
