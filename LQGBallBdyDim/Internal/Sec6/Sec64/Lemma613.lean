import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma613Bridge
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma613Rate
import LQGBallBdyDim.Internal.Sec6.Sec64.Defs
import LQGMetric.Field.CircleAvgBridge

/-!
# Lemma 6.13: `P[E^∘_{z,j}] ≥ (ε_j/ε_{j-1})^{α²/2 + o_j(1)}`

Gwynne, arXiv:1909.08588, (6.32)-(6.33) and Lemma 6.13 (`source/paper.txt` L3655-L3680), with the corrections of
the source audit S2-G10 and S2-T8.

Proof (no Girsanov, no reflection principle).  Put `ε = ε_{j-1}`, `u = log(3/ε)` and `B'_s = B_{u+s} - B_u`,
where `B_t = h_{e^{-t}}(z) - h_1(z)` is the pre-Brownian motion with continuous paths of
`CircleAvg.isPreBrownianReal_circleAvg`; thus `B'_s = h_r(z) - h_{ε/3}(z)` a.s. for `r = (ε/3) e^{-s}`, and
`B'` is again pre-Brownian (`IsPreBrownianReal.shift`).  The radii `[6ε_j, ε/3]` correspond to `s ∈ [0, T]` with
`T = log(ε/(18 ε_j)) = log(ε_{j-1}/ε_j) - log 18` (S2-T8).  The centre of `E^∘` is `α log(ε/r) = α (s + log 3)`,
so on `{|B'_T - αT| ≤ 1} ∩ {sup_s |B'_s - (s/T) B'_T| ≤ y}` (window times bridge; independent by
`Lemma613Bridge`) the event holds as soon as `y + 1 + |α| log 3 ≤ A log(ε_{j-1}/ε_j)^{3/4}` (the offset
`|α| log 3` of S2-T8).  The bridge supremum has probability `≥ 1/2` for `y ≥ (40 √10 + 4) √T`
(`l613_bridge_tail`) and the window has probability `≥ 2 (2πT)^{-1/2} exp(-(|α|T+1)²/(2T))` (`l613_window`);
`l613_numeric` converts this into `(ε_j/ε_{j-1})^{α²/2 + o_j}` with `o_j` of `Lemma613Rate`.

Base theorems used: `CircleAvg.isPreBrownianReal_circleAvg` (LQGMetric, unconditional given `IsWholePlaneGFF`),
`SupTail.integrable_iSup_of_continuous`, `SupTail.integral_iSup_family_le`, `SupTail.tail_iSup_abs_le`
(LQGMetric.Gaussian, unconditional), Mathlib's Brownian motion API.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal

namespace LQGBallBdyDim

/-- Gaussian window: `P[|N(0,v) - a| ≤ 1] ≥ 2 (2πv)^{-1/2} exp(-(|a|+1)²/(2v))`. -/
theorem l613_window {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ENNReal.ofReal (2 * ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(|a| + 1) ^ 2 / (2 * v)))) ≤
      gaussianReal 0 v (Icc (a - 1) (a + 1)) := by
  rw [gaussianReal_apply 0 hv]
  set c : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (-(|a| + 1) ^ 2 / (2 * v)) with hc
  have hvpos : (0 : ℝ) < v := by positivity
  have hle : ∀ x ∈ Icc (a - 1) (a + 1), ENNReal.ofReal c ≤ gaussianPDF 0 v x := by
    intro x hx
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hx2 : x ^ 2 ≤ (|a| + 1) ^ 2 := by
      have : |x| ≤ |a| + 1 := by
        rw [abs_le] at *
        constructor <;> cases abs_cases a <;> linarith [hx.1, hx.2]
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (|a| + 1) ^ 2 := by gcongr
    rw [sub_zero]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  calc ENNReal.ofReal (2 * c) = ENNReal.ofReal c * volume (Icc (a - 1) (a + 1)) := by
        rw [Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
        rw [mul_comm]; congr 2; ring_nf
    _ = ∫⁻ _ in Icc (a - 1) (a + 1), ENNReal.ofReal c := by rw [setLIntegral_const]
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc hle

/-- Window times bridge, probability form. -/
theorem l613_core {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (hc : ∀ ω, Continuous fun t => B t ω)
    {T : ℝ} (hT : 0 < T) {y : ℝ} (hy : 20 * √5 * 2 * √((1 + 1) * T) + 4 * √T ≤ y) (α : ℝ) :
    ENNReal.ofReal ((√(2 * Real.pi * T))⁻¹ * Real.exp (-(|α * T| + 1) ^ 2 / (2 * T))) ≤
      P {ω | |B T.toNNReal ω - α * T| ≤ 1 ∧ ∀ s : Icc (0 : ℝ) T, |l613Bridge B T s ω| ≤ y} := by
  have h1 := l613_lower hB hc hT hy (α * T)
  have hv : T.toNNReal ≠ 0 := by simpa using hT
  have hIcc : {x : ℝ | |x - α * T| ≤ 1} = Icc (α * T - 1) (α * T + 1) := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hS1 : P {ω | |B T.toNNReal ω - α * T| ≤ 1} =
      gaussianReal 0 T.toNNReal (Icc (α * T - 1) (α * T + 1)) := by
    have := (hB.hasLaw_eval T.toNNReal).measure_eq (p := fun x => |x - α * T| ≤ 1)
      (by rw [hIcc]; exact measurableSet_Icc)
    rw [this, hIcc]
  have h2 := l613_window hv (α * T)
  rw [← hS1] at h2
  have e : (T.toNNReal : ℝ) = T := Real.coe_toNNReal _ hT.le
  simp only [e] at h2
  calc ENNReal.ofReal ((√(2 * Real.pi * T))⁻¹ * Real.exp (-(|α * T| + 1) ^ 2 / (2 * T)))
      = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * ((√(2 * Real.pi * T))⁻¹ *
          Real.exp (-(|α * T| + 1) ^ 2 / (2 * T)))) := by
        have : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal 2 = 1 := by
          rw [show ENNReal.ofReal 2 = 2 by simp, one_div]
          exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, this, one_mul]
    _ ≤ (1 / 2 : ℝ≥0∞) * P {ω | |B T.toNNReal ω - α * T| ≤ 1} := by gcongr
    _ ≤ _ := h1


/-- a.e. identification of the shifted Brownian motion with a circle-average increment -/
theorem l613_ae_eq {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {B : ℝ≥0 → Ω → ℝ} {z : ℂ}
    (hBae : ∀ t : ℝ≥0, (fun ω => B t ω) =ᵐ[P]
      fun ω => circleAvg (h ω) (Real.exp (-(t : ℝ))) z - circleAvg (h ω) 1 z)
    {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    ∀ᵐ ω ∂P, B (u.toNNReal + s.toNNReal) ω - B u.toNNReal ω =
      circleAvg (h ω) (Real.exp (-(u + s))) z - circleAvg (h ω) (Real.exp (-u)) z := by
  filter_upwards [hBae (u.toNNReal + s.toNNReal), hBae u.toNNReal] with ω h1 h2
  rw [h1, h2]
  simp only [NNReal.coe_add, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs]
  ring

/-- **Lemma 6.13.**  For every `α` there is `A₀` and a rate `o_j → 0` such that for every whole-plane GFF `h`,
every parameter set `p` with `p.α = α` and `p.A ≥ A₀`, every `z ∈ ℂ` and `j ≥ 1`,
`P[E^∘_{z,j}] ≥ (ε_j/ε_{j-1})^{α²/2 + o_j}`.  (`A₀` depends only on `α`; the rate depends only on `α`, hence is
uniform in `z`, `h` and `A ≥ A₀`.  No normalisation of `h` is used: only circle-average increments around `z`.) -/
theorem lemma_6_13 (α : ℝ) :
    ∃ A0 : ℝ, ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {h : Ω → DistC}, IsWholePlaneGFF h P →
      ∀ (p : EvPar), p.α = α → A0 ≤ p.A → ∀ (z : ℂ) (j : ℕ), 1 ≤ j →
        ENNReal.ofReal ((epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + o j)) ≤ P (h ⁻¹' Ecirc p z j) := by
  refine ⟨20 * √5 * 2 * √2 + 5 + |α| * Real.log 3, l613Rate α, l613_rate_tendsto α, ?_⟩
  intro Ω _ P h hh p hpα hA z j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hP := hh.gaussian.isProbabilityMeasure
  simp only [Nat.add_sub_cancel]
  set ε : ℝ := epsJ i with hε
  set εj : ℝ := epsJ (i + 1) with hεj
  have hεpos : 0 < ε := epsJ_pos i
  have hεjpos : 0 < εj := epsJ_pos (i + 1)
  have hεle : ε ≤ 1 / 3 := epsJ_le_third i
  have hgap : 19 * εj ≤ ε := epsJ_succ_mul_le i
  set G : ℝ := logGap (i + 1) with hG
  have hGdef : G = Real.log (ε / εj) := by
    rw [hG]; unfold logGap; simp only [Nat.add_sub_cancel]; rfl
  have hG19 : Real.log 19 ≤ G := logGap_ge (i + 1) (by omega)
  have hlog18 : 0 < Real.log 18 := Real.log_pos (by norm_num)
  have hlog19 : 1 ≤ Real.log 19 := by
    have h1 : Real.exp 1 ≤ 19 := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 19 := Real.log_le_log (Real.exp_pos 1) h1
  have hG1 : 1 ≤ G := hlog19.trans hG19
  set T : ℝ := G - Real.log 18 with hT
  have hT0 : l613T0 ≤ T := by unfold l613T0; rw [hT]; linarith
  have hTpos : 0 < T := lt_of_lt_of_le l613T0_pos hT0
  have hTdef : T = Real.log ((ε / 3) / (6 * εj)) := by
    have : (ε / 3) / (6 * εj) = (ε / εj) / 18 := by field_simp; ring
    rw [this, Real.log_div (by positivity) (by norm_num), hT, hGdef]
  -- the Brownian motion
  obtain ⟨B, hBpre, hBc, hBae⟩ := CircleAvg.isPreBrownianReal_circleAvg hh z
  set u : ℝ := Real.log (3 / ε) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by rw [le_div_iff₀ hεpos]; linarith)
  have heu : Real.exp (-u) = ε / 3 := by
    rw [hu, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  set B' : ℝ≥0 → Ω → ℝ := fun t ω => B (u.toNNReal + t) ω - B u.toNNReal ω with hB'
  have hB'pre : IsPreBrownianReal B' P := hBpre.shift u.toNNReal
  have hB'c : ∀ ω, Continuous fun t => B' t ω := fun ω =>
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  -- the Brownian lower bound
  set y : ℝ := p.A * G ^ ((3 : ℝ) / 4) - |α| * Real.log 3 - 1 with hy
  have hGq1 : 1 ≤ G ^ ((3 : ℝ) / 4) := Real.one_le_rpow hG1 (by norm_num)
  have hsqrt : √T ≤ G ^ ((3 : ℝ) / 4) := by
    have h1 : √T ≤ √G := Real.sqrt_le_sqrt (by linarith)
    have h2 : √G = G ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow G
    have h3 : G ^ ((1 : ℝ) / 2) ≤ G ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
    linarith
  have hyT : 20 * √5 * 2 * √((1 + 1) * T) + 4 * √T ≤ y := by
    have hs2 : √((1 + 1) * T) = √2 * √T := by
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [hs2, hy]
    have hK : 0 ≤ 20 * √5 * 2 * √2 + 4 := by positivity
    have e1 : 20 * √5 * 2 * (√2 * √T) + 4 * √T = (20 * √5 * 2 * √2 + 4) * √T := by ring
    rw [e1]
    have hα : 0 ≤ |α| * Real.log 3 := by positivity
    have hA' : 20 * √5 * 2 * √2 + 5 + |α| * Real.log 3 ≤ p.A := hA
    have h1 : (20 * √5 * 2 * √2 + 4) * √T ≤ (20 * √5 * 2 * √2 + 4) * G ^ ((3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hsqrt hK
    nlinarith [mul_le_mul_of_nonneg_right hA' (by linarith : (0 : ℝ) ≤ G ^ ((3 : ℝ) / 4))]
  have hcore := l613_core hB'pre hB'c hTpos hyT α
  -- inclusion
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | |B' T.toNNReal ω - α * T| ≤ 1 ∧
      ∀ s : Icc (0 : ℝ) T, |l613Bridge B' T s ω| ≤ y} → ω ∈ h ⁻¹' Ecirc p z (i + 1) := by
    have hall : ∀ᵐ ω ∂P, ∀ r : {r // r ∈ ratRadii (6 * εj) (ε / 3)},
        B (u.toNNReal + (Real.log ((ε / 3) / r.1)).toNNReal) ω - B u.toNNReal ω =
          circleAvg (h ω) (Real.exp (-(u + Real.log ((ε / 3) / r.1)))) z -
            circleAvg (h ω) (Real.exp (-u)) z := by
      have : Countable {r // r ∈ ratRadii (6 * εj) (ε / 3)} :=
        (countable_ratRadii _ _).to_subtype
      rw [ae_all_iff]
      intro r
      obtain ⟨hr1, hr2, -⟩ := r.2
      have hr1 : 6 * εj ≤ r.1 := hr1
      have hr2 : r.1 ≤ ε / 3 := hr2
      have hrpos : 0 < r.1 := lt_of_lt_of_le (by positivity) hr1
      exact l613_ae_eq hBae hu0 (Real.log_nonneg (by rw [le_div_iff₀ hrpos]; linarith))
    filter_upwards [hall] with ω hω hmem
    obtain ⟨hw1, hw2⟩ := hmem
    intro r hr
    obtain ⟨hr1, hr2, hr3⟩ := hr
    have hr1 : 6 * εj ≤ r := hr1
    have hr2 : r ≤ ε / 3 := hr2
    have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr1
    set s : ℝ := Real.log ((ε / 3) / r) with hs
    have hs0 : 0 ≤ s := Real.log_nonneg (by rw [le_div_iff₀ hrpos]; linarith)
    have hsT : s ≤ T := by
      rw [hTdef, hs]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity) hr1)
    have hid := hω ⟨r, ⟨hr1, hr2, hr3⟩⟩
    have hexp : Real.exp (-(u + s)) = r := by
      rw [neg_add, Real.exp_add, heu, hs, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    rw [hexp, heu] at hid
    have hV := hw2 ⟨s, hs0, hsT⟩
    have hlogeps : Real.log (ε / r) = Real.log 3 + s := by
      rw [hs, ← Real.log_mul (by norm_num) (by positivity)]
      congr 1; field_simp
    simp only [l613Bridge, hB'] at hV hw1
    rw [hid] at hV
    show |circleAvg (h ω) r z - circleAvg (h ω) (ε / 3) z - p.α * Real.log (ε / r)| ≤
      p.A * G ^ ((3 : ℝ) / 4)
    rw [hlogeps, hpα]
    set a : ℝ := circleAvg (h ω) r z - circleAvg (h ω) (ε / 3) z with ha
    set b : ℝ := B (u.toNNReal + T.toNNReal) ω - B u.toNNReal ω with hb
    have h1 : |s / T * (b - α * T)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hs0 hTpos.le)]
      calc s / T * |b - α * T| ≤ 1 * 1 :=
            mul_le_mul ((div_le_one hTpos).2 hsT) hw1 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have key : a - α * (Real.log 3 + s) = (a - s / T * b) + s / T * (b - α * T) - α * Real.log 3 := by
      field_simp
      ring
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h3 : |α * Real.log 3| = |α| * Real.log 3 := by rw [abs_mul, abs_of_nonneg hl3]
    rw [key]
    calc |(a - s / T * b) + s / T * (b - α * T) - α * Real.log 3|
        ≤ |a - s / T * b| + |s / T * (b - α * T)| + |α * Real.log 3| := by
          refine (abs_sub _ _).trans ?_
          have := abs_add_le (a - s / T * b) (s / T * (b - α * T))
          linarith
      _ ≤ y + 1 + |α| * Real.log 3 := by rw [h3]; linarith
      _ = p.A * G ^ ((3 : ℝ) / 4) := by rw [hy]; ring
  have hmono := measure_mono_ae (μ := P) hae
  refine le_trans ?_ (hcore.trans hmono)
  apply ENNReal.ofReal_le_ofReal
  have hnum := l613_numeric α hT0
  have hTG : T + Real.log 18 = G := by rw [hT]; ring
  rw [hTG] at hnum
  refine le_trans (le_of_eq ?_) hnum
  have hrate : l613Rate α (i + 1) = (l613C α + Real.log T / 2) / G := rfl
  rw [hrate, Real.rpow_def_of_pos (by positivity)]
  congr 1
  have : Real.log (εj / ε) = -G := by rw [hGdef, ← Real.log_inv, inv_div]
  rw [this]; ring

end LQGBallBdyDim
