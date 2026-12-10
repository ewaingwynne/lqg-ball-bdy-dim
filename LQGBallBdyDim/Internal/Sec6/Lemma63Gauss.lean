import LQGMetric.Gaussian.SupTailField
import LQGMetric.Gaussian.FerniqueFinite
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGBallBdyDim.Internal.Sec6.Lemma62Tail

/-!
# Exponential moments of the supremum of the circle-average process (Lemma 6.3, S4-G4)

For a whole-plane GFF `h` with a jointly continuous circle-average version `H`
(`DFGPS.IsCircleAvgVersion`) and `0 < a ≤ 1`, the process `s ↦ H_1(0) - H_s(0)`, `s ∈ [a, 1]`, is a centred
continuous Gaussian process (`isGaussianProcess_avgProc`, `continuous_avgProc`, `avgProc_centered`) with
`E (X_s - X_t)² ≤ (2/a) |s - t|` (`avgProc_increment`, from the circle-average covariance).  Hence
(`avgSup_integrable`) its supremum `avgSup` is integrable (Dudley chaining of the base,
`SupTail.integral_iSup_family_le`, and `SupTail.integrable_iSup_of_continuous`) and, by Borell-TIS
(`SupTail.tail_iSup_le`), has Gaussian tails, so that `E exp(c · avgSup) < ∞` for all `c > 0`
(`avgSup_exp_lintegral_lt_top`).  For the normalised field `H_1(0) = 0` a.s., so `avgSup` is the supremum of
`-h_s(0)`; this replaces the reflection principle for Brownian motion in the printed proof of Lemma 6.3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set LQGMetric LQGMetric.DFGPS Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- the process `s ↦ H_1(0) - H_s(0)` on `[a, 1]` -/
def avgProc (H : ℝ → ℂ → Ω → ℝ) (a : ℝ) (s : Icc a 1) (ω : Ω) : ℝ := H 1 0 ω - H s 0 ω

theorem isGaussianProcess_avgProc (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {a : ℝ} (ha0 : 0 < a) : IsGaussianProcess (avgProc H a) P :=
  hH.isGaussianProcess hh (T := Icc a 1)
    (fun s => ((⟨1, mem_Ioi.2 one_pos⟩, (0 : ℂ)),
      (⟨s.1, mem_Ioi.2 (lt_of_lt_of_le ha0 s.2.1)⟩, (0 : ℂ))))

theorem avgProc_centered (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {a : ℝ} (ha0 : 0 < a) (s : Icc a 1) : ∫ ω, avgProc H a s ω ∂P = 0 :=
  hH.integral_sub hh one_pos (lt_of_lt_of_le ha0 s.2.1) 0 0

theorem continuous_avgProc (hH : IsCircleAvgVersion h P H) {a : ℝ} (ha0 : 0 < a) (ω : Ω) :
    Continuous fun s : Icc a 1 => avgProc H a s ω := by
  have h1 : ContinuousOn (fun s : ℝ => ((s, (0 : ℂ)) : ℝ × ℂ)) (Ioi 0) := by fun_prop
  have hc : ContinuousOn (fun s : ℝ => H s 0 ω) (Ioi 0) :=
    (hH.cont ω).comp h1 (fun s hs => Set.mk_mem_prod hs (mem_univ _))
  have : Continuous fun s : Icc a 1 => H s 0 ω :=
    hc.comp_continuous continuous_subtype_val
      (fun s => mem_Ioi.2 (lt_of_lt_of_le ha0 s.2.1))
  exact continuous_const.sub this

theorem avgProc_increment (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {a : ℝ} (ha0 : 0 < a) (s t : Icc a 1) :
    ∫ ω, (avgProc H a s ω - avgProc H a t ω) ^ 2 ∂P ≤ 2 / a * |(s : ℝ) - t| := by
  have := hH.integral_sq_sub hh (r := t) (s := s) (lt_of_lt_of_le ha0 t.2.1)
    (lt_of_lt_of_le ha0 s.2.1) 0 0
  have e : ∀ ω, (avgProc H a s ω - avgProc H a t ω) = H t 0 ω - H s 0 ω := fun ω => by
    simp [avgProc]
  simp_rw [e]
  refine this.trans ?_
  simp only [sub_self, norm_zero, add_zero]
  have hm : a ≤ min (t : ℝ) s := le_min t.2.1 s.2.1
  rw [abs_sub_comm]
  calc 2 * (|(s : ℝ) - t| / min (t : ℝ) s) ≤ 2 * (|(s : ℝ) - t| / a) := by
        gcongr
    _ = 2 / a * |(s : ℝ) - t| := by ring

theorem avgProc_variance (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {a : ℝ} (ha0 : 0 < a) (s : Icc a 1) : Var[avgProc H a s; P] ≤ (√(2 / a)) ^ 2 := by
  have := hH.variance_sub hh (r := 1) (s := s) one_pos (lt_of_lt_of_le ha0 s.2.1) 0 0
  have e : avgProc H a s = fun ω => H 1 0 ω - H s 0 ω := rfl
  rw [e, Real.sq_sqrt (by positivity)]
  refine this.trans ?_
  have hm : a ≤ min (1 : ℝ) s := le_min (s.2.1.trans s.2.2) s.2.1
  have h1 : |(1 : ℝ) - s| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [s.2.2])]; linarith [s.2.1]
  simp only [sub_self, norm_zero, add_zero]
  calc 2 * (|(1 : ℝ) - s| / min (1 : ℝ) s) ≤ 2 * (1 / a) := by
        gcongr
    _ = 2 / a := by ring


/-- the supremum of the circle-average process over `[a, 1]` -/
def avgSup (H : ℝ → ℂ → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ := ⨆ s : Icc a 1, avgProc H a s ω

theorem avgSup_integrable (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Integrable (avgSup H a) P ∧
      ∫ ω, avgSup H a ω ∂P ≤ 20 * √5 * √(2 / a) * √2 := by
  have : Nonempty (Icc a 1) := ⟨⟨1, ha1, le_rfl⟩⟩
  have hG := isGaussianProcess_avgProc hh hH ha0
  refine SupTail.integrable_iSup_of_continuous hG (continuous_avgProc hH ha0) ?_
  intro n t
  have hnorm : ∀ x y : ℝ, ‖(fun _ : Fin 1 => x) - (fun _ : Fin 1 => y)‖ = |x - y| := by
    intro x y
    have : ((fun _ : Fin 1 => x) - (fun _ : Fin 1 => y)) = fun _ : Fin 1 => x - y := by
      funext i; simp
    rw [this, pi_norm_const, Real.norm_eq_abs]
  have h := SupTail.integral_iSup_family_le hG (avgProc_centered hh hH ha0) (Nat.succ_pos n) t
    (fun s : Icc a 1 => (fun _ : Fin 1 => (s : ℝ))) (L := √(2 / a)) (a := 1) (d := 1)
    (Real.sqrt_nonneg _) (fun i j => by
      rw [hnorm]
      have := (t i).2; have := (t j).2
      rw [abs_le]; constructor <;> linarith [(t i).2.1, (t i).2.2, (t j).2.1, (t j).2.2])
    (fun i j => by
      rw [hnorm, Real.sq_sqrt (by positivity)]
      exact avgProc_increment hh hH ha0 (t i) (t j))
  refine h.trans (le_of_eq ?_)
  norm_num


/-- explicit constant of the exponential moment of `avgSup` (depends on `a, c` only) -/
def avgSupConst (a c : ℝ) : ℝ≥0∞ :=
  tailConst (Real.exp (c * (20 * √5 * √(2 / a) * √2)))
    (Real.exp (2 * c * (20 * √5 * √(2 / a) * √2) + 2 * c ^ 2 * (√(2 / a)) ^ 2)) 2 1

theorem avgSup_exp_lintegral_le [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * avgSup H a ω)) ∂P ≤ avgSupConst a c := by
  have : Nonempty (Icc a 1) := ⟨⟨1, ha1, le_rfl⟩⟩
  obtain ⟨hint, hM⟩ := avgSup_integrable hh hH ha0 ha1
  set M : ℝ := 20 * √5 * √(2 / a) * √2 with hMdef
  set σ : ℝ := √(2 / a) with hσ
  have hσ2 : σ ^ 2 = 2 / a := Real.sq_sqrt (by positivity)
  have hσpos : 0 < σ ^ 2 := by rw [hσ2]; positivity
  have hmeas : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (c * avgSup H a ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (hint.aemeasurable.const_mul c))
  have key := lintegral_rpow_le_tailConst (P := P) (X := fun ω => ENNReal.ofReal
    (Real.exp (c * avgSup H a ω))) hmeas (t₁ := Real.exp (c * M))
    (K := Real.exp (2 * c * M + 2 * c ^ 2 * σ ^ 2)) (β := 2) (η := 1) (Real.exp_pos _)
    (Real.exp_pos _).le one_pos one_lt_two ?_
  · simpa [avgSupConst, hMdef, hσ] using key
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  have hlog : c * M ≤ Real.log t := by
    rw [← Real.exp_le_exp, Real.exp_log ht0]; exact ht
  set u : ℝ := Real.log t / c - M with hu
  have hu0 : 0 ≤ u := by
    rw [hu, sub_nonneg, le_div_iff₀ hc]; linarith
  have hsub : {ω | ENNReal.ofReal t < ENNReal.ofReal (Real.exp (c * avgSup H a ω))} ⊆
      {ω | M + u ≤ ⨆ s : Icc a 1, avgProc H a s ω} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)] at hω
    have h1 : Real.log t < c * avgSup H a ω := (Real.log_lt_iff_lt_exp ht0).2 hω
    have : M + u = Real.log t / c := by rw [hu]; ring
    rw [this, div_le_iff₀ hc]
    have h1' : Real.log t < c * ⨆ s : Icc a 1, avgProc H a s ω := h1
    linarith
  have hG := isGaussianProcess_avgProc hh hH ha0
  have htail := SupTail.tail_iSup_le hG (avgProc_centered hh hH ha0) (continuous_avgProc hH ha0)
    hint (M := M) hM (σ := σ) (avgProc_variance hh hH ha0) hu0
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (htail.trans ?_)
  rw [Real.rpow_def_of_pos ht0, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hlt : Real.log t = c * (M + u) := by rw [hu]; field_simp; ring
  rw [hlt]
  have h2 : 0 ≤ (u - 2 * c * σ ^ 2) ^ 2 := sq_nonneg _
  have h3 : -u ^ 2 / (2 * σ ^ 2) ≤ 2 * c ^ 2 * σ ^ 2 - 2 * c * u := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem avgSupConst_lt_top {a : ℝ} (c : ℝ) (ha0 : 0 < a) (hc : 0 < c) : avgSupConst a c < ∞ :=
  tailConst_lt_top (Real.exp_pos _) one_pos one_lt_two

theorem avgSup_exp_lintegral_lt_top [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * avgSup H a ω)) ∂P < ∞ :=
  lt_of_le_of_lt (avgSup_exp_lintegral_le hh hH ha0 ha1 hc) (avgSupConst_lt_top c ha0 hc)

end LQGBallBdyDim
