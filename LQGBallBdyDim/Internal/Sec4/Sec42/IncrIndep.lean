import LQGBallBdyDim.Internal.Sec4.Sec42.GaussTail
import LQGBallBdyDim.Internal.Sec4.Lemma414
import LQGMetric.Field.CircleAvgGP

/-!
# §4.2: the circle-average increments across scales are independent Gaussians (Brownian motion)

Gwynne, arXiv:1909.08588, proof of Lemma 4.9 (`source/paper.txt` L1790-L1800): `t ↦ h_{e^{-t}}(z) - h_1(z)` is a
standard linear Brownian motion, so the increments `X_k = h_{ε_{k+1}}(z) - h_{ε_k}(z)` over the disjoint
intervals `[ε_{k+1}, ε_k]` are independent, `X_k ~ N(0, log(ε_k/ε_{k+1}))`.

* `incr h z k` is `X_k`; `law_incr` : `X_k ~ N(0, logGap (k+1))`; `iIndepFun_incr` : `(X_k)_{k<n}` independent
  (from `isGaussianProcess_incProc` and `covariance_cInc` of the base, covariance zero by `circCov z r z s = log max r s`).
* `prob_inter_cond1_le` : `P[⋂_{k<n} {|X_k - α T_{k+1}| ≤ A T_{k+1}^{3/4}}] ≤ ∏ 2 exp(-α² T/2 + |α| A T^{3/4})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory LQGMetric LQGMetric.CircleAvg Set Finset
open scoped ENNReal NNReal

namespace LQGBallBdyDim

theorem circCov_eq_log_max (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    circCov z r z s = Real.log (max r s) := by
  rw [circCov_center z hr s hs]
  rcases le_total r s with h | h
  · rw [max_eq_right h, (Real.posLog_eq_zero_iff _).2]
    · ring
    · rw [abs_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ hs]; linarith
  · rcases h.eq_or_lt with h' | h'
    · subst h'
      rw [max_self, inv_mul_cancel₀ hr.ne']; simp
    · rw [max_eq_left h, Real.posLog_eq_log (by
        rw [abs_of_nonneg (by positivity)]
        rw [le_inv_mul_iff₀ hs]; linarith), Real.log_mul (inv_ne_zero hs.ne') hr.ne', Real.log_inv]
      ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- the increment `X_k = h_{ε_{k+1}}(z) - h_{ε_k}(z)` -/
def incr (h : Ω → DistC) (z : ℂ) (k : ℕ) : Ω → ℝ := cInc h (epsJ (k + 1)) z (epsJ k) z

theorem incCov_incr (z : ℂ) (i j : ℕ) :
    incCov z (epsJ (i + 1)) z (epsJ i) z (epsJ (j + 1)) z (epsJ j) =
      if i = j then Real.log (epsJ i / epsJ (i + 1)) else 0 := by
  unfold incCov
  have p1 := epsJ_pos i; have p2 := epsJ_pos (i + 1); have q1 := epsJ_pos j; have q2 := epsJ_pos (j + 1)
  simp only [circCov_eq_log_max z, p1, p2, q1, q2, *]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, max_self]
    rw [max_eq_left (epsJ_succ_lt i).le, max_eq_right (epsJ_succ_lt i).le]
    rw [Real.log_div p1.ne' p2.ne']
    ring
  · rw [if_neg hij]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · -- `i < j`
      have e1 : epsJ (j + 1) ≤ epsJ (i + 1) := epsJ_strictAnti.antitone (by omega)
      have e2 : epsJ j ≤ epsJ (i + 1) := epsJ_strictAnti.antitone (by omega)
      have e3 : epsJ (j + 1) ≤ epsJ i := epsJ_strictAnti.antitone (by omega)
      have e4 : epsJ j ≤ epsJ i := epsJ_strictAnti.antitone (by omega)
      rw [max_eq_left e1, max_eq_left e2, max_eq_left e3, max_eq_left e4]
      ring
    · have e1 : epsJ (i + 1) ≤ epsJ (j + 1) := epsJ_strictAnti.antitone (by omega)
      have e2 : epsJ (i + 1) ≤ epsJ j := epsJ_strictAnti.antitone (by omega)
      have e3 : epsJ i ≤ epsJ (j + 1) := epsJ_strictAnti.antitone (by omega)
      have e4 : epsJ i ≤ epsJ j := epsJ_strictAnti.antitone (by omega)
      rw [max_eq_right e1, max_eq_right e2, max_eq_right e3, max_eq_right e4]
      ring

theorem law_incr [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (z : ℂ) (k : ℕ) :
    HasLaw (incr h z k) (gaussianReal 0 (Real.log (epsJ k / epsJ (k + 1))).toNNReal) P := by
  obtain ⟨hmap, -⟩ := map_cInc hh (epsJ_pos (k + 1)) (epsJ_pos k) z z
  refine ⟨(measurable_cInc hh _ z _ z).aemeasurable, ?_⟩
  have := incCov_incr z k k
  rw [if_pos rfl] at this
  show P.map (cInc h (epsJ (k + 1)) z (epsJ k) z) = _
  rw [hmap, this]

theorem hasGaussianLaw_incr [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (z : ℂ) (n : ℕ) :
    HasGaussianLaw (fun ω (k : Fin n) => incr h z k ω) P := by
  classical
  have hG := isGaussianProcess_incProc hh
  let pt : Fin n → IncIdx := fun k =>
    ((⟨epsJ (k + 1), epsJ_pos _⟩, z), (⟨epsJ k, epsJ_pos _⟩, z))
  let L : ((Finset.univ.image pt) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toFun x k := x ⟨pt k, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      map_add' x y := by ext; simp
      map_smul' m x := by ext; simp }
  have := (hG.hasGaussianLaw (Finset.univ.image pt)).map L
  have e : (fun ω (k : Fin n) => incr h z k ω) =
      L ∘ (fun ω => (Finset.univ.image pt).restrict fun x => incProc h x ω) := by
    funext ω k; rfl
  rw [e]
  exact this

theorem iIndepFun_incr [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (z : ℂ) (n : ℕ) :
    iIndepFun (fun (k : Fin n) => incr h z k) P := by
  refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero (hasGaussianLaw_incr hh z n) ?_
  intro i j hij
  have := covariance_cInc hh (epsJ_pos (i + 1)) (epsJ_pos i) (epsJ_pos (j + 1)) (epsJ_pos j) z z z z
  show cov[cInc h (epsJ (i + 1)) z (epsJ i) z, cInc h (epsJ (j + 1)) z (epsJ j) z; P] = 0
  rw [this, incCov_incr, if_neg]
  intro h'
  exact hij (Fin.ext h')

theorem exp_arg_le (α T w : ℝ) (hT : 0 < T) :
    -(max 0 (|α| * T - w) ^ 2) / (2 * T) ≤ -(α ^ 2 / 2) * T + |α| * w := by
  have hα : |α| ^ 2 = α ^ 2 := sq_abs α
  rw [div_le_iff₀ (by positivity), ← hα]
  have h0 := abs_nonneg α
  rcases le_or_gt 0 (|α| * T - w) with ha | ha
  · rw [max_eq_right ha]
    nlinarith [sq_nonneg w]
  · rw [max_eq_left ha.le]
    have hw : 0 ≤ |α| * T := mul_nonneg h0 hT.le
    have h3 : 0 ≤ |α| * (2 * w - |α| * T) := mul_nonneg h0 (by linarith)
    nlinarith [mul_nonneg hT.le h3]

theorem logGap_succ_eq (k : ℕ) : logGap (k + 1) = Real.log (epsJ k / epsJ (k + 1)) := by
  simp [logGap]

/-- per-scale Gaussian bound for the event `cond1` at scale `k+1` -/
theorem prob_cond1_incr_le [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (z : ℂ) (k : ℕ)
    (α A : ℝ) :
    P {ω | |incr h z k ω - α * logGap (k + 1)| ≤ A * logGap (k + 1) ^ ((3 : ℝ) / 4)} ≤
      ENNReal.ofReal (2 * Real.exp (-(α ^ 2 / 2) * logGap (k + 1) +
        |α| * (A * logGap (k + 1) ^ ((3 : ℝ) / 4)))) := by
  have hT : 0 < logGap (k + 1) := logGap_pos _ (by omega)
  have hl := law_incr hh z k
  rw [← logGap_succ_eq, Real.toNNReal_of_nonneg hT.le] at hl
  set T := logGap (k + 1)
  set w := A * T ^ ((3 : ℝ) / 4)
  have hx : 0 ≤ max 0 (|α| * T - w) := le_max_left _ _
  refine le_trans (measure_mono ?_) ((gauss_abs_tail hl hx).trans ?_)
  · intro ω hω
    simp only [mem_setOf_eq] at hω ⊢
    rcases le_total 0 (|α| * T - w) with ha | ha
    · rw [max_eq_right ha]
      have h1 : |α * T| - |incr h z k ω| ≤ |incr h z k ω - α * T| := by
        have := abs_sub_abs_le_abs_sub (α * T) (incr h z k ω)
        rwa [abs_sub_comm] at this
      rw [abs_mul, abs_of_pos hT] at h1
      linarith
    · rw [max_eq_left ha]; exact abs_nonneg _
  · refine ENNReal.ofReal_le_ofReal ?_
    have := exp_arg_le α T w hT
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) (by norm_num)

/-- product bound over the independent increments -/
theorem prob_inter_cond1_le [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (z : ℂ) (n : ℕ)
    (α A : ℝ) :
    P (⋂ k : Fin n, {ω | |incr h z k ω - α * logGap (k + 1)| ≤
        A * logGap (k + 1) ^ ((3 : ℝ) / 4)}) ≤
      ∏ k : Fin n, ENNReal.ofReal (2 * Real.exp (-(α ^ 2 / 2) * logGap (k + 1) +
        |α| * (A * logGap (k + 1) ^ ((3 : ℝ) / 4)))) := by
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (iIndepFun_incr hh z n))
    (Finset.univ : Finset (Fin n))
    (sets := fun k => {x : ℝ | |x - α * logGap (k + 1)| ≤ A * logGap (k + 1) ^ ((3 : ℝ) / 4)})
    (fun k _ => measurableSet_le (by fun_prop) measurable_const)
  have e : (⋂ k : Fin n, {ω | |incr h z k ω - α * logGap (k + 1)| ≤
        A * logGap (k + 1) ^ ((3 : ℝ) / 4)}) =
      ⋂ k ∈ (Finset.univ : Finset (Fin n)), incr h z k ⁻¹'
        {x : ℝ | |x - α * logGap (k + 1)| ≤ A * logGap (k + 1) ^ ((3 : ℝ) / 4)} := by
    ext ω; simp
  rw [e, hind]
  exact Finset.prod_le_prod' (fun k _ => prob_cond1_incr_le hh z k α A)

end LQGBallBdyDim
