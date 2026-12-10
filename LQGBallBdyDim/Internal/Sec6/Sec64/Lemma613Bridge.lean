import Mathlib.Probability.BrownianMotion.Basic
import LQGMetric.Gaussian.SupTailField
import LQGMetric.Gaussian.FerniqueFinite

/-!
# Lemma 6.13 (Brownian part): the bridge `B_s - (s/T) B_T` and the window-times-bridge bound

Gwynne, arXiv:1909.08588, Lemma 6.13 (`source/paper.txt` L3655-L3680), "straightforward Brownian motion
estimate".  Let `B` be a pre-Brownian motion with continuous paths and `T > 0`.

* `l613Bridge B T s = B_s - (s/T) B_T` is a continuous centred Gaussian process on `[0, T]`, jointly Gaussian
  with `B_T` and uncorrelated with it (`l613_cov_zero`), hence independent (`l613_indep`).
* `E (V_s - V_t)^2 ≤ 4 |s - t|` and `Var V_s ≤ 4T` (`l613_bridge_inc`, `l613_bridge_var`), so by the
  base chaining bound (`SupTail.integral_iSup_family_le`) `E sup V ≤ 40 √10 √T` and by Borell-TIS
  (`SupTail.tail_iSup_abs_le`) `P[sup |V| ≥ (40 √10 + 4) √T] ≤ 1/2` (`l613_bridge_tail`); this replaces
  the reflection principle.
* `l613_lower`: for `y ≥ (40 √10 + 4) √T`, `P[|B_T - a| ≤ 1 and sup |V| ≤ y] ≥ (1/2) P[|B_T - a| ≤ 1]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped NNReal ENNReal

namespace LQGBallBdyDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- second moment of a centred Gaussian -/
theorem l613_sq_integral {f : Ω → ℝ} {v : ℝ≥0} (hf : HasLaw f (gaussianReal 0 v) P) :
    ∫ ω, (f ω) ^ 2 ∂P = v := by
  have h1 := hf.variance_eq
  rw [variance_id_gaussianReal] at h1
  have h3 : P[f] = 0 := by rw [hf.integral_eq]; exact integral_id_gaussianReal
  rw [variance_of_integral_eq_zero hf.aemeasurable h3] at h1
  simpa using h1

/-- the Brownian bridge `B_s - (s/T) B_T`, `s ∈ [0, T]` -/
def l613Bridge (B : ℝ≥0 → Ω → ℝ) (T : ℝ) (s : Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  B s.1.toNNReal ω - (s.1 / T) * B T.toNNReal ω

/-- the single value `B_T` as a (one-indexed) process -/
def l613End (B : ℝ≥0 → Ω → ℝ) (T : ℝ) (_ : Unit) (ω : Ω) : ℝ := B T.toNNReal ω

theorem l613_joint_gaussian (hB : IsPreBrownianReal B P) (T : ℝ) :
    IsGaussianProcess (Sum.elim (l613End B T) (l613Bridge B T)) P := by
  classical
  refine hB.isGaussianProcess.of_isGaussianProcess ?_
  rintro (u | s)
  · refine ⟨{T.toNNReal}, ContinuousLinearMap.proj ⟨T.toNNReal, by simp⟩, fun ω => ?_⟩
    simp [l613End, Finset.restrict]
  · refine ⟨{s.1.toNNReal, T.toNNReal}, ContinuousLinearMap.proj ⟨s.1.toNNReal, by simp⟩ -
      (s.1 / T) • ContinuousLinearMap.proj ⟨T.toNNReal, by simp⟩, fun ω => ?_⟩
    simp [l613Bridge, Finset.restrict]

theorem l613_bridge_gaussian (hB : IsPreBrownianReal B P) (T : ℝ) :
    IsGaussianProcess (l613Bridge B T) P := by
  have := (l613_joint_gaussian hB T).comp_right (Sum.inr : Icc (0 : ℝ) T → Unit ⊕ Icc (0 : ℝ) T)
  exact this

theorem l613_cov_zero (hB : IsPreBrownianReal B P) {T : ℝ} (hT : 0 < T) (s : Icc (0 : ℝ) T) :
    cov[l613End B T (), l613Bridge B T s; P] = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have h1 := hB.isGaussianProcess.hasGaussianLaw_eval T.toNNReal
  have h2 := hB.isGaussianProcess.hasGaussianLaw_eval s.1.toNNReal
  unfold l613End l613Bridge
  rw [covariance_fun_sub_right h1.memLp_two h2.memLp_two (h1.memLp_two.const_mul _),
    covariance_const_mul_right, hB.covariance_fun_eval, hB.covariance_fun_eval]
  have hs0 : 0 ≤ s.1 := s.2.1
  have hsT : s.1 ≤ T := s.2.2
  rw [min_eq_right (Real.toNNReal_le_toNNReal hsT), min_self,
    Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hT.le]
  field_simp
  ring

theorem l613_indep (hB : IsPreBrownianReal B P) {T : ℝ} (hT : 0 < T) :
    IndepFun (fun ω (u : Unit) => l613End B T u ω) (fun ω s => l613Bridge B T s ω) P :=
  (l613_joint_gaussian hB T).indepFun_of_covariance_eq_zero
    (fun _ => hB.aemeasurable _) (fun s => (l613_bridge_gaussian hB T).aemeasurable s)
    (fun u s => by cases u; exact l613_cov_zero hB hT s)

theorem l613_memLp_B (hB : IsPreBrownianReal B P) (t : ℝ≥0) : MemLp (B t) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

theorem l613_sq_B (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    ∫ ω, (B t ω) ^ 2 ∂P = t := l613_sq_integral (hB.hasLaw_eval t)

theorem l613_sq_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    ∫ ω, (B s ω - B t ω) ^ 2 ∂P = |(s : ℝ) - t| := by
  have := l613_sq_integral (hB.hasLaw_sub s t)
  simpa [coe_nndist, Real.dist_eq] using this

theorem l613_bridge_inc (hB : IsPreBrownianReal B P) {T : ℝ} (hT : 0 < T) (s t : Icc (0 : ℝ) T) :
    ∫ ω, (l613Bridge B T s ω - l613Bridge B T t ω) ^ 2 ∂P ≤ 4 * |s.1 - t.1| := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hs0 : 0 ≤ s.1 := s.2.1
  have ht0 : 0 ≤ t.1 := t.2.1
  set δ : ℝ := (s.1 - t.1) / T with hδ
  have hδ1 : |δ| ≤ 1 := by
    rw [hδ, abs_div, abs_of_pos hT, div_le_one hT, abs_le]
    constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]
  have hD : MemLp (fun ω => B s.1.toNNReal ω - B t.1.toNNReal ω) 2 P :=
    (l613_memLp_B hB _).sub (l613_memLp_B hB _)
  have hE : MemLp (fun ω => δ * B T.toNNReal ω) 2 P := (l613_memLp_B hB _).const_mul _
  have hpt : ∀ ω, (l613Bridge B T s ω - l613Bridge B T t ω) ^ 2 ≤
      2 * (B s.1.toNNReal ω - B t.1.toNNReal ω) ^ 2 + 2 * (δ * B T.toNNReal ω) ^ 2 := by
    intro ω
    have : l613Bridge B T s ω - l613Bridge B T t ω =
        (B s.1.toNNReal ω - B t.1.toNNReal ω) - δ * B T.toNNReal ω := by
      simp only [l613Bridge, hδ]; ring
    rw [this]
    nlinarith [sq_nonneg ((B s.1.toNNReal ω - B t.1.toNNReal ω) + δ * B T.toNNReal ω)]
  have hint1 : Integrable (fun ω => (l613Bridge B T s ω - l613Bridge B T t ω) ^ 2) P := by
    have : MemLp (fun ω => l613Bridge B T s ω - l613Bridge B T t ω) 2 P := by
      refine (hD.sub hE).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
      simp only [l613Bridge, hδ, Pi.sub_apply]; ring
    exact this.integrable_sq
  calc ∫ ω, (l613Bridge B T s ω - l613Bridge B T t ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (B s.1.toNNReal ω - B t.1.toNNReal ω) ^ 2 + 2 * (δ * B T.toNNReal ω) ^ 2) ∂P :=
        integral_mono hint1 ((hD.integrable_sq.const_mul 2).add (hE.integrable_sq.const_mul 2)) hpt
    _ = 2 * |s.1 - t.1| + 2 * (δ ^ 2 * T) := by
        rw [integral_add (hD.integrable_sq.const_mul 2) (hE.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
        have e1 := l613_sq_sub hB s.1.toNNReal t.1.toNNReal
        have e2 := l613_sq_B hB T.toNNReal
        simp only [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ hT.le] at e1 e2
        simp_rw [mul_pow, integral_const_mul]
        rw [e1, e2]
    _ ≤ 4 * |s.1 - t.1| := by
        have : δ ^ 2 * T ≤ |s.1 - t.1| := by
          have h1 : δ ^ 2 ≤ |δ| := by
            rw [← sq_abs]; nlinarith [abs_nonneg δ]
          have h2 : |δ| * T = |s.1 - t.1| := by
            rw [hδ, abs_div, abs_of_pos hT]; field_simp
          nlinarith [mul_le_mul_of_nonneg_right h1 hT.le]
        linarith

theorem l613_bridge_centered (hB : IsPreBrownianReal B P) (T : ℝ) (s : Icc (0 : ℝ) T) :
    ∫ ω, l613Bridge B T s ω ∂P = 0 := by
  unfold l613Bridge
  rw [integral_sub (hB.integrable_eval _) ((hB.integrable_eval _).const_mul _), integral_const_mul,
    hB.integral_eval, hB.integral_eval]
  simp

omit [MeasurableSpace Ω] in
theorem l613_bridge_cont (hc : ∀ ω, Continuous fun t => B t ω) (T : ℝ) (ω : Ω) :
    Continuous fun s : Icc (0 : ℝ) T => l613Bridge B T s ω := by
  unfold l613Bridge
  have h1 : Continuous fun s : Icc (0 : ℝ) T => B (s : ℝ).toNNReal ω :=
    (hc ω).comp (continuous_real_toNNReal.comp continuous_subtype_val)
  exact h1.sub ((continuous_subtype_val.div_const T).mul continuous_const)

theorem l613_bridge_var (hB : IsPreBrownianReal B P) {T : ℝ} (hT : 0 < T) (s : Icc (0 : ℝ) T) :
    Var[l613Bridge B T s; P] ≤ (2 * √T) ^ 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hs0 : 0 ≤ s.1 := s.2.1
  have hsT : s.1 ≤ T := s.2.2
  set c : ℝ := s.1 / T with hc
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hT]; exact hsT
  have hc0 : 0 ≤ c := div_nonneg hs0 hT.le
  have hD : MemLp (fun ω => B s.1.toNNReal ω) 2 P := l613_memLp_B hB _
  have hE : MemLp (fun ω => c * B T.toNNReal ω) 2 P := (l613_memLp_B hB _).const_mul _
  have hV : MemLp (l613Bridge B T s) 2 P := by
    refine (hD.sub hE).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
    simp [l613Bridge, hc]
  refine (variance_le_expectation_sq hV.aestronglyMeasurable).trans ?_
  have hpt : ∀ ω, (l613Bridge B T s ω) ^ 2 ≤
      2 * (B s.1.toNNReal ω) ^ 2 + 2 * (c * B T.toNNReal ω) ^ 2 := by
    intro ω
    have : l613Bridge B T s ω = B s.1.toNNReal ω - c * B T.toNNReal ω := rfl
    rw [this]
    nlinarith [sq_nonneg (B s.1.toNNReal ω + c * B T.toNNReal ω)]
  calc ∫ ω, (l613Bridge B T s ^ 2) ω ∂P
      ≤ ∫ ω, (2 * (B s.1.toNNReal ω) ^ 2 + 2 * (c * B T.toNNReal ω) ^ 2) ∂P :=
        integral_mono hV.integrable_sq ((hD.integrable_sq.const_mul 2).add (hE.integrable_sq.const_mul 2)) hpt
    _ = 2 * s.1 + 2 * (c ^ 2 * T) := by
        rw [integral_add (hD.integrable_sq.const_mul 2) (hE.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
        have e1 := l613_sq_B hB s.1.toNNReal
        have e2 := l613_sq_B hB T.toNNReal
        simp only [Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hT.le] at e1 e2
        simp_rw [mul_pow, integral_const_mul]
        rw [e1, e2]
    _ ≤ (2 * √T) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hT.le]
        have : c ^ 2 * T ≤ T := by
          have := pow_le_one₀ (n := 2) hc0 hc1
          nlinarith
        nlinarith

/-- chaining bound: a continuous centred Gaussian process on `[0,T]` with
`E (X_s - X_t)² ≤ 4 |s - t|` has integrable supremum with `E sup ≤ 20 √5 · 2 · √(2T)`. -/
theorem l613_sup_bound {T : ℝ} (hT : 0 < T) {X : Icc (0 : ℝ) T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (h0 : ∀ s, ∫ ω, X s ω ∂P = 0)
    (hc : ∀ ω, Continuous fun s => X s ω)
    (hinc : ∀ s t, ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ 4 * |s.1 - t.1|) :
    Integrable (fun ω => ⨆ s, X s ω) P ∧
      ∫ ω, (⨆ s, X s ω) ∂P ≤ 20 * √5 * 2 * √((1 + 1) * T) := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  refine SupTail.integrable_iSup_of_continuous hX hc ?_
  intro n t
  have hnorm : ∀ x y : ℝ, ‖(fun _ : Fin 1 => x) - (fun _ : Fin 1 => y)‖ = |x - y| := by
    intro x y
    have : ((fun _ : Fin 1 => x) - (fun _ : Fin 1 => y)) = fun _ : Fin 1 => x - y := by
      funext i; simp
    rw [this, pi_norm_const, Real.norm_eq_abs]
  have h := SupTail.integral_iSup_family_le hX h0 (Nat.succ_pos n) t
    (fun s : Icc (0 : ℝ) T => (fun _ : Fin 1 => (s : ℝ))) (L := 2) (a := T) (d := 1)
    (by norm_num) (fun i j => by
      rw [hnorm, abs_le]
      constructor <;> linarith [(t i).2.1, (t i).2.2, (t j).2.1, (t j).2.2])
    (fun i j => by
      rw [hnorm]
      have := hinc (t i) (t j)
      norm_num
      exact this)
  simpa using h

/-- **Tail of the supremum of the bridge.**  `P[(K + 4) √T ≤ sup_s |V_s|] ≤ 1/2`. -/
theorem l613_bridge_tail (hB : IsPreBrownianReal B P) (hc : ∀ ω, Continuous fun t => B t ω)
    {T : ℝ} (hT : 0 < T) :
    P.real {ω | 20 * √5 * 2 * √((1 + 1) * T) + 4 * √T ≤ ⨆ s, |l613Bridge B T s ω|} ≤ 1 / 2 := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  have hG := l613_bridge_gaussian hB T
  have hinc : ∀ s t : Icc (0 : ℝ) T, ∫ ω, (l613Bridge B T s ω - l613Bridge B T t ω) ^ 2 ∂P ≤
      4 * |s.1 - t.1| := l613_bridge_inc hB hT
  obtain ⟨hi1, hm1⟩ := l613_sup_bound hT hG (l613_bridge_centered hB T) (l613_bridge_cont hc T) hinc
  have hG' : IsGaussianProcess (fun s ω => -l613Bridge B T s ω) P := SupTail.isGaussianProcess_neg hG
  obtain ⟨hi2, hm2⟩ := l613_sup_bound hT hG' (fun s => by simp [integral_neg, l613_bridge_centered hB T])
    (fun ω => (l613_bridge_cont hc T ω).neg) (fun s t => by
      have := hinc s t
      refine le_trans (le_of_eq ?_) this
      congr 1; funext ω; ring)
  have h := SupTail.tail_iSup_abs_le hG (l613_bridge_centered hB T) (l613_bridge_cont hc T) hi1 hi2
    hm1 hm2 (σ := 2 * √T) (l613_bridge_var hB hT) (u := 4 * √T) (by positivity)
  refine h.trans ?_
  have hs : (0 : ℝ) < √T := Real.sqrt_pos.2 hT
  have e : -(4 * √T) ^ 2 / (2 * (2 * √T) ^ 2) = -2 := by
    field_simp
    nlinarith [Real.sq_sqrt hT.le]
  rw [e]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  linarith

/-- **Window times bridge.**  For `y ≥ (K + 4)√T`, the event `{|B_T - a| ≤ 1}` and the event that the
bridge stays in `[-y, y]` are independent and the latter has probability `≥ 1/2`. -/
theorem l613_lower (hB : IsPreBrownianReal B P) (hc : ∀ ω, Continuous fun t => B t ω)
    {T : ℝ} (hT : 0 < T) {y : ℝ} (hy : 20 * √5 * 2 * √((1 + 1) * T) + 4 * √T ≤ y) (a : ℝ) :
    (1 / 2 : ℝ≥0∞) * P {ω | |B T.toNNReal ω - a| ≤ 1} ≤
      P {ω | |B T.toNNReal ω - a| ≤ 1 ∧ ∀ s : Icc (0 : ℝ) T, |l613Bridge B T s ω| ≤ y} := by
  have hP := hB.isGaussianProcess.isProbabilityMeasure
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ) T)
  set S1 : Set Ω := {ω | |B T.toNNReal ω - a| ≤ 1} with hS1
  set S2 : Set Ω := {ω | ∀ s : Icc (0 : ℝ) T, |l613Bridge B T s ω| ≤ y} with hS2
  have hind := l613_indep hB hT
  set F : Set (Unit → ℝ) := {v | |v () - a| ≤ 1} with hF
  set G : Set (Icc (0 : ℝ) T → ℝ) := {v | ∀ k, |v (u k)| ≤ y} with hG
  have hFm : MeasurableSet F := by
    have : F = (fun v : Unit → ℝ => |v () - a|) ⁻¹' Iic 1 := rfl
    rw [this]
    exact measurableSet_Iic.preimage (by fun_prop)
  have hGm : MeasurableSet G := by
    have : G = ⋂ k, (fun v : Icc (0 : ℝ) T → ℝ => |v (u k)|) ⁻¹' Iic y := by
      ext v; simp [hG]
    rw [this]
    exact MeasurableSet.iInter fun k =>
      measurableSet_Iic.preimage (continuous_abs.measurable.comp (measurable_pi_apply (u k)))
  have e1 : S1 = (fun ω (u : Unit) => l613End B T u ω) ⁻¹' F := rfl
  have e2 : S2 = (fun ω s => l613Bridge B T s ω) ⁻¹' G := by
    ext ω
    simp only [hS2, hG, mem_ofPred_eq, mem_preimage]
    constructor
    · intro h k; exact h _
    · intro h s
      have hcl : IsClosed {s : Icc (0 : ℝ) T | |l613Bridge B T s ω| ≤ y} :=
        isClosed_le (continuous_abs.comp (l613_bridge_cont hc T ω)) continuous_const
      exact hu.induction_on s hcl h
  have hnm : NullMeasurableSet S2 P := by
    have : S2 = ⋂ k, {ω | |l613Bridge B T (u k) ω| ≤ y} := by
      rw [e2]; ext ω; simp [hG]
    rw [this]
    refine NullMeasurableSet.iInter fun k => ?_
    have hm : AEMeasurable (fun ω => |l613Bridge B T (u k) ω|) P :=
      continuous_abs.measurable.comp_aemeasurable ((l613_bridge_gaussian hB T).aemeasurable (u k))
    exact hm.nullMeasurableSet_preimage (measurableSet_Iic (a := y))
  have hS2c : S2ᶜ ⊆ {ω | 20 * √5 * 2 * √((1 + 1) * T) + 4 * √T ≤ ⨆ s, |l613Bridge B T s ω|} := by
    intro ω hω
    simp only [hS2, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨s, hs⟩ := hω
    have hbdd : BddAbove (range fun s : Icc (0 : ℝ) T => |l613Bridge B T s ω|) :=
      (isCompact_range (continuous_abs.comp (l613_bridge_cont hc T ω))).bddAbove
    exact (hy.trans hs.le).trans (le_ciSup hbdd s)
  have hP2c : P S2ᶜ ≤ 1 / 2 := by
    refine (measure_mono hS2c).trans ?_
    have := l613_bridge_tail hB hc hT
    rw [← ofReal_measureReal (μ := P)]
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal this
      _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hP2 : 1 / 2 ≤ P S2 := by
    have h1 : P S2 + P S2ᶜ = 1 := by
      rw [measure_add_measure_compl₀ hnm]; exact measure_univ
    have h2 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
    have h3 : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ P S2 + 1 / 2 := by
      calc (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := h2
        _ = P S2 + P S2ᶜ := h1.symm
        _ ≤ P S2 + 1 / 2 := by gcongr
    exact (ENNReal.add_le_add_iff_right (by simp)).1 h3
  have := hind.measure_inter_preimage_eq_mul F G hFm hGm
  rw [← e1, ← e2] at this
  have e3 : S1 ∩ S2 = {ω | |B T.toNNReal ω - a| ≤ 1 ∧ ∀ s : Icc (0 : ℝ) T, |l613Bridge B T s ω| ≤ y} := rfl
  rw [e3] at this
  rw [this, mul_comm]
  gcongr

end LQGBallBdyDim
