import LQGMetric.Papers.MQ.HarmGrad
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Lemma 6.6: derivative bounds for harmonic functions

Source: Gwynne, arXiv:1909.08588, Lemma 6.6 (`source/paper.txt` L3277-L3294).  A harmonic function on a
neighbourhood of `closedBall 0 r` has all partial derivatives of order `m` on `ball 0 s` (`0 < s < r`)
bounded by `C_m(s, r)` times the supremum of `|f|` on `sphere 0 r`.

Directional derivatives: `pd L f` is the iterated directional derivative of `f` along the list `L` of
directions (`pd (v :: L) f = ∂_v (pd L f)`).  The paper's multi-indices `k ∈ {1,2}^m` are lists of
`1` and `Complex.I` (norm one).  The statement is for all directions of norm at most one.

* `pd_harmonicOnNhd`: all iterated directional derivatives of a harmonic function are harmonic.
* `abs_pd_le_of_ball_bound`: the estimate with the sup over the open ball.
* `abs_le_of_sphere_bound`: maximum principle `|f| ≤ M` on the sphere gives `|f| ≤ M` on the ball.
* `lemma_6_6`: the paper's statement (sup over `∂B_r(0)`).
-/


noncomputable section

open Metric Set Filter Topology InnerProductSpace

namespace LQGBallBdyDim

/-- Iterated directional derivative of `f` along the list of directions `L`:
`pd [] f = f` and `pd (v :: L) f u = D (pd L f) u v`. -/
def pd : List ℂ → (ℂ → ℝ) → (ℂ → ℝ)
  | [], f => f
  | v :: L, f => fun u => fderiv ℝ (pd L f) u v

@[simp] theorem pd_nil (f : ℂ → ℝ) : pd [] f = f := rfl

@[simp] theorem pd_cons (v : ℂ) (L : List ℂ) (f : ℂ → ℝ) :
    pd (v :: L) f = fun u => fderiv ℝ (pd L f) u v := rfl

/-- The directional derivative of a harmonic function is harmonic. -/
theorem harmonicOnNhd_fderiv_apply {f : ℂ → ℝ} {w : ℂ} {s : ℝ} (hf : HarmonicOnNhd f (ball w s))
    (v : ℂ) : HarmonicOnNhd (fun u => fderiv ℝ f u v) (ball w s) := by
  obtain ⟨F, hFa, hFre⟩ := hf.exists_analyticOnNhd_ball_re_eq
  intro u hu
  have hEq : (fun u => fderiv ℝ f u v) =ᶠ[𝓝 u] fun u => (deriv F u * v).re := by
    filter_upwards [isOpen_ball.mem_nhds hu] with y hy
    have hF : HasDerivAt F (deriv F y) y := (hFa y hy).differentiableAt.hasDerivAt
    have hF' : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F y)).restrictScalars ℝ) y :=
      hF.hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun z => (F z).re) (Complex.reCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv F y)).restrictScalars ℝ)) y :=
      Complex.reCLM.hasFDerivAt.comp y hF'
    have h3 : f =ᶠ[𝓝 y] fun z => (F z).re := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (hFre hz).symm
    rw [h3.fderiv_eq, h2.fderiv]
    simp [mul_comm]
  refine (harmonicAt_congr_nhds hEq).2 ?_
  have hd : AnalyticAt ℂ (fun u => deriv F u * v) u :=
    (hFa.deriv u hu).mul analyticAt_const
  exact hd.harmonicAt_re


/-- All iterated directional derivatives of a harmonic function are harmonic. -/
theorem pd_harmonicOnNhd {f : ℂ → ℝ} {w : ℂ} {s : ℝ} (hf : HarmonicOnNhd f (ball w s))
    (L : List ℂ) : HarmonicOnNhd (pd L f) (ball w s) := by
  induction L with
  | nil => exact hf
  | cons v L ih => exact harmonicOnNhd_fderiv_apply ih v

/-- **Lemma 6.6, ball form.**  For `0 < s < r` and `m`, there is `C ≥ 0` such that every `f`
harmonic on `ball 0 r` with `|f| ≤ M` there satisfies `|pd L f| ≤ C M` on `ball 0 s`, for all lists `L`
of `m` directions of norm at most one. -/
theorem exists_const_abs_pd_le (m : ℕ) :
    ∀ {s r : ℝ}, 0 < s → s < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℝ) (M : ℝ) (L : List ℂ), 0 < M →
      L.length = m → (∀ v ∈ L, ‖v‖ ≤ 1) → HarmonicOnNhd f (ball 0 r) →
      (∀ y ∈ ball (0 : ℂ) r, |f y| ≤ M) → ∀ u ∈ ball (0 : ℂ) s, |pd L f u| ≤ C * M := by
  induction m with
  | zero =>
    intro s r hs hsr
    refine ⟨1, zero_le_one, fun f M L hM hL _ _ hb u hu => ?_⟩
    obtain rfl : L = [] := List.length_eq_zero_iff.1 hL
    simpa using hb u (ball_subset_ball hsr.le hu)
  | succ m ih =>
    intro s r hs hsr
    set s' := (r + s) / 2 with hs'
    have hs's : s < s' := by rw [hs']; linarith
    have hs'r : s' < r := by rw [hs']; linarith
    obtain ⟨C, hC0, hC⟩ := ih (lt_trans hs hs's) hs'r
    have hC1 : 0 < C + 1 := by linarith
    have hss := sub_pos.2 hs's
    refine ⟨8 * (C + 1) / (s' - s), by positivity, ?_⟩
    intro f M L hM hL hLn hf hb u hu
    obtain ⟨v, L', rfl⟩ : ∃ v L', L = v :: L' := by
      cases L with
      | nil => simp at hL
      | cons v L' => exact ⟨v, L', rfl⟩
    have hL' : L'.length = m := by simpa using hL
    have hv : ‖v‖ ≤ 1 := hLn v (by simp)
    have hL'n : ∀ w ∈ L', ‖w‖ ≤ 1 := fun w hw => hLn w (by simp [hw])
    set g := pd L' f with hg
    have hgb : ∀ y ∈ ball (0 : ℂ) s', |g y| ≤ (C + 1) * M := fun y hy =>
      (hC f M L' hM hL' hL'n hf hb y hy).trans (by nlinarith)
    have hgh : HarmonicOnNhd g (ball (0 : ℂ) s') :=
      (pd_harmonicOnNhd hf L').mono (ball_subset_ball hs'r.le)
    have hu' : ‖u‖ < s := by simpa using hu
    have hsub : ball u (s' - s) ⊆ ball (0 : ℂ) s' := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      rw [mem_ball, dist_zero_right]
      calc ‖y‖ = ‖(y - u) + u‖ := by ring_nf
        _ ≤ ‖y - u‖ + ‖u‖ := norm_add_le _ _
        _ < (s' - s) + s := by linarith
        _ = s' := by ring
    have key : ‖fderiv ℝ g u‖ ≤ 8 * ((C + 1) * M) / (s' - s) := by
      refine LQGMetric.MQ.norm_fderiv_le_of_harmonic (a := 0) hss (by positivity)
        (hgh.mono hsub) ?_
      intro y hy
      simpa using hgb y (hsub hy)
    calc |pd (v :: L') f u| = |fderiv ℝ g u v| := rfl
      _ ≤ ‖fderiv ℝ g u v‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ g u‖ * ‖v‖ := (fderiv ℝ g u).le_opNorm v
      _ ≤ 8 * ((C + 1) * M) / (s' - s) * 1 := by gcongr
      _ = 8 * (C + 1) / (s' - s) * M := by ring

/-- Maximum principle: a function harmonic near `closedBall 0 r` with `|f| ≤ M` on `sphere 0 r` has
`|f| ≤ M` on `ball 0 r`. -/
theorem abs_le_of_sphere_bound {f : ℂ → ℝ} {r M : ℝ} (hr : 0 < r)
    (hf : HarmonicOnNhd f (closedBall 0 r)) (hb : ∀ y ∈ sphere (0 : ℂ) r, |f y| ≤ M) :
    ∀ y ∈ ball (0 : ℂ) r, |f y| ≤ M := by
  have hopen : IsOpen {x : ℂ | HarmonicAt f x} := isOpen_setOfPred_harmonicAt f
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) r).exists_cthickening_subset_open hopen hf
  have hball : HarmonicOnNhd f (ball (0 : ℂ) (r + δ)) := by
    intro x hx
    apply hsub
    rw [cthickening_closedBall hδ.le hr.le]
    exact ball_subset_closedBall (by rwa [add_comm] at hx)
  obtain ⟨F, hFa, hFre⟩ := hball.exists_analyticOnNhd_ball_re_eq
  have hcl : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) (r + δ) := by
    rw [closure_ball _ hr.ne']
    exact closedBall_subset_ball (by linarith)
  have hmax : ∀ σ : ℝ, (∀ y ∈ sphere (0 : ℂ) r, σ * f y ≤ M) →
      ∀ y ∈ ball (0 : ℂ) r, σ * f y ≤ M := by
    intro σ hσ y hy
    have hd : DiffContOnCl ℂ (fun z => Complex.exp (σ * F z)) (ball (0 : ℂ) r) := by
      refine DifferentiableOn.diffContOnCl ?_
      intro z hz
      have hz' := hcl hz
      exact (((hFa z hz').differentiableAt.const_mul (σ : ℂ)).cexp).differentiableWithinAt
    have hnorm : ∀ z ∈ ball (0 : ℂ) (r + δ), ‖Complex.exp (σ * F z)‖ = Real.exp (σ * f z) := by
      intro z hz
      rw [Complex.norm_exp, ← hFre hz]
      simp
    have hsph : sphere (0 : ℂ) r ⊆ ball (0 : ℂ) (r + δ) := fun z hz =>
      (closedBall_subset_ball (by linarith : r < r + δ)) (sphere_subset_closedBall hz)
    have := Complex.norm_le_of_forall_mem_frontier_norm_le (C := Real.exp M) isBounded_ball hd
      (fun z hz => by
        rw [frontier_ball _ hr.ne'] at hz
        rw [hnorm z (hsph hz)]
        exact Real.exp_le_exp.2 (hσ z hz)) (subset_closure hy)
    rw [hnorm y (hcl (subset_closure hy))] at this
    exact Real.exp_le_exp.1 this
  intro y hy
  rw [abs_le]
  have h1 := hmax 1 (fun z hz => by simpa using (abs_le.1 (hb z hz)).2) y hy
  have h2 := hmax (-1) (fun z hz => by have := (abs_le.1 (hb z hz)).1; linarith) y hy
  constructor <;> linarith

/-- **Lemma 6.6** (Gwynne, arXiv:1909.08588, `source/paper.txt` L3277-L3294).  Let `0 < s < r`.  For every
`m` there is a constant `C = C_m(s, r) ≥ 0` such that for every `f` harmonic on a neighbourhood of
`closedBall 0 r`, every list `L` of `m` directions of norm at most one (in particular the paper's
multi-indices `k ∈ {1, 2}^m`, see `lemma_6_6_multiIndex`) and every bound `M` for `|f|` on `sphere 0 r`:
`sup_{B_s(0)} |∂_L f| ≤ C M`, i.e. `sup_{B_s(0)} |∂_k f| ≤ C sup_{∂B_r(0)} |f|`.  The normalisation
`f 0 = 0` of the paper is not needed. -/
theorem lemma_6_6 (m : ℕ) {s r : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℝ) (M : ℝ) (L : List ℂ), 0 ≤ M → L.length = m →
      (∀ v ∈ L, ‖v‖ ≤ 1) → HarmonicOnNhd f (closedBall 0 r) →
      (∀ y ∈ sphere (0 : ℂ) r, |f y| ≤ M) → ∀ u ∈ ball (0 : ℂ) s, |pd L f u| ≤ C * M := by
  obtain ⟨C, hC0, hC⟩ := exists_const_abs_pd_le m hs hsr
  refine ⟨C, hC0, fun f M L hM hL hLn hf hb u hu => ?_⟩
  have hr : 0 < r := hs.trans hsr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hb' := abs_le_of_sphere_bound hr hf hb
  have hε' : 0 < ε / (C + 1) := by positivity
  have := hC f (M + ε / (C + 1)) L (by linarith) hL hLn (hf.mono ball_subset_closedBall)
    (fun y hy => (hb' y hy).trans (by linarith)) u hu
  refine this.trans ?_
  have h2 : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- The direction `1` or `Complex.I` indexed by `i : Fin 2` (the paper's index set `{1, 2}`). -/
def axisDir (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

theorem norm_axisDir (i : Fin 2) : ‖axisDir i‖ = 1 := by
  unfold axisDir; split_ifs <;> simp

/-- **Lemma 6.6, multi-index form** (`k ∈ {1, 2}^m`, `∂_k f = ∂_{k m} ⋯ ∂_{k 1} f` realised by `pd`
on the list of axis directions). -/
theorem lemma_6_6_multiIndex (m : ℕ) {s r : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℂ → ℝ) (M : ℝ) (k : Fin m → Fin 2), 0 ≤ M →
      HarmonicOnNhd f (closedBall 0 r) → (∀ y ∈ sphere (0 : ℂ) r, |f y| ≤ M) →
      ∀ u ∈ ball (0 : ℂ) s, |pd (List.ofFn fun i => axisDir (k i)) f u| ≤ C * M := by
  obtain ⟨C, hC0, hC⟩ := lemma_6_6 m hs hsr
  refine ⟨C, hC0, fun f M k hM hf hb u hu => hC f M _ hM (by simp) ?_ hf hb u hu⟩
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  exact (norm_axisDir _).le

end LQGBallBdyDim
