import LQGBallBdyDim.Internal.Sec6.RN.Lemma65
import LQGBallBdyDim.Internal.Sec6.Lemma66

/-!
# Derivative bounds for the cut-off of a harmonic function (inputs to the Gaussian majorant)

Gwynne, arXiv:1909.08588, Lemma 6.6 and (6.16) (`source/paper.txt` L3277-L3330), in the `iteratedFDeriv`
form needed to bound distributions on `𝓓_K`.  With `ψ = psi13` (support in `closedBall 0 (2/5)`),
`s = 41/100 < r = 21/50`:

* `exists_norm_iteratedFDeriv_le`: `‖D^m g‖ ≤ C_m M` on `B_s` for `g` harmonic near `closedBall 0 r`
  with `|g| ≤ M` on `sphere 0 r` (from `lemma_6_6`, via `pd_ofFn_eq_iteratedFDeriv`);
* `exists_norm_iteratedFDeriv_harmCut_le`: `‖D^i (ψ g)‖ ≤ C M` everywhere, `i ≤ N` (Leibniz);
* `exists_norm_iteratedFDeriv_cmTest_le`: `‖D^i (-Δφ/2π)‖ ≤ K ‖D^{i+2} φ‖`;
* `exists_norm_iteratedFDeriv_cmTest_harmCut_le`: the composite bound for `-Δ(ψ g)/(2π)`.
-/

noncomputable section
open Metric Set Filter Topology InnerProductSpace Laplacian

namespace LQGBallBdyDim

theorem opNorm_le_of_unit {m : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℂ) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : Fin m → ℂ, (∀ i, ‖w i‖ ≤ 1) → ‖f w‖ ≤ B) : ‖f‖ ≤ B := by
  refine f.opNorm_le_bound hB fun w => ?_
  by_cases hz : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := hz
    have : f w = 0 := f.map_coord_zero i hi
    rw [this, norm_zero]; positivity
  · push Not at hz
    set w' : Fin m → ℂ := fun i => (‖w i‖)⁻¹ • w i with hw'
    have h1 : ∀ i, ‖w' i‖ ≤ 1 := fun i => by
      simp only [hw', norm_smul, norm_inv, norm_norm]
      rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 (hz i))]
    have h2 : w = fun i => ‖w i‖ • w' i := by
      funext i
      simp only [hw', smul_smul]
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 (hz i)), one_smul]
    have h3 : f w = (∏ i, ‖w i‖) • f w' := by
      conv_lhs => rw [h2]
      exact f.map_smul_univ _ _
    rw [h3, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h w' h1) (Finset.prod_nonneg fun i _ => norm_nonneg _)

theorem pd_ofFn_eq_iteratedFDeriv {f : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s) :
    ∀ (m : ℕ) (w : Fin m → ℂ), ∀ u ∈ s, pd (List.ofFn w) f u = iteratedFDeriv ℝ m f u w := by
  intro m
  induction m with
  | zero =>
    intro w u hu
    simp
  | succ m ih =>
    intro w u hu
    rw [List.ofFn_succ, pd_cons]
    have hfd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f u := hf.contDiffAt (hs.mem_nhds hu)
    have hev : (pd (List.ofFn fun i => w i.succ) f) =ᶠ[𝓝 u]
        fun y => iteratedFDeriv ℝ m f y (Fin.tail w) := by
      filter_upwards [hs.mem_nhds hu] with y hy
      exact ih (Fin.tail w) y hy
    show fderiv ℝ _ u (w 0) = _
    rw [hev.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) u :=
      (hfd.iteratedFDeriv_right (i := m) (m := 1) (by simp)).differentiableAt (by simp)
    rw [iteratedFDeriv_succ_apply_left]
    have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℂ) ℝ (Fin.tail w)).hasFDerivAt.comp u
      hdiff.hasFDerivAt
    exact congrArg (fun L => L (w 0)) h2.fderiv

theorem exists_norm_iteratedFDeriv_le (m : ℕ) {s r : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℝ) (M : ℝ), 0 ≤ M → HarmonicOnNhd g (closedBall 0 r) →
      (∀ y ∈ sphere (0 : ℂ) r, |g y| ≤ M) → ∀ u ∈ ball (0 : ℂ) s,
        ‖iteratedFDeriv ℝ m g u‖ ≤ C * M := by
  obtain ⟨C, hC0, hC⟩ := lemma_6_6 m hs hsr
  refine ⟨C, hC0, fun g M hM hg hb u hu => ?_⟩
  have hcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ball 0 r) := fun x hx =>
    (HarmonicAt.analyticAt (hg x (ball_subset_closedBall hx))).contDiffAt.contDiffWithinAt
  refine opNorm_le_of_unit _ (by positivity) fun w hw => ?_
  have := pd_ofFn_eq_iteratedFDeriv isOpen_ball hcd m w u (ball_subset_ball hsr.le hu)
  rw [← this, Real.norm_eq_abs]
  exact hC g M _ hM (by simp) (fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact hw i) hg hb u hu

theorem exists_norm_iteratedFDeriv_le_upto (N : ℕ) {s r : ℝ} (hs : 0 < s) (hsr : s < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℝ) (M : ℝ), 0 ≤ M → HarmonicOnNhd g (closedBall 0 r) →
      (∀ y ∈ sphere (0 : ℂ) r, |g y| ≤ M) → ∀ m ≤ N, ∀ u ∈ ball (0 : ℂ) s,
        ‖iteratedFDeriv ℝ m g u‖ ≤ C * M := by
  choose C hC0 hC using fun m => exists_norm_iteratedFDeriv_le m hs hsr
  refine ⟨∑ m ∈ Finset.range (N + 1), C m, Finset.sum_nonneg fun m _ => hC0 m,
    fun g M hM hg hb m hm u hu => ?_⟩
  refine (hC m g M hM hg hb u hu).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun m _ => hC0 m) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))) hM

theorem exists_bound_iteratedFDeriv_psi13 (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ N, ∀ u : ℂ, ‖iteratedFDeriv ℝ j psi13 u‖ ≤ B := by
  have h : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℂ, ‖iteratedFDeriv ℝ j psi13 u‖ ≤ B := fun j => by
    obtain ⟨B, hB⟩ := (ContDiff.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top) psi13.contDiff).bounded_above_of_compact_support
      (psi13.hasCompactSupport.iteratedFDeriv j)
    exact ⟨max B 0, le_max_right _ _, fun u => (hB u).trans (le_max_left _ _)⟩
  choose B hB0 hB using h
  refine ⟨∑ j ∈ Finset.range (N + 1), B j, Finset.sum_nonneg fun j _ => hB0 j, fun j hj u => ?_⟩
  exact (hB j u).trans (Finset.single_le_sum (f := B) (fun j _ => hB0 j)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))

theorem exists_norm_iteratedFDeriv_harmCut_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℝ) (M : ℝ), 0 ≤ M → HarmonicOnNhd g (closedBall 0 (21 / 50)) →
      (∀ y ∈ sphere (0 : ℂ) (21 / 50), |g y| ≤ M) → ∀ i ≤ N, ∀ u : ℂ,
        ‖iteratedFDeriv ℝ i (harmCut psi13 g) u‖ ≤ C * M := by
  obtain ⟨C1, hC1, hC1b⟩ := exists_norm_iteratedFDeriv_le_upto N (s := 41 / 100) (r := 21 / 50)
    (by norm_num) (by norm_num)
  obtain ⟨B, hB, hBb⟩ := exists_bound_iteratedFDeriv_psi13 N
  refine ⟨2 ^ N * (B * C1), by positivity, fun g M hM hg hb i hi u => ?_⟩
  by_cases hu : u ∈ closedBall (0 : ℂ) psi13.rOut
  · have hu' : u ∈ ball (0 : ℂ) (41 / 100) := by
      rw [psi13_rOut] at hu
      exact closedBall_subset_ball (by norm_num) hu
    have hcdg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (ball 0 (41 / 100)) := fun x hx =>
      (HarmonicAt.analyticAt (hg x (ball_subset_closedBall (ball_subset_ball (by norm_num) hx)))).contDiffAt.contDiffWithinAt
    have hcdp : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) psi13 (ball 0 (41 / 100)) :=
      psi13.contDiff.contDiffOn
    have hmul := norm_iteratedFDerivWithin_mul_le hcdp hcdg isOpen_ball.uniqueDiffOn hu'
      (n := i) (by exact_mod_cast le_top)
    have e0 : ∀ (F : ℂ → ℝ) (n : ℕ), iteratedFDerivWithin ℝ n F (ball 0 (41 / 100)) u =
        iteratedFDeriv ℝ n F u := fun F n => iteratedFDerivWithin_of_isOpen n isOpen_ball hu'
    simp only [e0] at hmul
    change ‖iteratedFDeriv ℝ i (fun y => psi13 y * g y) u‖ ≤ _
    refine hmul.trans ?_
    have hterm : ∀ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j psi13 u‖ * ‖iteratedFDeriv ℝ (i - j) g u‖ ≤
          (i.choose j : ℝ) * (B * (C1 * M)) := by
      intro j hj
      have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h1 := hBb j (hj'.trans hi) u
      have h2 := hC1b g M hM hg hb (i - j) ((Nat.sub_le _ _).trans hi) u hu'
      have h3 : ‖iteratedFDeriv ℝ j psi13 u‖ * ‖iteratedFDeriv ℝ (i - j) g u‖ ≤ B * (C1 * M) :=
        mul_le_mul h1 h2 (norm_nonneg _) hB
      calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j psi13 u‖ * ‖iteratedFDeriv ℝ (i - j) g u‖
          = (i.choose j : ℝ) * (‖iteratedFDeriv ℝ j psi13 u‖ * ‖iteratedFDeriv ℝ (i - j) g u‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = 2 ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [hsum]
    have h2N : (2 : ℝ) ^ i ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hi
    have : 0 ≤ B * (C1 * M) := by positivity
    calc (2 : ℝ) ^ i * (B * (C1 * M)) ≤ 2 ^ N * (B * (C1 * M)) := mul_le_mul_of_nonneg_right h2N this
      _ = _ := by ring
  · have hz : harmCut psi13 g =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_closedBall).isOpen_compl.mem_nhds hu]
        with y hy
      have : psi13 y = 0 := by
        by_contra h
        exact hy (by rw [← psi13.tsupport_eq]; exact subset_tsupport _ h)
      simp [harmCut, this]
    have := (hz.iteratedFDeriv ℝ i).self_of_nhds
    rw [this, iteratedFDeriv_fun_zero]
    simp only [Pi.zero_apply, norm_zero]
    positivity

theorem contDiff_pd (L : List ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pd L f) := by
  induction L with
  | nil => exact hf
  | cons v L ih =>
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (pd L f)) :=
      ih.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
    exact this.clm_apply contDiff_const

theorem norm_iteratedFDeriv_pd_le {f : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (L : List ℂ) (hL : ∀ v ∈ L, ‖v‖ ≤ 1) :
    ∀ (i : ℕ) (u : ℂ), ‖iteratedFDeriv ℝ i (pd L f) u‖ ≤ ‖iteratedFDeriv ℝ (i + L.length) f u‖ := by
  induction L with
  | nil => intro i u; simp
  | cons v L ih =>
    intro i u
    have hv : ‖v‖ ≤ 1 := hL v (by simp)
    have hL' : ∀ w ∈ L, ‖w‖ ≤ 1 := fun w hw => hL w (by simp [hw])
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (pd L f)) :=
      (contDiff_pd L hf).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
    have hfun : pd (v :: L) f = (ContinuousLinearMap.apply ℝ ℝ v) ∘ (fderiv ℝ (pd L f)) := rfl
    rw [hfun]
    refine ((ContinuousLinearMap.apply ℝ ℝ v).norm_iteratedFDeriv_comp_left hcd.contDiffAt
      (by exact_mod_cast le_top)).trans ?_
    have hn : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
        simpa using (T.le_opNorm v).trans (by nlinarith [norm_nonneg T])
    rw [norm_iteratedFDeriv_fderiv]
    calc _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) (pd L f) u‖ := by gcongr
      _ ≤ ‖iteratedFDeriv ℝ (i + 1 + L.length) f u‖ := by rw [one_mul]; exact ih hL' (i + 1) u
      _ = _ := by simp only [List.length_cons]; rw [show i + 1 + L.length = i + (L.length + 1) by omega]

theorem exists_norm_iteratedFDeriv_cmTest_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ℂ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → ∀ (i : ℕ) (u : ℂ),
      ‖iteratedFDeriv ℝ i (fun z => -(2 * Real.pi)⁻¹ * Δ φ z) u‖ ≤
        K * ‖iteratedFDeriv ℝ (i + 2) φ u‖ := by
  refine ⟨(2 * Real.pi)⁻¹ * 2, by positivity, fun φ hφ i u => ?_⟩
  have hlap : Δ φ = fun z => pd [1, 1] φ z + pd [Complex.I, Complex.I] φ z := by
    funext z
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    have h1 := pd_ofFn_eq_iteratedFDeriv isOpen_univ hφ.contDiffOn 2 ![1, 1] z (mem_univ _)
    have h2 := pd_ofFn_eq_iteratedFDeriv isOpen_univ hφ.contDiffOn 2 ![Complex.I, Complex.I] z (mem_univ _)
    simp [List.ofFn_succ] at h1 h2
    exact congrArg₂ (· + ·) h1.symm h2.symm
  have hc1 := contDiff_pd [1, 1] hφ
  have hc2 := contDiff_pd [Complex.I, Complex.I] hφ
  have e1 := norm_iteratedFDeriv_pd_le hφ [1, 1] (by simp) i u
  have e2 := norm_iteratedFDeriv_pd_le hφ [Complex.I, Complex.I] (by simp) i u
  replace e1 : ‖iteratedFDeriv ℝ i (pd [1, 1] φ) u‖ ≤ ‖iteratedFDeriv ℝ (i + 2) φ u‖ := e1
  replace e2 : ‖iteratedFDeriv ℝ i (pd [Complex.I, Complex.I] φ) u‖ ≤ ‖iteratedFDeriv ℝ (i + 2) φ u‖ := e2
  have hfun : (fun z => -(2 * Real.pi)⁻¹ * Δ φ z) =
      (-(2 * Real.pi)⁻¹) • (fun x => pd [1, 1] φ x + pd [Complex.I, Complex.I] φ x) := by
    funext z; rw [hlap]; simp
  have hsum : iteratedFDeriv ℝ i (fun z => -(2 * Real.pi)⁻¹ * Δ φ z) u =
      (-(2 * Real.pi)⁻¹) • (iteratedFDeriv ℝ i (pd [1, 1] φ) u +
        iteratedFDeriv ℝ i (pd [Complex.I, Complex.I] φ) u) := by
    rw [hfun, iteratedFDeriv_const_smul_apply ((hc1.add hc2).contDiffAt.of_le (by exact_mod_cast le_top))]
    congr 1
    exact iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (by exact_mod_cast le_top)) (hc2.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [hsum, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  calc (2 * Real.pi)⁻¹ * ‖iteratedFDeriv ℝ i (pd [1, 1] φ) u + iteratedFDeriv ℝ i (pd [Complex.I, Complex.I] φ) u‖
      ≤ (2 * Real.pi)⁻¹ * (‖iteratedFDeriv ℝ (i + 2) φ u‖ + ‖iteratedFDeriv ℝ (i + 2) φ u‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add e1 e2)
    _ = _ := by ring

theorem exists_norm_iteratedFDeriv_cmTest_harmCut_le (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℝ) (M : ℝ), 0 ≤ M → HarmonicOnNhd g (closedBall 0 (21 / 50)) →
      (∀ y ∈ sphere (0 : ℂ) (21 / 50), |g y| ≤ M) → ∀ i ≤ N, ∀ u : ℂ,
        ‖iteratedFDeriv ℝ i (fun z => -(2 * Real.pi)⁻¹ * Δ (harmCut psi13 g) z) u‖ ≤ C * M := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_iteratedFDeriv_cmTest_le
  obtain ⟨C, hC, hCb⟩ := exists_norm_iteratedFDeriv_harmCut_le (N + 2)
  refine ⟨K * C, by positivity, fun g M hM hg hb i hi u => ?_⟩
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (harmCut psi13 g) := by
    have : ∀ u : ℂ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (harmCut psi13 g) u := by
      intro u
      by_cases hu : u ∈ closedBall (0 : ℂ) psi13.rOut
      · have hu' : u ∈ ball (0 : ℂ) (21 / 50) := by
          rw [psi13_rOut] at hu
          exact closedBall_subset_ball (by norm_num) hu
        exact psi13.contDiffAt.mul
          (HarmonicAt.analyticAt (hg u (ball_subset_closedBall hu'))).contDiffAt
      · have hz : harmCut psi13 g =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_closedBall).isOpen_compl.mem_nhds hu] with y hy
          have : psi13 y = 0 := by
            by_contra h
            exact hy (by rw [← psi13.tsupport_eq]; exact subset_tsupport _ h)
          simp [harmCut, this]
        exact contDiffAt_const.congr_of_eventuallyEq hz
    exact contDiff_iff_contDiffAt.2 this
  refine (hKb _ hcd i u).trans ?_
  calc K * ‖iteratedFDeriv ℝ (i + 2) (harmCut psi13 g) u‖ ≤ K * (C * M) :=
        mul_le_mul_of_nonneg_left (hCb g M hM hg hb (i + 2) (by omega) u) hK
    _ = K * C * M := by ring

/-- Dirichlet energy bound `(ψ g, ψ g)_∇ ≤ Ce M²` (inequality (6.18)). -/
theorem exists_energy_harmCut_le :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ (g : ℂ → ℝ) (M : ℝ), 0 ≤ M → HarmonicOnNhd g (closedBall 0 (21 / 50)) →
      (∀ y ∈ sphere (0 : ℂ) (21 / 50), |g y| ≤ M) →
        QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 g) ≤ Ce * M ^ 2 := by
  obtain ⟨C1, hC1, hC1b⟩ := exists_norm_iteratedFDeriv_harmCut_le 1
  refine ⟨(2 * Real.pi)⁻¹ * (C1 ^ 2 * (MeasureTheory.volume (ball (0 : ℂ) 1)).toReal), by positivity,
    fun g M hM hg hb => ?_⟩
  unfold QuantumZipper.dirichletEnergyOn
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ‖‖fderiv ℝ (harmCut psi13 g) z‖ ^ 2‖ ≤ (C1 * M) ^ 2 := by
    intro z _
    have h1 := hC1b g M hM hg hb 1 le_rfl z
    rw [norm_iteratedFDeriv_one] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := ball (0 : ℂ) 1) (f := fun z => ‖fderiv ℝ (harmCut psi13 g) z‖ ^ 2)
    Metric.isBounded_ball.measure_lt_top hpt
  have h2 : ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ (harmCut psi13 g) z‖ ^ 2 ≤
      (C1 * M) ^ 2 * (MeasureTheory.volume (ball (0 : ℂ) 1)).toReal :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, MeasureTheory.measureReal_def] using hint)
  calc (2 * Real.pi)⁻¹ * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ (harmCut psi13 g) z‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * ((C1 * M) ^ 2 * (MeasureTheory.volume (ball (0 : ℂ) 1)).toReal) := by
        gcongr
    _ = _ := by ring

end LQGBallBdyDim
