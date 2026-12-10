import LQGBallBdyDim.Internal.Sec6.RN.MajorantDeriv
import LQGBallBdyDim.Internal.Sec6.RN.MajorantDist
import LQGBallBdyDim.Internal.Sec6.RN.MajorantSeries

/-!
# The majorant `κ` and the bound `|x(ρ_{ψ f})| ≤ κ(x)` (packet GM1)

Gwynne, arXiv:1909.08588, proof of Lemma 6.5 (`source/paper.txt` L3299-L3345), made explicit.
For `f ∈ harmClass A`, `f = ∑ₙ Re (cₙ zⁿ)` on `B_{9/20}` with `‖cₙ‖ ≤ 18 (A+1) (20/9)ⁿ`
(`exists_taylor_coeffs`).  Writing `ρ_g = -Δ(ψ g)/(2π)` (`cmPsiTest`), the map `g ↦ ρ_g` is linear, and by
continuity of `x` on `𝓓_K` (`exists_dist_harm_bound`) the tails of the series are negligible, so
`|x ρ_f| ≤ ∑ₙ wₙ sₙ(x) =: κ(x)` with `wₙ = 18 (A+1) (20/9)ⁿ`, `sₙ(x) = |x ρ_{Re zⁿ}| + |x ρ_{Re (i zⁿ)}|`.
`sₙ(x) ≲ (21/50)ⁿ` for every `x`, so `κ(x) < ∞` for every `x` (`summable_wMaj_sMaj`), and `κ` is measurable.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.Blueprint

namespace LQGBallBdyDim

/-- `ρ_{ψ g} = -Δ(ψ g)/(2π)` as a test function on `𝔻` -/
def cmPsiTest (g : ℂ → ℝ) (hg : HarmonicOnNhd g (ball 0 1)) : TestOn (ballO 0 1) :=
  cmTestOn (shiftSub g hg)

theorem cmPsiTest_apply (g : ℂ → ℝ) (hg : HarmonicOnNhd g (ball 0 1)) (z : ℂ) :
    (cmPsiTest g hg : ℂ → ℝ) z = -(2 * Real.pi)⁻¹ * Δ (harmCut psi13 g) z := rfl

theorem contDiff_harmCut {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ball 0 1)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (harmCut psi13 g) := contDiff_bump_mul psi13 psi13_rOut_lt_one hg

theorem cmPsiTest_add {g₁ g₂ : ℂ → ℝ} (h₁ : HarmonicOnNhd g₁ (ball 0 1)) (h₂ : HarmonicOnNhd g₂ (ball 0 1)) :
    cmPsiTest (g₁ + g₂) (h₁.add h₂) = cmPsiTest g₁ h₁ + cmPsiTest g₂ h₂ := by
  ext z
  have e : harmCut psi13 (g₁ + g₂) = harmCut psi13 g₁ + harmCut psi13 g₂ := by
    funext u; simp [harmCut, mul_add]
  have hc1 : ContDiffAt ℝ 2 (harmCut psi13 g₁) z :=
    ((contDiff_harmCut h₁).contDiffAt).of_le (by simp)
  have hc2 : ContDiffAt ℝ 2 (harmCut psi13 g₂) z :=
    ((contDiff_harmCut h₂).contDiffAt).of_le (by simp)
  show (cmPsiTest (g₁ + g₂) (h₁.add h₂) : ℂ → ℝ) z = (cmPsiTest g₁ h₁ : ℂ → ℝ) z + (cmPsiTest g₂ h₂ : ℂ → ℝ) z
  rw [cmPsiTest_apply, cmPsiTest_apply, cmPsiTest_apply, e, hc1.laplacian_add hc2]
  ring

theorem cmPsiTest_smul (a : ℝ) {g : ℂ → ℝ} (h : HarmonicOnNhd g (ball 0 1))
    (h' : HarmonicOnNhd (fun z => a * g z) (ball 0 1)) :
    cmPsiTest (fun z => a * g z) h' = a • cmPsiTest g h := by
  ext z
  have e : harmCut psi13 (fun z => a * g z) = a • harmCut psi13 g := by
    funext u; simp [harmCut]; ring
  have hc1 : ContDiffAt ℝ 2 (harmCut psi13 g) z :=
    ((contDiff_harmCut h).contDiffAt).of_le (by simp)
  show (cmPsiTest (fun z => a * g z) h' : ℂ → ℝ) z = a * (cmPsiTest g h : ℂ → ℝ) z
  rw [cmPsiTest_apply, cmPsiTest_apply, e, laplacian_smul a hc1]
  simp; ring

theorem cmPsiTest_congr {g g' : ℂ → ℝ} (e : g = g') (h : HarmonicOnNhd g (ball 0 1))
    (h' : HarmonicOnNhd g' (ball 0 1)) : cmPsiTest g h = cmPsiTest g' h' := by
  subst e; rfl

theorem tsupport_cmT_subset (g : ℂ → ℝ) (hg : HarmonicOnNhd g (ball 0 1)) :
    tsupport (cmPsiTest g hg : ℂ → ℝ) ⊆ closedBall 0 (2 / 5) := by
  have h1 : tsupport (cmTest (zsTest (shiftSub g hg).2) : ℂ → ℝ) ⊆ tsupport (harmCut psi13 g) :=
    tsupport_cmTest_subset (shiftSub g hg).2
  refine h1.trans ?_
  refine (tsupport_mul_subset_left).trans ?_
  rw [psi13.tsupport_eq, psi13_rOut]

/-- **Continuity bound**: for each distribution `x` on `𝔻` there is `C` with
`|x(ρ_{ψ g})| ≤ C M` whenever `g` is harmonic on `𝔻` with `|g| ≤ M` on `∂B_{21/50}`. -/
theorem exists_dist_harm_bound (x : DistOn (ballO 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℝ) (hg : HarmonicOnNhd g (ball 0 1)) (M : ℝ), 0 ≤ M →
      (∀ y ∈ sphere (0 : ℂ) (21 / 50), |g y| ≤ M) → |x (cmPsiTest g hg)| ≤ C * M := by
  obtain ⟨N, Cx, hCx, hx⟩ := exists_distribution_bound x
  obtain ⟨Cd, hCd, hd⟩ := exists_norm_iteratedFDeriv_cmTest_harmCut_le N
  refine ⟨Cx * Cd, by positivity, fun g hg M hM hb => ?_⟩
  have hh : HarmonicOnNhd g (closedBall 0 (21 / 50)) :=
    hg.mono (closedBall_subset_ball (by norm_num))
  have := hx (cmPsiTest g hg) (tsupport_cmT_subset g hg) (Cd * M) (by positivity) (fun i hi u => by
    have e : (cmPsiTest g hg : ℂ → ℝ) = fun z => -(2 * Real.pi)⁻¹ * Δ (harmCut psi13 g) z :=
      funext (cmPsiTest_apply g hg)
    rw [e]
    exact hd g M hM hh hb i hi u)
  calc |x (cmPsiTest g hg)| ≤ Cx * (Cd * M) := this
    _ = Cx * Cd * M := by ring

/-- the monomial `Re (c zⁿ)` -/
def monoRe (n : ℕ) (c : ℂ) : ℂ → ℝ := fun z => (c * z ^ n).re

theorem harmonicOnNhd_monoRe (n : ℕ) (c : ℂ) (S : Set ℂ) : HarmonicOnNhd (monoRe n c) S :=
  fun _ _ => (analyticAt_const.mul (analyticAt_id.pow n)).harmonicAt_re

theorem abs_monoRe_le (n : ℕ) (c z : ℂ) : |monoRe n c z| ≤ ‖c‖ * ‖z‖ ^ n :=
  (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow])

/-- `ρ_{ψ Re (c zⁿ)}` -/
def monoPsiTest (n : ℕ) (c : ℂ) : TestOn (ballO 0 1) :=
  cmPsiTest (monoRe n c) (harmonicOnNhd_monoRe n c _)

theorem monoPsiTest_add (n : ℕ) (c₁ c₂ : ℂ) : monoPsiTest n (c₁ + c₂) = monoPsiTest n c₁ + monoPsiTest n c₂ := by
  unfold monoPsiTest
  rw [← cmPsiTest_add (harmonicOnNhd_monoRe n c₁ _) (harmonicOnNhd_monoRe n c₂ _)]
  refine cmPsiTest_congr ?_ _ _
  funext z; simp [monoRe, add_mul]

theorem monoPsiTest_real_mul (n : ℕ) (a : ℝ) (c : ℂ) : monoPsiTest n ((a : ℂ) * c) = a • monoPsiTest n c := by
  unfold monoPsiTest
  have h' : HarmonicOnNhd (fun z => a * monoRe n c z) (ball 0 1) := by
    have : (fun z => a * monoRe n c z) = monoRe n ((a : ℂ) * c) := by
      funext z; simp [monoRe, mul_assoc]
    rw [this]; exact harmonicOnNhd_monoRe n _ _
  rw [← cmPsiTest_smul a (harmonicOnNhd_monoRe n c _) h']
  refine cmPsiTest_congr ?_ _ _
  funext z; simp [monoRe, mul_assoc]

theorem abs_apply_mT_le (x : DistOn (ballO 0 1)) (n : ℕ) (c : ℂ) :
    |x (monoPsiTest n c)| ≤ ‖c‖ * (|x (monoPsiTest n 1)| + |x (monoPsiTest n Complex.I)|) := by
  have hc : c = (c.re : ℂ) * 1 + (c.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have h : monoPsiTest n c = c.re • monoPsiTest n 1 + c.im • monoPsiTest n Complex.I := by
    conv_lhs => rw [hc]
    rw [monoPsiTest_add, monoPsiTest_real_mul, monoPsiTest_real_mul]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc |c.re * x (monoPsiTest n 1) + c.im * x (monoPsiTest n Complex.I)|
      ≤ |c.re * x (monoPsiTest n 1)| + |c.im * x (monoPsiTest n Complex.I)| := abs_add_le _ _
    _ = |c.re| * |x (monoPsiTest n 1)| + |c.im| * |x (monoPsiTest n Complex.I)| := by rw [abs_mul, abs_mul]
    _ ≤ ‖c‖ * |x (monoPsiTest n 1)| + ‖c‖ * |x (monoPsiTest n Complex.I)| := by
        gcongr
        · exact Complex.abs_re_le_norm c
        · exact Complex.abs_im_le_norm c
    _ = _ := by ring

/-- `s_n(x) = |x ρ_{ψ Re zⁿ}| + |x ρ_{ψ Re (i zⁿ)}|` -/
def sMaj (n : ℕ) (x : DistOn (ballO 0 1)) : ℝ := |x (monoPsiTest n 1)| + |x (monoPsiTest n Complex.I)|

theorem sMaj_nonneg (n : ℕ) (x : DistOn (ballO 0 1)) : 0 ≤ sMaj n x :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem measurable_sMaj (n : ℕ) : Measurable (sMaj n) :=
  (continuous_abs.measurable.comp (measurable_distOn_apply (monoPsiTest n 1))).add
    (continuous_abs.measurable.comp (measurable_distOn_apply (monoPsiTest n Complex.I)))

theorem exists_sMaj_bound (x : DistOn (ballO 0 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, sMaj n x ≤ C * (21 / 50) ^ n := by
  obtain ⟨C, hC, hb⟩ := exists_dist_harm_bound x
  refine ⟨2 * C, by positivity, fun n => ?_⟩
  have key : ∀ c : ℂ, ‖c‖ = 1 → |x (monoPsiTest n c)| ≤ C * (21 / 50) ^ n := by
    intro c hc
    refine hb (monoRe n c) (harmonicOnNhd_monoRe n c _) ((21 / 50) ^ n) (by positivity) fun y hy => ?_
    have := abs_monoRe_le n c y
    rw [hc, one_mul, mem_sphere_zero_iff_norm.1 hy] at this
    exact this
  unfold sMaj
  have h1 := key 1 (by simp)
  have h2 := key Complex.I (by simp)
  linarith

/-- weights `w_n = 18 (A+1) ρ₁^{-n}` with `ρ₁ = 9/20` -/
def wMaj (A : ℝ) (n : ℕ) : ℝ := 18 * (A + 1) * (20 / 9) ^ n

theorem wMaj_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : 0 ≤ wMaj A n := by unfold wMaj; positivity

theorem summable_wMaj_sMaj {A : ℝ} (hA : 0 ≤ A) (x : DistOn (ballO 0 1)) :
    Summable fun n => wMaj A n * sMaj n x := by
  obtain ⟨C, hC, hb⟩ := exists_sMaj_bound x
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (wMaj_nonneg hA n) (sMaj_nonneg n x))
    (fun n => ?_) ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 14 / 15)
      (by norm_num)).mul_left (18 * (A + 1) * C))
  have h := hb n
  have hq : (20 / 9 : ℝ) ^ n * (21 / 50) ^ n = (14 / 15) ^ n := by
    rw [← mul_pow]; norm_num
  calc wMaj A n * sMaj n x ≤ (18 * (A + 1) * (20 / 9) ^ n) * (C * (21 / 50) ^ n) :=
        mul_le_mul_of_nonneg_left h (wMaj_nonneg hA n)
    _ = 18 * (A + 1) * C * ((20 / 9) ^ n * (21 / 50) ^ n) := by ring
    _ = _ := by rw [hq]

/-- **the Gaussian majorant** `κ(x) = ∑ₙ wₙ sₙ(x)` -/
def kappaMaj (A : ℝ) (x : DistOn (ballO 0 1)) : ℝ := ∑' n, wMaj A n * sMaj n x

theorem kappaMaj_nonneg {A : ℝ} (hA : 0 ≤ A) (x : DistOn (ballO 0 1)) : 0 ≤ kappaMaj A x :=
  tsum_nonneg fun n => mul_nonneg (wMaj_nonneg hA n) (sMaj_nonneg n x)

theorem measurable_kappaMaj {A : ℝ} (hA : 0 ≤ A) : Measurable (kappaMaj A) := by
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ n ∈ Finset.range N, wMaj A n * sMaj n x)
    (fun N => Finset.measurable_sum _ fun n _ => (measurable_sMaj n).const_mul _) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_wMaj_sMaj hA x).hasSum.tendsto_sum_nat

/-- the finite Taylor sums `∑_{n<N} Re (cₙ zⁿ)` -/
def taylorPartial (c : ℕ → ℂ) (N : ℕ) : ℂ → ℝ := fun z => ∑ n ∈ Finset.range N, monoRe n (c n) z

theorem harmonicOnNhd_taylorPartial (c : ℕ → ℂ) (N : ℕ) (S : Set ℂ) :
    HarmonicOnNhd (taylorPartial c N) S := by
  induction N with
  | zero =>
    have : taylorPartial c 0 = fun _ => 0 := by funext z; simp [taylorPartial]
    rw [this]; exact fun z _ => harmonicAt_const _
  | succ N ih =>
    have : taylorPartial c (N + 1) = taylorPartial c N + monoRe N (c N) := by
      funext z; simp [taylorPartial, Finset.sum_range_succ]
    rw [this]
    exact ih.add (harmonicOnNhd_monoRe N (c N) S)

theorem abs_apply_cmT_taylorPartial_le (x : DistOn (ballO 0 1)) (c : ℕ → ℂ) (N : ℕ) :
    |x (cmPsiTest (taylorPartial c N) (harmonicOnNhd_taylorPartial c N _))| ≤
      ∑ n ∈ Finset.range N, ‖c n‖ * sMaj n x := by
  induction N with
  | zero =>
    have : cmPsiTest (taylorPartial c 0) (harmonicOnNhd_taylorPartial c 0 _) = 0 := by
      ext z
      show -(2 * Real.pi)⁻¹ * Δ (harmCut psi13 (taylorPartial c 0)) z = 0
      have : harmCut psi13 (taylorPartial c 0) = fun _ => 0 := by
        funext u; simp [harmCut, taylorPartial]
      rw [this]; simp
    rw [this]; simp
  | succ N ih =>
    have e : taylorPartial c (N + 1) = taylorPartial c N + monoRe N (c N) := by
      funext z; simp [taylorPartial, Finset.sum_range_succ]
    have h := cmPsiTest_add (harmonicOnNhd_taylorPartial c N _) (harmonicOnNhd_monoRe N (c N) (ball 0 1))
    rw [Finset.sum_range_succ]
    have e2 : cmPsiTest (taylorPartial c (N + 1)) (harmonicOnNhd_taylorPartial c (N + 1) _) =
        cmPsiTest (taylorPartial c N) (harmonicOnNhd_taylorPartial c N _) + monoPsiTest N (c N) := by
      change _ = _ + cmPsiTest (monoRe N (c N)) (harmonicOnNhd_monoRe N (c N) _)
      rw [← h]; exact cmPsiTest_congr e _ _
    rw [e2, map_add]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    exact abs_apply_mT_le x N (c N)

/-- **`bound`**: `|x(ρ_{ψ f})| ≤ κ(x)` for every `f ∈ harmClass A`. -/
theorem abs_apply_cmT_le_kappaMaj {A : ℝ} (hA : 0 ≤ A) {f : ℂ → ℝ} (hf : f ∈ harmClass A)
    (x : DistOn (ballO 0 1)) : |x (cmPsiTest f hf.1)| ≤ kappaMaj A x := by
  obtain ⟨c, hc, hsum⟩ := exists_taylor_coeffs hf hA
  obtain ⟨C, hC, hb⟩ := exists_dist_harm_bound x
  set BA : ℝ := 18 * (A + 1) with hBA
  -- the tail function
  have hharm_r : ∀ N, HarmonicOnNhd (fun z => f z - taylorPartial c N z) (ball 0 1) := fun N =>
    hf.1.sub (harmonicOnNhd_taylorPartial c N _)
  have hsplit : ∀ N, |x (cmPsiTest f hf.1)| ≤ ∑ n ∈ Finset.range N, ‖c n‖ * sMaj n x +
      |x (cmPsiTest (fun z => f z - taylorPartial c N z) (hharm_r N))| := by
    intro N
    have h := cmPsiTest_add (harmonicOnNhd_taylorPartial c N (ball 0 1)) (hharm_r N)
    have e : cmPsiTest f hf.1 = cmPsiTest (taylorPartial c N) (harmonicOnNhd_taylorPartial c N _) +
        cmPsiTest (fun z => f z - taylorPartial c N z) (hharm_r N) := by
      rw [← h]; refine cmPsiTest_congr ?_ _ _
      funext z; simp
    rw [e, map_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_apply_cmT_taylorPartial_le x c N) le_rfl)
  -- tail bound on the sphere
  have htail : ∀ N, ∀ z ∈ sphere (0 : ℂ) (21 / 50),
      |f z - taylorPartial c N z| ≤ BA * (14 / 15) ^ N * 15 := by
    intro N z hz
    have hzn : ‖z‖ = 21 / 50 := mem_sphere_zero_iff_norm.1 hz
    have hzb : z ∈ ball (0 : ℂ) (9 / 20) := by rw [mem_ball_zero_iff, hzn]; norm_num
    have h1 := (hasSum_nat_add_iff' N).2 (hsum z hzb)
    have hgeo : HasSum (fun n : ℕ => BA * (14 / 15) ^ N * (14 / 15 : ℝ) ^ n)
        (BA * (14 / 15) ^ N * (1 - 14 / 15 : ℝ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have h2 := h1.norm_le_of_bounded hgeo (fun n => by
      have e1 : ‖(c (n + N) * z ^ (n + N)).re‖ ≤ ‖c (n + N)‖ * ‖z‖ ^ (n + N) :=
        (Real.norm_eq_abs _ ▸ Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_pow])
      refine e1.trans ?_
      rw [hzn]
      have := hc (n + N)
      calc ‖c (n + N)‖ * (21 / 50 : ℝ) ^ (n + N)
          ≤ (BA * (20 / 9) ^ (n + N)) * (21 / 50) ^ (n + N) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = BA * (14 / 15) ^ (n + N) := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ = _ := by rw [pow_add]; ring)
    have e2 : ∑ i ∈ Finset.range N, (c i * z ^ i).re = taylorPartial c N z := by
      simp [taylorPartial, monoRe]
    rw [e2] at h2
    rw [← Real.norm_eq_abs]
    refine h2.trans (le_of_eq ?_)
    norm_num
  have hbound : ∀ N, |x (cmPsiTest f hf.1)| ≤ kappaMaj A x + C * (BA * (14 / 15) ^ N * 15) := by
    intro N
    refine (hsplit N).trans ?_
    have h1 : ∑ n ∈ Finset.range N, ‖c n‖ * sMaj n x ≤ kappaMaj A x := by
      calc ∑ n ∈ Finset.range N, ‖c n‖ * sMaj n x
          ≤ ∑ n ∈ Finset.range N, wMaj A n * sMaj n x :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hc n) (sMaj_nonneg n x)
        _ ≤ kappaMaj A x := (summable_wMaj_sMaj hA x).sum_le_tsum _ fun n _ =>
            mul_nonneg (wMaj_nonneg hA n) (sMaj_nonneg n x)
    have h2 := hb _ (hharm_r N) (BA * (14 / 15) ^ N * 15) (by positivity) (htail N)
    linarith
  have hlim : Tendsto (fun N : ℕ => kappaMaj A x + C * (BA * (14 / 15) ^ N * 15)) atTop
      (𝓝 (kappaMaj A x + C * (BA * 0 * 15))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul BA).mul_const 15
  have := ge_of_tendsto' hlim hbound
  simpa using this

end LQGBallBdyDim
