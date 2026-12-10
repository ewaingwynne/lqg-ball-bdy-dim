import LQGBallBdyDim.Internal.Sec6.RN.MajorantBound
import LQGMetric.Papers.DFGPS.P4_1Gauss

/-!
# Exponential integrability of the majorant `κ(h̊)` (packet GM1)

Gwynne, arXiv:1909.08588, proof of Lemma 6.5 (`source/paper.txt` L3321-L3345) with Borell--TIS replaced
by an elementary Gaussian-series argument.  For a zero-boundary GFF `g` on `𝔻`:

* `variance_pairing_cmT`: `Var (g, ρ_{ψ h}) = (ψ h, ψ h)_∇` (Cameron--Martin isometry `covNorm_cmSigma`);
* `lintegral_exp_sMaj_le`: `E exp (t sₙ(g)) ≤ exp (2 t² E₁) + exp (2 t² E₂)` (Gaussian mgf, AM-GM);
* `exp_sum_le_one_add`: Jensen for `exp` with sub-probability weights `θₙ = (1/20)(19/20)ⁿ`;
* `lintegral_exp_kappaMaj_lt_top`: `E exp κ(g) < ∞`, since `tₙ ‖ψ Re zⁿ‖_∇ ≤ 360 (A+1) √Ce` is bounded.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.Blueprint

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → DistOn (ballO 0 1)}

omit [IsProbabilityMeasure P] in
/-- the variance of the pairing `(g, ρ_{ψ h})` is the Dirichlet energy of `ψ h` -/
theorem variance_pairing_cmT (hg : IsZeroBoundaryGFF (ballO 0 1) g P) {h : ℂ → ℝ}
    (hh : HarmonicOnNhd h (ball 0 1)) :
    Var[fun ω => g ω (cmPsiTest h hh); P] =
      QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 h) := by
  have hadm : ZBAdmissible (ballO 0 1) := zbAdmissible_of_isBounded isBounded_ball
  have h1 := LQGMetric.MQ.covNorm_cmSigma hadm hg.process (shiftSub h hh)
  simp only [QuantumZipper.CameronMartin.covNorm, QuantumZipper.CameronMartin.covShift,
    QuantumZipper.CameronMartin.covK, LQGMetric.MQ.cmSigma, Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same, one_mul] at h1
  have hm : Measurable (fun ω => g ω (cmPsiTest h hh)) :=
    (measurable_distOn_apply (cmPsiTest h hh)).comp hg.measurable
  rw [← covariance_self hm.aemeasurable]
  exact h1

theorem integrable_exp_pairing_cmPsi (hg : IsZeroBoundaryGFF (ballO 0 1) g P) {h : ℂ → ℝ}
    (hh : HarmonicOnNhd h (ball 0 1)) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * g ω (cmPsiTest h hh))) P ∧
      ∫ ω, Real.exp (t * g ω (cmPsiTest h hh)) ∂P =
        Real.exp (t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 h) / 2) := by
  have := LQGMetric.DFGPS.P41.gauss_exp_moment (P := P) (Y := fun ω => g ω (cmPsiTest h hh))
    (hg.process.gaussian.hasGaussianLaw_eval _) (hg.process.centered _) t
  rwa [variance_pairing_cmT hg hh] at this

theorem exp_two_mul_abs_le (t a : ℝ) : Real.exp (2 * t * |a|) ≤ Real.exp (2 * t * a) + Real.exp (-2 * t * a) := by
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [Real.exp_pos (-2 * t * a)]
  · rw [h]
    have : 2 * t * -a = -2 * t * a := by ring
    rw [this]; linarith [Real.exp_pos (2 * t * a)]

theorem exp_mul_add_abs_le (t a b : ℝ) :
    Real.exp (t * (|a| + |b|)) ≤
      (Real.exp (2 * t * a) + Real.exp (-2 * t * a) + Real.exp (2 * t * b) + Real.exp (-2 * t * b)) / 2 := by
  have h1 : Real.exp (t * (|a| + |b|)) = Real.exp (t * |a|) * Real.exp (t * |b|) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (t * |a|) * Real.exp (t * |b|) ≤ (Real.exp (2 * t * |a|) + Real.exp (2 * t * |b|)) / 2 := by
    have e1 : Real.exp (2 * t * |a|) = Real.exp (t * |a|) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * t * |b|) = Real.exp (t * |b|) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
    rw [e1, e2]
    nlinarith [sq_nonneg (Real.exp (t * |a|) - Real.exp (t * |b|))]
  have h3 := exp_two_mul_abs_le t a
  have h4 := exp_two_mul_abs_le t b
  rw [h1]; linarith

theorem lintegral_exp_sMaj_le (hg : IsZeroBoundaryGFF (ballO 0 1) g P) (n : ℕ) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * sMaj n (g ω))) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1)
          (harmCut psi13 (monoRe n 1))) +
        Real.exp (2 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1)
          (harmCut psi13 (monoRe n Complex.I)))) := by
  set h1 := harmonicOnNhd_monoRe n 1 (ball 0 1)
  set h2 := harmonicOnNhd_monoRe n Complex.I (ball 0 1)
  have a1 : Integrable (fun ω => Real.exp (2 * t * g ω (monoPsiTest n 1))) P ∧
      ∫ ω, Real.exp (2 * t * g ω (monoPsiTest n 1)) ∂P = Real.exp ((2 * t) ^ 2 *
        QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n 1)) / 2) :=
    integrable_exp_pairing_cmPsi hg h1 (2 * t)
  have a2 : Integrable (fun ω => Real.exp (-2 * t * g ω (monoPsiTest n 1))) P ∧
      ∫ ω, Real.exp (-2 * t * g ω (monoPsiTest n 1)) ∂P = Real.exp ((-2 * t) ^ 2 *
        QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n 1)) / 2) :=
    integrable_exp_pairing_cmPsi hg h1 (-2 * t)
  have b1 : Integrable (fun ω => Real.exp (2 * t * g ω (monoPsiTest n Complex.I))) P ∧
      ∫ ω, Real.exp (2 * t * g ω (monoPsiTest n Complex.I)) ∂P = Real.exp ((2 * t) ^ 2 *
        QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n Complex.I)) / 2) :=
    integrable_exp_pairing_cmPsi hg h2 (2 * t)
  have b2 : Integrable (fun ω => Real.exp (-2 * t * g ω (monoPsiTest n Complex.I))) P ∧
      ∫ ω, Real.exp (-2 * t * g ω (monoPsiTest n Complex.I)) ∂P = Real.exp ((-2 * t) ^ 2 *
        QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n Complex.I)) / 2) :=
    integrable_exp_pairing_cmPsi hg h2 (-2 * t)
  set F : Ω → ℝ := fun ω => (Real.exp (2 * t * g ω (monoPsiTest n 1)) + Real.exp (-2 * t * g ω (monoPsiTest n 1)) +
    Real.exp (2 * t * g ω (monoPsiTest n Complex.I)) + Real.exp (-2 * t * g ω (monoPsiTest n Complex.I))) / 2 with hF
  have hFi : Integrable F P := (((a1.1.add a2.1).add b1.1).add b2.1).div_const 2
  have hFint : ∫ ω, F ω ∂P = Real.exp (2 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1)
          (harmCut psi13 (monoRe n 1))) +
        Real.exp (2 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1)
          (harmCut psi13 (monoRe n Complex.I))) := by
    have i12 : Integrable (fun ω => Real.exp (2 * t * g ω (monoPsiTest n 1)) + Real.exp (-2 * t * g ω (monoPsiTest n 1))) P :=
      a1.1.add a2.1
    have i123 : Integrable (fun ω => Real.exp (2 * t * g ω (monoPsiTest n 1)) + Real.exp (-2 * t * g ω (monoPsiTest n 1)) +
        Real.exp (2 * t * g ω (monoPsiTest n Complex.I))) P := i12.add b1.1
    rw [hF, integral_div, integral_add i123 b2.1, integral_add i12 b1.1, integral_add a1.1 a2.1,
      a1.2, a2.2, b1.2, b2.2]
    have e1 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    have e2 : (-2 * t) ^ 2 = 4 * t ^ 2 := by ring
    rw [e1, e2]
    have e3 : 4 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n 1)) / 2 =
      2 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n 1)) := by ring
    have e4 : 4 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n Complex.I)) / 2 =
      2 * t ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n Complex.I)) := by ring
    rw [e3, e4]; ring
  have hFnn : 0 ≤ᵐ[P] F := Eventually.of_forall fun ω => by
    simp only [hF, Pi.zero_apply]; positivity
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * sMaj n (g ω))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (F ω) ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact exp_mul_add_abs_le t _ _
    _ = ENNReal.ofReal (∫ ω, F ω ∂P) := (ofReal_integral_eq_lintegral_ofReal hFi hFnn).symm
    _ = _ := by rw [hFint]

/-- Jensen for the exponential with sub-probability weights. -/
theorem exp_sum_le_one_add (N : ℕ) (θ b : ℕ → ℝ) (hθ : ∀ n, 0 ≤ θ n)
    (hS : ∑ n ∈ Finset.range N, θ n ≤ 1) :
    Real.exp (∑ n ∈ Finset.range N, θ n * b n) ≤ 1 + ∑ n ∈ Finset.range N, θ n * Real.exp (b n) := by
  set S := ∑ n ∈ Finset.range N, θ n with hSdef
  let w : ℕ → ℝ := fun i => if i < N then θ i else 1 - S
  let p : ℕ → ℝ := fun i => if i < N then b i else 0
  have hw0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ w i := by
    intro i _
    simp only [w]; split_ifs
    · exact hθ i
    · linarith
  have hw1 : ∑ i ∈ Finset.range (N + 1), w i = 1 := by
    rw [Finset.sum_range_succ]
    have : ∑ i ∈ Finset.range N, w i = S := Finset.sum_congr rfl fun i hi => by
      simp [w, Finset.mem_range.1 hi]
    simp only [this, w, lt_irrefl, ite_false]; ring
  have key := convexOn_exp.map_sum_le (t := Finset.range (N + 1)) (w := w) (p := p) hw0 hw1
    (fun _ _ => mem_univ _)
  simp only [smul_eq_mul] at key
  have e1 : ∑ i ∈ Finset.range (N + 1), w i * p i = ∑ n ∈ Finset.range N, θ n * b n := by
    have : ∑ i ∈ Finset.range N, w i * p i = ∑ n ∈ Finset.range N, θ n * b n :=
      Finset.sum_congr rfl fun i hi => by simp [w, p, Finset.mem_range.1 hi]
    rw [Finset.sum_range_succ, this]
    simp [w, p]
  have e2 : ∑ i ∈ Finset.range (N + 1), w i * Real.exp (p i) =
      ∑ n ∈ Finset.range N, θ n * Real.exp (b n) + (1 - S) := by
    have : ∑ i ∈ Finset.range N, w i * Real.exp (p i) = ∑ n ∈ Finset.range N, θ n * Real.exp (b n) :=
      Finset.sum_congr rfl fun i hi => by simp [w, p, Finset.mem_range.1 hi]
    rw [Finset.sum_range_succ, this]
    simp [w, p]
  rw [e1, e2] at key
  have : 0 ≤ S := Finset.sum_nonneg fun n _ => hθ n
  linarith

/-- Jensen weights `θ_n = (1/20)(19/20)ⁿ` (total mass `1`) -/
def thetaMaj (n : ℕ) : ℝ := (1 / 20) * (19 / 20) ^ n

theorem thetaMaj_pos (n : ℕ) : 0 < thetaMaj n := by unfold thetaMaj; positivity

theorem hasSum_thetaMaj : HasSum thetaMaj 1 := by
  have := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num)).mul_left (1 / 20)
  have e : (1 : ℝ) = 1 / 20 * (1 - 19 / 20)⁻¹ := by norm_num
  rw [e]; exact this

theorem sum_range_thetaMaj_le (N : ℕ) : ∑ n ∈ Finset.range N, thetaMaj n ≤ 1 := by
  have := hasSum_thetaMaj.summable.sum_le_tsum (Finset.range N) (fun i _ => (thetaMaj_pos i).le)
  rwa [hasSum_thetaMaj.tsum_eq] at this

/-- `t_n = w_n / θ_n` -/
def tMaj (A : ℝ) (n : ℕ) : ℝ := wMaj A n / thetaMaj n

theorem tMaj_nonneg {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : 0 ≤ tMaj A n :=
  div_nonneg (wMaj_nonneg hA n) (thetaMaj_pos n).le

theorem tMaj_mul_pow_le {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    tMaj A n * (21 / 50) ^ n ≤ 360 * (A + 1) := by
  have h1 : ((20 / 9 : ℝ) ^ n * (21 / 50) ^ n) = (56 / 57) ^ n * (19 / 20) ^ n := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have h2 : tMaj A n * (21 / 50) ^ n = 360 * (A + 1) * (56 / 57) ^ n := by
    unfold tMaj wMaj thetaMaj
    have : (19 / 20 : ℝ) ^ n ≠ 0 := by positivity
    calc 18 * (A + 1) * (20 / 9) ^ n / (1 / 20 * (19 / 20) ^ n) * (21 / 50) ^ n
        = 18 * (A + 1) * ((20 / 9) ^ n * (21 / 50) ^ n) / (1 / 20 * (19 / 20) ^ n) := by ring
      _ = _ := by rw [h1]; field_simp; ring
  rw [h2]
  have : (56 / 57 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem ofReal_exp_kappaMaj_le {A : ℝ} (hA : 0 ≤ A) (x : DistOn (ballO 0 1)) :
    ENNReal.ofReal (Real.exp (kappaMaj A x)) ≤
      1 + ∑' n, ENNReal.ofReal (thetaMaj n) * ENNReal.ofReal (Real.exp (tMaj A n * sMaj n x)) := by
  have hpart : ∀ N, ENNReal.ofReal (Real.exp (∑ n ∈ Finset.range N, wMaj A n * sMaj n x)) ≤
      1 + ∑' n, ENNReal.ofReal (thetaMaj n) * ENNReal.ofReal (Real.exp (tMaj A n * sMaj n x)) := by
    intro N
    have hJ := exp_sum_le_one_add N thetaMaj (fun n => tMaj A n * sMaj n x)
      (fun n => (thetaMaj_pos n).le) (sum_range_thetaMaj_le N)
    have e : ∑ n ∈ Finset.range N, thetaMaj n * (tMaj A n * sMaj n x) =
        ∑ n ∈ Finset.range N, wMaj A n * sMaj n x := Finset.sum_congr rfl fun n _ => by
      unfold tMaj; have := (thetaMaj_pos n).ne'; field_simp
    rw [e] at hJ
    calc ENNReal.ofReal (Real.exp (∑ n ∈ Finset.range N, wMaj A n * sMaj n x))
        ≤ ENNReal.ofReal (1 + ∑ n ∈ Finset.range N, thetaMaj n * Real.exp (tMaj A n * sMaj n x)) :=
          ENNReal.ofReal_le_ofReal hJ
      _ = 1 + ∑ n ∈ Finset.range N,
            ENNReal.ofReal (thetaMaj n) * ENNReal.ofReal (Real.exp (tMaj A n * sMaj n x)) := by
          rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun n _ =>
            mul_nonneg (thetaMaj_pos n).le (Real.exp_pos _).le), ENNReal.ofReal_one,
            ENNReal.ofReal_sum_of_nonneg fun n _ =>
              mul_nonneg (thetaMaj_pos n).le (Real.exp_pos _).le]
          simp only [ENNReal.ofReal_mul (thetaMaj_pos _).le]
      _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _
  have hlim : Tendsto (fun N => ENNReal.ofReal (Real.exp (∑ n ∈ Finset.range N, wMaj A n * sMaj n x)))
      atTop (𝓝 (ENNReal.ofReal (Real.exp (kappaMaj A x)))) :=
    (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
      (summable_wMaj_sMaj hA x).hasSum.tendsto_sum_nat))
  exact le_of_tendsto' hlim hpart

/-- the energy of `ψ Re (c zⁿ)` is at most `Ce ‖c‖² (21/50)^{2n}` -/
theorem energy_monoRe_le {Ce : ℝ}
    (hCe : ∀ (g : ℂ → ℝ) (M : ℝ), 0 ≤ M → HarmonicOnNhd g (closedBall 0 (21 / 50)) →
      (∀ y ∈ sphere (0 : ℂ) (21 / 50), |g y| ≤ M) →
        QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 g) ≤ Ce * M ^ 2)
    (n : ℕ) {c : ℂ} (hc : ‖c‖ = 1) :
    QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1) (harmCut psi13 (monoRe n c)) ≤
      Ce * ((21 / 50) ^ n) ^ 2 := by
  refine hCe _ _ (by positivity) (harmonicOnNhd_monoRe n c _) fun y hy => ?_
  have := abs_monoRe_le n c y
  rwa [hc, one_mul, mem_sphere_zero_iff_norm.1 hy] at this

theorem lintegral_exp_kappaMaj_lt_top {A : ℝ} (hA : 0 ≤ A) (hg : IsZeroBoundaryGFF (ballO 0 1) g P) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (kappaMaj A (g ω))) ∂P < ∞ := by
  obtain ⟨Ce, hCe0, hCe⟩ := exists_energy_harmCut_le
  set K : ℝ := 2 * (360 * (A + 1)) ^ 2 * Ce with hK
  -- per-term bound
  have hterm : ∀ n, ∫⁻ ω, ENNReal.ofReal (thetaMaj n) *
      ENNReal.ofReal (Real.exp (tMaj A n * sMaj n (g ω))) ∂P ≤
      ENNReal.ofReal (thetaMaj n) * ENNReal.ofReal (2 * Real.exp K) := by
    intro n
    have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (tMaj A n * sMaj n (g ω))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((measurable_sMaj n).comp hg.measurable).const_mul _))
    rw [lintegral_const_mul _ hm]
    refine mul_le_mul_right ?_ _
    refine (lintegral_exp_sMaj_le hg n (tMaj A n)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hE1 := energy_monoRe_le hCe n (c := 1) (by simp)
    have hE2 := energy_monoRe_le hCe n (c := Complex.I) (by simp)
    have ht := tMaj_mul_pow_le hA n
    have ht0 := tMaj_nonneg hA n
    have hb : 2 * tMaj A n ^ 2 * (Ce * ((21 / 50) ^ n) ^ 2) ≤ K := by
      have : tMaj A n ^ 2 * ((21 / 50 : ℝ) ^ n) ^ 2 = (tMaj A n * (21 / 50) ^ n) ^ 2 := by ring
      calc 2 * tMaj A n ^ 2 * (Ce * ((21 / 50) ^ n) ^ 2)
          = 2 * Ce * (tMaj A n ^ 2 * ((21 / 50 : ℝ) ^ n) ^ 2) := by ring
        _ = 2 * Ce * (tMaj A n * (21 / 50) ^ n) ^ 2 := by rw [this]
        _ ≤ 2 * Ce * (360 * (A + 1)) ^ 2 := by
            gcongr
        _ = K := by rw [hK]; ring
    have h1 : Real.exp (2 * tMaj A n ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1)
        (harmCut psi13 (monoRe n 1))) ≤ Real.exp K :=
      Real.exp_le_exp.2 (le_trans (by gcongr) hb)
    have h2 : Real.exp (2 * tMaj A n ^ 2 * QuantumZipper.dirichletEnergyOn (ball (0 : ℂ) 1)
        (harmCut psi13 (monoRe n Complex.I))) ≤ Real.exp K :=
      Real.exp_le_exp.2 (le_trans (by gcongr) hb)
    linarith
  have hmeas : ∀ n, Measurable fun ω => ENNReal.ofReal (thetaMaj n) *
      ENNReal.ofReal (Real.exp (tMaj A n * sMaj n (g ω))) := fun n =>
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_sMaj n).comp hg.measurable).const_mul _))).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (kappaMaj A (g ω))) ∂P
      ≤ ∫⁻ ω, (1 + ∑' n, ENNReal.ofReal (thetaMaj n) *
          ENNReal.ofReal (Real.exp (tMaj A n * sMaj n (g ω)))) ∂P :=
        lintegral_mono fun ω => ofReal_exp_kappaMaj_le hA (g ω)
    _ = 1 + ∑' n, ∫⁻ ω, ENNReal.ofReal (thetaMaj n) *
          ENNReal.ofReal (Real.exp (tMaj A n * sMaj n (g ω))) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n => (hmeas n).aemeasurable]
    _ ≤ 1 + ∑' n, ENNReal.ofReal (thetaMaj n) * ENNReal.ofReal (2 * Real.exp K) := by
        gcongr with n
        exact hterm n
    _ = 1 + ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal (2 * Real.exp K) := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => (thetaMaj_pos n).le)
          hasSum_thetaMaj.summable, hasSum_thetaMaj.tsum_eq]
    _ < ∞ := by
        refine ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end LQGBallBdyDim
