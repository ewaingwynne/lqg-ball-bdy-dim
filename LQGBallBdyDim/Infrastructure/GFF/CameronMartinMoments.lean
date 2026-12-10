import LQGBallBdyDim.Infrastructure.GFF.CameronMartinDistC

/-!
# Moments of the Cameron–Martin density and the Hölder transfer (Lemma A.2, Prop. 2.2 form)

Gwynne, arXiv:1909.08588, Lemma A.2 and its use in Proposition 2.2 (the Hölder step): for the
normalized whole-plane GFF `h` and a test function `φ` with `∮_{∂𝔻} φ = 0`, with
`M = dlaw(h + φ)/dlaw(h)` (`cmDensityC`) and `E = (φ, φ)_∇ = gradEnergy φ`:

* `integral_cmDensityC_rpow`: `𝔼[M(h)^p] = exp(p (p - 1) E / 2)` for every real `p` (and
  `lintegral_rnDeriv_map_addFun_rpow`, the same for the Radon–Nikodym derivative of the laws);
* `measure_addFun_le_rpow` (Hölder transfer): for `p > 1` and `q = p/(p-1)`
  (`1/p + 1/q = 1`), every measurable event `A ⊆ 𝒟'(ℂ)` satisfies
  `P[h + φ ∈ A] ≤ P[h ∈ A]^{1/q} · exp((p - 1) E / 2)`;
  the form with `x φ`, `x ∈ ℝ`, is obtained by replacing `φ` with `x • φ`
  (`gradEnergy (x • φ) = x² E`, `gradEnergy_smul`);
* `measure_le_rpow_addFun`: the symmetric statement `P[h ∈ A] ≤ P[h + φ ∈ A]^{1/q} · exp((p - 1) E / 2)`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LQGBallBdyDim

open LQGMetric

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `gradEnergy (x • φ) = x² · gradEnergy φ`. -/
theorem gradEnergy_smul (x : ℝ) (φ : TestC) : gradEnergy (x • φ : TestC) = x ^ 2 * gradEnergy φ := by
  have : ∀ z, fderiv ℝ (⇑(x • φ : TestC)) z = x • fderiv ℝ (⇑φ) z := fun z => by
    have h1 : (⇑(x • φ : TestC)) = fun w => x • φ w := rfl
    rw [h1]
    exact fderiv_const_smul (φ.contDiff.differentiable (by simp) z) x
  simp only [gradEnergy, this, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
  ring

/-- The variance of the pairing `⟨h, -Δφ/(2π)⟩` is `(φ, φ)_∇`. -/
theorem variance_pairing_cmTest0 {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (φ : TestC) :
    Var[fun ω => h ω (cmTest0 φ).1; P] = gradEnergy φ := by
  have hg := hh.gaussian.hasGaussianLaw_eval (cmTest0 φ)
  rw [← covariance_self hg.aemeasurable, hh.covariance_eq]
  exact logCov_cmTest_cmTest φ

/-- **Moments of the Cameron–Martin density**: `𝔼[M(h)^p] = exp(p (p - 1) E / 2)`. -/
theorem lintegral_cmDensityC_rpow [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (φ : TestC) (p : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (cmDensityC φ (h ω)) ^ p ∂P =
      ENNReal.ofReal (Real.exp (p * (p - 1) * gradEnergy φ / 2)) := by
  set ψ := (cmTest0 φ)
  set E := gradEnergy φ
  have hg : HasGaussianLaw (fun ω => h ω ψ.1) P := hh.gaussian.hasGaussianLaw_eval ψ
  have hZ : HasGaussianLaw (fun ω => p * h ω ψ.1) P := by
    have := hh.gaussian.hasGaussianLaw {ψ}
    have h1 := QuantumZipper.CameronMartin.hasGaussianLaw_finsetComb (X := fun (φ : TestC0) ω => h ω φ.1)
      hh.gaussian {ψ} (fun _ => p)
    simpa using h1
  have hZm : P[fun ω => p * h ω ψ.1] = 0 := by
    rw [integral_const_mul, hh.centered ψ, mul_zero]
  obtain ⟨hi, he⟩ := QuantumZipper.CameronMartin.gauss_exp
    (X := fun (φ : TestC0) ω => h ω φ.1) hh.gaussian hh.centered hZ hZm
  have hV : Var[fun ω => p * h ω ψ.1; P] = p ^ 2 * E := by
    rw [variance_const_mul, variance_pairing_cmTest0 hh]
  have eD : ∀ ω, cmDensityC φ (h ω) ^ p =
      Real.exp (p * h ω ψ.1) * Real.exp (-(p * E / 2)) := fun ω => by
    rw [cmDensityC, ← Real.exp_mul, ← Real.exp_add]
    congr 1; ring
  have e1 : ∀ ω, ENNReal.ofReal (cmDensityC φ (h ω)) ^ p =
      ENNReal.ofReal (cmDensityC φ (h ω) ^ p) := fun ω =>
    ENNReal.ofReal_rpow_of_pos (cmDensityC_pos φ _)
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [eD]
    rw [integral_mul_const, he, hV, ← Real.exp_add]
    congr 2; ring
  · simp_rw [eD]; exact hi.mul_const _
  · exact Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (cmDensityC_pos φ _).le _

/-- The moment identity for the Radon–Nikodym derivative of the laws. -/
theorem lintegral_rnDeriv_map_addFun_rpow [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    (p : ℝ) :
    ∫⁻ g, ((P.map fun ω => addFun (h ω) (testCont φ)).rnDeriv (P.map h) g) ^ p ∂(P.map h) =
      ENNReal.ofReal (Real.exp (p * (p - 1) * gradEnergy φ / 2)) := by
  have hm : Measurable fun g => ENNReal.ofReal (cmDensityC φ g) ^ p :=
    (ENNReal.measurable_ofReal.comp (measurable_cmDensityC φ)).pow_const p
  have hae : (fun g => ((P.map fun ω => addFun (h ω) (testCont φ)).rnDeriv (P.map h) g) ^ p)
      =ᵐ[P.map h] fun g => ENNReal.ofReal (cmDensityC φ g) ^ p :=
    (rnDeriv_map_addFun hh hφ).mono fun g hg => by simp only [hg]
  rw [lintegral_congr_ae hae, lintegral_map hm hh.1.measurable]
  exact lintegral_cmDensityC_rpow hh.1 φ p

/-- The moment identity for the reverse Radon–Nikodym derivative: the same value. -/
theorem lintegral_rnDeriv_map_addFun_inv_rpow [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    (p : ℝ) :
    ∫⁻ g, ((P.map h).rnDeriv (P.map fun ω => addFun (h ω) (testCont φ)) g) ^ p ∂
        (P.map fun ω => addFun (h ω) (testCont φ)) =
      ENNReal.ofReal (Real.exp (p * (p - 1) * gradEnergy φ / 2)) := by
  have hD : Measurable fun g => ENNReal.ofReal (cmDensityC φ g) :=
    ENNReal.measurable_ofReal.comp (measurable_cmDensityC φ)
  have hm : Measurable fun g => ENNReal.ofReal (cmDensityInvC φ g) ^ p :=
    (ENNReal.measurable_ofReal.comp (measurable_cmDensityInvC φ)).pow_const p
  have hae : (fun g => ((P.map h).rnDeriv (P.map fun ω => addFun (h ω) (testCont φ)) g) ^ p)
      =ᵐ[P.map fun ω => addFun (h ω) (testCont φ)] fun g => ENNReal.ofReal (cmDensityInvC φ g) ^ p :=
    (rnDeriv_map_addFun_inv hh hφ).mono fun g hg => by simp only [hg]
  rw [lintegral_congr_ae hae,
    map_addFun_eq_withDensity hh hφ, lintegral_withDensity_eq_lintegral_mul _ hD hm,
    lintegral_map ((hD.mul hm)) hh.1.measurable]
  have : ∀ ω, (ENNReal.ofReal (cmDensityC φ (h ω)) *
      ENNReal.ofReal (cmDensityInvC φ (h ω)) ^ p) =
      ENNReal.ofReal (cmDensityC φ (h ω)) ^ (1 - p) := fun ω => by
    have hD0 : 0 < cmDensityC φ (h ω) := cmDensityC_pos φ _
    have hI : cmDensityInvC φ (h ω) = (cmDensityC φ (h ω))⁻¹ :=
      eq_inv_of_mul_eq_one_right (cmDensityC_mul_cmDensityInvC φ _)
    rw [hI, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hD0), ENNReal.ofReal_rpow_of_pos hD0,
      ← ENNReal.ofReal_mul hD0.le]
    congr 1
    rw [Real.inv_rpow hD0.le, Real.rpow_sub hD0, Real.rpow_one, div_eq_mul_inv]
  simp only [Pi.mul_apply, this]
  rw [lintegral_cmDensityC_rpow hh.1 φ (1 - p)]
  congr 2; ring

/-! ### Hölder transfer -/

/-- Hölder for a density: `ν(A) ≤ (∫ D^p dμ)^{1/p} μ(A)^{1/q}` for `ν = D · μ`. -/
theorem withDensity_le_lintegral_rpow_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {D : α → ℝ≥0∞} (hD : Measurable D) {p q : ℝ} (hpq : p.HolderConjugate q) {A : Set α}
    (hA : MeasurableSet A) :
    μ.withDensity D A ≤ (∫⁻ a, D a ^ p ∂μ) ^ (1 / p) * μ A ^ (1 / q) := by
  have h1 : μ.withDensity D A = ∫⁻ a, (D * A.indicator (1 : α → ℝ≥0∞)) a ∂μ := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ A <;> simp [ha, Set.indicator]
  have h2 : ∫⁻ a, (A.indicator (1 : α → ℝ≥0∞) a) ^ q ∂μ = μ A := by
    have : ∀ a, (A.indicator (1 : α → ℝ≥0∞) a) ^ q = A.indicator 1 a := fun a => by
      by_cases ha : a ∈ A
      · simp [ha]
      · simp [ha, ENNReal.zero_rpow_of_pos hpq.symm.pos]
    simp_rw [this]
    rw [lintegral_indicator hA]; simp
  rw [h1]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hD.aemeasurable
    ((measurable_one.indicator hA).aemeasurable)).trans ?_
  rw [h2]

/-- Hölder transfer with explicit exponents, for an abstract density. -/
theorem withDensity_le_of_moment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {D : α → ℝ≥0∞} (hD : Measurable D) {p : ℝ} (hp : 1 < p) {A : Set α} (hA : MeasurableSet A)
    {c : ℝ} (hc : ∫⁻ a, D a ^ p ∂μ = ENNReal.ofReal (Real.exp (p * c))) :
    μ.withDensity D A ≤ ENNReal.ofReal (Real.exp c) * μ A ^ (1 - 1 / p) := by
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  have key := withDensity_le_lintegral_rpow_mul μ hD hpq hA
  rw [hc, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    show p * c * (1 / p) = c by field_simp,
    show 1 / p.conjExponent = 1 - 1 / p by
      have := hpq.inv_add_inv_eq_one
      rw [one_div, one_div]; linarith] at key
  exact key

/-- **Hölder transfer for `h + φ`** (the step of Proposition 2.2): for `1 < p` and `q = p/(p-1)`,
`P[h + φ ∈ A] ≤ exp((p-1)(φ,φ)_∇/2) · P[h ∈ A]^{1/q}` with `1/q = 1 - 1/p`. -/
theorem measure_addFun_le_rpow [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    P ((fun ω => addFun (h ω) (testCont φ)) ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) * P (h ⁻¹' A) ^ (1 - 1 / p) := by
  have hY : Measurable fun ω => addFun (h ω) (testCont φ) :=
    (measurable_addFun_left _).comp hh.1.measurable
  have hD : Measurable fun g => ENNReal.ofReal (cmDensityC φ g) :=
    ENNReal.measurable_ofReal.comp (measurable_cmDensityC φ)
  have key := withDensity_le_of_moment (P.map h) hD hp hA
    (c := (p - 1) * gradEnergy φ / 2) (by
      rw [lintegral_map (hD.pow_const p) hh.1.measurable,
        lintegral_cmDensityC_rpow hh.1 φ p]
      congr 2; ring)
  rwa [← map_addFun_eq_withDensity hh hφ, Measure.map_apply hY hA,
    Measure.map_apply hh.1.measurable hA] at key

/-- The symmetric Hölder transfer: `P[h ∈ A] ≤ exp((p-1)(φ,φ)_∇/2) · P[h + φ ∈ A]^{1/q}`. -/
theorem measure_le_rpow_addFun [IsProbabilityMeasure P] {h : Ω → DistC}
    (hh : IsNormalizedWPGFF h P) {φ : TestC} (hφ : Real.circleAverage (testCont φ) 0 1 = 0)
    {p : ℝ} (hp : 1 < p) {A : Set DistC} (hA : MeasurableSet A) :
    P (h ⁻¹' A) ≤
      ENNReal.ofReal (Real.exp ((p - 1) * gradEnergy φ / 2)) *
        P ((fun ω => addFun (h ω) (testCont φ)) ⁻¹' A) ^ (1 - 1 / p) := by
  have hY : Measurable fun ω => addFun (h ω) (testCont φ) :=
    (measurable_addFun_left _).comp hh.1.measurable
  have hD : Measurable fun g => ENNReal.ofReal (cmDensityInvC φ g) :=
    ENNReal.measurable_ofReal.comp (measurable_cmDensityInvC φ)
  have key := withDensity_le_of_moment (P.map fun ω => addFun (h ω) (testCont φ)) hD hp hA
    (c := (p - 1) * gradEnergy φ / 2) (by
      have := lintegral_rnDeriv_map_addFun_inv_rpow hh hφ p
      have hae : (fun g => ((P.map h).rnDeriv
          (P.map fun ω => addFun (h ω) (testCont φ)) g) ^ p)
          =ᵐ[P.map fun ω => addFun (h ω) (testCont φ)]
          fun g => ENNReal.ofReal (cmDensityInvC φ g) ^ p :=
        (rnDeriv_map_addFun_inv hh hφ).mono fun g hg => by simp only [hg]
      rw [lintegral_congr_ae hae] at this
      rw [this]
      congr 2; ring)
  rwa [← map_eq_withDensity_inv hh hφ, Measure.map_apply hY hA,
    Measure.map_apply hh.1.measurable hA] at key

end LQGBallBdyDim
