import LQGMetricKPZ.Internal.Thick.Nu
import LQGBallBdyDim.Internal.Sec5.Frostman.Lattice

/-!
# Frostman glue (packet D1): moments of the random measures `ν_n`

For a probability space `(Ω, P)`, events `G z` (`z ∈ D`), a finite measure `μ` and the cells `latCell h`, the
random measure of (5.55) is `ν = nuMeasure P G (latCell h) D μ = Σ_{z ∈ D} 1_{G z}/P(G z) • μ.restrict (latCell h z)`.
From the pair bound in the kernel form
`P(G z ∩ G w) ≤ C (|x - y|^{-κ} + 1) P(G z) P(G w)`  (`x ∈ cell z`, `y ∈ cell w`)
we obtain (the cell versions of (5.57) and (5.58)):

* `latNu_second_moment_le`: `E ν(ℂ)² ≤ C (I_κ(μ) + μ(ℂ)²)`;
* `latNu_energy_le`:  `E I_Δ(ν) ≤ C (I_{κ+Δ}(μ) + I_Δ(μ))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace LQGBallBdyDim

open LQGMetricKPZ

lemma rieszKernel_mul_rieszKernel_add {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (u : ℂ) :
    rieszKernel c u * rieszKernel b u = rieszKernel (c + b) u := by
  by_cases hu : u = 0
  · subst hu
    have h0 : ∀ {a : ℝ}, 0 < a → rieszKernel a 0 = ⊤ := fun {a} ha => by
      unfold rieszKernel
      simp only [nnnorm_zero, ENNReal.coe_zero]
      exact ENNReal.zero_rpow_of_neg (by linarith)
    rw [h0 hc, h0 hb, h0 (add_pos hc hb)]
    simp
  · rw [rieszKernel_eq_ofReal c hu, rieszKernel_eq_ofReal b hu, rieszKernel_eq_ofReal _ hu,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (norm_pos_iff.2 hu), neg_add]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the pair bound in the kernel form -/
def PairKernelBound (P : Measure Ω) (G : ℂ → Set Ω) (h : ℝ) (D : Finset ℂ) (κ C : ℝ) : Prop :=
  ∀ z ∈ D, ∀ w ∈ D, ∀ x ∈ latCell h z, ∀ y ∈ latCell h w,
    P (G z ∩ G w) ≤ ENNReal.ofReal C * (rieszKernel κ (x - y) + 1) * (P (G z) * P (G w))

section moments

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℂ → Set Ω} {h : ℝ} {D : Finset ℂ}
  {μ : Measure ℂ} [IsFiniteMeasure μ] {κ C : ℝ}

lemma latNu_double_le (hG : ∀ z ∈ D, MeasurableSet (G z)) (hP : ∀ z ∈ D, P (G z) ≠ 0)
    (hdisj : (D : Set ℂ).PairwiseDisjoint (latCell h)) (hpair : PairKernelBound P G h D κ C)
    {g : ℂ → ℂ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, ∫⁻ x, ∫⁻ y, g x y ∂(nuMeasure P G (latCell h) D μ ω) ∂(nuMeasure P G (latCell h) D μ ω)
        ∂P ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal C * (rieszKernel κ (x - y) + 1) * g x y ∂μ ∂μ := by
  have hBm : Measurable (Function.uncurry fun x y : ℂ =>
      ENNReal.ofReal C * (rieszKernel κ (x - y) + 1)) :=
    (((measurable_rieszKernel κ).comp (measurable_fst.sub measurable_snd)).add_const 1).const_mul _
  exact lintegral_nuMeasure_double_le (B := fun x y => ENNReal.ofReal C * (rieszKernel κ (x - y) + 1))
    hG (fun z _ => measurableSet_latCell h z) hdisj hP hg (hBm.mul hg) hpair

/-- `E ν(ℂ)² ≤ C (I_κ(μ) + μ(ℂ)²)` -/
theorem latNu_second_moment_le (hG : ∀ z ∈ D, MeasurableSet (G z)) (hP : ∀ z ∈ D, P (G z) ≠ 0)
    (hdisj : (D : Set ℂ).PairwiseDisjoint (latCell h)) (hpair : PairKernelBound P G h D κ C) :
    ∫⁻ ω, (nuMeasure P G (latCell h) D μ ω univ) ^ 2 ∂P ≤
      ENNReal.ofReal C * (energy κ μ + μ univ ^ 2) := by
  have hh := latNu_double_le (μ := μ) hG hP hdisj hpair (g := fun _ _ => 1) measurable_const
  have e1 : ∀ ω, ∫⁻ x, ∫⁻ y, (1 : ℝ≥0∞) ∂(nuMeasure P G (latCell h) D μ ω)
      ∂(nuMeasure P G (latCell h) D μ ω) = (nuMeasure P G (latCell h) D μ ω univ) ^ 2 := by
    intro ω
    simp [lintegral_const, sq]
  simp_rw [e1] at hh
  refine hh.trans (le_of_eq ?_)
  have hk : ∀ x : ℂ, Measurable fun y : ℂ => rieszKernel κ (x - y) := fun x =>
    (measurable_rieszKernel κ).comp (measurable_const.sub measurable_id)
  have e2 : ∀ x : ℂ, ∫⁻ y, ENNReal.ofReal C * (rieszKernel κ (x - y) + 1) * 1 ∂μ =
      ENNReal.ofReal C * (∫⁻ y, rieszKernel κ (x - y) ∂μ + μ univ) := by
    intro x
    simp_rw [mul_one]
    rw [lintegral_const_mul _ ((hk x).add_const 1), lintegral_add_right _ measurable_const]
    simp
  simp_rw [e2]
  rw [lintegral_const_mul _ (by
    have := (measurable_rieszKernel κ).comp (measurable_fst.sub measurable_snd)
    exact (this.lintegral_prod_right' (ν := μ)).add_const (μ univ)),
    lintegral_add_right _ measurable_const]
  simp [energy, sq]

/-- `E I_Δ(ν) ≤ C (I_{κ+Δ}(μ) + I_Δ(μ))` -/
theorem latNu_energy_le {Δ : ℝ} (hΔ : 0 < Δ) (hκ : 0 < κ)
    (hG : ∀ z ∈ D, MeasurableSet (G z)) (hP : ∀ z ∈ D, P (G z) ≠ 0)
    (hdisj : (D : Set ℂ).PairwiseDisjoint (latCell h)) (hpair : PairKernelBound P G h D κ C) :
    ∫⁻ ω, energy Δ (nuMeasure P G (latCell h) D μ ω) ∂P ≤
      ENNReal.ofReal C * (energy (κ + Δ) μ + energy Δ μ) := by
  have hgm : Measurable (Function.uncurry fun x y : ℂ => rieszKernel Δ (x - y)) :=
    (measurable_rieszKernel Δ).comp (measurable_fst.sub measurable_snd)
  have hh := latNu_double_le (μ := μ) hG hP hdisj hpair hgm
  refine hh.trans (le_of_eq ?_)
  have hk : ∀ (a : ℝ) (x : ℂ), Measurable fun y : ℂ => rieszKernel a (x - y) := fun a x =>
    (measurable_rieszKernel a).comp (measurable_const.sub measurable_id)
  have e1 : ∀ x y : ℂ, ENNReal.ofReal C * (rieszKernel κ (x - y) + 1) * rieszKernel Δ (x - y) =
      ENNReal.ofReal C * (rieszKernel (κ + Δ) (x - y) + rieszKernel Δ (x - y)) := by
    intro x y
    rw [mul_assoc, add_mul, rieszKernel_mul_rieszKernel_add hκ hΔ, one_mul]
  simp_rw [e1]
  have e2 : ∀ x : ℂ, ∫⁻ y, ENNReal.ofReal C * (rieszKernel (κ + Δ) (x - y) +
      rieszKernel Δ (x - y)) ∂μ = ENNReal.ofReal C * (∫⁻ y, rieszKernel (κ + Δ) (x - y) ∂μ +
      ∫⁻ y, rieszKernel Δ (x - y) ∂μ) := by
    intro x
    have hsum : Measurable fun y : ℂ => rieszKernel (κ + Δ) (x - y) + rieszKernel Δ (x - y) :=
      (hk _ x).add (hk Δ x)
    rw [lintegral_const_mul _ hsum, lintegral_add_left (hk _ x)]
  simp_rw [e2]
  have hm : ∀ a : ℝ, Measurable fun x : ℂ => ∫⁻ y, rieszKernel a (x - y) ∂μ := fun a =>
    ((measurable_rieszKernel a).comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  have hsum : Measurable fun x : ℂ => ∫⁻ y, rieszKernel (κ + Δ) (x - y) ∂μ +
      ∫⁻ y, rieszKernel Δ (x - y) ∂μ := (hm _).add (hm Δ)
  rw [lintegral_const_mul _ hsum, lintegral_add_left (hm _)]
  rfl

end moments

end LQGBallBdyDim
