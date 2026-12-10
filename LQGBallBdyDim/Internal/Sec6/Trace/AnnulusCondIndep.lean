import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusFreeze
import LQGMetric.Field.Measurable
import LQGMetric.Statement.Field

/-!
# Abstract conditional independence from the outside (Lemma 4.5)

Gwynne, arXiv:1909.08588, Lemma 4.5 (`source/paper.txt` L1480-L1600).  Abstract form: if `Y = hz + 𝔥` on `U`,
with `hz` independent of `𝒢` and `𝔥` the function `∫ Fm(τ, ·) ·` of a trace variable `τ`, then for any
sub-σ-algebra `𝒦 ≤ 𝒢` for which `τ` is a.e. `𝒦`-measurable, the conditional probability of every event
`{restrictTo U Y ∈ S, hz ∈ R}` given `𝒦` is one fixed function of `τ` (`exists_condExp_eq_comp`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open LQGMetric

namespace LQGBallBdyDim

namespace Trace

/-- the pairing vector of a distribution with test functions supported in `U` -/
def pairVec (U : Opens ℂ) (x : DistC) : TestOn U → ℝ :=
  fun φ => x (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ)

theorem coe_monoCLM_top (U : Opens ℂ) (φ : TestOn U) :
    ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ : TestC) : ℂ → ℝ) = (φ : ℂ → ℝ) := by
  funext u
  simp [TestFunction.monoCLM_apply]

theorem tsupport_monoCLM_top (U : Opens ℂ) (φ : TestOn U) :
    tsupport ((TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ : TestC) : ℂ → ℝ) ⊆
      (U : Set ℂ) := by
  rw [coe_monoCLM_top]; exact φ.tsupport_subset

theorem measurable_pairVec (U : Opens ℂ) : Measurable (pairVec U) :=
  measurable_pi_iff.2 fun _ => measurable_distOn_apply _

/-- every measurable set of distributions on `U` is the preimage of a cylinder set -/
theorem exists_cylinder_of_measurableSet {U : Opens ℂ} {S : Set (DistOn U)} (hS : MeasurableSet S) :
    ∃ S' : Set (TestOn U → ℝ), MeasurableSet S' ∧
      ∀ x : DistOn U, x ∈ S ↔ (fun φ : TestOn U => x φ) ∈ S' := by
  have : MeasurableSet[MeasurableSpace.comap (fun (h : DistOn U) (φ : TestOn U) => h φ)
      MeasurableSpace.pi] S := hS
  obtain ⟨S', hS', rfl⟩ := this
  exact ⟨S', hS', fun x => Iff.rfl⟩

/-- **Conditional independence from the outside** (abstract form of Lemma 4.5): let `τ` be a variable and suppose
that a.s. the pairing of `Y` with test functions supported in `U` is `hz + ∫ Fm(τ, ·) ·`.  Then for measurable
`S ⊆ 𝒟'(U)` and measurable `R ⊆ 𝒟'(ℂ) × E'` the event `G = {restrictTo U Y ∈ S, (hz, τ) ∈ R}` has
`P[1_G | 𝒦] = ψ(τ)` for every σ-algebra `𝒦` independent of `hz` for which `τ` is a.e. equal to a
`𝒦`-measurable variable; `ψ` does not depend on `𝒦`. -/
theorem exists_condExp_eq_comp {Ω E' : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {hz Y : Ω → DistC} (hhz : Measurable hz)
    (U : Opens ℂ) [MeasurableSpace E']
    (Fm : E' → ℂ → ℝ) (hFm : Measurable fun p : E' × ℂ => Fm p.1 p.2) {τ : Ω → E'}
    (hY : ∀ᵐ ω ∂P, ∀ ψ : TestC, tsupport (ψ : ℂ → ℝ) ⊆ (U : Set ℂ) →
      Y ω ψ = hz ω ψ + ∫ u, Fm (τ ω) u * ψ u)
    {S : Set (DistOn U)} (hS : MeasurableSet S) {R : Set (DistC × E')} (hR : MeasurableSet R) :
    ∃ ψ : E' → ℝ, Measurable ψ ∧ ∀ 𝒦 : MeasurableSpace Ω, 𝒦 ≤ mΩ →
      Indep (MeasurableSpace.comap hz inferInstance) 𝒦 P → ∀ τ' : Ω → E', Measurable[𝒦] τ' →
      τ =ᵐ[P] τ' →
      P[{ω | restrictTo U (Y ω) ∈ S ∧ (hz ω, τ ω) ∈ R}.indicator (fun _ => (1 : ℝ)) | 𝒦] =ᵐ[P]
        fun ω => ψ (τ ω) := by
  classical
  obtain ⟨S', hS', hSS'⟩ := exists_cylinder_of_measurableSet hS
  set ξ : E' → (TestOn U → ℝ) := fun t φ =>
    ∫ u, Fm t u * (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ : ℂ → ℝ) u with hξ
  have hξm : Measurable ξ := by
    refine measurable_pi_iff.2 fun φ => ?_
    have hψ : Measurable fun u : ℂ =>
        (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ : ℂ → ℝ) u :=
      (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ).contDiff.continuous.measurable
    exact ((hFm.mul (hψ.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  set A : Set (DistC × E') := {q | (fun φ => pairVec U q.1 φ + ξ q.2 φ) ∈ S' ∧ q ∈ R} with hA
  have hAm : MeasurableSet A := by
    refine MeasurableSet.inter ?_ hR
    have : Measurable fun q : DistC × E' => fun φ => pairVec U q.1 φ + ξ q.2 φ :=
      ((measurable_pairVec U).comp measurable_fst).add (hξm.comp measurable_snd)
    exact this hS'
  set Φ : DistC × E' → ℝ := A.indicator (fun _ => (1 : ℝ)) with hΦ
  have hΦm : Measurable Φ := measurable_const.indicator hAm
  have hΦb : ∀ q, |Φ q| ≤ 1 := by
    intro q; by_cases hq : q ∈ A <;> simp [hΦ, hq]
  refine ⟨fun t => ∫ x, Φ (x, t) ∂(P.map hz), ?_, ?_⟩
  · exact (hΦm.stronglyMeasurable.integral_prod_left' (μ := P.map hz)).measurable
  intro 𝒦 h𝒦 hind τ' hτ' hττ'
  have hfz := condExp_freeze (mΩ := mΩ) h𝒦 le_rfl hhz hind hτ' hΦm hΦb
  have e1 : {ω | restrictTo U (Y ω) ∈ S ∧ (hz ω, τ ω) ∈ R}.indicator (fun _ => (1 : ℝ)) =ᵐ[P]
      fun ω => Φ (hz ω, τ' ω) := by
    filter_upwards [hY, hττ'] with ω hω hω'
    have hv : (fun φ : TestOn U => restrictTo U (Y ω) φ) =
        fun φ => pairVec U (hz ω) φ + ξ (τ ω) φ := by
      funext φ
      exact hω _ (tsupport_monoCLM_top U φ)
    by_cases hm : restrictTo U (Y ω) ∈ S ∧ (hz ω, τ ω) ∈ R
    · have : (hz ω, τ ω) ∈ A := by
        refine ⟨?_, hm.2⟩
        rw [← hv]; exact (hSS' _).1 hm.1
      simp only [Set.indicator_of_mem (show ω ∈ {ω | restrictTo U (Y ω) ∈ S ∧ (hz ω, τ ω) ∈ R} from hm),
        hΦ, ← hω', Set.indicator_of_mem this]
    · have : (hz ω, τ ω) ∉ A := by
        intro hq
        apply hm
        refine ⟨?_, hq.2⟩
        rw [hSS', hv]; exact hq.1
      simp only [Set.indicator_of_notMem (show ω ∉ {ω | restrictTo U (Y ω) ∈ S ∧ (hz ω, τ ω) ∈ R} from hm),
        hΦ, ← hω', Set.indicator_of_notMem this]
  refine (condExp_congr_ae e1).trans (hfz.trans ?_)
  filter_upwards [hττ'] with ω hω
  rw [hω]

end Trace

end LQGBallBdyDim
