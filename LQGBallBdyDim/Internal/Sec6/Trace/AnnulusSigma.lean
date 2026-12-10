import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusIdent
import LQGBallBdyDim.Internal.Sec6.Sec64.Defs
import LQGBallBdyDim.Internal.Sec4.Modes.CircleLocal

/-!
# σ-algebras of the trace, inside the σ-algebra of the field outside the annulus

Gwynne, arXiv:1909.08588, Lemma 4.5 (`source/paper.txt` L1480-L1600).  For `X = centerAt e z` and
`V = A_{a,b}(z)` write `𝒢 = σ(X|_{ℂ ∖ V}) = fieldSigmaClosed X Vᶜ`.  The circle traces of `X` on circles
contained in `ℂ ∖ V` and the restrictions of `X` to open sets contained in `ℂ ∖ V` are `𝒢`-measurable
(`measurable_circTrace_closed`, `measurable_pair_closed`).  The modes of index `≥ 1` on `∂B_r(z)` of a field
are a.s. equal to a function measurable w.r.t. the field on a closed annulus around `∂B_r(z)`
(`exists_ae_measurable_nzModes`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (fieldSigma fieldSigmaClosed nbhdO annulus)

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type}

theorem measurable_closed_of {α : Type*} [MeasurableSpace α] (h : Ω → DistC) (K : Set ℂ) {F : Ω → α}
    (hF : ∀ ε : ℝ, 0 < ε → Measurable[fieldSigma h (nbhdO ε K)] F) :
    Measurable[fieldSigmaClosed h K] F := by
  rw [measurable_iff_comap_le]
  unfold fieldSigmaClosed
  exact le_iInf₂ fun ε hε => (hF ε hε).comap_le

theorem measurable_pair_closed [MeasurableSpace Ω] (h : Ω → DistC) {K : Set ℂ} (ψ : TestC) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ K) :
    Measurable[fieldSigmaClosed h K] fun ω => h ω ψ :=
  measurable_closed_of h K fun _ hε =>
    GM.measurable_pair_fieldSigma h ψ (hψ.trans (Metric.self_subset_thickening hε K))

theorem measurable_circlePair_closed [MeasurableSpace Ω] (h : Ω → DistC) {K : Set ℂ} (z : ℂ) (r : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) (hr : sphere z |r| ⊆ K) :
    Measurable[fieldSigmaClosed h K] fun ω => circlePair (h ω) z r w :=
  measurable_closed_of h K fun ε hε =>
    (measurable_circlePair_fieldSigma h z r hw hε).mono
      (GM.fieldSigma_mono h (fun _ hx => Metric.thickening_subset_of_subset ε hr hx)) le_rfl

theorem measurable_circTrace_closed [MeasurableSpace Ω] (h : Ω → DistC) {K : Set ℂ} (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hs : sphere z r ⊆ K) :
    Measurable[fieldSigmaClosed h K] fun ω => circTrace z r (h ω) := by
  let : MeasurableSpace Ω := fieldSigmaClosed h K
  have hs' : sphere z |r| ⊆ K := by rwa [abs_of_pos hr]
  have h1 : Measurable fun ω => circleAvg (h ω) r z := by
    have := measurable_circlePair_closed h z r (w := fun _ => 1) continuous_const hs'
    simpa [circlePair_one] using this
  have h2 : Measurable fun ω => fun k => cmode (h ω) z r k := by
    refine measurable_pi_iff.2 fun k => ?_
    exact (measurable_circlePair_closed h z r (w := fun θ => Real.cos (k * θ)) (by fun_prop) hs').const_mul _
  have h3 : Measurable fun ω => fun k => smode (h ω) z r k := by
    refine measurable_pi_iff.2 fun k => ?_
    exact (measurable_circlePair_closed h z r (w := fun θ => Real.sin (k * θ)) (by fun_prop) hs').const_mul _
  exact (h1.prodMk h2).prodMk h3

theorem measurable_restrictTo_closed [MeasurableSpace Ω] (h : Ω → DistC) {K : Set ℂ} (W : Opens ℂ) (hW : (W : Set ℂ) ⊆ K) :
    Measurable[fieldSigmaClosed h K] fun ω => restrictTo W (h ω) := by
  let : MeasurableSpace Ω := fieldSigmaClosed h K
  refine measurable_distOn_iff.2 fun φ => ?_
  exact measurable_pair_closed h _ ((tsupport_monoCLM_top W φ).trans hW)

theorem measurable_centerAt_restrict_closed [MeasurableSpace Ω] (h : Ω → DistC) {K : Set ℂ} (W : Opens ℂ)
    (hW : (W : Set ℂ) ⊆ K) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hs : sphere z ρ ⊆ K) :
    Measurable[fieldSigmaClosed h K] fun ω => restrictTo W (centerAt ρ z (h ω)) := by
  let : MeasurableSpace Ω := fieldSigmaClosed h K
  refine measurable_distOn_iff.2 fun φ => ?_
  have hc : Measurable fun ω => circleAvg (h ω) ρ z := by
    have := measurable_circlePair_closed h (K := K) z ρ (w := fun _ => 1) continuous_const (by rwa [abs_of_pos hρ])
    simpa [circlePair_one] using this
  have hp := measurable_pair_closed h _ ((tsupport_monoCLM_top W φ).trans hW)
  show Measurable fun ω => centerAt ρ z (h ω) (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := W) (Ω₂ := ⊤) φ)
  simp_rw [centerAt_apply]
  exact hp.add (hc.neg.mul_const _)

theorem sphere_subset_compl_annulus' (z : ℂ) {a b r : ℝ} (h : r ≤ a ∨ b ≤ r) :
    sphere z r ⊆ ((annulus z a b : Opens ℂ) : Set ℂ)ᶜ := by
  intro u hu hu'
  obtain ⟨h1, h2⟩ : a < ‖u - z‖ ∧ ‖u - z‖ < b := hu'
  rw [mem_sphere_iff_norm] at hu
  rcases h with h | h <;> linarith

theorem annulus_subset_compl_annulus {z : ℂ} {a b c d : ℝ} (h : b ≤ c) :
    ((annulus z c d : Opens ℂ) : Set ℂ) ⊆ ((annulus z a b : Opens ℂ) : Set ℂ)ᶜ := by
  intro u hu hu'
  obtain ⟨h1, h2⟩ : c < ‖u - z‖ ∧ ‖u - z‖ < d := hu
  obtain ⟨h3, h4⟩ : a < ‖u - z‖ ∧ ‖u - z‖ < b := hu'
  linarith

theorem nzModes_centerAt (e : ℝ) (z : ℂ) (f : DistC) (z' : ℂ) (r : ℝ) :
    nzModes z' r (centerAt e z f) = nzModes z' r f := by
  unfold nzModes
  refine Prod.ext ?_ ?_ <;> funext k <;> by_cases hk : k = 0
  · simp [hk]
  · simp [hk, cmode_centerAt e z f z' r (Nat.one_le_iff_ne_zero.2 hk)]
  · simp [hk]
  · simp [hk, smode_centerAt e z f z' r (Nat.one_le_iff_ne_zero.2 hk)]

/-- the modes of index `≥ 1` on a circle in the closed annulus are a.s. equal to a function measurable w.r.t. the
field on the open annulus -/
theorem exists_ae_measurable_nzModes [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → DistC}
    (hg : IsWholePlaneGFF g P) (z : ℂ) {a b r : ℝ} (ha : 0 < a) (hab : a < b) (hr : r ∈ Icc a b) :
    ∃ τ : Ω → (ℕ → ℝ) × (ℕ → ℝ), Measurable[fieldSigma g (annulus z a b)] τ ∧
      (fun ω => nzModes z r (g ω)) =ᵐ[P] τ := by
  classical
  have hF : ∀ (c : Bool) (k : ℕ), ∃ F : Ω → ℝ, 1 ≤ k →
      (Measurable[fieldSigma g (annulus z a b)] F ∧
        (fun ω => circlePair (g ω) z r (modeW c k)) =ᵐ[P] F) := by
    intro c k
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF1, hF2⟩ := exists_measurable_circlePair_closed hg z ha hab hr c hk
      exact ⟨F, fun _ => ⟨hF1, hF2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose F hF using hF
  refine ⟨fun ω => (fun k => if k = 0 then 0 else 2 * F true k ω,
    fun k => if k = 0 then 0 else 2 * F false k ω), ?_, ?_⟩
  · let : MeasurableSpace Ω := fieldSigma g (annulus z a b)
    refine Measurable.prodMk (measurable_pi_iff.2 fun k => ?_) (measurable_pi_iff.2 fun k => ?_)
    · by_cases hk : k = 0
      · simp only [hk, ite_true]; exact measurable_const
      · simp only [hk, ite_false]
        exact ((hF true k (Nat.one_le_iff_ne_zero.2 hk)).1).const_mul _
    · by_cases hk : k = 0
      · simp only [hk, ite_true]; exact measurable_const
      · simp only [hk, ite_false]
        exact ((hF false k (Nat.one_le_iff_ne_zero.2 hk)).1).const_mul _
  · have hae : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ c : Bool, 1 ≤ k → circlePair (g ω) z r (modeW c k) = F c k ω := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro c
      by_cases hk : 1 ≤ k
      · filter_upwards [(hF c k hk).2] with ω hω _; exact hω
      · exact Eventually.of_forall fun ω h => absurd h hk
    filter_upwards [hae] with ω hω
    unfold nzModes
    refine Prod.ext ?_ ?_ <;> funext k <;> by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false, circlePair_cos_eq, hω k true (Nat.one_le_iff_ne_zero.2 hk)]
    · simp [hk]
    · simp only [hk, ite_false, circlePair_sin_eq, hω k false (Nat.one_le_iff_ne_zero.2 hk)]

/-- independence of the zero-boundary part from a variable a.e. equal to a function of the outside field -/
theorem indep_comap_of_ae [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X hhar hz : Ω → DistC}
    {V : Opens ℂ} (H : IsMarkovDecomp P X V hhar hz) {β : Type*} [mβ : MeasurableSpace β]
    {Ψ Ψ' : Ω → β} (hΨ' : Measurable[fieldSigmaClosed X (V : Set ℂ)ᶜ] Ψ') (hae : Ψ =ᵐ[P] Ψ') :
    Indep (MeasurableSpace.comap hz inferInstance) (MeasurableSpace.comap Ψ mβ) P := by
  have h1 : Indep (MeasurableSpace.comap hz inferInstance) (MeasurableSpace.comap Ψ' mβ) P :=
    indep_of_indep_of_le_right H.indep_outside hΨ'.comap_le
  have h2 : IndepFun hz Ψ' P := (IndepFun_iff_Indep hz Ψ' P).2 h1
  exact (IndepFun_iff_Indep hz Ψ P).1 (h2.congr (Filter.EventuallyEq.refl _ _) hae.symm)

end Trace

end LQGBallBdyDim
