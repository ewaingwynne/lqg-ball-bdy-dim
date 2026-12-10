import LQGBallBdyDim.Internal.Sec6.Sec64.MarkovTower
import LQGBallBdyDim.Internal.Sec4.Sec42.Locality
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusSigma

/-!
# The σ-algebra of the centred field outside the annulus `A_{e/3,e}(z)`

Gwynne, arXiv:1909.08588, proof of Lemma 4.11 (`source/paper.txt` L1750-L1815), Lemma 4.5.

Let `X = h - h_e(z)` and `𝒥 = σ(X|_{ℂ∖A_{e/3,e}(z)}) = fieldSigmaClosed X (A_{e/3,e}(z))ᶜ`.  The zero-boundary part of the
Markov decomposition of `X` on the annulus is independent of `𝒥`.  Here we show that the events used in
(4.18)-(4.22) are a.s. events of `𝒥`:

* `fieldSigma_raw_le_aeCentred`: since `h_1(0) = 0` a.s., the raw field on an open set is, a.s., a function of the
  centred field on any larger open set containing `∂𝔻`;
* `aeEventIn_iInf`: an a.s. event of all `𝒢_ε` (`𝒢` monotone) is an a.s. event of `⨅_ε 𝒢_ε`;
* `aeEventIn_outSig_centred`: events of `σ(h|_{ℂ∖B_e(z)})` are a.s. events of `𝒥`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric LQGMetric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn fieldSigma fieldSigmaClosed annulus nbhdO ballO)

namespace LQGBallBdyDim

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem aeEventIn_iInf {𝒢 : ℝ → MeasurableSpace Ω} (hmono : ∀ ε ε' : ℝ, ε ≤ ε' → 𝒢 ε ≤ 𝒢 ε')
    {E : Set Ω} (hE : ∀ ε : ℝ, 0 < ε → AEEventIn P (𝒢 ε) E) :
    AEEventIn P (⨅ ε : ℝ, ⨅ _ : 0 < ε, 𝒢 ε) E := by
  have hk : ∀ k : ℕ, ∃ G : Set Ω, MeasurableSet[𝒢 (1 / ((k : ℝ) + 1))] G ∧ E =ᵐ[P] G := fun k =>
    hE _ (by positivity)
  choose G hG eG using hk
  refine ⟨⋂ N : ℕ, ⋃ k : ℕ, G (k + N), ?_, ?_⟩
  · rw [MeasurableSpace.measurableSet_iInf]
    intro ε
    rw [MeasurableSpace.measurableSet_iInf]
    intro hε
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hε
    have e : (⋂ N : ℕ, ⋃ k : ℕ, G (k + N)) = ⋂ N : ℕ, ⋃ k : ℕ, G (k + (N + k₀)) := by
      ext ω
      simp only [mem_iInter, mem_iUnion]
      constructor
      · intro h N
        obtain ⟨k, hk⟩ := h (N + k₀)
        exact ⟨k, hk⟩
      · intro h N
        obtain ⟨k, hk⟩ := h N
        exact ⟨k + k₀, by rw [show k + k₀ + N = k + (N + k₀) by ring]; exact hk⟩
    rw [e]
    refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k => ?_
    have hle : 𝒢 (1 / (((k + (N + k₀) : ℕ) : ℝ) + 1)) ≤ 𝒢 ε := by
      refine hmono _ _ ?_
      have h1 : (1 : ℝ) / (((k + (N + k₀) : ℕ) : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      exact h1.trans hk₀.le
    exact hle _ (hG _)
  · have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, (ω ∈ E ↔ ω ∈ G k) := ae_all_iff.2 fun k => Filter.eventuallyEqSet_iff.1 (eG k)
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hall] with ω hω
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro hE' N
      exact ⟨0, (hω _).1 hE'⟩
    · intro h
      obtain ⟨k, hk⟩ := h 0
      exact (hω _).2 hk

theorem measurable_circleAvg_of_sphere_open {Ω' : Type} (Y : Ω' → DistC) {V : TopologicalSpace.Opens ℂ} {r : ℝ}
    (w : ℂ) (hS : sphere w |r| ⊆ (V : Set ℂ)) :
    Measurable[fieldSigma Y V] fun ω => circleAvg (Y ω) r w := by
  obtain ⟨ε, hε, hεV⟩ := (isCompact_sphere w |r|).exists_thickening_subset_open V.isOpen hS
  exact (GM.measurable_circleAvg_fieldSigma Y r w hε).mono
    (GM.fieldSigma_mono Y (V := nbhdO ε (sphere w |r|)) (W := V) hεV) le_rfl

/-- since `h_1(0) = 0` a.s., the raw field on `V₁` is a.s. a function of the centred field on `V₂ ⊇ V₁ ∪ ∂𝔻` -/
theorem fieldSigma_raw_le_aeCentred (hn : IsNormalizedWPGFF h P) (z : ℂ) (e : ℝ)
    {V₁ V₂ : TopologicalSpace.Opens ℂ} (h12 : V₁ ≤ V₂) (hunit : sphere (0 : ℂ) 1 ⊆ (V₂ : Set ℂ)) :
    fieldSigma h V₁ ≤ aeSigma P (fieldSigma (fun ω => centerAt e z (h ω)) V₂) := by
  have hFc : Measurable[fieldSigma (fun ω => centerAt e z (h ω)) V₂] fun ω =>
      circleAvg (centerAt e z (h ω)) 1 0 :=
    measurable_circleAvg_of_sphere_open (fun ω => centerAt e z (h ω)) 0
      (by rwa [abs_one])
  suffices hm : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e z (h ω)) V₂)]
      fun ω => restrictTo V₁ (h ω) from hm.comap_le
  refine (@measurable_distOn_iff V₁ Ω (aeSigma P (fieldSigma (fun ω => centerAt e z (h ω)) V₂)) _).2
    fun φ => ?_
  set φt : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V₁) (Ω₂ := ⊤) φ with hφt
  have hc : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e z (h ω)) V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e z (h ω)))) φ :=
    (measurable_aeSigma (g := fun ω => (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e z (h ω)))) φ)
      ((measurable_distOn_apply φ).comp ((GM.measurable_distRes V₁ V₂).comp
        (comap_measurable (fun ω => restrictTo V₂ (centerAt e z (h ω)))))) Filter.EventuallyEq.rfl)
  have hF : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e z (h ω)) V₂)] fun ω =>
      circleAvg (centerAt e z (h ω)) 1 0 :=
    measurable_aeSigma hFc Filter.EventuallyEq.rfl
  have hfin : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e z (h ω)) V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e z (h ω)))) φ +
        (-circleAvg (centerAt e z (h ω)) 1 0) * ∫ x, φt x :=
    hc.add (hF.neg.mul_const _)
  refine measurable_aeSigma_of_ae_eq hfin ?_
  filter_upwards [CircleAvg.ae_circleAvg_addConst hn.1 0 one_pos, hn.2] with ω h1 h2
  have e1 : restrictTo V₁ (h ω) φ = h ω φt := rfl
  have e2 : (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e z (h ω)))) φ = centerAt e z (h ω) φt := by
    rw [GM.distRes_restrictTo h12]; rfl
  have e3 : circleAvg (centerAt e z (h ω)) 1 0 = -circleAvg (h ω) e z := by
    show circleAvg (addConst (h ω) (-circleAvg (h ω) e z)) 1 0 = _
    rw [h1, h2, zero_add]
  rw [e1, e2, e3, centerAt_apply]
  ring

/-- re-centring: the field centred at `e` on `V₁` is a.s. a function of the field centred at `e'` on
`V₂ ⊇ V₁ ∪ ∂B_e(z)` -/
theorem fieldSigma_centred_le_aeCentred (hh : IsWholePlaneGFF h P) (z : ℂ) {e : ℝ} (he : 0 < e) (e' : ℝ)
    {V₁ V₂ : TopologicalSpace.Opens ℂ} (h12 : V₁ ≤ V₂) (hs : sphere z |e| ⊆ (V₂ : Set ℂ)) :
    fieldSigma (fun ω => centerAt e z (h ω)) V₁ ≤
      aeSigma P (fieldSigma (fun ω => centerAt e' z (h ω)) V₂) := by
  have hFc : Measurable[fieldSigma (fun ω => centerAt e' z (h ω)) V₂] fun ω =>
      circleAvg (centerAt e' z (h ω)) e z :=
    measurable_circleAvg_of_sphere_open (fun ω => centerAt e' z (h ω)) z hs
  suffices hm : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e' z (h ω)) V₂)]
      fun ω => restrictTo V₁ (centerAt e z (h ω)) from hm.comap_le
  refine (@measurable_distOn_iff V₁ Ω (aeSigma P (fieldSigma (fun ω => centerAt e' z (h ω)) V₂)) _).2
    fun φ => ?_
  set φt : TestC := TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V₁) (Ω₂ := ⊤) φ with hφt
  have hc : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e' z (h ω)) V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e' z (h ω)))) φ :=
    (measurable_aeSigma (g := fun ω => (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e' z (h ω)))) φ)
      ((measurable_distOn_apply φ).comp ((GM.measurable_distRes V₁ V₂).comp
        (comap_measurable (fun ω => restrictTo V₂ (centerAt e' z (h ω)))))) Filter.EventuallyEq.rfl)
  have hF : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e' z (h ω)) V₂)] fun ω =>
      circleAvg (centerAt e' z (h ω)) e z :=
    measurable_aeSigma hFc Filter.EventuallyEq.rfl
  have hfin : Measurable[aeSigma P (fieldSigma (fun ω => centerAt e' z (h ω)) V₂)] fun ω =>
      (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e' z (h ω)))) φ +
        (-circleAvg (centerAt e' z (h ω)) e z) * ∫ x, φt x :=
    hc.add (hF.neg.mul_const _)
  refine measurable_aeSigma_of_ae_eq hfin ?_
  filter_upwards [ae_circleAvg_centerAt hh z e' he] with ω h1
  have e1 : restrictTo V₁ (centerAt e z (h ω)) φ = centerAt e z (h ω) φt := rfl
  have e2 : (GM.distRes V₁ V₂ (restrictTo V₂ (centerAt e' z (h ω)))) φ = centerAt e' z (h ω) φt := by
    rw [GM.distRes_restrictTo h12]; rfl
  rw [e1, e2, h1, centerAt_apply, centerAt_apply]
  ring

theorem sphere_unit_subset_compl {z : ℂ} (hz : ‖z‖ < 1 / 3) {a b : ℝ} (hb : b ≤ 1 / 3) :
    sphere (0 : ℂ) 1 ⊆ ((annulus z a b : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ := by
  intro w hw hwA
  have h1 : ‖w‖ = 1 := by simpa using hw
  have h2 : ‖w - z‖ < b := hwA.2
  have h3 : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
  linarith

/-- an a.s. event of `σ(h|_{ℂ∖B_b(z)})` is an a.s. event of `σ((h - h_e(z))|_{ℂ∖A_{a,b}(z)})` -/
theorem aeEventIn_J_of_out (hn : IsNormalizedWPGFF h P) {z : ℂ} (hz : ‖z‖ < 1 / 3) {a b : ℝ}
    (hb : b ≤ 1 / 3) (e : ℝ) {E : Set Ω} (hE : AEEventIn P (Trace.outSig h z b) E) :
    AEEventIn P (fieldSigmaClosed (fun ω => centerAt e z (h ω))
      ((annulus z a b : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ) E := by
  set K : Set ℂ := ((annulus z a b : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ with hK
  have hKK : ((ballO z b : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ ⊆ K := by
    intro w hw hwA
    exact hw (show w ∈ Metric.ball z b from by
      have := hwA.2
      rw [mem_ball_iff_norm]; exact this)
  have hunit : sphere (0 : ℂ) 1 ⊆ K := sphere_unit_subset_compl hz hb
  unfold fieldSigmaClosed
  refine aeEventIn_iInf (𝒢 := fun ε => fieldSigma (fun ω => centerAt e z (h ω)) (nbhdO ε K))
    (fun ε ε' hεε' => GM.fieldSigma_mono _ (fun w hw => Metric.thickening_mono hεε' K hw)) ?_
  intro ε hε
  have hE' : AEEventIn P (fieldSigma h (nbhdO ε ((ballO z b : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ)) E := by
    unfold Trace.outSig fieldSigmaClosed at hE
    exact aeEventIn_mono (iInf₂_le ε hε) hE
  refine aeEventIn_of_le_aeSigma ?_ hE'
  refine fieldSigma_raw_le_aeCentred hn z e ?_ ?_
  · exact fun w hw => Metric.thickening_subset_of_subset ε hKK hw
  · exact fun w hw => Metric.self_subset_thickening hε K (hunit hw)

/-- an a.s. event of the field centred at `e₀` on a ball `B_c(z) ⊆ ℂ ∖ A_{a,b}(z)` is an a.s. event of
`σ((h - h_e(z))|_{ℂ∖A_{a,b}(z)})`, when `∂B_{e₀}(z) ⊆ ℂ ∖ A_{a,b}(z)` -/
theorem aeEventIn_J_of_ball (hh : IsWholePlaneGFF h P) (z : ℂ) {a b c e₀ : ℝ} (hc : c ≤ a) (he₀ : 0 < e₀)
    (hs : e₀ ≤ a ∨ b ≤ e₀) (e : ℝ) {E : Set Ω}
    (hE : AEEventIn P (fieldSigma (fun ω => centerAt e₀ z (h ω)) (ballO z c)) E) :
    AEEventIn P (fieldSigmaClosed (fun ω => centerAt e z (h ω))
      ((annulus z a b : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ) E := by
  set K : Set ℂ := ((annulus z a b : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ with hK
  have hball : ((ballO z c : TopologicalSpace.Opens ℂ) : Set ℂ) ⊆ K := by
    intro w hw hwA
    have h1 : ‖w - z‖ < c := by
      have : w ∈ Metric.ball z c := hw
      rwa [mem_ball_iff_norm] at this
    have h2 : a < ‖w - z‖ := hwA.1
    linarith
  have hsph : sphere z |e₀| ⊆ K := by
    rw [abs_of_pos he₀]; exact Trace.sphere_subset_compl_annulus' z hs
  unfold fieldSigmaClosed
  refine aeEventIn_iInf (𝒢 := fun ε => fieldSigma (fun ω => centerAt e z (h ω)) (nbhdO ε K))
    (fun ε ε' hεε' => GM.fieldSigma_mono _ (fun w hw => Metric.thickening_mono hεε' K hw)) ?_
  intro ε hε
  refine aeEventIn_of_le_aeSigma ?_ hE
  exact fieldSigma_centred_le_aeCentred hh z he₀ e
    (fun w hw => Metric.self_subset_thickening hε K (hball hw))
    (fun w hw => Metric.self_subset_thickening hε K (hsph hw))

end

end LQGBallBdyDim
