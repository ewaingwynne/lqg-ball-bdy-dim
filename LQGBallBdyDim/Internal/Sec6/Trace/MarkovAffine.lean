import LQGBallBdyDim.Infrastructure.GFF.WholePlaneMarkov
import LQGMetric.Papers.DFGPS.MarkovNorm

/-!
# Transport of a Markov decomposition along `u ↦ r u + z`

Gwynne, arXiv:1909.08588, Lemma A.1 (`source/paper.txt` L3866-L3882) and §4.1.1.  If `h = 𝔥 + h̊` is a Markov
decomposition on `V` (`IsMarkovDecomp`), then `g = h(r·+z) = 𝔥(r·+z) + h̊(r·+z)` is a Markov decomposition on
`V' = {y | r y + z ∈ V}` (`IsMarkovDecomp.affineComp`).  This is the converse direction of the transport of
`DFGPS.markov_normAt` (which pulls a decomposition of the rescaled field back to `V`); the same base lemmas
are used: `GM.restrictTo_apply_eq_scale`, `DFGPS.fieldSigmaClosed_le_affineComp`,
`DFGPS.fieldSigmaClosed_affineComp_le`, `IsZeroBoundaryGFF.affine`, `harmonicOnNhd_comp_holo`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric TopologicalSpace
open LQGMetric LQGMetric.DFGPS GFFInv LQGMetric.Blueprint

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC} {V V' : Opens ℂ}
  {r : ℝ} {z : ℂ}

theorem affOpens_eq_of_mem (hr : 0 < r) (hUV : ∀ y : ℂ, y ∈ V' ↔ r • y + z ∈ V) :
    affOpens r z V' = V := by
  ext x
  show affMap r z x ∈ (V' : Set ℂ) ↔ x ∈ (V : Set ℂ)
  have : r • affMap r z x + z = x := by
    rw [affMap, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, neg_add_cancel_right]
  have h1 := hUV (affMap r z x)
  rw [this] at h1
  exact h1

theorem hUV_inv (hr : 0 < r) (hUV : ∀ y : ℂ, y ∈ V' ↔ r • y + z ∈ V) :
    ∀ y : ℂ, y ∈ V ↔ r⁻¹ • y + -(r⁻¹ • z) ∈ V' := by
  intro y
  rw [hUV]
  have : r • (r⁻¹ • y + -(r⁻¹ • z)) + z = y := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_neg, smul_smul,
      mul_inv_cancel₀ hr.ne', one_smul, neg_add_cancel_right]
  rw [this]

/-- the restriction of the transported field to `V'` as the `distAffine` of the restriction to
`rV' + z` -/
theorem restrictTo_affineComp_eq_distAffine (hr : 0 < r) (V' : Opens ℂ) (k : DistC) :
    restrictTo V' (affineComp r z k) =
      distAffine r z hr.ne' (U := V') (restrictTo (affOpens r z V') k) := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [distAffine_apply]
  show affineComp r z k (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V') (Ω₂ := ⊤) φ) = _
  rw [GFFInv.affineComp_apply]
  congr 1
  show k _ = k _
  congr 1
  ext x
  rw [testAffinePull_apply _ _ hr.ne']
  simp only [TestFunction.monoCLM_apply, le_refl, le_top, and_self, ite_true]
  erw [TestFunction.monoCLM_apply]
  simp only [le_refl, le_top, and_self, ite_true]
  show φ _ = φ (affMap r z x)
  congr 1
  simp [affMap, div_eq_inv_mul, sub_eq_add_neg, Complex.real_smul]
  ring

/-- the transported field restricted to `V' = {y | r y + z ∈ V}` is represented by `g'(r·+z)` if `k|_V` is
represented by `g'` -/
theorem restrictTo_affineComp_eq_integral (hr : 0 < r) {V : Opens ℂ} {k : DistC} {g' : ℂ → ℝ}
    (hg'p : ∀ φ : TestOn V, restrictTo V k φ = ∫ x, g' x * φ x)
    (φ : TestOn (preOpens r z V)) :
    restrictTo (preOpens r z V) (LQGMetric.affineComp r z k) φ =
      ∫ x, (g' ∘ fun y => r • y + z) x * φ x := by
  have hUV : ∀ y : ℂ, y ∈ preOpens r z V ↔ r • y + z ∈ V := mem_preOpens hr.ne' V
  have hr' : (0 : ℝ) < r⁻¹ := inv_pos.2 hr
  have hUV' := hUV_inv hr hUV
  have e1 := affInvC_affineComp (r := r) (z := z) hr.ne' k
  unfold affInvC at e1
  rw [GM.restrictTo_apply_eq_scale hr' hUV', e1, hg'p]
  conv_lhs => rw [GFFInv.integral_eq_smul_add _ hr z]
  have hint : ∀ v : ℂ, g' (r • v + z) * (GM.testScalePush hr'.ne' hUV' φ) (r • v + z) =
      (g' ∘ fun y => r • y + z) v * φ v := by
    intro v
    rw [GM.testScalePush_apply]
    have : r⁻¹ • (r • v + z) + -(r⁻¹ • z) = v := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, add_neg_cancel_right]
    simp only [this, Function.comp_apply]
  simp_rw [hint]
  have : r⁻¹ ^ 2 * (r ^ 2 * ∫ v, (g' ∘ fun y => r • y + z) v * φ v) =
      ∫ v, (g' ∘ fun y => r • y + z) v * φ v := by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne']; simp
  exact this

/-- zero-boundary GFFs are transported along `u ↦ r u + z` -/
theorem isZeroBoundaryGFF_affineComp (hr : 0 < r) (V' : Opens ℂ) {hz : Ω → DistC}
    (hzb : IsZeroBoundaryGFF (affOpens r z V') (fun ω => restrictTo (affOpens r z V') (hz ω)) P) :
    IsZeroBoundaryGFF V' (fun ω => restrictTo V' (affineComp r z (hz ω))) P := by
  have := IsZeroBoundaryGFF.affine hr.ne' hzb
  convert this using 2 with ω
  exact restrictTo_affineComp_eq_distAffine hr V' (hz ω)

/-- **A Markov decomposition on `V` of `h` gives one on `V' = {y | r y + z ∈ V}` of `h(r·+z)`.** -/
theorem IsMarkovDecomp.affineComp (H : IsMarkovDecomp P h V hhar hz) (hr : 0 < r) (z : ℂ) :
    IsMarkovDecomp P (fun ω => LQGMetric.affineComp r z (h ω)) (preOpens r z V)
      (fun ω => LQGMetric.affineComp r z (hhar ω)) (fun ω => LQGMetric.affineComp r z (hz ω)) := by
  have hmA : Measurable (LQGMetric.affineComp r z) := measurable_affineComp _ _
  have hUV : ∀ y : ℂ, y ∈ preOpens r z V ↔ r • y + z ∈ V := mem_preOpens hr.ne' V
  have hV : affOpens r z (preOpens r z V) = V := affOpens_eq_of_mem hr hUV
  refine ⟨fun ω => ?_, ?_, ?_, ?_, ?_, fun ω => ?_, ?_⟩
  · show LQGMetric.affineComp r z (h ω) = LQGMetric.affineComp r z (hhar ω) + LQGMetric.affineComp r z (hz ω)
    rw [H.1 ω, GM.affineComp_add]
  · filter_upwards [H.2.1] with ω hω
    obtain ⟨g', hg'h, hg'p⟩ := hω
    refine ⟨g' ∘ fun y => r • y + z, ?_, fun φ => ?_⟩
    · refine harmonicOnNhd_comp_holo V.isOpen (preOpens r z V).isOpen hg'h ?_ fun x hx => ?_
      · have : (fun y : ℂ => r • y + z) = fun y : ℂ => (r : ℂ) * y + z := by
          funext y; simp [Complex.real_smul]
        rw [this]; fun_prop
      · exact (hUV x).1 hx
    · exact restrictTo_affineComp_eq_integral hr hg'p φ
  · obtain ⟨G, hGm, hG⟩ := H.determined
    refine ⟨fun ω => LQGMetric.affineComp r z (G ω),
      hmA.comp (hGm.mono (fieldSigmaClosed_le_affineComp hr V h) le_rfl), ?_⟩
    filter_upwards [hG] with ω hω
    simp only [hω]
  · exact H.indepFun.comp hmA hmA
  · exact isZeroBoundaryGFF_affineComp hr _ (by rw [hV]; exact H.zeroBoundary)
  · refine DFunLike.ext _ _ fun φ => ?_
    have hUV2 : ∀ y : ℂ, y ∈ toOpens (closure ((preOpens r z V : Opens ℂ) : Set ℂ))ᶜ
          isClosed_closure.isOpen_compl ↔
        r • y + z ∈ toOpens (closure (V : Set ℂ))ᶜ isClosed_closure.isOpen_compl := by
      intro y
      let T : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight z)
      have hT : ((preOpens r z V : Opens ℂ) : Set ℂ) = T ⁻¹' (V : Set ℂ) := by
        ext y; exact hUV y
      show y ∈ (closure ((preOpens r z V : Opens ℂ) : Set ℂ))ᶜ ↔ T y ∈ (closure (V : Set ℂ))ᶜ
      rw [hT, ← T.preimage_closure]; rfl
    have hr' : (0 : ℝ) < r⁻¹ := inv_pos.2 hr
    have hUV2' := hUV_inv hr hUV2
    have e1 := affInvC_affineComp (r := r) (z := z) hr.ne' (hz ω)
    unfold affInvC at e1
    rw [GM.restrictTo_apply_eq_scale hr' hUV2', e1, H.2.2.2.2.2.1 ω]
    simp
  · refine indep_of_indep_of_le_right (indep_of_indep_of_le_left H.indep_outside ?_) ?_
    · rw [show (fun ω => LQGMetric.affineComp r z (hz ω)) = LQGMetric.affineComp r z ∘ hz from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hmA.comap_le
    · exact fieldSigmaClosed_affineComp_le hr V h

end LQGBallBdyDim
