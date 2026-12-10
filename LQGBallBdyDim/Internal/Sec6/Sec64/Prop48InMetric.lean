import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48InBase
import LQGBallBdyDim.Internal.Sec4.Lemma43Metric

/-!
# Proposition 4.8: locality of conditions 3, 4, 5 on `A_{ε_j,6ε_j}(z)`

Same arguments as `Lemma43Metric`/`Lemma43Circle` with `V = A_{ε_j,6ε_j}(z)` and the centring at `6ε_j`
(`inSig`), see `Prop48InBase`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.DFGPS.L32M
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

theorem sphere_sub_inV {z : ℂ} {j : ℕ} {r : ℝ} (h1 : epsJ j < r) (h2 : r < 6 * epsJ j) :
    sphere z r ⊆ (inV z j : Set ℂ) := fun w hw => by
  have := mem_sphere_iff_norm.1 hw
  show epsJ j < ‖w - z‖ ∧ ‖w - z‖ < 6 * epsJ j
  rw [this]; exact ⟨h1, h2⟩

theorem inV_hsub {z : ℂ} {j : ℕ} {ρ₁ ρ₂ : ℝ} (h1 : epsJ j < ρ₁) (h2 : ρ₂ < 6 * epsJ j) :
    ∀ w : ℂ, ρ₁ ≤ ‖w - z‖ → ‖w - z‖ ≤ ρ₂ → w ∈ (inV z j : Set ℂ) := fun w a b =>
  show epsJ j < ‖w - z‖ ∧ ‖w - z‖ < 6 * epsJ j from ⟨by linarith, by linarith⟩

theorem tsupport_cmTest_phiZJ_subset_in (z : ℂ) (j : ℕ) :
    tsupport (cmTest (phiZJ z j) : ℂ → ℝ) ⊆ (inV z j : Set ℂ) := by
  intro u hu
  have h1 := (GM.tsupport_cmTest_subset_m2m4 _ hu)
  obtain ⟨h2, h3⟩ := tsupport_phiZJ_subset z j h1
  have := epsJ_pos j
  show epsJ j < ‖u - z‖ ∧ ‖u - z‖ < 6 * epsJ j
  constructor <;> linarith

variable (p : EvPar)

theorem aeEventIn_cond5_in {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} (z : ℂ)
    (j : ℕ) : AEEventIn P (inSig h z j) (h ⁻¹' cond5 p z j) := by
  set V := inV z j with hV
  let φV : TestOn V := ⟨cmTest (phiZJ z j), (cmTest (phiZJ z j)).contDiff,
    (cmTest (phiZJ z j)).hasCompactSupport, tsupport_cmTest_phiZJ_subset_in z j⟩
  have e : cond5 p z j = {f | |(restrictTo V (centerAt (6 * epsJ j) z f)) φV| ≤ p.kA j} := by
    ext f
    have : (restrictTo V (centerAt (6 * epsJ j) z f)) φV =
        GM.dirInner (centerAt (6 * epsJ j) z f) (phiZJ z j) := by
      show (centerAt (6 * epsJ j) z f) (TestFunction.monoCLM ℝ φV) = _
      unfold GM.dirInner; congr 1
      ext x; simp [TestFunction.monoCLM_apply, φV]
    simp only [cond5, mem_ofPred_eq, this, dirInner_centerAt]
  have hm : Measurable[inSig h z j] fun ω => (restrictTo V (centerAt (6 * epsJ j) z (h ω))) φV :=
    (measurable_distOn_apply φV).comp (comap_measurable _)
  refine ⟨_, ?_, Filter.EventuallyEq.rfl⟩
  rw [e]
  exact (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const :
    MeasurableSet[inSig h z j] {ω | |(restrictTo V (centerAt (6 * epsJ j) z (h ω))) φV| ≤ p.kA j})

theorem aeEventIn_cond4_in (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ)
    (j : ℕ) :
    AEEventIn P (inSig h z j) (h ⁻¹' cond4 p z j) := by
  have hε := epsJ_pos j
  have hε'0 : 0 < 6 * epsJ j := by linarith
  set ε' := 6 * epsJ j with hε'
  set ht : Ω → DistC := fun ω => centerAt ε' z (h ω) with hht
  have hX : IsWholePlaneGFF ht P := isWholePlaneGFF_centerAt hh z ε'
  have hgp := GM.Tight.isGFFPlusCont_of_wp hX
  set V := inV z j with hV
  obtain ⟨Φ, hΦ, hΦae⟩ := hD.locality P ht hgp V
  obtain ⟨b, hbS, hbD⟩ := exists_denseSeq (S := sphere z (2 * epsJ j))
    (NormedSpace.sphere_nonempty.2 (by linarith))
  obtain ⟨c, hcS, hcD⟩ := exists_denseSeq (S := sphere z (3 * epsJ j))
    (NormedSpace.sphere_nonempty.2 (by linarith))
  obtain ⟨F, hF, hFae⟩ := measurable_centred_circleAvg_in hh z j
    (show epsJ j ∈ Icc (epsJ j) (6 * epsJ j) from ⟨le_rfl, (epsJ_lt_six j).le⟩)
  have hF' : Measurable[fieldSigma ht V] F := hF
  let R : Ω → (ℕ × ℕ → ℝ≥0∞) × ℝ := fun ω => (fun q => Φ (restrictTo V (ht ω)) (b q.1) (c q.2), F ω)
  have hR : Measurable[fieldSigma ht V] R := by
    have hG : Measurable fun x : DistOn V => fun q : ℕ × ℕ => Φ x (b q.1) (c q.2) :=
      measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hΦ)
    exact (hG.comp (Measurable.of_comap_le le_rfl)).prodMk hF'
  set S : Set ((ℕ × ℕ → ℝ≥0∞) × ℝ) := {x | ENNReal.ofReal (p.A⁻¹ * epsJ j ^ (xiGamma p.γ * Q p.γ) *
      Real.exp (xiGamma p.γ * x.2)) ≤ ⨅ q, x.1 q}
  have hS : MeasurableSet S := measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.measurable_exp.comp (measurable_snd.const_mul _))))
    (Measurable.iInf fun q => (measurable_pi_apply q).comp measurable_fst)
  refine ⟨R ⁻¹' S, ?_, ?_⟩
  · exact hR hS
  · filter_upwards [hΦae, hD.length P ht hgp, ae_scale_centerAt hh hD z ε', hFae] with ω h1 hl hsc hFω
    have he := Real.exp_pos (xiGamma p.γ * (-circleAvg (h ω) ε' z))
    have hsd := setDist_eq_iInf_dense (p.D (ht ω)) hl V.isOpen (z := z) (ρ₁ := 2 * epsJ j)
      (ρ₂ := 3 * epsJ j) (by linarith) (inV_hsub (by linarith) (by linarith)) hbS hcS hbD hcD
    have hRe : ∀ q : ℕ × ℕ, Φ (restrictTo V (ht ω)) (b q.1) (c q.2) =
        (p.D (ht ω)).internal V (b q.1) (c q.2) := fun q =>
      (h1 _ (sphere_sub_inV (by linarith) (by linarith) (hbS _)) _
        (sphere_sub_inV (by linarith) (by linarith) (hcS _))).symm
    have hprod : Real.exp (xiGamma p.γ * (-circleAvg (h ω) ε' z)) *
        (p.A⁻¹ * epsJ j ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg (h ω) (epsJ j) z)) =
        p.A⁻¹ * epsJ j ^ (xiGamma p.γ * Q p.γ) *
          Real.exp (xiGamma p.γ * (circleAvg (h ω) (epsJ j) z - circleAvg (h ω) ε' z)) := by
      have : Real.exp (xiGamma p.γ * (-circleAvg (h ω) ε' z)) *
          Real.exp (xiGamma p.γ * circleAvg (h ω) (epsJ j) z) =
          Real.exp (xiGamma p.γ * (circleAvg (h ω) (epsJ j) z - circleAvg (h ω) ε' z)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = p.A⁻¹ * epsJ j ^ (xiGamma p.γ * Q p.γ) * (Real.exp (xiGamma p.γ * (-circleAvg (h ω) ε' z)) *
            Real.exp (xiGamma p.γ * circleAvg (h ω) (epsJ j) z)) := by ring
        _ = _ := by rw [this]
    have key := ofReal_le_setDist_iff_of_scale (Dh := p.D (h ω)) (Dg := p.D (ht ω)) he hsc
      (sphere z (2 * epsJ j)) (sphere z (3 * epsJ j)) (p.A⁻¹ * epsJ j ^ (xiGamma p.γ * Q p.γ) *
        Real.exp (xiGamma p.γ * circleAvg (h ω) (epsJ j) z))
    rw [hprod] at key
    refine propext ?_
    have hRe' : (⨅ q : ℕ × ℕ, (R ω).1 q) =
        ⨅ q : ℕ × ℕ, (p.D (ht ω)).internal V (b q.1) (c q.2) := iInf_congr hRe
    show ENNReal.ofReal _ ≤ Blueprint.setDist (p.D (h ω)) _ _ ↔
      ENNReal.ofReal (_ * Real.exp (xiGamma p.γ * (R ω).2)) ≤ ⨅ q, (R ω).1 q
    rw [hRe', ← hsd]
    show _ ↔ ENNReal.ofReal (_ * Real.exp (xiGamma p.γ * F ω)) ≤ _
    rw [← hFω]
    exact key.symm


theorem aeEventIn_cond3_in (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ)
    (j : ℕ) :
    AEEventIn P (inSig h z j) (h ⁻¹' cond3 p z j) := by
  have hε := epsJ_pos j
  have hε'0 : 0 < 6 * epsJ j := by linarith
  set ε' := 6 * epsJ j with hε'
  set ht : Ω → DistC := fun ω => centerAt ε' z (h ω) with hht
  have hX : IsWholePlaneGFF ht P := isWholePlaneGFF_centerAt hh z ε'
  have hgp := GM.Tight.isGFFPlusCont_of_wp hX
  set V := inV z j with hV
  set W : TopologicalSpace.Opens ℂ := annulus z (5 * epsJ j) (6 * epsJ j) with hW
  have hWV : W ≤ V := fun w hw => by
    have h1 : 5 * epsJ j < ‖w - z‖ := hw.1
    have h2 : ‖w - z‖ < 6 * epsJ j := hw.2
    show epsJ j < ‖w - z‖ ∧ ‖w - z‖ < 6 * epsJ j
    constructor <;> linarith
  obtain ⟨ΦV, hΦV, hΦVae⟩ := hD.locality P ht hgp V
  obtain ⟨ΦW, hΦW, hΦWae⟩ := hD.locality P ht hgp W
  obtain ⟨a3, ha3S, ha3D⟩ := exists_denseSeq (S := sphere z (11 * epsJ j / 2))
    (NormedSpace.sphere_nonempty.2 (by linarith))
  obtain ⟨a4, ha4S, ha4D⟩ := exists_denseSeq (S := sphere z (4 * epsJ j))
    (NormedSpace.sphere_nonempty.2 (by linarith))
  obtain ⟨a5, ha5S, ha5D⟩ := exists_denseSeq (S := sphere z (5 * epsJ j))
    (NormedSpace.sphere_nonempty.2 (by linarith))
  let R : Ω → (ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞) := fun ω =>
    (fun q => ΦW (restrictTo W (ht ω)) (a3 q.1) (a3 q.2),
      fun q => ΦV (restrictTo V (ht ω)) (a4 q.1) (a5 q.2))
  have hR : Measurable[fieldSigma ht V] R := by
    have hG1 : Measurable fun x : DistOn W => fun q : ℕ × ℕ => ΦW x (a3 q.1) (a3 q.2) :=
      measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hΦW)
    have hG2 : Measurable fun x : DistOn V => fun q : ℕ × ℕ => ΦV x (a4 q.1) (a5 q.2) :=
      measurable_pi_iff.2 fun q => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hΦV)
    exact ((hG1.comp (Measurable.of_comap_le le_rfl)).mono (GM.fieldSigma_mono ht hWV) le_rfl).prodMk
      (hG2.comp (Measurable.of_comap_le le_rfl))
  set S : Set ((ℕ × ℕ → ℝ≥0∞) × (ℕ × ℕ → ℝ≥0∞)) :=
    {x | ⨆ q, x.1 q ≤ ENNReal.ofReal (1 / 100) * ⨅ q, x.2 q}
  have hS : MeasurableSet S := measurableSet_le
    (Measurable.iSup fun q => (measurable_pi_apply q).comp measurable_fst)
    (measurable_const.mul (Measurable.iInf fun q => (measurable_pi_apply q).comp measurable_snd))
  refine ⟨R ⁻¹' S, ?_, ?_⟩
  · exact hR hS
  · filter_upwards [hΦVae, hΦWae, hD.length P ht hgp, ae_scale_centerAt hh hD z ε'] with ω h1 h2 hl hsc
    have he := Real.exp_pos (xiGamma p.γ * (-circleAvg (h ω) ε' z))
    have hsphW : sphere z (11 * epsJ j / 2) ⊆ (W : Set ℂ) := fun w hw => by
      have := mem_sphere_iff_norm.1 hw
      show 5 * epsJ j < ‖w - z‖ ∧ ‖w - z‖ < 6 * epsJ j
      rw [this]; constructor <;> linarith
    have hdiam := internalDiam_eq_iSup (p.D (ht ω)) hl W.isOpen hsphW ha3S ha3D
    have hsd := setDist_eq_iInf_dense (p.D (ht ω)) hl V.isOpen (z := z) (ρ₁ := 4 * epsJ j)
      (ρ₂ := 5 * epsJ j) (by linarith) (inV_hsub (by linarith) (by linarith)) ha4S ha5S ha4D ha5D
    have hR1 : ∀ q : ℕ × ℕ, ΦW (restrictTo W (ht ω)) (a3 q.1) (a3 q.2) =
        (p.D (ht ω)).internal W (a3 q.1) (a3 q.2) := fun q =>
      (h2 _ (hsphW (ha3S _)) _ (hsphW (ha3S _))).symm
    have hR2 : ∀ q : ℕ × ℕ, ΦV (restrictTo V (ht ω)) (a4 q.1) (a5 q.2) =
        (p.D (ht ω)).internal V (a4 q.1) (a5 q.2) := fun q =>
      (h1 _ (sphere_sub_inV (by linarith) (by linarith) (ha4S _)) _
        (sphere_sub_inV (by linarith) (by linarith) (ha5S _))).symm
    have key := diam_le_setDist_iff_of_scale (Dh := p.D (h ω)) (Dg := p.D (ht ω)) he hsc
      (sphere z (11 * epsJ j / 2)) (W : Set ℂ) (sphere z (4 * epsJ j)) (sphere z (5 * epsJ j))
      (ENNReal.ofReal (1 / 100))
    refine propext ?_
    show Blueprint.internalDiam (p.D (h ω)) _ _ ≤ _ * Blueprint.setDist (p.D (h ω)) _ _ ↔
      ⨆ q, (R ω).1 q ≤ ENNReal.ofReal (1 / 100) * ⨅ q, (R ω).2 q
    have e1 : (⨆ q : ℕ × ℕ, (R ω).1 q) = ⨆ q : ℕ × ℕ, (p.D (ht ω)).internal W (a3 q.1) (a3 q.2) :=
      iSup_congr hR1
    have e2 : (⨅ q : ℕ × ℕ, (R ω).2 q) = ⨅ q : ℕ × ℕ, (p.D (ht ω)).internal V (a4 q.1) (a5 q.2) :=
      iInf_congr hR2
    rw [e1, e2, ← hdiam, ← hsd]
    exact key.symm


end LQGBallBdyDim
