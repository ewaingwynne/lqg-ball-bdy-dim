import LQGBallBdyDim.Internal.Sec4.Lemma43Circle
import LQGMetric.Papers.DFGPS.L3_2Meas

/-!
# Lemma 4.3 (locality), metric part: conditions 3, 4, 6

Gwynne, arXiv:1909.08588, Lemma 4.3 (`source/paper.txt` L1441-L1457), conditions 3, 4, 6 of `E_{z,j}`.
Following the DFGPS Lemma 3.2 argument in the base (`DFGPS.aeEventIn_annEvent`): with `g = h - h_{ε_{j-1}}(z)`
(a whole-plane GFF), a.s. `D_g = e^{-ξ h_{ε_{j-1}}(z)} D_h` (`IsStrongLQGMetric.ae_dist_addConst`), the
three conditions are invariant under this rescaling (up to rewriting `h_ε(z)` as `g_ε(z) + h_{ε_{j-1}}(z)`),
and for `g` they are countable (in)equalities between internal distances `D_g(·,·;V)` at dense sequences
(`internalDiam_eq_iSup`, `setDist_eq_iInf_dense`), which the locality axiom expresses through
`g|_V`, `V = A_{ε_j,ε_{j-1}/3}(z)` (for condition 3 also through `g|_{A_{5ε_j,6ε_j}(z)}`).
The circle average `g_ε(z)` in condition 4 is handled by `exists_measurable_circleAvg_closed`.
Hypothesis: `p.D` is a strong LQG metric for `p.γ` (the only metric axioms used: length, locality, Weyl scaling).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)
open LQGMetric.DFGPS.L32M (exists_denseSeq internalDiam_eq_iSup setDist_eq_iInf_dense internalDiam_of_scale)

namespace LQGBallBdyDim

theorem scale_le_iff {e : ℝ} (he : 0 < e) (x y : ℝ≥0∞) :
    ENNReal.ofReal e * x ≤ ENNReal.ofReal e * y ↔ x ≤ y :=
  ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 he).ne' ENNReal.ofReal_ne_top

theorem diam_le_setDist_iff_of_scale {Dh Dg : ContMetric} {e : ℝ} (he : 0 < e)
    (hsc : ∀ u v, Dg.1 (u, v) = e * Dh.1 (u, v)) (S W B C : Set ℂ) (κ : ℝ≥0∞) :
    Blueprint.internalDiam Dg S W ≤ κ * Blueprint.setDist Dg B C ↔
      Blueprint.internalDiam Dh S W ≤ κ * Blueprint.setDist Dh B C := by
  rw [internalDiam_of_scale he hsc, GM.setDist_of_scale he hsc, mul_left_comm, scale_le_iff he]

theorem ofReal_le_setDist_iff_of_scale {Dh Dg : ContMetric} {e : ℝ} (he : 0 < e)
    (hsc : ∀ u v, Dg.1 (u, v) = e * Dh.1 (u, v)) (B C : Set ℂ) (X : ℝ) :
    ENNReal.ofReal (e * X) ≤ Blueprint.setDist Dg B C ↔
      ENNReal.ofReal X ≤ Blueprint.setDist Dh B C := by
  rw [GM.setDist_of_scale he hsc, ENNReal.ofReal_mul he.le, scale_le_iff he]

theorem diam_le_ofReal_iff_of_scale {Dh Dg : ContMetric} {e : ℝ} (he : 0 < e)
    (hsc : ∀ u v, Dg.1 (u, v) = e * Dh.1 (u, v)) (S W : Set ℂ) (X : ℝ) :
    Blueprint.internalDiam Dg S W ≤ ENNReal.ofReal (e * X) ↔
      Blueprint.internalDiam Dh S W ≤ ENNReal.ofReal X := by
  rw [internalDiam_of_scale he hsc, ENNReal.ofReal_mul he.le, scale_le_iff he]


variable (p : EvPar)

theorem epsJ_lt_third {j : ℕ} (hj : 1 ≤ j) : epsJ j < epsJ (j - 1) / 3 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have := epsJ_succ_mul_le i; have := epsJ_pos (i + 1)
  simp only [Nat.add_sub_cancel]; linarith

theorem epsJ_nineteen {j : ℕ} (hj : 1 ≤ j) : 19 * epsJ j ≤ epsJ (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simpa using epsJ_succ_mul_le i

/-- the open annulus `V = A_{ε_j,ε_{j-1}/3}(z)` -/
abbrev annV (z : ℂ) (j : ℕ) : TopologicalSpace.Opens ℂ := annulus z (epsJ j) (epsJ (j - 1) / 3)

theorem sphere_sub_annV {z : ℂ} {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (h1 : epsJ j < r)
    (h2 : r < epsJ (j - 1) / 3) : sphere z r ⊆ (annV z j : Set ℂ) := fun w hw => by
  have := mem_sphere_iff_norm.1 hw
  show epsJ j < ‖w - z‖ ∧ ‖w - z‖ < epsJ (j - 1) / 3
  rw [this]; exact ⟨h1, h2⟩

theorem annV_hsub {z : ℂ} {j : ℕ} {ρ₁ ρ₂ : ℝ} (h1 : epsJ j < ρ₁) (h2 : ρ₂ < epsJ (j - 1) / 3) :
    ∀ w : ℂ, ρ₁ ≤ ‖w - z‖ → ‖w - z‖ ≤ ρ₂ → w ∈ (annV z j : Set ℂ) := fun w a b =>
  show epsJ j < ‖w - z‖ ∧ ‖w - z‖ < epsJ (j - 1) / 3 from ⟨by linarith, by linarith⟩

/-- common a.s. facts for `h` and `g = h - h_{ε_{j-1}}(z)` -/
theorem ae_scale_centerAt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {γ : ℝ} {D : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ D) (z : ℂ) (ε' : ℝ) :
    ∀ᵐ ω ∂P, ∀ u v, (D (centerAt ε' z (h ω))).1 (u, v) =
      Real.exp (xiGamma γ * (-circleAvg (h ω) ε' z)) * (D (h ω)).1 (u, v) := by
  filter_upwards [hD.ae_dist_addConst (GM.Tight.isGFFPlusCont_of_wp hh)] with ω hω u v
  exact hω _ u v

theorem aeEventIn_cond6 (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond6 p z j) := by
  have hε := epsJ_pos j
  have hlt := epsJ_lt_third hj
  have hε'0 : 0 < epsJ (j - 1) := lt_trans hε (by linarith)
  set ε' := epsJ (j - 1) with hε'
  set ht : Ω → DistC := fun ω => centerAt ε' z (h ω) with hht
  have hX : IsWholePlaneGFF ht P := isWholePlaneGFF_centerAt hh z ε'
  have hgp := GM.Tight.isGFFPlusCont_of_wp hX
  set V := annV z j with hV
  obtain ⟨Φ, hΦ, hΦae⟩ := hD.locality P ht hgp V
  have hne : (V : Set ℂ).Nonempty := ⟨z + (((epsJ j + ε' / 3) / 2 : ℝ) : ℂ), by
    show epsJ j < ‖z + (((epsJ j + ε' / 3) / 2 : ℝ) : ℂ) - z‖ ∧ _
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith⟩
  obtain ⟨v, hvV, hvD⟩ := exists_denseSeq hne
  let R : Ω → (ℕ × ℕ → ℝ≥0∞) := fun ω p' => Φ (restrictTo V (ht ω)) (v p'.1) (v p'.2)
  have hR : Measurable[fieldSigma ht V] R := by
    have hG : Measurable fun x : DistOn V => fun p' : ℕ × ℕ => Φ x (v p'.1) (v p'.2) :=
      measurable_pi_iff.2 fun p' => (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hΦ)
    exact hG.comp (Measurable.of_comap_le le_rfl)
  set S : Set (ℕ × ℕ → ℝ≥0∞) := {x | ⨆ q, x q ≤ ENNReal.ofReal (c6 p j * ε' ^ (xiGamma p.γ * Q p.γ))}
  have hS : MeasurableSet S := measurableSet_le (Measurable.iSup fun q => measurable_pi_apply q)
    measurable_const
  refine ⟨R ⁻¹' S, ?_, ?_⟩
  · rw [comap_annSigma_eq]; exact hR hS
  · filter_upwards [hΦae, hD.length P ht hgp, ae_scale_centerAt hh hD z ε',
      ae_circleAvg_centerAt hh z ε' hε'0] with ω h1 hl hsc hav
    have he := Real.exp_pos (xiGamma p.γ * (-circleAvg (h ω) ε' z))
    have hdiam := internalDiam_eq_iSup (p.D (ht ω)) hl V.isOpen subset_rfl hvV hvD
    have hRe : ∀ q : ℕ × ℕ, R ω q = (p.D (ht ω)).internal V (v q.1) (v q.2) := fun q =>
      (h1 _ (hvV _) _ (hvV _)).symm
    have hprod : Real.exp (xiGamma p.γ * (-circleAvg (h ω) ε' z)) *
        (c6 p j * ε' ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg (h ω) ε' z)) =
        c6 p j * ε' ^ (xiGamma p.γ * Q p.γ) := by
      have : Real.exp (xiGamma p.γ * (-circleAvg (h ω) ε' z)) *
          Real.exp (xiGamma p.γ * circleAvg (h ω) ε' z) = 1 := by
        rw [← Real.exp_add]; simp
      calc _ = c6 p j * ε' ^ (xiGamma p.γ * Q p.γ) * (Real.exp (xiGamma p.γ * (-circleAvg (h ω) ε' z)) *
            Real.exp (xiGamma p.γ * circleAvg (h ω) ε' z)) := by ring
        _ = _ := by rw [this, mul_one]
    have key := diam_le_ofReal_iff_of_scale (Dh := p.D (h ω)) (Dg := p.D (ht ω)) he hsc
      (V : Set ℂ) (V : Set ℂ) (c6 p j * ε' ^ (xiGamma p.γ * Q p.γ) *
        Real.exp (xiGamma p.γ * circleAvg (h ω) ε' z))
    rw [hprod] at key
    refine propext ?_
    show Blueprint.internalDiam (p.D (h ω)) (annJ z j) (annJ z j) ≤ _ ↔ ⨆ q, R ω q ≤ _
    simp only [hRe]
    rw [← hdiam]
    exact key.symm


theorem aeEventIn_cond4 (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond4 p z j) := by
  have hε := epsJ_pos j
  have hlt := epsJ_lt_third hj
  have h19 := epsJ_nineteen hj
  have hε'0 : 0 < epsJ (j - 1) := lt_trans hε (by linarith)
  set ε' := epsJ (j - 1) with hε'
  set ht : Ω → DistC := fun ω => centerAt ε' z (h ω) with hht
  have hX : IsWholePlaneGFF ht P := isWholePlaneGFF_centerAt hh z ε'
  have hgp := GM.Tight.isGFFPlusCont_of_wp hX
  set V := annV z j with hV
  obtain ⟨Φ, hΦ, hΦae⟩ := hD.locality P ht hgp V
  obtain ⟨b, hbS, hbD⟩ := exists_denseSeq (S := sphere z (2 * epsJ j))
    (NormedSpace.sphere_nonempty.2 (by linarith))
  obtain ⟨c, hcS, hcD⟩ := exists_denseSeq (S := sphere z (3 * epsJ j))
    (NormedSpace.sphere_nonempty.2 (by linarith))
  obtain ⟨F, hF, hFae⟩ := measurable_centered_circleAvg hh z hj
    (show epsJ j ∈ Icc (epsJ j) (epsJ (j - 1) / 3) from ⟨le_rfl, hlt.le⟩)
  have hF' : Measurable[fieldSigma ht V] F := by rwa [comap_annSigma_eq] at hF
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
  · rw [comap_annSigma_eq]; exact hR hS
  · filter_upwards [hΦae, hD.length P ht hgp, ae_scale_centerAt hh hD z ε', hFae] with ω h1 hl hsc hFω
    have he := Real.exp_pos (xiGamma p.γ * (-circleAvg (h ω) ε' z))
    have hsd := setDist_eq_iInf_dense (p.D (ht ω)) hl V.isOpen (z := z) (ρ₁ := 2 * epsJ j)
      (ρ₂ := 3 * epsJ j) (by linarith) (annV_hsub (by linarith) (by linarith)) hbS hcS hbD hcD
    have hRe : ∀ q : ℕ × ℕ, Φ (restrictTo V (ht ω)) (b q.1) (c q.2) =
        (p.D (ht ω)).internal V (b q.1) (c q.2) := fun q =>
      (h1 _ (sphere_sub_annV hj (by linarith) (by linarith) (hbS _)) _
        (sphere_sub_annV hj (by linarith) (by linarith) (hcS _))).symm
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


theorem aeEventIn_cond3 (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond3 p z j) := by
  have hε := epsJ_pos j
  have hlt := epsJ_lt_third hj
  have h19 := epsJ_nineteen hj
  have hε'0 : 0 < epsJ (j - 1) := lt_trans hε (by linarith)
  set ε' := epsJ (j - 1) with hε'
  set ht : Ω → DistC := fun ω => centerAt ε' z (h ω) with hht
  have hX : IsWholePlaneGFF ht P := isWholePlaneGFF_centerAt hh z ε'
  have hgp := GM.Tight.isGFFPlusCont_of_wp hX
  set V := annV z j with hV
  set W : TopologicalSpace.Opens ℂ := annulus z (5 * epsJ j) (6 * epsJ j) with hW
  have hWV : W ≤ V := fun w hw => by
    have h1 : 5 * epsJ j < ‖w - z‖ := hw.1
    have h2 : ‖w - z‖ < 6 * epsJ j := hw.2
    show epsJ j < ‖w - z‖ ∧ ‖w - z‖ < ε' / 3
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
  · rw [comap_annSigma_eq]; exact hR hS
  · filter_upwards [hΦVae, hΦWae, hD.length P ht hgp, ae_scale_centerAt hh hD z ε'] with ω h1 h2 hl hsc
    have he := Real.exp_pos (xiGamma p.γ * (-circleAvg (h ω) ε' z))
    have hsphW : sphere z (11 * epsJ j / 2) ⊆ (W : Set ℂ) := fun w hw => by
      have := mem_sphere_iff_norm.1 hw
      show 5 * epsJ j < ‖w - z‖ ∧ ‖w - z‖ < 6 * epsJ j
      rw [this]; constructor <;> linarith
    have hdiam := internalDiam_eq_iSup (p.D (ht ω)) hl W.isOpen hsphW ha3S ha3D
    have hsd := setDist_eq_iInf_dense (p.D (ht ω)) hl V.isOpen (z := z) (ρ₁ := 4 * epsJ j)
      (ρ₂ := 5 * epsJ j) (by linarith) (annV_hsub (by linarith) (by linarith)) ha4S ha5S ha4D ha5D
    have hR1 : ∀ q : ℕ × ℕ, ΦW (restrictTo W (ht ω)) (a3 q.1) (a3 q.2) =
        (p.D (ht ω)).internal W (a3 q.1) (a3 q.2) := fun q =>
      (h2 _ (hsphW (ha3S _)) _ (hsphW (ha3S _))).symm
    have hR2 : ∀ q : ℕ × ℕ, ΦV (restrictTo V (ht ω)) (a4 q.1) (a5 q.2) =
        (p.D (ht ω)).internal V (a4 q.1) (a5 q.2) := fun q =>
      (h1 _ (sphere_sub_annV hj (by linarith) (by linarith) (ha4S _)) _
        (sphere_sub_annV hj (by linarith) (by linarith) (ha5S _))).symm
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

/-- **Lemma 4.3, metric part**: conditions 3, 4, 6 of `E_{z,j}` are a.s. events of
`σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`. -/
theorem aeEventIn_metric_part (hD : IsStrongLQGMetric p.γ p.D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ)
    {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' (cond3 p z j ∩ cond4 p z j ∩ cond6 p z j)) :=
  aeEventIn_inter (aeEventIn_inter (aeEventIn_cond3 p hD hh z hj) (aeEventIn_cond4 p hD hh z hj))
    (aeEventIn_cond6 p hD hh z hj)

end LQGBallBdyDim
