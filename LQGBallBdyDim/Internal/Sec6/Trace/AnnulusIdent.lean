import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusFm
import LQGMetric.Papers.DFGPS.L2_17CoreH

/-!
# The fields `h^{in}`, `h^{out}` on the annulus are `hz + 𝔥`

Gwynne, arXiv:1909.08588, §4.1.1-4.1.2 (`source/paper.txt` L1480-L1600).  Let `h` be a normalized whole-plane
GFF, `X = h - h_{e'}(z)` its centring, and `(𝔥, hz)` a Markov decomposition of `X` on `V = A_{a,b}(z)`.  Almost
surely, for test functions `ψ` supported in `A_{m,b}(z)` (`a < m < b`),
`(h - h_b(z) - harmInExt h) ψ = hz ψ + ∫ FmOut (modes of h on ∂B_b(z)) ψ`
(`ae_identity_in`), and for `ψ` supported in `A_{a,m}(z)` (with `e' = b`)
`(h - h_b(z) - harmOutExt h) ψ = hz ψ + ∫ FmIn (trace of X on ∂B_a(z)) ψ` (`ae_identity_out`).
The proof uses `ae_harm_eq_annHarm_at_of_modeVar` (the harmonic part of `X` is `annHarm`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric LQGMetric.CircleAvg

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem cmode_centerAt (e : ℝ) (z : ℂ) (f : DistC) (z' : ℂ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    cmode (centerAt e z f) z' r k = cmode f z' r k := by
  rw [circlePair_cos_eq, circlePair_cos_eq, circlePair_centerAt e z f true hk z' r]

theorem smode_centerAt (e : ℝ) (z : ℂ) (f : DistC) (z' : ℂ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    smode (centerAt e z f) z' r k = smode f z' r k := by
  rw [circlePair_sin_eq, circlePair_sin_eq, circlePair_centerAt e z f false hk z' r]

theorem harmOut_eq_FmOut (a b : ℝ) (z : ℂ) (f : DistC) (u : ℂ) :
    harmOut f z a b u = FmOut a b z (nzModes z b f) u := by
  unfold harmOut FmOut nzModes
  exact modeSum_congr_zero (outW_zero _ _ _) fun k hk => by
    simp [Nat.one_le_iff_ne_zero.1 hk]

theorem harmOut_centerAt (e : ℝ) (a b : ℝ) (z : ℂ) (f : DistC) (u : ℂ) :
    harmOut (centerAt e z f) z a b u = FmOut a b z (nzModes z b f) u := by
  rw [← harmOut_eq_FmOut]
  unfold harmOut
  exact modeSum_congr_zero (outW_zero _ _ _) fun k hk => ⟨cmode_centerAt e z f z b hk, smode_centerAt e z f z b hk⟩

theorem harmIn_centerAt (e : ℝ) (a b : ℝ) (z : ℂ) (f : DistC)
    (hd : circleAvg (centerAt e z f) a z - circleAvg (centerAt e z f) b z = circleAvg f a z - circleAvg f b z)
    (u : ℂ) : harmIn (centerAt e z f) z a b u = harmIn f z a b u := by
  unfold harmIn
  rw [hd]
  congr 1
  exact modeSum_congr_zero (inW_zero _ _ _) fun k hk => ⟨cmode_centerAt e z f z a hk, smode_centerAt e z f z a hk⟩

theorem harmIn_eq_FmIn (a b : ℝ) (z : ℂ) (f : DistC) (u : ℂ)
    (hb : circleAvg f b z = 0) :
    harmIn f z a b u = FmIn a b z (circTrace z a f) u := by
  unfold harmIn FmIn circTrace
  rw [hb, sub_zero]

/-- a function continuous on an open set `U` times a test function supported in `U` is integrable -/
theorem integrable_mul_of_continuousOn {g : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U)
    (ψ : TestC) (hs : tsupport (ψ : ℂ → ℝ) ⊆ U) : Integrable (fun u => g u * ψ u) := by
  have hc : Continuous fun u => g u * ψ u := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ tsupport (ψ : ℂ → ℝ)
    · exact ((hg.continuousAt (hU.mem_nhds (hs hu)))).mul ψ.continuous.continuousAt
    · have : (fun u => g u * ψ u) =ᶠ[𝓝 u] fun _ => 0 := by
        have hopen : IsOpen (tsupport (ψ : ℂ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
        filter_upwards [hopen.mem_nhds hu] with v hv
        rw [image_eq_zero_of_notMem_tsupport hv, mul_zero]
      exact continuousAt_const.congr this.symm
  refine hc.integrable_of_hasCompactSupport ?_
  exact ψ.hasCompactSupport.mul_left

theorem integrable_test (ψ : TestC) : Integrable (fun u => ψ u) :=
  ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport

theorem harmonic_continuousOn_annulus {g : ℂ → ℝ} {z : ℂ} {a b : ℝ}
    (hg : HarmonicOnNhd g {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b}) :
    ContinuousOn g {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := hg.continuousOn

theorem isOpen_annulusSet' (z : ℂ) (a b : ℝ) : IsOpen {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} :=
  (Blueprint.annulus z a b).isOpen

theorem annulus_mono {z : ℂ} {a b a' b' : ℝ} (h1 : a ≤ a') (h2 : b' ≤ b) :
    ((Blueprint.annulus z a' b' : Opens ℂ) : Set ℂ) ⊆ (Blueprint.annulus z a b : Opens ℂ) := by
  intro u hu
  obtain ⟨x, y⟩ : a' < ‖u - z‖ ∧ ‖u - z‖ < b' := hu
  exact (show a < ‖u - z‖ ∧ ‖u - z‖ < b from ⟨by linarith, by linarith⟩)

/-- the pairing of a distribution with a test function supported in `V` is its restriction to `V` -/
theorem apply_eq_restrictTo' {V : Opens ℂ} (T : DistC) (ψ : TestC) (hψ : tsupport (ψ : ℂ → ℝ) ⊆ V) :
    T ψ = restrictTo V T (DFGPS.L217.testOnOf ψ hψ) :=
  DFGPS.L217.apply_eq_restrictTo_testOnOf T ψ hψ

theorem addFun_apply_eq (T : DistC) (H : C(ℂ, ℝ)) (ψ : TestC) :
    addFun T H ψ = T ψ + ∫ x, ψ x * H x := by
  show (T + ofCont H) ψ = _
  rw [add_apply, ofCont_apply]

/-- **`h^{in}` is `hz + 𝔥^{out}`** on `A_{m,b}(z)`. -/
theorem ae_identity_in [IsProbabilityMeasure P] (hμ : IsNormalizedWPGFF h P) (z : ℂ) {a m b e' : ℝ}
    (ha : 0 < a) (ham : a < m) (hmb : m < b) (he' : 0 < e') {hhar hz : Ω → DistC}
    (H : IsMarkovDecomp P (fun ω => centerAt e' z (h ω)) (Blueprint.annulus z a b) hhar hz) :
    ∀ᵐ ω ∂P, ∀ ψ : TestC, tsupport (ψ : ℂ → ℝ) ⊆ ((Blueprint.annulus z m b : Opens ℂ) : Set ℂ) →
      addFun (centerAt b z (h ω)) (-(harmInExt (h ω) z a b m)) ψ =
        hz ω ψ + ∫ u, FmOut a b z (nzModes z b (h ω)) u * ψ u := by
  have hab : a < b := ham.trans hmb
  have hb : 0 < b := ha.trans hab
  have hX : IsWholePlaneGFF (fun ω => centerAt e' z (h ω)) P := isWholePlaneGFF_centerAt hμ.1 z e'
  have key := ae_harm_eq_annHarm_at_of_modeVar hX (modeVar_centerAt hμ z he') ha hab H
  filter_upwards [key, ae_circleAvg_centerAt hμ.1 z e' hb, ae_circleAvg_centerAt hμ.1 z e' ha,
    ae_harmInExt_apply hμ.1 z ha ham hmb.le, ae_harmonicOnNhd_harmOut hX z ha hab]
    with ω ⟨g, hgh, hgf, hgm⟩ hcb hca hext hharm
  intro ψ hψ
  have hψV : tsupport (ψ : ℂ → ℝ) ⊆ ((Blueprint.annulus z a b : Opens ℂ) : Set ℂ) :=
    hψ.trans (annulus_mono ham.le le_rfl)
  have e1 : hhar ω ψ = ∫ u, g u * ψ u := by
    rw [apply_eq_restrictTo' (V := Blueprint.annulus z a b) _ ψ hψV]
    exact hgf (DFGPS.L217.testOnOf ψ hψV)
  have e2 : centerAt e' z (h ω) ψ = hhar ω ψ + hz ω ψ := by
    have h1 : centerAt e' z (h ω) = hhar ω + hz ω := H.1 ω
    rw [h1]; exact add_apply _ _ _
  rw [centerAt_apply] at e2
  rw [addFun_apply_eq, centerAt_apply]
  set c := circleAvg (h ω) b z - circleAvg (h ω) e' z with hc
  have hpt : ∀ u, g u * ψ u = (c + FmOut a b z (nzModes z b (h ω)) u + harmInExt (h ω) z a b m u) * ψ u := by
    intro u
    by_cases hu : u ∈ tsupport (ψ : ℂ → ℝ)
    · obtain ⟨hu1, hu2⟩ : m < ‖u - z‖ ∧ ‖u - z‖ < b := hψ hu
      have hgu := hgm u (by linarith) hu2
      rw [hgu]
      unfold annHarm
      rw [hcb]
      have hd : circleAvg (centerAt e' z (h ω)) a z - circleAvg (centerAt e' z (h ω)) b z =
          circleAvg (h ω) a z - circleAvg (h ω) b z := by rw [hca, hcb]; ring
      rw [harmOut_centerAt, harmIn_centerAt e' a b z (h ω) hd u, hext u hu1.le hu2.le]
    · rw [image_eq_zero_of_notMem_tsupport hu]; simp
  have hint1 : Integrable (fun u => FmOut a b z (nzModes z b (h ω)) u * ψ u) := by
    have hh := integrable_mul_of_continuousOn (isOpen_annulusSet' z a b) hharm.continuousOn ψ hψV
    exact hh.congr (ae_of_all _ fun u => by
      show harmOut (centerAt e' z (h ω)) z a b u * ψ u = FmOut a b z (nzModes z b (h ω)) u * ψ u
      rw [harmOut_centerAt e' a b z (h ω) u])
  have hint2 : Integrable (fun u => harmInExt (h ω) z a b m u * ψ u) :=
    integrable_mul_of_continuousOn isOpen_univ (harmInExt (h ω) z a b m).continuous.continuousOn ψ
      (subset_univ _)
  have hint3 := integrable_test ψ
  have e3 : ∫ u, g u * ψ u = c * (∫ x, ψ x) + (∫ u, FmOut a b z (nzModes z b (h ω)) u * ψ u) +
      ∫ u, harmInExt (h ω) z a b m u * ψ u := by
    calc ∫ u, g u * ψ u = ∫ u, (c * ψ u + FmOut a b z (nzModes z b (h ω)) u * ψ u +
          harmInExt (h ω) z a b m u * ψ u) := integral_congr_ae (Eventually.of_forall fun u => by
            simp only [hpt u]; ring)
      _ = _ := by
        have i1 : ∫ u, c * ψ u = c * ∫ x, ψ x := integral_const_mul c _
        have i2 : ∫ u, (c * ψ u + FmOut a b z (nzModes z b (h ω)) u * ψ u +
            harmInExt (h ω) z a b m u * ψ u) =
            (∫ u, (c * ψ u + FmOut a b z (nzModes z b (h ω)) u * ψ u)) +
              ∫ u, harmInExt (h ω) z a b m u * ψ u :=
          integral_add ((hint3.const_mul c).add hint1) hint2
        have i3 : ∫ u, (c * ψ u + FmOut a b z (nzModes z b (h ω)) u * ψ u) =
            (∫ u, c * ψ u) + ∫ u, FmOut a b z (nzModes z b (h ω)) u * ψ u :=
          integral_add (hint3.const_mul c) hint1
        rw [i2, i3, i1]
  have e4 : ∫ x, ψ x * (-(harmInExt (h ω) z a b m)) x = -∫ u, harmInExt (h ω) z a b m u * ψ u := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ContinuousMap.neg_apply]; ring
  rw [e4]
  rw [e1] at e2
  rw [e3] at e2
  linear_combination e2 - (∫ x, ψ x) * hc

/-- **`h^{out}` is `hz + 𝔥^{in}`** on `A_{a,m}(z)` (normalization circle `∂B_b(z)`). -/
theorem ae_identity_out [IsProbabilityMeasure P] (hμ : IsNormalizedWPGFF h P) (z : ℂ) {a m b : ℝ}
    (ha : 0 < a) (ham : a < m) (hmb : m < b) {hhar hz : Ω → DistC}
    (H : IsMarkovDecomp P (fun ω => centerAt b z (h ω)) (Blueprint.annulus z a b) hhar hz) :
    ∀ᵐ ω ∂P, ∀ ψ : TestC, tsupport (ψ : ℂ → ℝ) ⊆ ((Blueprint.annulus z a m : Opens ℂ) : Set ℂ) →
      addFun (centerAt b z (h ω)) (-(harmOutExt (h ω) z a b m)) ψ =
        hz ω ψ + ∫ u, FmIn a b z (circTrace z a (centerAt b z (h ω))) u * ψ u := by
  have hab : a < b := ham.trans hmb
  have hb : 0 < b := ha.trans hab
  have hX : IsWholePlaneGFF (fun ω => centerAt b z (h ω)) P := isWholePlaneGFF_centerAt hμ.1 z b
  have key := ae_harm_eq_annHarm_at_of_modeVar hX (modeVar_centerAt hμ z hb) ha hab H
  filter_upwards [key, ae_circleAvg_centerAt_self hμ.1 z hb,
    ae_harmOutExt_apply hμ.1 z ha ham.le hmb, ae_harmonicOnNhd_harmIn hX z ha hab]
    with ω ⟨g, hgh, hgf, hgm⟩ hcb hext hharm
  intro ψ hψ
  have hψV : tsupport (ψ : ℂ → ℝ) ⊆ ((Blueprint.annulus z a b : Opens ℂ) : Set ℂ) :=
    hψ.trans (annulus_mono le_rfl hmb.le)
  have e1 : hhar ω ψ = ∫ u, g u * ψ u := by
    rw [apply_eq_restrictTo' (V := Blueprint.annulus z a b) _ ψ hψV]
    exact hgf (DFGPS.L217.testOnOf ψ hψV)
  have e2 : centerAt b z (h ω) ψ = hhar ω ψ + hz ω ψ := by
    have h1 : centerAt b z (h ω) = hhar ω + hz ω := H.1 ω
    rw [h1]; exact add_apply _ _ _
  rw [centerAt_apply] at e2
  rw [addFun_apply_eq, centerAt_apply]
  have hpt : ∀ u, g u * ψ u = (harmOutExt (h ω) z a b m u +
      FmIn a b z (circTrace z a (centerAt b z (h ω))) u) * ψ u := by
    intro u
    by_cases hu : u ∈ tsupport (ψ : ℂ → ℝ)
    · obtain ⟨hu1, hu2⟩ : a < ‖u - z‖ ∧ ‖u - z‖ < m := hψ hu
      have hgu := hgm u hu1 (by linarith)
      rw [hgu]
      unfold annHarm
      rw [hcb, zero_add, harmOut_centerAt, ← harmOut_eq_FmOut, hext u hu1.le hu2.le,
        ← harmIn_eq_FmIn a b z _ u hcb]
    · rw [image_eq_zero_of_notMem_tsupport hu]; simp
  have hint1 : Integrable (fun u => FmIn a b z (circTrace z a (centerAt b z (h ω))) u * ψ u) := by
    have hh := integrable_mul_of_continuousOn (isOpen_annulusSet' z a b) hharm.continuousOn ψ hψV
    exact hh.congr (ae_of_all _ fun u => by
      show harmIn (centerAt b z (h ω)) z a b u * ψ u =
        FmIn a b z (circTrace z a (centerAt b z (h ω))) u * ψ u
      rw [harmIn_eq_FmIn a b z _ u hcb])
  have hint2 : Integrable (fun u => harmOutExt (h ω) z a b m u * ψ u) :=
    integrable_mul_of_continuousOn isOpen_univ (harmOutExt (h ω) z a b m).continuous.continuousOn ψ
      (subset_univ _)
  have e3 : ∫ u, g u * ψ u = (∫ u, harmOutExt (h ω) z a b m u * ψ u) +
      ∫ u, FmIn a b z (circTrace z a (centerAt b z (h ω))) u * ψ u := by
    calc ∫ u, g u * ψ u = ∫ u, (harmOutExt (h ω) z a b m u * ψ u +
          FmIn a b z (circTrace z a (centerAt b z (h ω))) u * ψ u) :=
            integral_congr_ae (Eventually.of_forall fun u => by simp only [hpt u]; ring)
      _ = _ := integral_add hint2 hint1
  have e4 : ∫ x, ψ x * (-(harmOutExt (h ω) z a b m)) x = -∫ u, harmOutExt (h ω) z a b m u * ψ u := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [ContinuousMap.neg_apply]; ring
  rw [e4]
  rw [e1, e3] at e2
  have : circleAvg (h ω) b z = circleAvg (h ω) b z := rfl
  linear_combination e2

end Trace

end LQGBallBdyDim
