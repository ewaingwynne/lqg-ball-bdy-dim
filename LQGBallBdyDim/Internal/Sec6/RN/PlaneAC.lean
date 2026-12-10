import LQGBallBdyDim.Infrastructure.GFF.WholePlaneMarkov
import LQGBallBdyDim.Infrastructure.GFF.ZeroBoundaryCM
import LQGMetric.Papers.GM.S2.SpatialIndepAsm1
import LQGMetric.Papers.GM.S2.SpatialIndepShift
import Mathlib.Analysis.Complex.Harmonic.Analytic
import LQGMetric.Blueprint.M2Defs

/-!
# Plane step of Lemma 6.4: mutual absolute continuity of `law(h|_{B_s})` and `law(h̊|_{B_s})`

Gwynne, arXiv:1909.08588, proof of Lemma 6.4 (`source/paper.txt` L3369-L3377); audit S4-G12.
For the Markov decomposition `h = 𝔥 + h̊` of a normalized whole-plane GFF on `𝔻` (`V = 𝔻` is open and
disjoint from `∂𝔻`, so `exists_markovDecomp` applies), the laws of `h|_{B_s}` and of the zero-boundary
field restricted to `B_s` are mutually absolutely continuous (`plane_mutually_ac`), `0 < s < 1`.
Proof: `𝔥|_𝔻` is a.s. a harmonic function, independent of `h̊`; on `B_s` it agrees with the
`C_c^∞(𝔻)` function `ψ𝔥` (`exists_shift_of_harmonic`), so the law of `h|_{B_s}` is a mixture of laws
`law((h̊ + ψ𝔥)|_{B_s})`, each mutually absolutely continuous with `law(h̊|_{B_s})` by the
zero-boundary Cameron–Martin theorem (`ZeroBoundaryCM`).  Also `harmCut`: the cut-off `ψ g ∈ C_c^∞(𝔻)`
of a harmonic function.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.MarkovZB LQGMetric.Blueprint InnerProductSpace

namespace LQGBallBdyDim

lemma restrictTo_ofCont_apply (U : Opens ℂ) (F : C(ℂ, ℝ)) (φ : TestOn U) :
    restrictTo U (ofCont F) φ = ∫ x, F x * (φ : ℂ → ℝ) x := by
  have : restrictTo U (ofCont F) φ = ofCont F (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) φ) := rfl
  rw [this, ofCont_apply]
  simp only [TestFunction.monoCLM_apply]
  simp [mul_comm]

theorem contDiff_bump_mul (ψ : ContDiffBump (0 : ℂ)) (hr : ψ.rOut < 1) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g (ball 0 1)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ψ u * g u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u ∈ ball (0 : ℂ) 1
  · exact ψ.contDiffAt.mul ((HarmonicAt.analyticAt (hg u hu)).contDiffAt)
  · have : u ∉ closedBall (0 : ℂ) ψ.rOut := fun h => hu (closedBall_subset_ball hr h)
    have hz : (fun u => ψ u * g u) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(isClosed_closedBall).isOpen_compl.mem_nhds this] with y hy
      have : ψ y = 0 := by
        by_contra h
        exact hy (by rw [← ψ.tsupport_eq]; exact subset_tsupport _ h)
      simp [this]
    exact contDiffAt_const.congr_of_eventuallyEq hz



/-- the cut-off `ψ g` as an element of `C_c^∞(D)` -/
def harmCut (ψ : ContDiffBump (0 : ℂ)) (g : ℂ → ℝ) : ℂ → ℝ := fun u => ψ u * g u

theorem harmCut_mem {ψ : ContDiffBump (0 : ℂ)} (hr : ψ.rOut < 1) {g : ℂ → ℝ}
    (hg : HarmonicOnNhd g (ball 0 1)) : harmCut ψ g ∈ QuantumZipper.zeroSpace (ball (0 : ℂ) 1) := by
  refine ⟨contDiff_bump_mul ψ hr hg, ψ.hasCompactSupport.mul_right, ?_⟩
  exact (tsupport_mul_subset_left).trans (by
    rw [ψ.tsupport_eq]; exact closedBall_subset_ball hr)

theorem continuous_harmCut {ψ : ContDiffBump (0 : ℂ)} (hr : ψ.rOut < 1) {g : ℂ → ℝ}
    (hg : HarmonicOnNhd g (ball 0 1)) : Continuous (harmCut ψ g) :=
  (contDiff_bump_mul ψ hr hg).continuous

open LQGMetric.GM in
theorem exists_shift_of_harmonic {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {g : ℂ → ℝ}
    (hg : HarmonicOnNhd g (ball 0 1)) {t : DistOn (ballO 0 1)}
    (ht : ∀ φ : TestOn (ballO 0 1), t φ = ∫ x, g x * φ x) :
    ∃ (F : zsSub ((ballO 0 1 : Opens ℂ) : Set ℂ)) (G : DistOn (ballO 0 1)),
      (∀ φ : TestOn (ballO 0 1), G φ = ∫ x, F.1 x * φ x) ∧
      ∀ y : DistOn (ballO 0 1), distRes (ballO 0 s) (ballO 0 1) (y + t) =
        distRes (ballO 0 s) (ballO 0 1) (y + G) := by
  let ψ : ContDiffBump (0 : ℂ) := ⟨s, (s + 1) / 2, hs0, by linarith⟩
  have hr : ψ.rOut < 1 := by show (s + 1) / 2 < 1; linarith
  have hmem := harmCut_mem hr hg
  refine ⟨⟨harmCut ψ g, hmem⟩, restrictTo (ballO 0 1) (ofCont ⟨harmCut ψ g, continuous_harmCut hr hg⟩),
    fun φ => restrictTo_ofCont_apply _ _ φ, fun y => ?_⟩
  ext φ
  have hBD : ballO 0 s ≤ ballO 0 1 := fun x hx => ball_subset_ball hs1.le hx
  show (y + t) (testIncl _ _ φ) = (y + restrictTo (ballO 0 1) (ofCont ⟨harmCut ψ g, continuous_harmCut hr hg⟩))
    (testIncl _ _ φ)
  simp only [ContinuousLinearMap.add_apply, Pi.add_apply]
  congr 1
  rw [ht, restrictTo_ofCont_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [coe_testIncl hBD, harmCut]
  by_cases hx : φ x = 0
  · simp [hx]
  · have hxB : x ∈ ball (0 : ℂ) s := φ.tsupport_subset (subset_tsupport _ hx)
    have : ψ x = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hxB)
    show g x * φ x = ψ x * g x * φ x
    rw [this, one_mul]

open LQGMetric.GM in
/-- **Plane step of Lemma 6.4 (S4-G12).**  For the Markov decomposition of a normalized whole-plane GFF
on `𝔻`, the laws of `h|_{B_s}` and `h̊|_{B_s}` (`h̊ = hz|_𝔻` zero-boundary) are mutually absolutely
continuous, `0 < s < 1`. -/
theorem plane_mutually_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {hhar hz : Ω → DistC}
    (H : IsMarkovDecomp P h (ballO 0 1) hhar hz) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (P.map fun ω => distRes (ballO 0 s) (ballO 0 1) (restrictTo (ballO 0 1) (h ω))) ≪
      (P.map fun ω => distRes (ballO 0 s) (ballO 0 1) (restrictTo (ballO 0 1) (hz ω))) ∧
    (P.map fun ω => distRes (ballO 0 s) (ballO 0 1) (restrictTo (ballO 0 1) (hz ω))) ≪
      (P.map fun ω => distRes (ballO 0 s) (ballO 0 1) (restrictTo (ballO 0 1) (h ω))) := by
  set D : Opens ℂ := ballO 0 1 with hD
  set B : Opens ℂ := ballO 0 s with hB
  set R := distRes B D with hRdef
  have hR : Measurable R := measurable_distRes B D
  have hadm : ZBAdmissible D := zbAdmissible_of_isBounded isBounded_ball
  have hne : (D : Set ℂ).Nonempty := ⟨0, mem_ball_self one_pos⟩
  set g : Ω → DistOn D := fun ω => restrictTo D (hz ω) with hgdef
  set a : Ω → DistOn D := fun ω => restrictTo D (hhar ω) with hadef
  set X : Ω → DistOn D := fun ω => restrictTo D (h ω) with hXdef
  have hg : IsZeroBoundaryGFF D g P := H.zeroBoundary
  have hmg : Measurable g := hg.measurable
  have hmX : Measurable X := (measurable_restrictTo D).comp hh.1.measurable
  have hXe : ∀ ω, X ω = a ω + g ω := fun ω => by
    simp only [hXdef, hadef, hgdef]; rw [H.1 ω]; exact restrictTo_add_gm D _ _
  have hma : Measurable a := by
    have : a = fun ω => X ω - g ω := by funext ω; rw [hXe ω]; abel
    rw [this]
    exact measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hmX).sub ((measurable_distOn_apply φ).comp hmg)
  have hind : IndepFun a g P := H.indepFun.comp (measurable_restrictTo D) (measurable_restrictTo D)
  have hprod : P.map (fun ω => (a ω, g ω)) = (P.map a).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hma.aemeasurable hmg.aemeasurable).1 hind
  set K : DistOn D × DistOn D → DistOn B := fun p => R (p.2 + p.1) with hK
  have hmK : Measurable K := measurable_distOn_iff.2 fun φ => by
    show Measurable fun p : DistOn D × DistOn D => (p.2 + p.1) (testIncl B D φ)
    exact ((measurable_distOn_apply _).comp measurable_snd).add
      ((measurable_distOn_apply _).comp measurable_fst)
  have hKX : P.map (fun ω => R (X ω)) = ((P.map a).prod (P.map g)).map K := by
    rw [← hprod, Measure.map_map hmK (hma.prodMk hmg)]
    congr 1; funext ω; simp [hK, hXe, add_comm]
  have hρ0 : P.map (fun ω => R (g ω)) = (P.map g).map R := by
    rw [Measure.map_map hR hmg]; rfl
  -- a.s. goodness
  have hgood : ∀ᵐ ω ∂P, ∃ (F : zsSub (D : Set ℂ)) (G : DistOn D),
      (∀ φ : TestOn D, G φ = ∫ x, F.1 x * φ x) ∧ ∀ y : DistOn D, R (y + a ω) = R (y + G) := by
    filter_upwards [H.2.1] with ω ⟨gg, hgg, hrep⟩
    exact exists_shift_of_harmonic hs0 hs1 hgg hrep
  have hslice : ∀ S : Set (DistOn B), MeasurableSet S → ∀ᵐ ω ∂P,
      (P.map g) (Prod.mk (a ω) ⁻¹' (K ⁻¹' S)) = 0 ↔ (P.map fun ω => R (g ω)) S = 0 := by
    intro S hS
    filter_upwards [hgood] with ω ⟨F, G, hG, hRG⟩
    have hset : Prod.mk (a ω) ⁻¹' (K ⁻¹' S) = (fun y => R (y + G)) ⁻¹' S := by
      ext y; simp [hK, hRG y]
    have hmapG : Measurable fun y : DistOn D => R (y + G) := hR.comp (measurable_distOn_iff.2 fun φ =>
      (measurable_distOn_apply φ).add_const _)
    have e1 : (P.map g) ((fun y => R (y + G)) ⁻¹' S) = (P.map fun ω => R (g ω + G)) S := by
      rw [← Measure.map_apply hmapG hS, Measure.map_map hmapG hmg]; rfl
    have e2 : (P.map fun ω => R (g ω)) S = (P.map g) (R ⁻¹' S) := by
      rw [hρ0, Measure.map_apply hR hS]
    rw [hset, e1]
    constructor
    · intro h0
      exact (map_restrict_absolutelyContinuous_add_zb hadm hne hg F G hG hR) h0
    · intro h0
      exact (map_restrict_add_absolutelyContinuous_zb hadm hne hg F G hG hR) h0
  have hiff : ∀ S : Set (DistOn B), MeasurableSet S →
      ((P.map fun ω => R (X ω)) S = 0 ↔ (P.map fun ω => R (g ω)) S = 0) := by
    intro S hS
    have hT : MeasurableSet (K ⁻¹' S) := hmK hS
    have hX : (P.map fun ω => R (X ω)) S =
        ∫⁻ t, (P.map g) (Prod.mk t ⁻¹' (K ⁻¹' S)) ∂(P.map a) := by
      rw [hKX, Measure.map_apply hmK hS, Measure.prod_apply hT]
    have hc : Measurable fun t => (P.map g) (Prod.mk t ⁻¹' (K ⁻¹' S)) :=
      measurable_measure_prodMk_left hT
    rw [hX, lintegral_eq_zero_iff hc]
    have hm0 : MeasurableSet {t | (P.map g) (Prod.mk t ⁻¹' (K ⁻¹' S)) = 0} :=
      hc (measurableSet_singleton 0)
    constructor
    · intro h0
      have h1 : ∀ᵐ t ∂(P.map a), (P.map g) (Prod.mk t ⁻¹' (K ⁻¹' S)) = 0 := h0
      have h2 := ae_of_ae_map hma.aemeasurable h1
      obtain ⟨ω, hω1, hω2⟩ := (h2.and (hslice S hS)).exists
      exact (hω2.1 hω1)
    · intro h0
      have h2 : ∀ᵐ ω ∂P, (P.map g) (Prod.mk (a ω) ⁻¹' (K ⁻¹' S)) = 0 := by
        filter_upwards [hslice S hS] with ω hω using hω.2 h0
      exact (ae_map_iff hma.aemeasurable hm0).2 h2
  have hmX' : Measurable fun ω => R (X ω) := hR.comp hmX
  have hmg' : Measurable fun ω => R (g ω) := hR.comp hmg
  have hXeq : (fun ω => R (restrictTo D (h ω))) = fun ω => R (X ω) := rfl
  have key : ∀ (μ ν : Measure (DistOn B)), (∀ S, MeasurableSet S → (μ S = 0 → ν S = 0)) → ν ≪ μ := by
    intro μ ν hmu S hS
    have hT := measurableSet_toMeasurable μ S
    have h0 : μ (toMeasurable μ S) = 0 := by rwa [measure_toMeasurable]
    exact measure_mono_null (subset_toMeasurable μ S) (hmu _ hT h0)
  exact ⟨key _ _ fun S hS h => (hiff S hS).2 h, key _ _ fun S hS h => (hiff S hS).1 h⟩

end LQGBallBdyDim
