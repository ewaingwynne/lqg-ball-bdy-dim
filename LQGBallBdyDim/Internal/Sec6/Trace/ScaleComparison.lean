import LQGBallBdyDim.Internal.Sec6.Trace.Canon7
import LQGBallBdyDim.Internal.Sec6.Trace.CentreMarkov
import LQGBallBdyDim.Internal.Sec4.HarmConds

/-!
# The comparison (4.17) at scale `(z, ε)` with the canonical condition 7

Gwynne, arXiv:1909.08588, Lemma 4.11 and its proof (`source/paper.txt` L1705-L1750): conditionally on
`h|_{ℂ∖B_ε(z)}` the law of `(h - h_ε(z))|_{B_{ε}(z)}` is a zero-boundary GFF plus the harmonic function
`𝔥_{z}`; on `{𝔥_z ∈ F}` (condition 8) and for the trace-determined condition 7 at the next scale
(`h(ε·+z) - h_ε(z)` restricted to `B_{1/3}` lies in `c7can A L`), the Radon-Nikodym derivative of that
conditional law with respect to the marginal law of `(h - h_ε(z))|_{B_{ε/3}(z)}` lies in `[L⁻¹, L]`.

`comparison_4_17_can_at` : for a normalized whole-plane GFF `h`, `z`, `ε > 0` and a Markov decomposition
`h = 𝔥 + h̊` on `B_ε(z)`: with `𝒢 = σ(h|_{ℂ∖B_ε(z)})` there is a `𝒢`-measurable `a''` (the rescaled harmonic
part `𝔥(ε·+z) - h_ε(z)` on `𝔻`) such that the conditional probability of `{h̃|_{B_{1/3}} ∈ G'}`,
`h̃ = h(ε·+z) - h_ε(z)`, is the explicit kernel at `a''`, and on `{h ∈ cond8At A z ε}` (`sup_{B_{ε/2}(z)}
|𝔥 - h_ε(z)| ≤ A`, rational points) it is within `[L⁻¹, L]` times the marginal probability, for every
measurable `G' ⊆ c7can A L`.  The identification of the Markov harmonic part with `harmBall`
(`ae_harm_eq_harmBall_at`, general centre) turns the paper's condition `𝔥_{z} ∈ F_{z}` into `cond8At`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
open InnerProductSpace
open LQGMetric
open LQGMetric.Blueprint (ballO nbhdO fieldSigma fieldSigmaClosed)

namespace LQGBallBdyDim

namespace Trace

/-- the circle average on `∂B_ρ(z)` is measurable w.r.t. the field outside `B_ρ(z)` -/
theorem measurable_circleAvg_outside {Ω : Type} (h : Ω → DistC) (z : ℂ) {ρ : ℝ} :
    Measurable[fieldSigmaClosed h ((ballO z ρ : Opens ℂ) : Set ℂ)ᶜ] fun ω => circleAvg (h ω) ρ z := by
  have e : (fun ω => circleAvg (h ω) ρ z) = fun ω => circlePair (h ω) z ρ (fun _ => 1) := by
    funext ω; rw [circlePair_one]
  rw [e]
  intro s hs
  unfold fieldSigmaClosed
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  have hsub : sphere z |ρ| ⊆ ((ballO z ρ : Opens ℂ) : Set ℂ)ᶜ := by
    intro x hx hxb
    have h1 : dist x z = |ρ| := hx
    have h2 : dist x z < ρ := hxb
    linarith [le_abs_self ρ]
  have hle : nbhdO ε (sphere z |ρ|) ≤ nbhdO ε ((ballO z ρ : Opens ℂ) : Set ℂ)ᶜ :=
    fun _ hx => Metric.thickening_subset_of_subset ε hsub hx
  exact GM.fieldSigma_mono h hle _
    (measurable_circlePair_fieldSigma h z ρ (w := fun _ => 1) continuous_const hε hs)

theorem harmBall_self (f : DistC) (z : ℂ) (r : ℝ) : harmBall f z r z = 0 := by
  unfold harmBall modeSum
  have : ∀ N : ℕ, ∑ k ∈ Finset.range N, (if k = 0 then (0 : ℝ) else (‖z - z‖ / r) ^ k) *
      (cmode f z r k * Real.cos (k * Complex.arg (z - z)) +
        smode f z r k * Real.sin (k * Complex.arg (z - z))) = 0 := by
    intro N
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  simp only [this]
  exact (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq

theorem preOpens_scale_ballO (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    DFGPS.preOpens ε z (ballO z ε) = ballO 0 1 := by
  ext y
  show y ∈ DFGPS.preOpens ε z (ballO z ε) ↔ y ∈ ballO 0 1
  rw [DFGPS.mem_preOpens hε.ne']
  have : ∀ y : ℂ, ‖(ε : ℂ) * y‖ = ε * ‖y‖ := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  simp only [ballO, Opens.mem_mk, Metric.mem_ball, dist_eq_norm, Complex.real_smul, add_sub_cancel_right,
    sub_zero, this]
  constructor
  · intro h; by_contra hc; have := not_lt.1 hc; nlinarith
  · intro h; nlinarith

/-- condition 8 at an arbitrary scale: `sup_{B_{ε/2}(z)} |harmBall f z ε| ≤ A` (rational points) -/
def cond8At (A : ℝ) (z : ℂ) (ε : ℝ) : Set DistC :=
  {f | ∀ u ∈ ratPts ∩ ball z (ε / 2), |harmBall f z ε u| ≤ A}

theorem cond8_eq_cond8At (p : EvPar) (z : ℂ) (j : ℕ) : cond8 p z j = cond8At p.A z (epsJ j) := rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC}

theorem addConst_add_left (X Y : DistC) (a : ℝ) : addConst (X + Y) a = addConst X a + Y := by
  refine DFunLike.ext _ _ fun φ => ?_
  simp only [GFFInv.addConst_apply, add_apply]
  ring

/-- the rescaled harmonic part on `𝔻` as a function of `(G, c)` -/
def rescHarm (ε : ℝ) (z : ℂ) (p : DistC × ℝ) : DistOn (ballO 0 1) :=
  restrictTo (ballO 0 1) (addConst (affineComp ε z p.1) (-p.2))

theorem measurable_rescHarm (ε : ℝ) (z : ℂ) : Measurable (rescHarm ε z) := by
  unfold rescHarm
  refine (measurable_restrictTo _).comp ?_
  unfold addConst
  exact measurable_addFun.comp (((measurable_affineComp ε z).comp measurable_fst).prodMk
    (ContinuousMap.continuous_const'.measurable.comp measurable_snd.neg))

/-- **the rescaled harmonic part is in the class `F_A`** (Lemma 4.11: condition 8 gives `𝔥_{z,j} ∈ F_{z,j}`).
If `g'` represents `𝔥` on `B_ε(z)` and `g' u = h_ε(z) + harmBall h z ε u`, and `|harmBall| ≤ A` on the rational
points of `B_{ε/2}(z)`, then `f = g'(ε·+z) - h_ε(z) ∈ harmClass A`. -/
theorem rescaled_mem_harmClass {g' : ℂ → ℝ} {z : ℂ} {ε A c : ℝ} (hε : 0 < ε)
    (hg'h : HarmonicOnNhd g' (ball z ε)) {F : DistC}
    (hv : ∀ u ∈ ball z ε, g' u = c + harmBall F z ε u) (hF : F ∈ cond8At A z ε) :
    (fun u : ℂ => g' (ε • u + z) - c) ∈ harmClass A := by
  have hmaps : ∀ x ∈ ball (0 : ℂ) 1, ε • x + z ∈ ball z ε := by
    intro x hx
    simp only [mem_ball, dist_eq_norm, Complex.real_smul, add_sub_cancel_right, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, sub_zero] at hx ⊢
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HarmonicOnNhd (g' ∘ fun y : ℂ => ε • y + z) (ball 0 1) := by
      refine harmonicOnNhd_comp_holo (V := ball z ε) isOpen_ball isOpen_ball hg'h ?_ hmaps
      have : (fun y : ℂ => ε • y + z) = fun y : ℂ => (ε : ℂ) * y + z := by
        funext y; simp [Complex.real_smul]
      rw [this]; fun_prop
    exact h1.sub (harmonicOnNhd_const c)
  · show g' (ε • (0 : ℂ) + z) - c = 0
    have hz : z ∈ ball z ε := mem_ball_self hε
    rw [smul_zero, zero_add, hv z hz, harmBall_self]; ring
  · intro u hu
    have hu2 : ε • u + z ∈ ball z (ε / 2) := by
      simp only [mem_ball, dist_eq_norm, Complex.real_smul, add_sub_cancel_right, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, sub_zero] at hu ⊢
      nlinarith
    -- the function `x ↦ |g' x - c|` is continuous on `B_ε(z)` and `≤ A` on the rational points
    have hcont : ContinuousOn (fun x => |g' x - c|) (ball z ε) :=
      (continuous_abs.comp_continuousOn ((hg'h.continuousOn.sub continuousOn_const)))
    have hD : ∀ x ∈ ratPts ∩ ball z (ε / 2), |g' x - c| ≤ A := by
      intro x hx
      have := hF x hx
      rw [hv x (ball_subset_ball (by linarith) hx.2)] at *
      simpa using this
    have hcl : ε • u + z ∈ closure (ratPts ∩ ball z (ε / 2)) :=
      (inter_comm (ball z (ε / 2)) ratPts) ▸ dense_ratPts.open_subset_closure_inter isOpen_ball hu2
    have hsub : ball z (ε / 2) ⊆ ball z ε := ball_subset_ball (by linarith)
    have hc2 : ContinuousWithinAt (fun x => |g' x - c|) (ratPts ∩ ball z (ε / 2)) (ε • u + z) :=
      (hcont.mono hsub |>.continuousAt (isOpen_ball.mem_nhds hu2)).continuousWithinAt
    have hm := hc2.mem_closure_image hcl
    have hle : closure ((fun x => |g' x - c|) '' (ratPts ∩ ball z (ε / 2))) ⊆ Iic A :=
      closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hD x hx) isClosed_Iic
    exact hle hm

/-- outside σ-algebra of `B_ε(z)` -/
def outSig {Ω : Type} (h : Ω → DistC) (z : ℂ) (ε : ℝ) : MeasurableSpace Ω :=
  fieldSigmaClosed h ((ballO z ε : Opens ℂ) : Set ℂ)ᶜ

/-- integrability of `g'(ε·+z) φ` for a test function `φ` on `𝔻` and `g'` continuous on `B_ε(z)` -/
theorem integrable_harmAff_mul_test {g' : ℂ → ℝ} {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : ContinuousOn g' (ball z ε)) (φ : TestOn (ballO 0 1)) :
    Integrable fun u : ℂ => g' (ε • u + z) * φ u := by
  have hmaps : ∀ x ∈ ball (0 : ℂ) 1, ε • x + z ∈ ball z ε := by
    intro x hx
    simp only [mem_ball, dist_eq_norm, Complex.real_smul, add_sub_cancel_right, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, sub_zero] at hx ⊢
    nlinarith
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport.isCompact
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ ball (0 : ℂ) 1 := φ.tsupport_subset
  have hc : ContinuousOn (fun u : ℂ => g' (ε • u + z) * φ u) (tsupport (φ : ℂ → ℝ)) := by
    refine ContinuousOn.mul ?_ φ.continuous.continuousOn
    exact hg.comp (by fun_prop : Continuous fun u : ℂ => ε • u + z).continuousOn
      (fun x hx => hmaps x (hsub hx))
  have := hc.integrableOn_compact hK (μ := volume)
  refine this.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  have : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [this]

/-- **The comparison (4.17) at scale `(z, ε)`, canonical condition 7.** -/
theorem comparison_4_17_can_at [IsProbabilityMeasure P] (A L : ℝ) (hh : IsNormalizedWPGFF h P)
    (z : ℂ) {ε : ℝ} (hε : 0 < ε) (H : IsMarkovDecomp P h (ballO z ε) hhar hz)
    {G' : Set (DistOn (ballO 0 (1 / 3)))} (hG' : MeasurableSet G') (hsub : G' ⊆ c7can A L) :
    ∃ a'' : Ω → DistOn (ballO 0 1),
      Measurable[fieldSigmaClosed h ((ballO z ε : Opens ℂ) : Set ℂ)ᶜ] a'' ∧
      (∀ S : Set Ω, MeasurableSet[fieldSigmaClosed h ((ballO z ε : Opens ℂ) : Set ℂ)ᶜ] S →
        P (S ∩ (fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) ⁻¹' G') =
          ∫⁻ ω in S, shiftKernel P (fun ω => restrictTo (ballO 0 1) (affineComp ε z (hz ω))) G'
            (a'' ω) ∂P) ∧
      ∀ᵐ ω ∂P, h ω ∈ cond8At A z ε →
        ENNReal.ofReal L⁻¹ *
            (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) G' ≤
          shiftKernel P (fun ω => restrictTo (ballO 0 1) (affineComp ε z (hz ω))) G' (a'' ω) ∧
        shiftKernel P (fun ω => restrictTo (ballO 0 1) (affineComp ε z (hz ω))) G' (a'' ω) ≤
          ENNReal.ofReal L *
            (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) G' := by
  have hBD : ballO 0 (1 / 3) ≤ ballO 0 1 := fun x hx => ball_subset_ball (by norm_num) hx
  have Hg := H.affineComp hε z
  rw [preOpens_scale_ballO z hε] at Hg
  have hZ : IsZeroBoundaryGFF (ballO 0 1) (fun ω => restrictTo (ballO 0 1) (affineComp ε z (hz ω))) P :=
    Hg.zeroBoundary
  have hn := isNormalizedWPGFF_rescaledField hh.1 hε z
  obtain ⟨G, hGm, hGae⟩ := H.determined
  have hc : Measurable[outSig h z ε] fun ω => circleAvg (h ω) ε z := measurable_circleAvg_outside h z
  set a'' : Ω → DistOn (ballO 0 1) := fun ω => rescHarm ε z (G ω, circleAvg (h ω) ε z) with ha''
  have ha''m : Measurable[outSig h z ε] a'' := (measurable_rescHarm ε z).comp (hGm.prodMk hc)
  have h𝒢le : outSig h z ε ≤ ‹MeasurableSpace Ω› := GM.fieldSigmaClosed_le_gm hh.1.measurable _
  have hadd : Measurable fun p : DistOn (ballO 0 1) × DistOn (ballO 0 1) => p.1 + p.2 :=
    measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_fst).add
      ((measurable_distOn_apply φ).comp measurable_snd)
  set zB : Ω → DistOn (ballO 0 1) := fun ω => restrictTo (ballO 0 1) (affineComp ε z (hz ω)) with hzB
  refine ⟨a'', ha''m, ?_, ?_⟩
  · intro S hS
    have hind : Indep (outSig h z ε) (MeasurableSpace.comap zB inferInstance) P := by
      refine indep_of_indep_of_le_right H.indep_outside.symm ?_
      rw [show zB = (fun f : DistC => restrictTo (ballO 0 1) (affineComp ε z f)) ∘ hz from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_restrictTo _).comp (measurable_affineComp ε z)).comap_le
    have := freezing_core h𝒢le hadd (a' := a'') (P := P) (g := zB) ha''m hZ.measurable hind
      (GM.measurable_distRes (ballO 0 (1 / 3)) (ballO 0 1)) hG' hS
    have hT : (fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) ⁻¹' G' =ᵐ[P]
        {ω | GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (zB ω + a'' ω) ∈ G'} := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [hGae] with ω hω
      have e1 : restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω)) =
          GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (zB ω + a'' ω) := by
        rw [← GM.distRes_restrictTo hBD]
        congr 1
        simp only [ha'', rescHarm, hzB, rescaledField]
        rw [H.1 ω, ← hω, GM.affineComp_add, addConst_add_left, GM.restrictTo_add_gm, add_comm]
      show restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω)) ∈ G' ↔ _
      rw [e1]
    rw [measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ S) hT)]
    exact this
  · filter_upwards [hGae, ae_harm_eq_harmBall_at hh hε H] with ω hω hid hcond
    obtain ⟨g', hg'h, hg'f, hg'v⟩ := hid
    have hmem := rescaled_mem_harmClass hε hg'h hg'v hcond
    set f : harmClass A := ⟨_, hmem⟩ with hf
    have key := restrictTo_affineComp_eq_integral (r := ε) (z := z) hε hg'f
    rw [preOpens_scale_ballO z hε] at key
    have hrep : ∀ φ : TestOn (ballO 0 1), a'' ω φ = ∫ x, f.1 x * φ x := by
      intro φ
      have e1 : a'' ω φ = restrictTo (ballO 0 1) (affineComp ε z (hhar ω)) φ +
          (∫ x, φ x) * (-circleAvg (h ω) ε z) := by
        simp only [ha'', rescHarm]
        rw [← hω]
        exact DG.L22T.restrictTo_addConst _ _ _ φ
      rw [e1, key φ]
      have i1 : Integrable fun x : ℂ => (g' ∘ fun y => ε • y + z) x * φ x :=
        integrable_harmAff_mul_test hε hg'h.continuousOn φ
      have i2 : Integrable fun x : ℂ => circleAvg (h ω) ε z * φ x :=
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
      have : ∀ x : ℂ, f.1 x * φ x = (g' ∘ fun y => ε • y + z) x * φ x -
          circleAvg (h ω) ε z * φ x := fun x => by simp [hf]; ring
      simp_rw [this]
      rw [integral_sub i1 i2, integral_const_mul]
      ring
    have hfun : (fun y : DistOn (ballO 0 1) =>
          GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + a'' ω)) =
        fun y => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + shiftDist f.1 f.2.1) := by
      funext y
      ext φ
      have h1 : a'' ω (GM.testIncl _ _ φ) = ∫ x, f.1 x * φ x := by
        rw [hrep]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [GM.coe_testIncl hBD]
      have h2 := shiftDist_restrict f.1 f.2.1 φ
      show y (GM.testIncl _ _ φ) + a'' ω (GM.testIncl _ _ φ) =
        y (GM.testIncl _ _ φ) + shiftDist f.1 f.2.1 (GM.testIncl _ _ φ)
      rw [h1]
      exact congrArg _ h2.symm
    have hmap : Measurable fun y : DistOn (ballO 0 1) =>
        GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (y + shiftDist f.1 f.2.1) :=
      (GM.measurable_distRes _ _).comp (measurable_distOn_iff.2 fun φ =>
        (measurable_distOn_apply φ).add_const _)
    have hMv := (canon7_spec A).2.2.2.2.2 P hn hZ f
    have hker : shiftKernel P zB G' (a'' ω) =
        ((P.map fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))).withDensity
          (fun x => canMv A f (traceIn (1 / 3) x))) G' := by
      unfold shiftKernel
      rw [hfun, hMv, ← Measure.map_apply hmap hG', Measure.map_map hmap hZ.measurable]
      rfl
    rw [hker, withDensity_apply _ hG']
    have hb : ∀ w ∈ G', ENNReal.ofReal L⁻¹ ≤ canMv A f (traceIn (1 / 3) w) ∧
        canMv A f (traceIn (1 / 3) w) ≤ ENNReal.ofReal L := fun w hw =>
      ⟨(hsub hw).1.trans ((canon7_spec A).2.2.2.1 f _).1,
        ((canon7_spec A).2.2.2.1 f _).2.trans (hsub hw).2⟩
    constructor
    · calc ENNReal.ofReal L⁻¹ *
            (P.map fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) G'
          = ∫⁻ _ in G', ENNReal.ofReal L⁻¹
              ∂(P.map fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) := by
            rw [setLIntegral_const]
        _ ≤ _ := setLIntegral_mono' hG' fun w hw => (hb w hw).1
    · calc _ ≤ ∫⁻ _ in G', ENNReal.ofReal L
              ∂(P.map fun ω => restrictTo (ballO 0 (1 / 3)) (rescaledField ε z (h ω))) :=
            setLIntegral_mono' hG' fun w hw => (hb w hw).2
        _ = _ := by rw [setLIntegral_const]

end Trace

end LQGBallBdyDim
