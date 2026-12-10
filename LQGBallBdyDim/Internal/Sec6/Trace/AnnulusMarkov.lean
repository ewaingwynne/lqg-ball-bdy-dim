import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusTest
import LQGBallBdyDim.Internal.Sec6.Trace.AnnulusProb
import LQGBallBdyDim.Internal.Sec6.Trace.MarkovModes
import LQGBallBdyDim.Internal.Sec6.Trace.ModeFactsAt
import LQGBallBdyDim.Internal.Sec6.Trace.CentreMarkov
import LQGBallBdyDim.Internal.Sec4.Modes.ModeHarmonic

/-!
# Markov harmonic part on an annulus is `h_b(z) + 𝔥^{out} + 𝔥^{in}`

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1480-L1600): on `A_{a,b}(z)` the harmonic part of the
whole-plane GFF `h` (Markov decomposition `IsMarkovDecomp` on the annulus) is, almost surely, the harmonic
function whose circle modes on `∂B_a(z)` and `∂B_b(z)` are those of `h` (`ae_harm_eq_annHarm_at`).

Route (as for the ball, `MarkovModes.lean`): at a radius `r ∈ (a,b)` the mode of `h` is `A_r + B_r` with `A_r`
the mode of the harmonic part (measurable w.r.t. the field outside the annulus,
`exists_decomp_at_radius`) and `B_r` a centred Gaussian independent of it.  A harmonic function on an annulus
has Laurent modes `α r^k + β r^{-k}` (`AnnulusLaurent.lean`); the scaled modes `c_m A_{r_m}` converge to the
Laurent extension at the end `e ∈ {a, b}`, while `Var(c_m M_{r_m} - M_e) → 0`, and `Var(c A - N) ≤ Var(c M - N)`
(`AnnulusProb.lean`) forces the extension to equal `M_e` (`ae_end_eq`, `ae_end_a`, `ae_end_b`).  Solving for
`α, β` gives the interpolation `interpMode`, which is the mode series of `annHarm` (`AnnulusSeries.lean`);
Fourier uniqueness on circles (`AnnulusFourier.lean`) finishes.  Translation to the centre `z` is by
`IsMarkovDecomp.affineComp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (fieldSigma fieldSigmaClosed nbhdO)

namespace LQGBallBdyDim

namespace Trace

/-- the mollified circle mode of a distribution on `V` at radius `r`, in the limit `n → ∞` -/
def annLim (V : Opens ℂ) (r : ℝ) (i : ℕ × Bool) (x : DistOn V) : ℝ :=
  limUnder atTop fun n : ℕ => x (cutTest V (circW (trW i) n 0 r))

theorem measurable_annLim (V : Opens ℂ) (r : ℝ) (i : ℕ × Bool) : Measurable (annLim V r i) :=
  (StronglyMeasurable.limUnder (l := atTop) fun n =>
    (measurable_distOn_apply (cutTest V (circW (trW i) n 0 r))).stronglyMeasurable).measurable

/-- the modes of the field on a circle contained in the closed set `K` are measurable w.r.t. the field
on `K` -/
theorem measurable_mode_outside_of {Ω : Type} (h : Ω → DistC) {K : Set ℂ} {ρ : ℝ}
    (hsub : sphere (0 : ℂ) |ρ| ⊆ K) (i : ℕ × Bool) :
    Measurable[fieldSigmaClosed h K] fun ω => circlePair (h ω) 0 ρ (trW i) := by
  intro s hs
  unfold fieldSigmaClosed
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  have hle : nbhdO ε (sphere (0 : ℂ) |ρ|) ≤ nbhdO ε K :=
    fun _ hx => Metric.thickening_subset_of_subset ε hsub hx
  exact GM.fieldSigma_mono h hle _ (measurable_circlePair_fieldSigma h 0 ρ (continuous_trW i) hε hs)

/-- for large `n` the mollified circle test function is supported in the annulus -/
theorem eventually_tsupport_circW_subset_ann {a b r : ℝ} (har : a < r) (hrb : r < b) (hr : 0 ≤ r)
    (i : ℕ × Bool) :
    ∀ᶠ n : ℕ in atTop, tsupport (circW (trW i) n 0 r : ℂ → ℝ) ⊆
      ((Blueprint.annulus 0 a b : Opens ℂ) : Set ℂ) := by
  have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ)⁻¹ ^ n < min (r - a) (b - r) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (gt_mem_nhds (lt_min (by linarith) (by linarith)))
  filter_upwards [hev] with n hn
  intro u hu
  obtain ⟨h1, h2⟩ := tsupport_circW_subset_shell (continuous_trW i) n hr hu
  have e1 : (2 : ℝ)⁻¹ ^ n < r - a := lt_of_lt_of_le hn (min_le_left _ _)
  have e2 : (2 : ℝ)⁻¹ ^ n < b - r := lt_of_lt_of_le hn (min_le_right _ _)
  show a < ‖u - 0‖ ∧ ‖u - 0‖ < b
  rw [sub_zero]
  constructor <;> linarith

/-- for large `n` the cut test functions are the mollified modes -/
theorem eventually_restrictTo_cutTest_ann {a b r : ℝ} (har : a < r) (hrb : r < b) (hr : 0 ≤ r)
    (f : DistC) (i : ℕ × Bool) :
    ∀ᶠ n : ℕ in atTop, restrictTo (Blueprint.annulus 0 a b) f
        (cutTest (Blueprint.annulus 0 a b) (circW (trW i) n 0 r)) = circlePairN f 0 r (trW i) n := by
  filter_upwards [eventually_tsupport_circW_subset_ann har hrb hr i] with n hn
  rw [restrictTo_cutTest hn, apply_circW (continuous_trW i)]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC}

theorem annulus_coe_eq (a b : ℝ) :
    ((Blueprint.annulus 0 a b : Opens ℂ) : Set ℂ) = {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} := by
  ext u; simp [Blueprint.annulus]

/-- **Decomposition of the circle mode at radius `r` in the annulus**: the mode of `h` is the sum of the mode
of the harmonic part (measurable w.r.t. the field outside the annulus) and a centred Gaussian
independent of the field outside. -/
theorem exists_decomp_at_radius [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) {a b : ℝ}
    (ha : 0 < a) (H : IsMarkovDecomp P h (Blueprint.annulus 0 a b) hhar hz) (i : ℕ × Bool) {r : ℝ}
    (har : a < r) (hrb : r < b) :
    ∃ A B : Ω → ℝ, Measurable[fieldSigmaClosed h ((Blueprint.annulus 0 a b : Opens ℂ) : Set ℂ)ᶜ] A ∧
      Measurable B ∧ MemLp B 2 P ∧ ∫ ω, B ω ∂P = 0 ∧
      Indep (fieldSigmaClosed h ((Blueprint.annulus 0 a b : Opens ℂ) : Set ℂ)ᶜ)
        (MeasurableSpace.comap B inferInstance) P ∧
      (∀ᵐ ω ∂P, circlePair (h ω) 0 r (trW i) = A ω + B ω) ∧
      (∀ᵐ ω ∂P, ∀ g : ℂ → ℝ, HarmonicOnNhd g {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} →
        IsFunOn (Blueprint.annulus 0 a b) (restrictTo (Blueprint.annulus 0 a b) (hhar ω)) g →
        A ω = circInt g r i) := by
  have hr : 0 < r := ha.trans har
  set V : Opens ℂ := Blueprint.annulus 0 a b with hV
  obtain ⟨Gv, hGv, hGae⟩ := H.determined
  have hZB := H.zeroBoundary
  set A : Ω → ℝ := fun ω => annLim V r i (restrictTo V (Gv ω)) with hAdef
  set B : Ω → ℝ := fun ω => annLim V r i (restrictTo V (hz ω)) with hBdef
  have hAm : Measurable[fieldSigmaClosed h ((V : Opens ℂ) : Set ℂ)ᶜ] A :=
    (measurable_annLim V r i).comp ((measurable_restrictTo _).comp hGv)
  have hBm : Measurable B := (measurable_annLim V r i).comp hZB.measurable
  have hA1 : ∀ᵐ ω ∂P, ∀ g : ℂ → ℝ, HarmonicOnNhd g {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} →
      IsFunOn V (restrictTo V (hhar ω)) g → A ω = circInt g r i := by
    filter_upwards [hGae] with ω hω g hg hf
    have := tendsto_apply_cutTest_circW_ann ha hf hg har hrb i
    simp only [hAdef, ← hω]
    exact this.limUnder_eq
  have key : ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, HarmonicOnNhd g {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} ∧
      IsFunOn V (restrictTo V (hhar ω)) g ∧
      Tendsto (fun n => restrictTo V (hz ω) (cutTest V (circW (trW i) n 0 r))) atTop
        (𝓝 (circlePair (h ω) 0 r (trW i) - circInt g r i)) := by
    filter_upwards [H.2.1, ae_tendsto_circlePairN_trW hh i hr] with ω hω hc
    obtain ⟨g, hg, hf⟩ := hω
    rw [hV, annulus_coe_eq] at hg
    have hf' : IsFunOn V (restrictTo V (hhar ω)) g := hf
    refine ⟨g, hg, hf', ?_⟩
    have h1 := tendsto_apply_cutTest_circW_ann ha hf' hg har hrb i
    refine (hc.sub h1).congr' ?_
    filter_upwards [eventually_restrictTo_cutTest_ann har hrb hr.le (h ω) i] with n hn
    have : restrictTo V (h ω) = restrictTo V (hhar ω) + restrictTo V (hz ω) := by
      rw [H.1 ω, GM.restrictTo_add_gm]
    show circlePairN (h ω) 0 r (trW i) n - _ = _
    rw [← hn, this]
    show restrictTo V (hhar ω) _ + restrictTo V (hz ω) _ - restrictTo V (hhar ω) _ = _
    ring
  have hBlim : ∀ᵐ ω ∂P, Tendsto (fun n => restrictTo V (hz ω) (cutTest V (circW (trW i) n 0 r)))
      atTop (𝓝 (B ω)) := by
    filter_upwards [key] with ω ⟨g, hg, hf, ht⟩
    rw [show B ω = _ from ht.limUnder_eq]
    exact ht
  have hBg : ∃ V0 : NNReal, P.map B = gaussianReal 0 V0 := by
    have hG : ∀ n, HasGaussianLaw (fun ω => restrictTo V (hz ω) (cutTest V (circW (trW i) n 0 r))) P :=
      fun n => hZB.process.gaussian.hasGaussianLaw_eval _
    have hmap : ∀ n, P.map (fun ω => restrictTo V (hz ω) (cutTest V (circW (trW i) n 0 r))) =
        gaussianReal 0 (Var[fun ω => restrictTo V (hz ω) (cutTest V (circW (trW i) n 0 r)); P]).toNNReal := by
      intro n
      rw [(hG n).map_eq_gaussianReal, hZB.process.centered]
    obtain ⟨V0, -, hV0⟩ := exists_gaussianReal_of_ae_tendsto (fun n => (hG n).aemeasurable)
      hBm.aemeasurable hmap hBlim
    exact ⟨V0, hV0⟩
  obtain ⟨V0, hV0⟩ := hBg
  refine ⟨A, B, hAm, hBm, (gaussianReal_facts hBm.aemeasurable hV0).2,
    integral_eq_zero_of_map_gaussian hBm.aemeasurable hV0, ?_, ?_, hA1⟩
  · refine indep_of_indep_of_le_right H.indep_outside.symm ?_
    have hc : Measurable fun f : DistC => annLim V r i (restrictTo V f) :=
      (measurable_annLim V r i).comp (measurable_restrictTo _)
    rw [show B = (fun f : DistC => annLim V r i (restrictTo V f)) ∘ hz from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hc.comap_le
  · filter_upwards [key, hA1] with ω ⟨g, hg, hf, ht⟩ hA
    have hB' : B ω = circlePair (h ω) 0 r (trW i) - circInt g r i := ht.limUnder_eq
    rw [hB', hA g hg hf]
    ring

/-- **One end of the annulus.**  If `q_m` are radii in `(a,b)`, `c_m` scalings with `Var(c_m M_{q_m} - N) → 0`
for a variable `N` measurable w.r.t. the field outside the annulus, and the scaled Laurent forms converge to the
value at `e`, then a.s. the Laurent extension of the harmonic part to the end `e` is `N`. -/
theorem ae_end_eq [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) {a b : ℝ} (ha : 0 < a)
    (H : IsMarkovDecomp P h (Blueprint.annulus 0 a b) hhar hz) (i : ℕ × Bool) {q c : ℕ → ℝ} {e : ℝ}
    (hqa : ∀ m, a < q m) (hqb : ∀ m, q m < b) {N : Ω → ℝ}
    (hN : Measurable[fieldSigmaClosed h ((Blueprint.annulus 0 a b : Opens ℂ) : Set ℂ)ᶜ] N)
    (hN2 : MemLp N 2 P) (hN0 : ∫ ω, N ω ∂P = 0)
    (hM2 : ∀ m, MemLp (fun ω => circlePair (h ω) 0 (q m) (trW i)) 2 P)
    (hM0 : ∀ m, ∫ ω, circlePair (h ω) 0 (q m) (trW i) ∂P = 0)
    (hvar : Tendsto (fun m => Var[fun ω => c m * circlePair (h ω) 0 (q m) (trW i) - N ω; P]) atTop (𝓝 0))
    (hcont : ∀ α β : ℝ, Tendsto (fun m => c m * (α * lauA i.1 (q m) + β * lauB i.1 (q m))) atTop
      (𝓝 (α * lauA i.1 e + β * lauB i.1 e))) :
    ∀ᵐ ω ∂P, ∀ (g : ℂ → ℝ) (α β : ℝ), HarmonicOnNhd g {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} →
      IsFunOn (Blueprint.annulus 0 a b) (restrictTo (Blueprint.annulus 0 a b) (hhar ω)) g →
      (∀ r : ℝ, a < r → r < b → circInt g r i = α * lauA i.1 r + β * lauB i.1 r) →
      α * lauA i.1 e + β * lauB i.1 e = N ω := by
  choose A B hAm hBm hB2 hB0 hind hdec hid using
    fun m => exists_decomp_at_radius hh ha H i (hqa m) (hqb m)
  have h𝒢 : fieldSigmaClosed h ((Blueprint.annulus 0 a b : Opens ℂ) : Set ℂ)ᶜ ≤ ‹MeasurableSpace Ω› :=
    GM.fieldSigmaClosed_le_gm hh.measurable _
  have hAmem : ∀ m, MemLp (A m) 2 P := fun m =>
    ((hM2 m).sub (hB2 m)).ae_eq (by filter_upwards [hdec m] with ω hω; simp [hω])
  have hA0 : ∀ m, ∫ ω, A m ω ∂P = 0 := by
    intro m
    have e1 : A m =ᵐ[P] fun ω => circlePair (h ω) 0 (q m) (trW i) - B m ω := by
      filter_upwards [hdec m] with ω hω; rw [hω]; ring
    rw [integral_congr_ae e1, integral_sub ((hM2 m).integrable one_le_two) ((hB2 m).integrable one_le_two),
      hM0, hB0]
    simp
  set X : ℕ → Ω → ℝ := fun m ω => c m * A m ω - N ω with hXdef
  have hX : ∀ m, Measurable (X m) := fun m =>
    (((hAm m).mono h𝒢 le_rfl).const_mul _).sub (hN.mono h𝒢 le_rfl)
  have hXmem : ∀ m, MemLp (X m) 2 P := fun m => ((hAmem m).const_mul _).sub hN2
  have hX0 : ∀ m, ∫ ω, X m ω ∂P = 0 := by
    intro m
    simp only [hXdef]
    rw [integral_sub (((hAmem m).integrable one_le_two).const_mul _) (hN2.integrable one_le_two),
      integral_const_mul, hA0, hN0]
    simp
  have hint : Tendsto (fun m => ∫⁻ ω, ENNReal.ofReal ((X m ω) ^ 2) ∂P) atTop (𝓝 0) := by
    simp_rw [lintegral_ofReal_sq_eq_var (hXmem _) (hX0 _)]
    have h2 : Tendsto (fun m => ENNReal.ofReal
        Var[fun ω => c m * circlePair (h ω) 0 (q m) (trW i) - N ω; P]) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hvar
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun m => zero_le)
      (fun m => ENNReal.ofReal_le_ofReal
        (var_sub_le_of_indep (c m) (hAm m) hN (hAmem m) hN2 (hB2 m) (hind m) (hdec m)))
  have key := ae_eq_zero_of_tendsto_sq hX hint
  filter_upwards [key, ae_all_iff.2 hid] with ω hk hidω g α β hg hf hlau
  have hlim : Tendsto (fun m => X m ω) atTop (𝓝 (α * lauA i.1 e + β * lauB i.1 e - N ω)) := by
    refine ((hcont α β).sub_const (N ω)).congr fun m => ?_
    simp only [hXdef]
    rw [hidω m g hg hf, hlau _ (hqa m) (hqb m)]
  have := hk _ hlim
  linarith

/-! ### The two ends -/

/-- the variance profile `Var((ρ/r)^k M_r - M_ρ)` of the modes of the whole-plane GFF, as a function of
`t = ρ / r` -/
def varF (k : ℕ) (t : ℝ) : ℝ := if k = 0 then Real.log t else ((t ^ k) ^ 2 - 1) / (4 * k)

theorem tendsto_varF (k : ℕ) : Tendsto (varF k) (𝓝 1) (𝓝 0) := by
  by_cases hk : k = 0
  · have e : varF k = Real.log := by funext t; simp [varF, hk]
    rw [e]
    have := (Real.continuousAt_log (one_ne_zero)).tendsto
    simpa using this
  · have e : varF k = fun t : ℝ => ((t ^ k) ^ 2 - 1) / (4 * (k : ℝ)) := by
      funext t; simp [varF, hk]
    rw [e]
    have : Continuous fun t : ℝ => ((t ^ k) ^ 2 - 1) / (4 * (k : ℝ)) := by fun_prop
    have h2 := this.tendsto 1
    simpa using h2

/-- the second-moment facts about the circle modes about `0` which the annulus identification uses -/
structure ModeVar (h : Ω → DistC) (P : Measure Ω) : Prop where
  memLp : ∀ (i : ℕ × Bool) {r : ℝ}, 0 < r →
    MemLp (fun ω => circlePair (h ω) 0 r (trW i)) 2 P ∧ ∫ ω, circlePair (h ω) 0 r (trW i) ∂P = 0
  var : ∀ (i : ℕ × Bool) {r ρ : ℝ}, 0 < r → r < ρ →
    Var[fun ω => (ρ / r) ^ i.1 * circlePair (h ω) 0 r (trW i) - circlePair (h ω) 0 ρ (trW i); P] =
      varF i.1 (ρ / r)

theorem continuousAt_scaled (k : ℕ) (α β : ℝ) {e x : ℝ} (he : 0 < e) :
    ContinuousAt (fun s : ℝ => (x / s) ^ k * (α * lauA k s + β * lauB k s)) e := by
  have hlog : ContinuousAt Real.log e := Real.continuousAt_log he.ne'
  have hdiv : ContinuousAt (fun s : ℝ => x / s) e := continuousAt_const.div continuousAt_id he.ne'
  by_cases hk : k = 0
  · simp only [lauA, lauB, hk, ite_true]
    exact (hdiv.pow 0).mul (continuousAt_const.add (continuousAt_const.mul hlog))
  · simp only [lauA, lauB, hk, ite_false]
    have hp : ContinuousAt (fun s : ℝ => s ^ k) e := continuousAt_id.pow k
    have hi : ContinuousAt (fun s : ℝ => (s ^ k)⁻¹) e := hp.inv₀ (pow_ne_zero _ he.ne')
    exact (hdiv.pow k).mul ((continuousAt_const.mul hp).add (continuousAt_const.mul hi))

theorem tendsto_scaled (k : ℕ) (α β : ℝ) {e : ℝ} (he : 0 < e) {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 e)) :
    Tendsto (fun m => (e / q m) ^ k * (α * lauA k (q m) + β * lauB k (q m))) atTop
      (𝓝 (α * lauA k e + β * lauB k e)) := by
  have := (continuousAt_scaled k α β (x := e) he).tendsto.comp hq
  rw [div_self he.ne', one_pow, one_mul] at this
  exact this

/-- radii `b - (b - a)/(m+2) ↑ b` -/
def rUp (a b : ℝ) (m : ℕ) : ℝ := b - (b - a) / ((m : ℝ) + 2)

/-- radii `a + (b - a)/(m+2) ↓ a` -/
def rDown (a b : ℝ) (m : ℕ) : ℝ := a + (b - a) / ((m : ℝ) + 2)

theorem tendsto_delta (a b : ℝ) : Tendsto (fun m : ℕ => (b - a) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem delta_pos {a b : ℝ} (hab : a < b) (m : ℕ) : 0 < (b - a) / ((m : ℝ) + 2) := by
  have : 0 < b - a := by linarith
  positivity

theorem delta_lt {a b : ℝ} (hab : a < b) (m : ℕ) : (b - a) / ((m : ℝ) + 2) < b - a := by
  have : 0 < b - a := by linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem rUp_mem {a b : ℝ} (hab : a < b) (m : ℕ) : a < rUp a b m ∧ rUp a b m < b := by
  have h1 := delta_pos hab m
  have h2 := delta_lt hab m
  unfold rUp
  constructor <;> linarith

theorem rDown_mem {a b : ℝ} (hab : a < b) (m : ℕ) : a < rDown a b m ∧ rDown a b m < b := by
  have h1 := delta_pos hab m
  have h2 := delta_lt hab m
  unfold rDown
  constructor <;> linarith

theorem tendsto_rUp (a b : ℝ) : Tendsto (rUp a b) atTop (𝓝 b) := by
  have := (tendsto_const_nhds (x := b)).sub (tendsto_delta a b)
  rw [sub_zero] at this
  exact this

theorem tendsto_rDown (a b : ℝ) : Tendsto (rDown a b) atTop (𝓝 a) := by
  have := (tendsto_const_nhds (x := a)).add (tendsto_delta a b)
  rw [add_zero] at this
  exact this

theorem sphere_subset_compl_annulus {a b : ℝ} (ha : 0 < a) (hab : a < b) {ρ : ℝ} (hρ : ρ = a ∨ ρ = b) :
    sphere (0 : ℂ) |ρ| ⊆ ((Blueprint.annulus 0 a b : Opens ℂ) : Set ℂ)ᶜ := by
  intro u hu hu'
  have h1 : ‖u‖ = |ρ| := by simpa using hu
  have h2 : a < ‖u - 0‖ ∧ ‖u - 0‖ < b := hu'
  rw [sub_zero] at h2
  rcases hρ with rfl | rfl
  · rw [abs_of_pos ha] at h1; linarith [h2.1]
  · rw [abs_of_pos (ha.trans hab)] at h1; linarith [h2.2]

/-- **Outer end of the annulus**: the Laurent extension of the harmonic part to `∂B_b` is the mode of `h`. -/
theorem ae_end_b [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (hM : ModeVar h P) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (H : IsMarkovDecomp P h (Blueprint.annulus 0 a b) hhar hz)
    (i : ℕ × Bool) :
    ∀ᵐ ω ∂P, ∀ (g : ℂ → ℝ) (α β : ℝ), HarmonicOnNhd g {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} →
      IsFunOn (Blueprint.annulus 0 a b) (restrictTo (Blueprint.annulus 0 a b) (hhar ω)) g →
      (∀ r : ℝ, a < r → r < b → circInt g r i = α * lauA i.1 r + β * lauB i.1 r) →
      α * lauA i.1 b + β * lauB i.1 b = circlePair (h ω) 0 b (trW i) := by
  have hb : 0 < b := ha.trans hab
  have hpos : ∀ m, 0 < rUp a b m := fun m => ha.trans (rUp_mem hab m).1
  refine ae_end_eq hh ha H i (q := rUp a b) (c := fun m => (b / rUp a b m) ^ i.1) (e := b)
    (fun m => (rUp_mem hab m).1) (fun m => (rUp_mem hab m).2)
    (measurable_mode_outside_of h (sphere_subset_compl_annulus ha hab (Or.inr rfl)) i)
    (hM.memLp i hb).1 (hM.memLp i hb).2 (fun m => (hM.memLp i (hpos m)).1)
    (fun m => (hM.memLp i (hpos m)).2) ?_ (fun α β => tendsto_scaled i.1 α β hb (tendsto_rUp a b))
  have h1 : Tendsto (fun m => b / rUp a b m) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := b)).div (tendsto_rUp a b) hb.ne'
    rwa [div_self hb.ne'] at this
  refine ((tendsto_varF i.1).comp h1).congr fun m => ?_
  exact (hM.var i (hpos m) (rUp_mem hab m).2).symm

/-- **Inner end of the annulus**: the Laurent extension of the harmonic part to `∂B_a` is the mode of `h`. -/
theorem ae_end_a [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (hM : ModeVar h P) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (H : IsMarkovDecomp P h (Blueprint.annulus 0 a b) hhar hz)
    (i : ℕ × Bool) :
    ∀ᵐ ω ∂P, ∀ (g : ℂ → ℝ) (α β : ℝ), HarmonicOnNhd g {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} →
      IsFunOn (Blueprint.annulus 0 a b) (restrictTo (Blueprint.annulus 0 a b) (hhar ω)) g →
      (∀ r : ℝ, a < r → r < b → circInt g r i = α * lauA i.1 r + β * lauB i.1 r) →
      α * lauA i.1 a + β * lauB i.1 a = circlePair (h ω) 0 a (trW i) := by
  have hpos : ∀ m, 0 < rDown a b m := fun m => ha.trans (rDown_mem hab m).1
  refine ae_end_eq hh ha H i (q := rDown a b) (c := fun m => (a / rDown a b m) ^ i.1) (e := a)
    (fun m => (rDown_mem hab m).1) (fun m => (rDown_mem hab m).2)
    (measurable_mode_outside_of h (sphere_subset_compl_annulus ha hab (Or.inl rfl)) i)
    (hM.memLp i ha).1 (hM.memLp i ha).2 (fun m => (hM.memLp i (hpos m)).1)
    (fun m => (hM.memLp i (hpos m)).2) ?_ (fun α β => tendsto_scaled i.1 α β ha (tendsto_rDown a b))
  have h1 : Tendsto (fun m => rDown a b m / a) atTop (𝓝 1) := by
    have := (tendsto_rDown a b).div_const a
    rwa [div_self ha.ne'] at this
  have h2 : Tendsto (fun m => varF i.1 (rDown a b m / a)) atTop (𝓝 0) := (tendsto_varF i.1).comp h1
  have hle : ∀ m, Var[fun ω => (a / rDown a b m) ^ i.1 * circlePair (h ω) 0 (rDown a b m) (trW i) -
      circlePair (h ω) 0 a (trW i); P] ≤ varF i.1 (rDown a b m / a) := by
    intro m
    have hs : a < rDown a b m := (rDown_mem hab m).1
    have hv := hM.var i ha hs
    have hc : (a / rDown a b m) ^ i.1 * (rDown a b m / a) ^ i.1 = 1 := by
      rw [← mul_pow]
      have : a / rDown a b m * (rDown a b m / a) = 1 := by field_simp [(hpos m).ne', ha.ne']
      rw [this, one_pow]
    have e : (fun ω => (a / rDown a b m) ^ i.1 * circlePair (h ω) 0 (rDown a b m) (trW i) -
        circlePair (h ω) 0 a (trW i)) = fun ω => (-(a / rDown a b m) ^ i.1) *
        ((rDown a b m / a) ^ i.1 * circlePair (h ω) 0 a (trW i) -
          circlePair (h ω) 0 (rDown a b m) (trW i)) := by
      funext ω
      have : (a / rDown a b m) ^ i.1 * ((rDown a b m / a) ^ i.1 * circlePair (h ω) 0 a (trW i)) =
          circlePair (h ω) 0 a (trW i) := by rw [← mul_assoc, hc, one_mul]
      linear_combination this
    rw [e, variance_const_mul, hv]
    have hv0 : 0 ≤ varF i.1 (rDown a b m / a) := hv ▸ variance_nonneg _ _
    have hc1 : (a / rDown a b m) ^ i.1 ≤ 1 :=
      pow_le_one₀ (div_nonneg ha.le (hpos m).le) ((div_le_one (hpos m)).2 hs.le)
    have hc0 : 0 ≤ (a / rDown a b m) ^ i.1 := pow_nonneg (div_nonneg ha.le (hpos m).le) _
    have : (-(a / rDown a b m) ^ i.1) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun m => variance_nonneg _ _) hle

theorem laurent_interp {a b r α β Mb Ma : ℝ} (k : ℕ) (ha : 0 < a) (har : a < r) (hrb : r < b)
    (hb : α * lauA k b + β * lauB k b = Mb) (hA : α * lauA k a + β * lauB k a = Ma) :
    α * lauA k r + β * lauB k r =
      if k = 0 then Mb + (Ma - Mb) * (Real.log (b / r) / Real.log (b / a))
      else outW a b r k * Mb + inW a b r k * Ma := by
  have hr : 0 < r := ha.trans har
  have hb0 : 0 < b := hr.trans hrb
  by_cases hk : k = 0
  · simp only [lauA, lauB, hk, ite_true] at hb hA ⊢
    rw [← hb, ← hA, Real.log_div hb0.ne' hr.ne', Real.log_div hb0.ne' ha.ne']
    have hlt : Real.log a < Real.log b := Real.log_lt_log ha (har.trans hrb)
    have : Real.log b - Real.log a ≠ 0 := by linarith
    field_simp
    ring
  · simp only [lauA, lauB, hk, ite_false] at hb hA ⊢
    unfold outW inW
    simp only [hk, ite_false]
    have hp : 0 < a ^ k := pow_pos ha k
    have hs : 0 < r ^ k := pow_pos hr k
    have hq : 0 < b ^ k := pow_pos hb0 k
    have hpq : a ^ k < b ^ k := pow_lt_pow_left₀ (har.trans hrb) ha.le hk
    simp only [div_pow]
    generalize a ^ k = p at *
    generalize b ^ k = q at *
    generalize r ^ k = s at *
    have h1 : p / q < 1 := (div_lt_one hq).2 hpq
    have h2 : 1 < q / p := (one_lt_div hp).2 hpq
    have hd : q / p - p / q ≠ 0 := by linarith
    have hd2 : q ^ 2 - p ^ 2 ≠ 0 := by nlinarith
    have hd3 : -p ^ 2 + q ^ 2 ≠ 0 := by nlinarith
    subst hb hA
    field_simp
    ring

/-- the interpolation of the circle modes (about `0`) at the two boundary circles `∂B_a`, `∂B_b` -/
def interpMode (f : DistC) (a b r : ℝ) (i : ℕ × Bool) : ℝ :=
  if i.1 = 0 then circlePair f 0 b (trW i) +
      (circlePair f 0 a (trW i) - circlePair f 0 b (trW i)) * (Real.log (b / r) / Real.log (b / a))
  else outW a b r i.1 * circlePair f 0 b (trW i) + inW a b r i.1 * circlePair f 0 a (trW i)

/-- **Annulus identification, centre `0`**: almost surely the harmonic part is represented by a function
whose circle modes at every radius `r ∈ (a, b)` are the interpolation of the modes of `h` at the two boundary
circles. -/
theorem ae_circInt_eq_interp [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (hM : ModeVar h P)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (H : IsMarkovDecomp P h (Blueprint.annulus 0 a b) hhar hz) :
    ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, HarmonicOnNhd g {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} ∧
      IsFunOn (Blueprint.annulus 0 a b) (restrictTo (Blueprint.annulus 0 a b) (hhar ω)) g ∧
      ∀ (i : ℕ × Bool) (r : ℝ), a < r → r < b → circInt g r i = interpMode (h ω) a b r i := by
  filter_upwards [H.2.1, ae_all_iff.2 (fun i => ae_end_b hh hM ha hab H i),
    ae_all_iff.2 (fun i => ae_end_a hh hM ha hab H i)] with ω hω hb ha'
  obtain ⟨g, hg, hf⟩ := hω
  rw [annulus_coe_eq] at hg
  have hf' : IsFunOn (Blueprint.annulus 0 a b) (restrictTo (Blueprint.annulus 0 a b) (hhar ω)) g := hf
  refine ⟨g, hg, hf', fun i r h1 h2 => ?_⟩
  obtain ⟨α, β, hlau⟩ := exists_laurent_circInt ha.le hab (show HarmonicOnNhd g (ringSet a b) from hg) i
  rw [hlau r h1 h2, laurent_interp i.1 ha h1 h2 (hb i g α β hg hf' hlau) (ha' i g α β hg hf' hlau)]
  rfl

/-- the translated field has the mode second moments of `h` about the centre `z` -/
theorem modeVar_affineComp_one [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (z : ℂ) :
    ModeVar (fun ω => affineComp 1 z (h ω)) P := by
  refine ⟨fun i r hr => ?_, fun i r ρ hr hrρ => ?_⟩
  · simp only [circlePair_affineComp_one]
    exact memLp_mode_at hh z i hr
  · simp only [circlePair_affineComp_one]
    rw [variance_mode_sub_at hh z i hr hrρ]
    rfl

theorem preOpens_one_annulus (z : ℂ) (a b : ℝ) :
    DFGPS.preOpens 1 z (Blueprint.annulus z a b) = Blueprint.annulus 0 a b := by
  ext y
  show y ∈ DFGPS.preOpens 1 z (Blueprint.annulus z a b) ↔ y ∈ Blueprint.annulus 0 a b
  rw [DFGPS.mem_preOpens one_ne_zero]
  show a < ‖(1 : ℝ) • y + z - z‖ ∧ ‖(1 : ℝ) • y + z - z‖ < b ↔ a < ‖y - 0‖ ∧ ‖y - 0‖ < b
  simp

/-- **Annulus identification** (Gwynne, arXiv:1909.08588, §4.1.1): for a normalized whole-plane GFF `h`, a
Markov decomposition `h = 𝔥 + h̊` on the annulus `A_{a,b}(z)` has, almost surely, the harmonic part
represented on the annulus by `h_b(z) + 𝔥^{out} + 𝔥^{in}` (`annHarm h z a b`: the harmonic function
whose circle modes on `∂B_a(z)` and `∂B_b(z)` are those of `h`, with the `HarmExt` normalization). -/
theorem ae_harm_eq_annHarm_at_of_modeVar [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    {z : ℂ} {a b : ℝ} (hM : ModeVar (fun ω => affineComp 1 z (h ω)) P)
    (ha : 0 < a) (hab : a < b) (H : IsMarkovDecomp P h (Blueprint.annulus z a b) hhar hz) :
    ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, HarmonicOnNhd g {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} ∧
      IsFunOn (Blueprint.annulus z a b) (restrictTo (Blueprint.annulus z a b) (hhar ω)) g ∧
      ∀ u : ℂ, a < ‖u - z‖ → ‖u - z‖ < b → g u = annHarm (h ω) z a b u := by
  have H' := H.affineComp one_pos z
  rw [preOpens_one_annulus] at H'
  have key := ae_circInt_eq_interp (hh.affineComp one_pos z) hM ha hab H'
  filter_upwards [key, ae_mode_growth hh z (ha.trans hab), ae_mode_growth hh z ha,
    ae_harmonicOnNhd_harmOut hh z ha hab, ae_harmonicOnNhd_harmIn hh z ha hab] with ω
    ⟨g0, hg0h, hg0f, hg0m⟩ ⟨A, hA⟩ ⟨A', hA'⟩ hOut hIn
  set G0 : ℂ → ℝ := fun w => annHarm (h ω) z a b (w + z) with hG0
  have hring : IsOpen {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} := by
    rw [← annulus_coe_eq]; exact (Blueprint.annulus 0 a b).isOpen
  have hringz : IsOpen {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} := (Blueprint.annulus z a b).isOpen
  have hGh : HarmonicOnNhd G0 {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} := by
    have hsum : HarmonicOnNhd (annHarm (h ω) z a b) {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} :=
      ((harmonicOnNhd_const (circleAvg (h ω) b z)).add hOut).add hIn
    refine harmonicOnNhd_comp_holo (f := fun w : ℂ => w + z) hringz hring hsum (by fun_prop) ?_
    intro w hw
    simpa using hw
  have hcirc : ∀ (i : ℕ × Bool) (r : ℝ), a < r → r < b → circInt G0 r i = circInt g0 r i := by
    intro i r h1 h2
    rw [hg0m i r h1 h2, circInt_annHarm ha hab hA hA' h1 h2 i]
    unfold interpMode
    simp only [circlePair_affineComp_one]
    by_cases hi : i.1 = 0
    · simp only [hi, ite_true, circlePair_trW_zero_at hi]
    · simp only [hi, ite_false]
  have heq : ∀ u : ℂ, a < ‖u‖ → ‖u‖ < b → g0 u = G0 u := fun u h1 h2 =>
    eq_on_circle_of_circInt_eq (continuous_circle_of_harmonic ha.le hg0h h1 h2)
      (continuous_circle_of_harmonic ha.le hGh h1 h2) (fun i => (hcirc i _ h1 h2).symm) rfl
  have hUV : ∀ y : ℂ, y ∈ Blueprint.annulus 0 a b ↔ (1 : ℝ) • y + z ∈ Blueprint.annulus z a b := by
    intro y
    show a < ‖y - 0‖ ∧ ‖y - 0‖ < b ↔ a < ‖(1 : ℝ) • y + z - z‖ ∧ ‖(1 : ℝ) • y + z - z‖ < b
    simp
  refine ⟨fun u => g0 (u - z), ?_, ?_, fun u hu1 hu2 => ?_⟩
  · refine harmonicOnNhd_comp_holo (f := fun u : ℂ => u - z) (V := {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b})
      hring hringz hg0h (by fun_prop) fun x hx => ?_
    simpa using hx
  · intro φ
    rw [GM.restrictTo_apply_eq_scale one_pos hUV, hg0f]
    simp_rw [GM.testScalePush_apply]
    have e : ∀ x : ℂ, g0 x * φ ((1 : ℝ) • x + z) = (fun u : ℂ => g0 (u - z) * φ u) (x + z) := by
      intro x; simp
    simp_rw [e]
    rw [integral_add_right_eq_self (fun u : ℂ => g0 (u - z) * φ u) z, one_pow, one_mul]
  · show g0 (u - z) = _
    rw [heq _ hu1 hu2]
    simp [hG0]

/-- **Annulus identification, normalized field** (`ae_harm_eq_annHarm_at_of_modeVar` with the mode second
moments of a normalized whole-plane GFF). -/
theorem ae_harm_eq_annHarm_at [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) {z : ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (H : IsMarkovDecomp P h (Blueprint.annulus z a b) hhar hz) :
    ∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, HarmonicOnNhd g {u : ℂ | a < ‖u - z‖ ∧ ‖u - z‖ < b} ∧
      IsFunOn (Blueprint.annulus z a b) (restrictTo (Blueprint.annulus z a b) (hhar ω)) g ∧
      ∀ u : ℂ, a < ‖u - z‖ → ‖u - z‖ < b → g u = annHarm (h ω) z a b u :=
  ae_harm_eq_annHarm_at_of_modeVar hh.1 (modeVar_affineComp_one hh z) ha hab H

end Trace
