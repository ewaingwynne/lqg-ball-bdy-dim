import LQGBallBdyDim.Internal.Sec6.Trace.ModeFacts
import LQGBallBdyDim.Internal.Sec6.Trace.TraceHarm
import LQGBallBdyDim.Internal.Sec6.Trace.IndepDecomp
import LQGBallBdyDim.Infrastructure.GFF.WholePlaneMarkov
import LQGMetric.Field.CircleAvgGaussLim
import LQGBallBdyDim.Internal.Sec4.Modes.CircleLocal
import LQGMetric.Papers.GM.S2.SpatialIndepAsm1

/-!
# The Markov harmonic part on a disc is the harmonic extension of the circle modes

Gwynne, arXiv:1909.08588, §4.1.1 (`source/paper.txt` L1272-L1290: "the harmonic part of `h|_{B}` is the
harmonic extension of the values of `h` on `∂B`"), Lemma A.1, and the proof of Lemma 4.4.

Let `h` be a normalized whole-plane GFF, `0 < ρ`, and `h = 𝔥 + h̊` a Markov decomposition on `B_ρ(0)`
(`IsMarkovDecomp`; it exists for `ρ < 1`).  Then almost surely

* `ae_traceIn_harm_eq_bdy` : the inner trace (limiting Fourier coefficients) of `𝔥|_B` is the family of
  modes of `h` on the circle `∂B_ρ(0)` (`bdyTrace ρ h`);
* `ae_traceHarm_bdy` : `𝔥|_B` is the Fourier series with these coefficients (`traceHarm ρ (bdyTrace ρ h)`);
* `ae_traceConv_zero` : the zero-boundary part has zero trace.

Route: for `r < ρ` the mode of `h` at radius `r` is `A + B`, `A = (r/ρ)^k y_k(𝔥)` measurable w.r.t. the
field outside `B` and `B` (the mode of `h̊`) a centred Gaussian independent of it; the covariances of the
modes of `h` then force `y_k(𝔥) = mode_k(h, ρ)` (`IndepDecomp.lean`).  No zero-boundary covariance and no
statement about mass of `h̊` on the circle is used.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace
open InnerProductSpace
open LQGMetric LQGMetric.CircleAvg
open LQGMetric.Blueprint (ballO fieldSigma fieldSigmaClosed nbhdO)

namespace LQGBallBdyDim

namespace Trace

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h hhar hz : Ω → DistC} {ρ : ℝ}

/-- the inner limit at radius `trR ρ m` -/
def innerLim (ρ : ℝ) (i : ℕ × Bool) (m : ℕ) (x : DistOn (ballO 0 ρ)) : ℝ :=
  limUnder atTop fun n : ℕ => x (trTest ρ i m n)

theorem measurable_innerLim (ρ : ℝ) (i : ℕ × Bool) (m : ℕ) : Measurable (innerLim ρ i m) :=
  (StronglyMeasurable.limUnder (l := atTop) fun n =>
    (measurable_distOn_apply (trTest ρ i m n)).stronglyMeasurable).measurable

omit [MeasurableSpace Ω] in
/-- the modes of the field on `∂B_ρ(0)` are measurable w.r.t. the field outside `B_ρ(0)` -/
theorem measurable_mode_outside (h : Ω → DistC) (ρ : ℝ) (i : ℕ × Bool) :
    Measurable[fieldSigmaClosed h ((ballO 0 ρ : Opens ℂ) : Set ℂ)ᶜ]
      fun ω => circlePair (h ω) 0 ρ (trW i) := by
  intro s hs
  unfold fieldSigmaClosed
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  have hsub : sphere (0 : ℂ) |ρ| ⊆ ((ballO 0 ρ : Opens ℂ) : Set ℂ)ᶜ := by
    intro x hx hxb
    have h1 : dist x 0 = |ρ| := hx
    have h2 : dist x 0 < ρ := hxb
    linarith [le_abs_self ρ]
  have hle : nbhdO ε (sphere (0 : ℂ) |ρ|) ≤ nbhdO ε ((ballO 0 ρ : Opens ℂ) : Set ℂ)ᶜ :=
    fun _ hx => Metric.thickening_subset_of_subset ε hsub hx
  exact GM.fieldSigma_mono h hle _ (measurable_circlePair_fieldSigma h 0 ρ (continuous_trW i) hε hs)

/-- the harmonic part: its harmonic function and limiting Fourier coefficients -/
theorem ae_harm_data (hρ : 0 < ρ) (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, ∃ (g : ℂ → ℝ) (y : ℕ × Bool → ℝ), HarmonicOnNhd g (ball 0 ρ) ∧
      IsFunOn (ballO 0 ρ) (restrictTo (ballO 0 ρ) (hhar ω)) g ∧
      (∀ r : ℝ, 0 < r → r < ρ → ∀ i : ℕ × Bool, circInt g r i = (r / ρ) ^ i.1 * y i) ∧
      ∀ u ∈ ball (0 : ℂ) ρ, HasSum (recTerm ρ y u) (g u - y (0, true)) := by
  filter_upwards [H.2.1] with ω hω
  obtain ⟨g, hg, hfun⟩ := hω
  obtain ⟨y, hy, hsum⟩ := exists_harm_coeffs hρ hg
  exact ⟨g, y, hg, hfun, hy, hsum⟩

theorem ae_tendsto_restrictTo_trTest (hh : IsWholePlaneGFF h P) (hρ : 0 < ρ) (i : ℕ × Bool) :
    ∀ᵐ ω ∂P, ∀ m : ℕ, Tendsto (fun n => restrictTo (ballO 0 ρ) (h ω) (trTest ρ i m n)) atTop
      (𝓝 (circlePair (h ω) 0 (trR ρ m) (trW i))) := by
  rw [ae_all_iff]; intro m
  filter_upwards [ae_tendsto_circlePairN_trW hh i (trR_pos hρ m)] with ω hω
  exact hω.congr' ((eventually_restrictTo_trTest hρ (h ω) i m).mono fun n hn => hn.symm)

/-- the second-moment facts about the circle modes (centre `0`) which the identification of the Markov
harmonic part uses: the modes are square integrable and centred, and `Var((ρ/r)^k mode_k(r) - mode_k(ρ))`
tends to `0` as `r ↑ ρ` along `trR ρ m`.  Satisfied by every normalized whole-plane GFF
(`IsNormalizedWPGFF.modeMoments`) and by its translates (`CentreMarkov.lean`). -/
structure ModeMoments (h : Ω → DistC) (P : Measure Ω) : Prop where
  memLp : ∀ (i : ℕ × Bool) {r : ℝ}, 0 < r →
    MemLp (fun ω => circlePair (h ω) 0 r (trW i)) 2 P ∧ ∫ ω, circlePair (h ω) 0 r (trW i) ∂P = 0
  var : ∀ (i : ℕ × Bool) {ρ : ℝ}, 0 < ρ →
    Tendsto (fun m => Var[fun ω => (ρ / trR ρ m) ^ i.1 * circlePair (h ω) 0 (trR ρ m) (trW i) -
      circlePair (h ω) 0 ρ (trW i); P]) atTop (𝓝 0)

/-- satisfiability of `ModeMoments` -/
theorem modeMoments_of_normalized [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) :
    ModeMoments h P :=
  ⟨fun i _ hr => memLp_mode hh i hr, fun i _ hρ => tendsto_variance_mode hh i hρ⟩

/-- **Identification of the harmonic part**: its limiting Fourier coefficients are the modes of the
field on the circle (for fields with `ModeMoments`). -/
theorem ae_traceIn_harm_eq_bdy_of_moments [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hM : ModeMoments h P) (hρ : 0 < ρ) (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, traceIn ρ (restrictTo (ballO 0 ρ) (hhar ω)) = bdyTrace ρ (h ω) := by
  obtain ⟨Gv, hGv, hGae⟩ := H.determined
  suffices hs : ∀ i : ℕ × Bool, (fun ω => traceIn ρ (restrictTo (ballO 0 ρ) (Gv ω)) i) =ᵐ[P]
      fun ω => circlePair (h ω) 0 ρ (trW i) by
    filter_upwards [ae_all_iff.2 hs, hGae] with ω h1 h2
    funext i
    rw [h2]
    exact h1 i
  intro i
  have hZB := H.zeroBoundary
  -- the modes of the zero-boundary part at radius `trR ρ m`
  have key : ∀ᵐ ω ∂P, ∀ m : ℕ,
      Tendsto (fun n => restrictTo (ballO 0 ρ) (hz ω) (trTest ρ i m n)) atTop
        (𝓝 (circlePair (h ω) 0 (trR ρ m) (trW i) -
          (trR ρ m / ρ) ^ i.1 * traceIn ρ (restrictTo (ballO 0 ρ) (Gv ω)) i)) := by
    filter_upwards [ae_harm_data hρ H, ae_tendsto_restrictTo_trTest hh hρ i, hGae] with ω hd hf hG m
    obtain ⟨g, y, hg, hfun, hy, -⟩ := hd
    have htr := (traceConv_of_harmonic hρ hfun hg hy).traceIn_eq
    have h1 := tendsto_apply_cutTest_circW hfun hg (trR_pos hρ m) (trR_lt hρ m) i
    rw [hy _ (trR_pos hρ m) (trR_lt hρ m)] at h1
    rw [← hG, htr]
    refine ((hf m).sub h1).congr fun n => ?_
    have : restrictTo (ballO 0 ρ) (h ω) = restrictTo (ballO 0 ρ) (hhar ω) +
        restrictTo (ballO 0 ρ) (hz ω) := by rw [H.1 ω, GM.restrictTo_add_gm]
    rw [this]
    show restrictTo (ballO 0 ρ) (hhar ω) (trTest ρ i m n) + restrictTo (ballO 0 ρ) (hz ω) (trTest ρ i m n) -
      restrictTo (ballO 0 ρ) (hhar ω) (trTest ρ i m n) = _
    ring
  set B : ℕ → Ω → ℝ := fun m ω => innerLim ρ i m (restrictTo (ballO 0 ρ) (hz ω)) with hBdef
  have hBmeas : ∀ m, Measurable (B m) := fun m => (measurable_innerLim ρ i m).comp hZB.measurable
  have hBlim : ∀ m, ∀ᵐ ω ∂P,
      Tendsto (fun n => restrictTo (ballO 0 ρ) (hz ω) (trTest ρ i m n)) atTop (𝓝 (B m ω)) := by
    intro m
    filter_upwards [key] with ω hω
    have := hω m
    rw [show B m ω = _ from this.limUnder_eq]
    exact this
  have hBeq : ∀ m, B m =ᵐ[P] fun ω => circlePair (h ω) 0 (trR ρ m) (trW i) -
      (trR ρ m / ρ) ^ i.1 * traceIn ρ (restrictTo (ballO 0 ρ) (Gv ω)) i := by
    intro m
    filter_upwards [key] with ω hω
    exact (hω m).limUnder_eq
  have hBg : ∀ m, ∃ V : NNReal, P.map (B m) = gaussianReal 0 V := by
    intro m
    have hG : ∀ n, HasGaussianLaw (fun ω => restrictTo (ballO 0 ρ) (hz ω) (trTest ρ i m n)) P :=
      fun n => hZB.process.gaussian.hasGaussianLaw_eval (trTest ρ i m n)
    have hmap : ∀ n, P.map (fun ω => restrictTo (ballO 0 ρ) (hz ω) (trTest ρ i m n)) =
        gaussianReal 0 (Var[fun ω => restrictTo (ballO 0 ρ) (hz ω) (trTest ρ i m n); P]).toNNReal := by
      intro n
      rw [(hG n).map_eq_gaussianReal, hZB.process.centered]
    obtain ⟨V, -, hV⟩ := exists_gaussianReal_of_ae_tendsto (fun n => (hG n).aemeasurable)
      (hBmeas m).aemeasurable hmap (hBlim m)
    exact ⟨V, hV⟩
  refine ae_eq_of_indep_decomp (𝒢 := fieldSigmaClosed h ((ballO 0 ρ : Opens ℂ) : Set ℂ)ᶜ)
    (M := fun m ω => circlePair (h ω) 0 (trR ρ m) (trW i)) (B := B)
    (c := fun m => (ρ / trR ρ m) ^ i.1) ?_ (measurable_mode_outside h ρ i) (hM.memLp i hρ).1
    (hM.memLp i hρ).2 (fun m => (hM.memLp i (trR_pos hρ m)).1)
    (fun m => (hM.memLp i (trR_pos hρ m)).2) (fun m => ?_) (fun m => ?_) (fun m => ?_)
    (fun m => ?_) (hM.var i hρ)
  · exact (measurable_pi_apply i).comp ((measurable_traceIn ρ).comp
      ((measurable_restrictTo _).comp hGv))
  · obtain ⟨V, hV⟩ := hBg m
    exact (gaussianReal_facts (hBmeas m).aemeasurable hV).2
  · obtain ⟨V, hV⟩ := hBg m
    exact integral_eq_zero_of_map_gaussian (hBmeas m).aemeasurable hV
  · refine indep_of_indep_of_le_right H.indep_outside.symm ?_
    have hc : Measurable fun f : DistC => innerLim ρ i m (restrictTo (ballO 0 ρ) f) :=
      (measurable_innerLim ρ i m).comp (measurable_restrictTo _)
    rw [show B m = (fun f : DistC => innerLim ρ i m (restrictTo (ballO 0 ρ) f)) ∘ hz from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hc.comap_le
  · filter_upwards [hBeq m] with ω hω
    rw [hω]
    have hr := trR_pos hρ m
    have hprod : (ρ / trR ρ m) ^ i.1 * (trR ρ m / ρ) ^ i.1 = 1 := by
      rw [← mul_pow]
      have : ρ / trR ρ m * (trR ρ m / ρ) = 1 := by field_simp
      rw [this, one_pow]
    have : (ρ / trR ρ m) ^ i.1 * ((trR ρ m / ρ) ^ i.1 * traceIn ρ (restrictTo (ballO 0 ρ) (Gv ω)) i) =
        traceIn ρ (restrictTo (ballO 0 ρ) (Gv ω)) i := by rw [← mul_assoc, hprod, one_mul]
    linarith

/-- **Identification of the harmonic part**: its limiting Fourier coefficients are the modes of the
field on the circle. -/
theorem ae_traceIn_harm_eq_bdy [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (hρ : 0 < ρ)
    (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, traceIn ρ (restrictTo (ballO 0 ρ) (hhar ω)) = bdyTrace ρ (h ω) :=
  ae_traceIn_harm_eq_bdy_of_moments hh.1 (modeMoments_of_normalized hh) hρ H

/-- the trace of the harmonic part exists and is the trace of the field on the circle -/
theorem ae_traceConv_harm [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (hρ : 0 < ρ)
    (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, TraceConv ρ (restrictTo (ballO 0 ρ) (hhar ω)) (bdyTrace ρ (h ω)) := by
  filter_upwards [ae_harm_data hρ H, ae_traceIn_harm_eq_bdy hh hρ H] with ω hd he
  obtain ⟨g, y, hg, hfun, hy, -⟩ := hd
  have hc := traceConv_of_harmonic hρ hfun hg hy
  rw [← he, hc.traceIn_eq]
  exact hc

/-- **The harmonic part is the Fourier series of the modes of the field on the circle.** -/
theorem ae_traceHarm_bdy [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (hρ : 0 < ρ)
    (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, traceHarm ρ (bdyTrace ρ (h ω)) = restrictTo (ballO 0 ρ) (hhar ω) := by
  filter_upwards [ae_harm_data hρ H, ae_traceIn_harm_eq_bdy hh hρ H] with ω hd he
  obtain ⟨g, y, hg, hfun, hy, hsum⟩ := hd
  have hc := traceConv_of_harmonic hρ hfun hg hy
  rw [← he, hc.traceIn_eq]
  exact traceHarm_of_harmonic hρ hfun hg hy hsum

/-- the zero-boundary part has zero trace -/
theorem ae_traceConv_zero [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P) (hρ : 0 < ρ)
    (H : IsMarkovDecomp P h (ballO 0 ρ) hhar hz) :
    ∀ᵐ ω ∂P, TraceConv ρ (restrictTo (ballO 0 ρ) (hz ω)) 0 := by
  filter_upwards [ae_traceConv_harm hh hρ H, ae_traceConv_field hh.1 hρ] with ω h1 h2
  have := h2.sub h1
  rw [sub_self] at this
  have e : restrictTo (ballO 0 ρ) (h ω) - restrictTo (ballO 0 ρ) (hhar ω) =
      restrictTo (ballO 0 ρ) (hz ω) := by
    rw [H.1 ω, GM.restrictTo_add_gm]; abel
  rwa [e] at this

end Trace

end LQGBallBdyDim
