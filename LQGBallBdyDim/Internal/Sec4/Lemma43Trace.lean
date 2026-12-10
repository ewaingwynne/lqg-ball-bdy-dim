import LQGBallBdyDim.Internal.Sec4.Lemma43Harm

/-!
# Lemma 4.3 (locality), condition 10 (AUTO-13)

Gwynne, arXiv:1909.08588, Lemma 4.3 (`source/paper.txt` L1441-L1457) for condition 10 of `E_{z,j}`, in the
trace form of AUTO-13: the event is the preimage of a Borel set under the two-circle trace map `annTrace`
(Doob-Dynkin, `exists_cond10_factor`), and the traces of `h - h_{ε_{j-1}}(z)` on the two boundary circles of
the annulus `A_{ε_j,ε_{j-1}/3}(z)` are a.s. equal to `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`-measurable
functions (collar locality of GT1: `exists_measurable_cmode_annSigma`, `measurable_centered_circleAvg`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- the preimage of a measurable set under a map a.e. equal to a measurable map for `comap h m'` is an
`AEEventIn` -/
theorem aeEventIn_preimage_of_ae_eq {Y : Type*} [MeasurableSpace Y] (m' : MeasurableSpace DistC)
    {T F : Ω → Y} (hF : Measurable[MeasurableSpace.comap h m'] F) (e : T =ᵐ[P] F) {S : Set Y}
    (hS : MeasurableSet S) : AEEventIn P (MeasurableSpace.comap h m') (T ⁻¹' S) := by
  refine ⟨F ⁻¹' S, hF hS, ?_⟩
  exact Filter.eventuallyEqSet_iff.2 (by
    filter_upwards [e] with ω hω
    simp only [mem_preimage, hω])

theorem measurable_trace_mk {Ω' : Type} [MeasurableSpace Ω'] {F0 : Ω' → ℝ} {FC FS : ℕ → Ω' → ℝ}
    (h0 : Measurable F0) (hC : ∀ k, Measurable (FC k)) (hS : ∀ k, Measurable (FS k)) :
    Measurable fun ω => ((F0 ω, fun k => FC k ω), fun k => FS k ω) :=
  (h0.prodMk (measurable_pi_iff.2 hC)).prodMk (measurable_pi_iff.2 hS)

theorem measurable_pair_mk {Ω' : Type} [MeasurableSpace Ω'] {Y Y' : Type*} [MeasurableSpace Y]
    [MeasurableSpace Y'] {F1 : Ω' → Y} {F2 : Ω' → Y'} (h1 : Measurable F1) (h2 : Measurable F2) :
    Measurable fun ω => (F1 ω, F2 ω) := h1.prodMk h2

theorem exists_measurable_circTrace_annSigma (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j)
    {r : ℝ} (hr : r ∈ Icc (epsJ j) (epsJ (j - 1) / 3)) :
    ∃ F : Ω → (ℝ × (ℕ → ℝ)) × (ℕ → ℝ), Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => circTrace z r (centerAt (epsJ (j - 1)) z (h ω))) =ᵐ[P] F := by
  have hr0 : 0 < r := lt_of_lt_of_le (epsJ_pos _) hr.1
  obtain ⟨F0, hF0, e0⟩ := measurable_centered_circleAvg hh z hj hr
  have hC : ∀ k, ∃ F : Ω → ℝ, Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => cmode (centerAt (epsJ (j - 1)) z (h ω)) z r k) =ᵐ[P] F := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := exists_measurable_cmode_annSigma hh z hj hr hk
      refine ⟨F, hF, ?_⟩
      refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_) e
      show 2 * circlePair (centerAt (epsJ (j - 1)) z (h ω)) z r (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) = _
      unfold cmode
      rw [show (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) = modeW true k from rfl,
        circlePair_centerAt _ z (h ω) true hk z r]
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨fun ω => 2 * F0 ω, hF0.const_mul 2, ?_⟩
      filter_upwards [e0, ae_circleAvg_centerAt hh z (epsJ (j - 1)) hr0] with ω h1 h2
      unfold cmode
      have : (fun θ : ℝ => Real.cos (((0 : ℕ) : ℝ) * θ)) = fun _ => 1 := by
        funext θ; simp
      rw [this, circlePair_one, h2, ← h1]
  have hS : ∀ k, ∃ F : Ω → ℝ, Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => smode (centerAt (epsJ (j - 1)) z (h ω)) z r k) =ᵐ[P] F := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := exists_measurable_smode_annSigma hh z hj hr hk
      refine ⟨F, hF, ?_⟩
      refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_) e
      show 2 * circlePair (centerAt (epsJ (j - 1)) z (h ω)) z r (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) = _
      unfold smode
      rw [show (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) = modeW false k from rfl,
        circlePair_centerAt _ z (h ω) false hk z r]
    · have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨fun _ => 0, @measurable_const ℝ Ω _ (MeasurableSpace.comap h (annSigma z j)) 0, ?_⟩
      refine Filter.Eventually.of_forall fun ω => ?_
      unfold smode circlePair
      have : (fun θ : ℝ => Real.sin (((0 : ℕ) : ℝ) * θ)) = fun _ => 0 := by
        funext θ; simp
      rw [this]
      have h0 : circlePairN (centerAt (epsJ (j - 1)) z (h ω)) z r (fun _ => 0) = fun _ => 0 := by
        funext n; simp [circlePairN]
      show 2 * Filter.atTop.limUnder (circlePairN (centerAt (epsJ (j - 1)) z (h ω)) z r fun _ => 0) = 0
      rw [h0, (tendsto_const_nhds (x := (0 : ℝ))).limUnder_eq]
      simp
  choose FC hFC eC using hC
  choose FS hFS eS using hS
  refine ⟨fun ω => ((F0 ω, fun k => FC k ω), fun k => FS k ω), ?_, ?_⟩
  · exact @measurable_trace_mk Ω (MeasurableSpace.comap h (annSigma z j)) F0 FC FS hF0 hFC hFS
  · have h1 : ∀ᵐ ω ∂P, ∀ k, cmode (centerAt (epsJ (j - 1)) z (h ω)) z r k = FC k ω :=
      ae_all_iff.2 eC
    have h2 : ∀ᵐ ω ∂P, ∀ k, smode (centerAt (epsJ (j - 1)) z (h ω)) z r k = FS k ω :=
      ae_all_iff.2 eS
    filter_upwards [h1, h2, e0, ae_circleAvg_centerAt hh z (epsJ (j - 1)) hr0] with ω a1 a2 a3 a4
    unfold circTrace
    rw [a4, a3]
    simp only [Prod.mk.injEq, true_and]
    exact ⟨funext a1, funext a2⟩

/-- **Lemma 4.3, condition 10** (trace form, AUTO-13): `h ⁻¹' cond10` is a.s. an event of
`σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`. -/
theorem aeEventIn_cond10 (p : EvPar) (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (z : ℂ) {j : ℕ}
    (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond10 p μ z j) := by
  obtain ⟨Φ, hΦ, e⟩ := exists_cond10_factor p μ z j
  obtain ⟨F1, hF1, e1⟩ := exists_measurable_circTrace_annSigma hh z hj
    (r := epsJ j) ⟨le_rfl, epsJ_le_div_three hj⟩
  obtain ⟨F2, hF2, e2⟩ := exists_measurable_circTrace_annSigma hh z hj
    (r := epsJ (j - 1) / 3) ⟨epsJ_le_div_three hj, le_rfl⟩
  rw [e, ← preimage_comp]
  refine aeEventIn_preimage_of_ae_eq (annSigma z j) (T := fun ω => annTrace z j (h ω))
    (F := fun ω => (F1 ω, F2 ω))
    (@measurable_pair_mk Ω (MeasurableSpace.comap h (annSigma z j)) _ _ _ _ _ _ hF1 hF2) ?_ (hΦ measurableSet_Ici)
  filter_upwards [e1, e2] with ω a1 a2
  exact Prod.ext a1 a2

end LQGBallBdyDim
