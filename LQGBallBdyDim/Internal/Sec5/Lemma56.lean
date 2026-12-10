import LQGBallBdyDim.Internal.Sec5.Lemma56Harm
import LQGBallBdyDim.Internal.Sec5.Lemma56Cond7

/-!
# Lemma 5.6

Gwynne, arXiv:1909.08588, Lemma 5.6 (`source/paper.txt` L2329-L2359), audits S3-04, S2-Q1.

**Lemma 5.6.** Let `R > 0`.  If `K` is large enough (depending only on `R`, `α`, `γ`), then a.s. whenever
`E^n(z)` (with `K = A`, i.e. for `p.withK`) occurs, `E^n(z; h + xφ_{z,1})` occurs (for `p`, i.e. with the
constant `K`) for each `x ∈ [0, R]`.

* `lemma_5_6_det` : the deterministic statement at a field `f` with Weyl scaling (`WeylScalingAt p f`) and
  regular circle traces (`TraceRegOn f z radiusSet`), for every `x ∈ [0, R]` simultaneously, and for `c7` of
  trace form (`c7 = traceIn (1/3) ⁻¹' S`: `cond7T`, `c7can`).  The constants: `K ≥ A + R`, `K ≥ A e^{ξR}`,
  `K ≥ A + R |(φ,φ)_∇|`.
* `ae_lemma_5_6` : the almost sure form for a whole-plane GFF `h` and a strong LQG metric.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable {z : ℂ} {f : DistC} {x : ℝ}

theorem cond1_withK (p : EvPar) (z : ℂ) (j : ℕ) : cond1 p.withK z j = cond1 p z j := rfl
theorem cond3_withK (p : EvPar) (z : ℂ) (j : ℕ) : cond3 p.withK z j = cond3 p z j := rfl
theorem cond4_withK (p : EvPar) (z : ℂ) (j : ℕ) : cond4 p.withK z j = cond4 p z j := rfl
theorem cond8_withK (p : EvPar) (z : ℂ) (j : ℕ) : cond8 p.withK z j = cond8 p z j := rfl
theorem cond9Out_withK (p : EvPar) (z : ℂ) (j : ℕ) : cond9Out p.withK z j = cond9Out p z j := rfl
theorem cond9In_withK (p : EvPar) (z : ℂ) (j : ℕ) : cond9In p.withK z j = cond9In p z j := rfl
theorem Hout_withK (p : EvPar) (z : ℂ) (j : ℕ) : Hout p.withK z j = Hout p z j := rfl
theorem Hin_withK (p : EvPar) (z : ℂ) (j : ℕ) : Hin p.withK z j = Hin p z j := rfl
theorem cond10_withK (p : EvPar) (μ : Measure DistC) (z : ℂ) (j : ℕ) :
    cond10 p.withK μ z j = cond10 p μ z j := rfl
theorem cond10Zero_withK (p : EvPar) (μ : Measure DistC) (z : ℂ) :
    cond10Zero p.withK μ z = cond10Zero p μ z := rfl
theorem cond1Zero_withK (p : EvPar) (z : ℂ) : cond1Zero p.withK z = cond1Zero p z := rfl

/-- **Lemma 5.6, deterministic form.** -/
theorem lemma_5_6_det (p : EvPar) (μ : Measure DistC) {S : Set (ℕ × Bool → ℝ)}
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' S) {n : ℕ} {R : ℝ}
    (hA : 0 ≤ p.A) (hξ : 0 ≤ xiGamma p.γ) (hK1 : p.A + R ≤ p.K)
    (hK2 : p.A * Real.exp (xiGamma p.γ * R) ≤ p.K) (hK3 : p.A + R * |dirSelf z| ≤ p.K)
    (hS : TraceRegOn f z radiusSet) (hW : WeylScalingAt p f) (hx : x ∈ Icc (0 : ℝ) R)
    (hf : f ∈ En p.withK μ c7 n z) : shiftBy f (phiZJ z 1) x ∈ En p μ c7 n z := by
  obtain ⟨hx0, hxR⟩ := hx
  obtain ⟨hz0, hfm⟩ := hf
  refine ⟨?_, ?_⟩
  · -- the scale-0 event
    obtain ⟨⟨⟨h1, h8⟩, h9⟩, h10⟩ := hz0
    refine ⟨⟨⟨?_, cond8_shift p hS h8⟩, cond9Out_shift p hS h9⟩, ?_⟩
    · exact (cond1Zero_shift p hS).2 h1
    · exact (cond10Zero_shift_iff p μ hS).2 h10
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    obtain ⟨⟨hE, hHout⟩, hHin⟩ := hfm j hj
    obtain ⟨⟨⟨⟨hE16, h7⟩, h8⟩, h9⟩, h10⟩ := hE
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hE16
    obtain ⟨h9o, h9i⟩ := h9
    have c5 : shiftBy f (phiZJ z 1) x ∈ cond5 p z j := by
      by_cases hj2 : j = 1
      · subst hj2; exact cond5_shift_one p hx0 hxR hK3 h5
      · exact cond5_shift_ge_two p (by omega) h5
    have e16 : shiftBy f (phiZJ z 1) x ∈ Ezj16 p z j :=
      ⟨⟨⟨⟨⟨cond1_shift p hS hj1 h1, cond2_shift p hS hj1 hx0 hxR hK1 hA h2⟩,
        cond3_shift p hj1 hξ hx0 hW h3⟩, cond4_shift p hS hξ hx0 hW h4⟩, c5⟩,
        cond6_shift p hj1 hS hξ hx0 hxR hA hK2 hW h6⟩
    have eE : shiftBy f (phiZJ z 1) x ∈ Ezj p μ c7 z j :=
      ⟨⟨⟨⟨e16, (cond7Ev_shift_iff hc7 hS hj1).2 h7⟩, cond8_shift p hS h8⟩,
        ⟨cond9Out_shift p hS h9o, cond9In_shift p hS h9i⟩⟩, (cond10_shift_iff p μ hS hj1).2 h10⟩
    exact ⟨⟨eE, Hout_shift p hS hW (j - 1) hHout⟩, Hin_shift p hS hW (j - 1) hHin⟩

/-- **Lemma 5.6, almost sure form**: for a normalized (or any) whole-plane GFF `h` and a strong LQG metric `p.D`,
a.s., for every `n` and every `x ∈ [0, R]` simultaneously, `E^n(z)` (with `K = A`) implies `E^n(z; h + xφ_{z,1})`. -/
theorem ae_lemma_5_6 (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) (μ : Measure DistC)
    {S : Set (ℕ × Bool → ℝ)} {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc7 : c7 = Trace.traceIn (1 / 3) ⁻¹' S) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsWholePlaneGFF h P) (z : ℂ) {R : ℝ}
    (hA : 0 ≤ p.A) (hξ : 0 ≤ xiGamma p.γ) (hK1 : p.A + R ≤ p.K)
    (hK2 : p.A * Real.exp (xiGamma p.γ * R) ≤ p.K) (hK3 : p.A + R * |dirSelf z| ≤ p.K) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) R, h ω ∈ En p.withK μ c7 n z →
      shiftBy (h ω) (phiZJ z 1) x ∈ En p μ c7 n z := by
  filter_upwards [ae_traceRegOn hh z countable_radiusSet,
    ae_weylAt hD P (LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh) p rfl rfl] with ω hS hW n x hx hf
  exact lemma_5_6_det p μ hc7 hA hξ hK1 hK2 hK3 hS hW hx hf

end LQGBallBdyDim
