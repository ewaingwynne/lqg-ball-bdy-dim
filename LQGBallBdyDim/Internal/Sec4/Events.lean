import LQGBallBdyDim.Internal.Sec4.HarmConds
import LQGBallBdyDim.Internal.Sec6.RN.Comparison

/-!
# §4.1: the events `E_{z,j}`, `E_{z,0}`, `E^n_m(z)` (definitions and measurability)

Gwynne, arXiv:1909.08588, §4.1 (`source/paper.txt` L1290-L1345, L1580-L1610), with AUTO-3/4/11 and
the conventions of `review/plans/S1-events-design.md`.

* Every event is a set of fields `Set DistC` (so it can be evaluated at `h` and at `h + xφ`, S2-Q1).
* Condition 7 is carried by a parameter `c7 : Set (DistOn (ballO 0 (1/3)))` (a measurable set of fields
  on `B_{1/3}(0)`: the paper's condition `RN ∈ [L⁻¹, L] for all f ∈ F_A` realised as the good set
  `cond7 lo hi L` of `Internal/Sec6/RN/Comparison.lean`); the event is the preimage of `c7` under the
  rescaled field `h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)` restricted to `B_{1/3}`.
* Condition 10 (AUTO-13) is the explicit conditional-probability event
  `{3/4 ≤ μ[1_{H^{out}_{z,j-1} ∩ H^{in}_{z,j}} | σ(traces of f - f_{ε_{j-1}}(z) on ∂B_{ε_j}(z), ∂B_{ε_{j-1}/3}(z))]}`
  for a probability measure `μ` on fields (the law of the whole-plane GFF), with the canonical
  (strongly measurable) version of the conditional expectation.  The σ-algebra is `annTraceSigma`, the
  pull-back along the two-circle trace map `annTrace`; by Markov this agrees a.s. with the paper's conditioning
  on the annulus field `annSigma`, and the event is a function of the two traces (`mem_cond10_iff_of_annTrace_eq`),
  hence invariant under shifts which vanish near the two circles (Lemma 5.6).
* The scale-0 event `E_{z,0}` conditions on the circle trace σ-algebra `traceSigma z ε_0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable (p : EvPar)

/-! ### σ-algebras -/

/-- `σ((f - f_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})` -/
def annSigma (z : ℂ) (j : ℕ) : MeasurableSpace DistC :=
  MeasurableSpace.comap (fun f : DistC => restrictTo (Blueprint.annulus z (epsJ j) (epsJ (j - 1) / 3))
    (centerAt (epsJ (j - 1)) z f)) inferInstance

theorem annSigma_le (z : ℂ) (j : ℕ) : annSigma z j ≤ (inferInstance : MeasurableSpace DistC) :=
  ((measurable_restrictTo _).comp (measurable_centerAt _ z)).comap_le

/-- the circle-trace σ-algebra of `∂B_r(z)`: the circle average and all Fourier modes (S2-G2) -/
def traceSigma (z : ℂ) (r : ℝ) : MeasurableSpace DistC :=
  MeasurableSpace.comap (fun f : DistC =>
    ((circleAvg f r z, fun k => cmode f z r k), fun k => smode f z r k)) inferInstance

theorem measurable_trace (z : ℂ) (r : ℝ) : Measurable fun f : DistC =>
    ((circleAvg f r z, fun k => cmode f z r k), fun k => smode f z r k) :=
  ((measurable_circleAvg_left r z).prodMk (measurable_pi_iff.2 fun k => measurable_cmode z r k)).prodMk
    (measurable_pi_iff.2 fun k => measurable_smode z r k)

theorem traceSigma_le (z : ℂ) (r : ℝ) : traceSigma z r ≤ (inferInstance : MeasurableSpace DistC) :=
  (measurable_trace z r).comap_le

/-- the trace of a field on `∂B_r(z)`: circle average and the cosine and sine modes -/
def circTrace (z : ℂ) (r : ℝ) (f : DistC) : (ℝ × (ℕ → ℝ)) × (ℕ → ℝ) :=
  ((circleAvg f r z, fun k => cmode f z r k), fun k => smode f z r k)

theorem measurable_circTrace (z : ℂ) (r : ℝ) : Measurable (circTrace z r) := measurable_trace z r

theorem traceSigma_eq_comap (z : ℂ) (r : ℝ) :
    traceSigma z r = MeasurableSpace.comap (circTrace z r) inferInstance := rfl

/-- the pair of traces of the centred field `f - f_{ε_{j-1}}(z)` on `∂B_{ε_j}(z)` and `∂B_{ε_{j-1}/3}(z)` -/
def annTrace (z : ℂ) (j : ℕ) (f : DistC) :
    ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) :=
  (circTrace z (epsJ j) (centerAt (epsJ (j - 1)) z f),
    circTrace z (epsJ (j - 1) / 3) (centerAt (epsJ (j - 1)) z f))

theorem measurable_annTrace (z : ℂ) (j : ℕ) : Measurable (annTrace z j) :=
  ((measurable_circTrace z _).comp (measurable_centerAt _ z)).prodMk
    ((measurable_circTrace z _).comp (measurable_centerAt _ z))

/-- `σ(traces of (f - f_{ε_{j-1}}(z)) on ∂B_{ε_j}(z) and ∂B_{ε_{j-1}/3}(z))` (AUTO-13) -/
def annTraceSigma (z : ℂ) (j : ℕ) : MeasurableSpace DistC :=
  MeasurableSpace.comap (annTrace z j) inferInstance

theorem annTraceSigma_le (z : ℂ) (j : ℕ) :
    annTraceSigma z j ≤ (inferInstance : MeasurableSpace DistC) :=
  (measurable_annTrace z j).comap_le

/-! ### Conditions 7 and 10 -/

/-- Condition 7: the rescaled field `h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)` restricted to `B_{1/3}(0)` lies in `c7`. -/
def cond7Ev (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) (j : ℕ) : Set DistC :=
  {f | restrictTo (ballO 0 (1 / 3)) (rescaledField (epsJ (j - 1)) z f) ∈ c7}

theorem measurable_rescaledField (r : ℝ) (z : ℂ) : Measurable (rescaledField r z) := by
  unfold rescaledField addConst
  exact measurable_addFun.comp ((measurable_affineComp r z).prodMk
    (ContinuousMap.continuous_const'.measurable.comp (measurable_circleAvg_left r z).neg))

theorem measurableSet_cond7Ev {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc : MeasurableSet c7) (z : ℂ)
    (j : ℕ) : MeasurableSet (cond7Ev c7 z j) :=
  ((measurable_restrictTo _).comp (measurable_rescaledField _ z)) hc

/-- Condition 10 for `j ≥ 1` (AUTO-13):
`μ[1_{H^{out}_{z,j-1} ∩ H^{in}_{z,j}} | σ(traces of f - f_{ε_{j-1}}(z) on ∂B_{ε_j}(z), ∂B_{ε_{j-1}/3}(z))] ≥ 3/4`
(`μ` = law of the field; canonical strongly measurable version of the conditional expectation). -/
def cond10 (μ : Measure DistC) (z : ℂ) (j : ℕ) : Set DistC :=
  {f | (3 / 4 : ℝ) ≤
    (μ[(Hout p z (j - 1) ∩ Hin p z j).indicator (fun _ => (1 : ℝ)) | annTraceSigma z j]) f}

theorem measurableSet_cond10 (μ : Measure DistC) (z : ℂ) (j : ℕ) : MeasurableSet (cond10 p μ z j) :=
  annTraceSigma_le z j _ (measurableSet_le measurable_const
    ((stronglyMeasurable_condExp (m := annTraceSigma z j)).measurable))

/-- the canonical version of the conditional expectation given `annTraceSigma` is a function of the traces -/
theorem condExp_annTrace_eq (μ : Measure DistC) (X : DistC → ℝ) (z : ℂ) (j : ℕ) {f g : DistC}
    (hfg : annTrace z j f = annTrace z j g) :
    (μ[X | annTraceSigma z j]) f = (μ[X | annTraceSigma z j]) g :=
  (stronglyMeasurable_condExp (m := annTraceSigma z j)).measurable.factorsThrough hfg

/-- condition 10 is a function of the two traces: it is unchanged under any modification of the field
which leaves the traces of the centred field on `∂B_{ε_j}(z)` and `∂B_{ε_{j-1}/3}(z)` unchanged -/
theorem mem_cond10_iff_of_annTrace_eq (μ : Measure DistC) (z : ℂ) (j : ℕ) {f g : DistC}
    (hfg : annTrace z j f = annTrace z j g) : f ∈ cond10 p μ z j ↔ g ∈ cond10 p μ z j := by
  simp only [cond10, mem_ofPred_eq]
  rw [condExp_annTrace_eq μ _ z j hfg]

/-- Doob-Dynkin: the conditional probability in condition 10 is a Borel function of the two traces -/
theorem exists_cond10_factor (μ : Measure DistC) (z : ℂ) (j : ℕ) :
    ∃ Φ : (((ℝ × (ℕ → ℝ)) × (ℕ → ℝ)) × ((ℝ × (ℕ → ℝ)) × (ℕ → ℝ))) → ℝ, Measurable Φ ∧
      cond10 p μ z j = annTrace z j ⁻¹' (Φ ⁻¹' Ici (3 / 4)) := by
  obtain ⟨Φ, hΦ, e⟩ := Measurable.exists_eq_measurable_comp
    (stronglyMeasurable_condExp (m := annTraceSigma z j)
      (μ := μ) (f := (Hout p z (j - 1) ∩ Hin p z j).indicator (fun _ => (1 : ℝ)))).measurable
  refine ⟨Φ, hΦ, ?_⟩
  ext f
  simp only [cond10, mem_ofPred_eq, mem_preimage, mem_Ici]
  rw [show (μ[(Hout p z (j - 1) ∩ Hin p z j).indicator (fun _ => (1 : ℝ)) | annTraceSigma z j]) f =
    Φ (annTrace z j f) from congrFun e f]

/-- Condition 10 for `E_{z,0}`: `μ[1_{H^{in}_{z,0}} | σ(f|_{∂B_{ε_0}(z)})] ≥ 3/4`. -/
def cond10Zero (μ : Measure DistC) (z : ℂ) : Set DistC :=
  {f | (3 / 4 : ℝ) ≤ (μ[(Hin p z 0).indicator (fun _ => (1 : ℝ)) | traceSigma z (epsJ 0)]) f}

theorem measurableSet_cond10Zero (μ : Measure DistC) (z : ℂ) : MeasurableSet (cond10Zero p μ z) :=
  traceSigma_le z _ _ (measurableSet_le measurable_const
    ((stronglyMeasurable_condExp (m := traceSigma z (epsJ 0))).measurable))

/-! ### The events -/

/-- the conditions 1-6 of `E_{z,j}` -/
def Ezj16 (z : ℂ) (j : ℕ) : Set DistC :=
  cond1 p z j ∩ cond2 p z j ∩ cond3 p z j ∩ cond4 p z j ∩ cond5 p z j ∩ cond6 p z j

/-- the event `E_{z,j}` (`j ≥ 1`) of §4.1.1: conditions 1-10. -/
def Ezj (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) (j : ℕ) : Set DistC :=
  Ezj16 p z j ∩ cond7Ev c7 z j ∩ cond8 p z j ∩ cond9 p z j ∩ cond10 p μ z j

/-- Condition 1 of `E_{z,0}`: `|f_{ε_0}(z)| ≤ A` (paper.txt L1594). -/
def cond1Zero (z : ℂ) : Set DistC :=
  {f | |circleAvg f (epsJ 0) z| ≤ p.A}

theorem measurableSet_cond1Zero (z : ℂ) : MeasurableSet (cond1Zero p z) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_circleAvg_left (epsJ 0) z)) measurable_const

/-- the scale-0 event `E_{z,0}`: conditions 1, 7 (as (4.7)), 9, 10. -/
def Ez0 (μ : Measure DistC) (z : ℂ) : Set DistC :=
  cond1Zero p z ∩ cond8 p z 0 ∩ cond9Out p z 0 ∩ cond10Zero p μ z

theorem Ez0_circleAvg_le {μ : Measure DistC} {z : ℂ} {f : DistC} (h : f ∈ Ez0 p μ z) :
    |circleAvg f (epsJ 0) z| ≤ p.A :=
  h.1.1.1

/-- `E^n_m(z) = ⋂_{j=m}^n E_{z,j} ∩ H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}` (4.9); the whole space if `m > n`. -/
def Enm (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (n m : ℕ) (z : ℂ) : Set DistC :=
  {f | ∀ j ∈ Finset.Icc m n, f ∈ Ezj p μ c7 z j ∩ Hout p z (j - 1) ∩ Hin p z (j - 1)}

/-- `E^n(z) = E_{z,0} ∩ E^n_1(z)` (4.9); `E^0(z) = E_{z,0}`. -/
def En (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (n : ℕ) (z : ℂ) : Set DistC :=
  Ez0 p μ z ∩ Enm p μ c7 n 1 z

theorem Enm_of_lt (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) {n m : ℕ} (h : n < m)
    (z : ℂ) : Enm p μ c7 n m z = univ := by
  ext f
  simp only [Enm, mem_setOf_eq, mem_univ, iff_true]
  intro j hj
  exact absurd (Finset.mem_Icc.1 hj) (by omega)

theorem En_zero (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) :
    En p μ c7 0 z = Ez0 p μ z := by
  simp [En, Enm_of_lt p μ c7 (Nat.zero_lt_one) z]

/-! ### Measurability (the part not involving `H^{out}`, `H^{in}`) -/

theorem borelOnLen_Ezj16 (hD : Measurable p.D) (z : ℂ) (j : ℕ) : GM.BorelOnLen p.D (Ezj16 p z j) := by
  refine ((((((GM.borelOnLen_of_measurableSet _ (measurableSet_cond1 p z j)).inter
    (GM.borelOnLen_of_measurableSet _ (measurableSet_cond2 p z j))).inter (borelOnLen_cond3 p hD z j)).inter
    (GM.borelOnLen_of_measurableSet _ (measurableSet_cond4 p hD z j))).inter
    (GM.borelOnLen_of_measurableSet _ (measurableSet_cond5 p z j))).inter (borelOnLen_cond6 p hD z j))

theorem borelOnLen_Ezj (hD : Measurable p.D) (μ : Measure DistC) {c7 : Set (DistOn (ballO 0 (1 / 3)))}
    (hc : MeasurableSet c7) (z : ℂ) (j : ℕ) : GM.BorelOnLen p.D (Ezj p μ c7 z j) :=
  ((((borelOnLen_Ezj16 p hD z j).inter (GM.borelOnLen_of_measurableSet _ (measurableSet_cond7Ev hc z j))).inter
    (GM.borelOnLen_of_measurableSet _ (measurableSet_cond8 p z j))).inter
    (GM.borelOnLen_of_measurableSet _ (measurableSet_cond9 p z j))).inter
    (GM.borelOnLen_of_measurableSet _ (measurableSet_cond10 p μ z j))

theorem measurableSet_Ez0 (μ : Measure DistC) (z : ℂ) : MeasurableSet (Ez0 p μ z) :=
  (((measurableSet_cond1Zero p z).inter (measurableSet_cond8 p z 0)).inter
    (measurableSet_cond9Out p z 0)).inter (measurableSet_cond10Zero p μ z)

end LQGBallBdyDim
