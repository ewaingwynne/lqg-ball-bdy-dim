import LQGBallBdyDim.Internal.Sec4.Lemma415
import LQGBallBdyDim.Internal.Sec4.AeLemmas
import LQGBallBdyDim.Internal.Sec2.Lemma25Prob

/-!
# §5: the long-range events `G_{z,n}`, `𝒢^n(z)`, `F_C`, and the shift `h + xφ` (Notation 5.4)

Gwynne, arXiv:1909.08588, §5 (`source/paper.txt` L2193-L2330), audit S3-02, S3-03.

All events are sets of fields `f : DistC` (so that Notation 5.4 is just evaluation at the shifted field).

* `distOB p f z n = D_f(0, B_{ε_n}(z))` (real number; `setDist` of `{0}` and the ball is finite);
* `Gzn p s β z n = {D_f(0, B_{ε_n}(z)) ∈ [s, s + ε_n^β]}` (5.1);
* `calGn p μ c7 s β n z = E^n(z) ∩ G_{z,n}` (5.2);
* `FC p C = {D_f(∂B_{5/6}(0), ∂B_{7/8}(0)) ≥ C}` (5.6);
* `shiftBy f φ x = f + xφ` (Notation 5.4 for the shifts used in §5);
* `shiftSet f φ R G = {x ∈ [0, R] : f + xφ ∈ G}` and the Fubini identity `lintegral_shift_eq`:
  for `X` uniform on `[0, R]` and independent of `h`, `P[h ∈ E, h + Xφ ∈ G] = 𝔼[1_E(h) |shiftSet|/R]`
  (the conditional probability `P[h + Xφ ∈ G | h]` is `|shiftSet (h) φ R G| / R`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- `D_f(0, B_{ε_n}(z))` as a real number. -/
def distOB (p : EvPar) (f : DistC) (z : ℂ) (n : ℕ) : ℝ :=
  (Blueprint.setDist (p.D f) {0} (Metric.ball z (epsJ n))).toReal

/-- `G_{z,n} = {D_h(0, B_{ε_n}(z)) ∈ [s, s + ε_n^β]}` (5.1). -/
def Gzn (p : EvPar) (s β : ℝ) (z : ℂ) (n : ℕ) : Set DistC :=
  {f | distOB p f z n ∈ Icc s (s + epsJ n ^ β)}

/-- `𝒢^n(z) = E^n(z) ∩ G_{z,n}` (5.2). -/
def calGn (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) (s β : ℝ)
    (n : ℕ) (z : ℂ) : Set DistC :=
  En p μ c7 n z ∩ Gzn p s β z n

/-- `F_C = {D_h(∂B_{5/6}(0), ∂B_{7/8}(0)) ≥ C}` (5.6). -/
def FC (p : EvPar) (C : ℝ) : Set DistC :=
  {f | ENNReal.ofReal C ≤ Blueprint.setDist (p.D f) (sphere (0 : ℂ) (5 / 6)) (sphere (0 : ℂ) (7 / 8))}

/-- the shifted field `f + xφ` (Notation 5.4) -/
def shiftBy (f : DistC) (φ : TestC) (x : ℝ) : DistC := addFun f (x • testCont φ)

theorem shiftBy_zero (f : DistC) (φ : TestC) : shiftBy f φ 0 = f := by
  simp [shiftBy, GM.addFun_zero_eq]

/-- `{x ∈ [0, R] : f + xφ ∈ G}` -/
def shiftSet (f : DistC) (φ : TestC) (R : ℝ) (G : Set DistC) : Set ℝ :=
  {x | x ∈ Icc (0 : ℝ) R ∧ shiftBy f φ x ∈ G}

/-- `ε_n ≤ 1` and hence `ε_n^β ∈ (0, 1]` for `β ≥ 0`. -/
theorem epsJ_rpow_le_one {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : epsJ n ^ β ≤ 1 := by
  refine Real.rpow_le_one (epsJ_pos n).le ?_ hβ
  have := epsJ_le_third n; linarith

theorem epsJ_rpow_pos (β : ℝ) (n : ℕ) : 0 < epsJ n ^ β := Real.rpow_pos_of_pos (epsJ_pos n) β

/-! ### Measurability -/

theorem measurable_distOB {p : EvPar} (hD : Measurable p.D) (z : ℂ) (n : ℕ) :
    Measurable fun f => distOB p f z n :=
  ENNReal.measurable_toReal.comp ((GM.measurable_setDist _ _).comp hD)

theorem measurableSet_Gzn {p : EvPar} (hD : Measurable p.D) (s β : ℝ) (z : ℂ) (n : ℕ) :
    MeasurableSet (Gzn p s β z n) :=
  (measurable_distOB hD z n) measurableSet_Icc

theorem measurableSet_FC {p : EvPar} (hD : Measurable p.D) (C : ℝ) : MeasurableSet (FC p C) :=
  measurableSet_le measurable_const ((GM.measurable_setDist _ _).comp hD)

theorem measurable_shiftBy (φ : TestC) : Measurable fun q : DistC × ℝ => shiftBy q.1 φ q.2 := by
  have h1 : Measurable fun q : DistC × ℝ => (q.1, q.2 • testCont φ) :=
    measurable_fst.prodMk ((continuous_id.smul continuous_const).measurable.comp measurable_snd)
  exact measurable_addFun.comp h1

theorem measurableSet_shiftSet {G : Set DistC} (hG : MeasurableSet G) (f : DistC) (φ : TestC) (R : ℝ) :
    MeasurableSet (shiftSet f φ R G) := by
  have h : Measurable fun x : ℝ => shiftBy f φ x :=
    (measurable_shiftBy φ).comp (measurable_const.prodMk measurable_id)
  exact measurableSet_Icc.inter (h hG)

/-! ### The Fubini identity (conditional probability given `h`) -/

section Fubini

variable {Ω : Type*} [MeasurableSpace Ω] {h : Ω → DistC}

/-- For `X` uniform on `[0, R]` (Lebesgue measure on `[0, R]`, total mass `R`) and independent of `h`
(product measure), `P ⊗ Leb|_{[0,R]}[h ∈ E, h + Xφ ∈ G] = ∫_{h ∈ E} |{x ∈ [0, R] : h + xφ ∈ G}| dP`. -/
theorem lintegral_shift_eq {P : Measure Ω} [SFinite P] (hh : Measurable h) {E G : Set DistC}
    (hE : MeasurableSet E) (hG : MeasurableSet G) (φ : TestC) (R : ℝ) :
    (P.prod (volume.restrict (Icc (0 : ℝ) R))) {q : Ω × ℝ | h q.1 ∈ E ∧ shiftBy (h q.1) φ q.2 ∈ G} =
      ∫⁻ ω in h ⁻¹' E, volume (shiftSet (h ω) φ R G) ∂P := by
  have hS : MeasurableSet {q : Ω × ℝ | h q.1 ∈ E ∧ shiftBy (h q.1) φ q.2 ∈ G} := by
    refine (hE.preimage (hh.comp measurable_fst)).inter ?_
    exact ((measurable_shiftBy φ).comp ((hh.comp measurable_fst).prodMk measurable_snd)) hG
  rw [Measure.prod_apply hS, ← lintegral_indicator (hh hE)]
  refine lintegral_congr fun ω => ?_
  have hsec : ∀ ω, MeasurableSet {x : ℝ | shiftBy (h ω) φ x ∈ G} := fun ω =>
    ((measurable_shiftBy φ).comp (measurable_const.prodMk measurable_id)) hG
  by_cases hω : h ω ∈ E
  · rw [indicator_of_mem (show ω ∈ h ⁻¹' E from hω)]
    have : Prod.mk ω ⁻¹' {q : Ω × ℝ | h q.1 ∈ E ∧ shiftBy (h q.1) φ q.2 ∈ G} =
        {x : ℝ | shiftBy (h ω) φ x ∈ G} := by
      ext x; simp [hω]
    rw [this, Measure.restrict_apply (hsec ω)]
    congr 1
    ext x; simp [shiftSet, and_comm]
  · rw [indicator_of_notMem (show ω ∉ h ⁻¹' E from hω)]
    have : Prod.mk ω ⁻¹' {q : Ω × ℝ | h q.1 ∈ E ∧ shiftBy (h q.1) φ q.2 ∈ G} = ∅ := by
      ext x; simp [hω]
    rw [this]; simp

end Fubini

end LQGBallBdyDim
