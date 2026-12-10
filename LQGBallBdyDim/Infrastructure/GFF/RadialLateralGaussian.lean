import LQGBallBdyDim.Infrastructure.GFF.RadialNewton
import LQGMetric.Field.CircleAvgKolm

/-!
# One Gaussian process for pairings and circle-average increments

For a whole-plane GFF `h` we package, as a single centred Gaussian process indexed by
`I = (𝓓(ℂ) × (0,∞)) ⊕ ((0,∞) × (0,∞))`,

* `pairNorm h φ ρ = ⟨h, φ⟩ - (∫ φ) h_ρ(0)` (the pairing of `h - h_ρ(0)` with `φ`; for `∫ φ = 0` this
  is just `⟨h, φ⟩`), and
* `cInc h r 0 s 0 = h_r(0) - h_s(0)`.

The covariances needed for Lemma 6.7:

* `cov_pairNorm_cInc`: `cov(pairNorm φ ρ, h_r - h_s) = -∫ φ f + (∫ φ) ⨍_{∂B_ρ} f`,
  `f = log max(r, |·|) - log max(s, |·|)` (Newton limit);
* `cov_cInc_cInc`: the Brownian-motion covariance in `log`-radius of the increments.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric

namespace LQGBallBdyDim

open LQGMetric LQGMetric.CircleAvg LQGMetric.CircleAvgIndep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

/-- `⟨h, φ⟩ - (∫ φ) h_ρ(0)`: the pairing of `h - h_ρ(0)` with `φ`. -/
def pairNorm (h : Ω → DistC) (φ : TestC) (ρ : ℝ) (ω : Ω) : ℝ :=
  h ω φ - (∫ y, φ y) * circleAvg (h ω) ρ 0

/-- the index type of the joint Gaussian process -/
abbrev RIdx : Type := (TestC × Ioi (0 : ℝ)) ⊕ (Ioi (0 : ℝ) × Ioi (0 : ℝ))

/-- the joint process `(pairNorm φ ρ)_{φ, ρ}`, `(h_r(0) - h_s(0))_{r, s}` -/
def bigProc (h : Ω → DistC) : RIdx → Ω → ℝ
  | Sum.inl p => pairNorm h p.1 p.2
  | Sum.inr q => cInc h q.1 0 q.2 0

/-- the mean-zero test function `φ - (∫ φ) σ_{0,ρ}^{(n)}` -/
def testPN (φ : TestC) (ρ : ℝ) (n : ℕ) : TestC0 :=
  ⟨φ - (∫ y, φ y) • circBump n 0 ρ, by
    have e : ⇑(φ - (∫ y, φ y) • circBump n 0 ρ) =
        fun x => φ x - (∫ y, φ y) * circBump n 0 ρ x := by ext x; simp
    rw [e, integral_sub (integrable_testC _) ((integrable_testC _).const_mul _),
      integral_const_mul, integral_circBump, mul_one, sub_self]⟩

/-- the approximating test functions -/
def bigTest (n : ℕ) : RIdx → TestC0
  | Sum.inl p => testPN p.1 p.2 n
  | Sum.inr q => circDiff n 0 q.1 n 0 q.2

omit [MeasurableSpace Ω] in
lemma pairNorm_eq_addConst (h : Ω → DistC) (φ : TestC) (ρ : ℝ) (ω : Ω) :
    pairNorm h φ ρ ω = addConst (h ω) (-circleAvg (h ω) ρ 0) φ := by
  rw [GFFInv.addConst_apply]; simp [pairNorm]; ring

lemma measurable_pairNorm (hh : IsWholePlaneGFF h P) (φ : TestC) (ρ : ℝ) :
    Measurable (pairNorm h φ ρ) :=
  ((measurable_distOn_apply φ).comp hh.measurable).sub
    ((((measurable_circleAvg_left ρ 0).comp hh.measurable)).const_mul _)

lemma measurable_bigProc (hh : IsWholePlaneGFF h P) (i : RIdx) : Measurable (bigProc h i) := by
  rcases i with ⟨φ, ρ⟩ | ⟨r, s⟩
  · exact measurable_pairNorm hh φ ρ
  · exact measurable_cInc hh r 0 s 0

lemma ae_tendsto_bigTest (hh : IsWholePlaneGFF h P) (i : RIdx) :
    ∀ᵐ ω ∂P, Tendsto (fun n => h ω (bigTest n i).1) atTop (𝓝 (bigProc h i ω)) := by
  rcases i with ⟨φ, ρ⟩ | ⟨r, s⟩
  · filter_upwards [ae_tendsto_mollAvg hh 0 ρ.2] with ω ⟨a, ha⟩
    simp only [bigProc, pairNorm, bigTest, testPN]
    rw [circleAvg_eq_of_tendsto ha]
    have e : ∀ n, h ω (φ - (∫ y, φ y) • circBump n 0 ρ) =
        h ω φ - (∫ y, φ y) * mollAvg (h ω) n 0 ρ := by
      intro n; simp [mollAvg_eq]
    simp_rw [e]
    exact tendsto_const_nhds.sub (ha.const_mul _)
  · filter_upwards [CircleAvg.ae_tendsto_mInc hh r.2 s.2 0 0] with ω hω
    refine hω.congr fun n => ?_
    simp only [bigTest, CircleAvg.mInc]
    exact mollAvg_sub_eq _ _ _ _ _ _ _

variable (hh : IsWholePlaneGFF h P)
include hh

theorem isGaussianProcess_bigProc : IsGaussianProcess (bigProc h) P := by
  have := hh.gaussian.isProbabilityMeasure
  exact isGaussianProcess_of_ae_tendsto
    (fun n => hh.gaussian.comp_right (bigTest n)) (fun n i => hh.centered _)
    (measurable_bigProc hh) (ae_tendsto_bigTest hh)

theorem tendsto_cov_bigProc (i j : RIdx) :
    Tendsto (fun n => logCov (bigTest n i).1 (bigTest n j).1) atTop
      (𝓝 cov[bigProc h i, bigProc h j; P]) := by
  have := hh.gaussian.isProbabilityMeasure
  have h1 := tendsto_covariance_of_ae_tendsto
    (fun n => hh.gaussian.comp_right (bigTest n)) (fun n i => hh.centered _)
    (measurable_bigProc hh) (ae_tendsto_bigTest hh) i j
  refine h1.congr fun n => ?_
  exact hh.covariance_eq _ _

/-- **Covariance of a normalized pairing with a circle-average increment** (Newton). -/
theorem cov_pairNorm_cInc (φ : TestC) {ρ r s : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hs : 0 < s) :
    cov[pairNorm h φ ρ, cInc h r 0 s 0; P] =
      -(∫ x, φ x * circLogDiff hr.ne' hs.ne' 0 0 x) +
        (∫ y, φ y) * Real.circleAverage (circLogDiff hr.ne' hs.ne' 0 0) 0 ρ := by
  have h1 := tendsto_cov_bigProc hh (Sum.inl (φ, ⟨ρ, hρ⟩)) (Sum.inr (⟨r, hr⟩, ⟨s, hs⟩))
  exact tendsto_nhds_unique h1 (tendsto_logCov_newton hρ hr hs φ)

/-- **Covariance of two circle-average increments about `0`.** -/
theorem cov_cInc_cInc {r s r' s' : ℝ} (hr : 0 < r) (hs : 0 < s) (hr' : 0 < r') (hs' : 0 < s') :
    cov[cInc h r 0 s 0, cInc h r' 0 s' 0; P] =
      -Real.log (max r r') + Real.log (max r s') + Real.log (max s r') - Real.log (max s s') := by
  rw [CircleAvg.covariance_cInc hh hr hs hr' hs']
  have hc : ∀ {a b : ℝ}, 0 < a → 0 < b → circCov 0 a 0 b = Real.log (max a b) := by
    intro a b ha hb
    unfold circCov
    have : circLog 0 b = fun x => Real.log (max b ‖(0:ℂ) - x‖) :=
      funext fun x => circLog_eq_log_max hb 0 x
    rw [this]
    have h2 : Real.circleAverage (fun x : ℂ => Real.log (max b ‖(0:ℂ) - x‖)) 0 a =
        Real.log (max b a) := by
      refine Real.circleAverage_const_on_circle fun x hx => ?_
      rw [mem_sphere_iff_norm, abs_of_pos ha] at hx
      rw [sub_zero] at hx
      simp [hx]
    rw [h2, max_comm]
  unfold incCov
  rw [hc hr hr', hc hr hs', hc hs hr', hc hs hs']

end LQGBallBdyDim
