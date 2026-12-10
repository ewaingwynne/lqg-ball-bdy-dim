import LQGBallBdyDim.Internal.Sec6.RN.Abstract65
import LQGBallBdyDim.Internal.Sec6.RN.PlaneAC

/-!
# Lemma 6.5 (unit scale, `s = s₀ = 1/3`, `r = 1/2`) with a simultaneous version

Gwynne, arXiv:1909.08588, Lemma 6.5 (`source/paper.txt` L3262-L3275, proof L3299-L3345).  Data:
`𝔻 = B_1(0)`, the class `harmClass A` of harmonic `f` on `𝔻` with `f(0) = 0` and `sup_{B_{1/2}} |f| ≤ A`
(the form used by condition 7 of `E_{z,j}`; S4-04), the bump `psi13` (`= 1` on `B_{1/3}`, supported in
`closedBall 0 (2/5)`), and the shift `ψ f ∈ C_c^∞(𝔻)` (`shiftSub`) whose restriction to `B_{1/3}` is `f`.

Restrictions recorded: only `s = s₀ = 1/3` (the paper has all `s ∈ (0, s₀]`) and the single radius
`r = 1/2`; the consumers (Lemma 4.11, Lemma 6.11) use exactly these.

`GaussMajorant A` packages the one analytic input of the proof (the paper's (6.18)-(6.19) with
Borell–TIS): a measurable `κ` with `|x(cmTestOn(ψ f))| ≤ κ x` for all `f` simultaneously and all `x`,
a uniform bound `c` for the Dirichlet energies `(ψf, ψf)_∇`, and `E exp κ(h̊) < ∞`.
`lemma_6_5` is the conditional form (distinct name, hypothesis a `GaussMajorant`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology TopologicalSpace
open scoped ENNReal
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.Blueprint InnerProductSpace

namespace LQGBallBdyDim

/-- the bump `ψ`: `1` on `closedBall 0 (1/3)`, supported in `closedBall 0 (2/5)`. -/
def psi13 : ContDiffBump (0 : ℂ) := ⟨1 / 3, 2 / 5, by norm_num, by norm_num⟩

theorem psi13_rOut : psi13.rOut = 2 / 5 := rfl

theorem psi13_rOut_lt_one : psi13.rOut < 1 := by rw [psi13_rOut]; norm_num

/-- harmonic functions on `𝔻` with `f 0 = 0` and `sup_{B_{1/2}} |f| ≤ A` (the class `F_{z,j}` of
condition 7 at unit scale) -/
def harmClass (A : ℝ) : Set (ℂ → ℝ) :=
  {f | HarmonicOnNhd f (ball 0 1) ∧ f 0 = 0 ∧ ∀ u ∈ ball (0 : ℂ) (1 / 2), |f u| ≤ A}

/-- `ψ f ∈ C_c^∞(𝔻)` -/
def shiftSub (f : ℂ → ℝ) (hf : HarmonicOnNhd f (ball 0 1)) :
    zsSub ((ballO 0 1 : Opens ℂ) : Set ℂ) :=
  ⟨harmCut psi13 f, harmCut_mem psi13_rOut_lt_one hf⟩

/-- the distribution `φ ↦ ∫ ψ f φ` on `𝔻` -/
def shiftDist (f : ℂ → ℝ) (hf : HarmonicOnNhd f (ball 0 1)) : DistOn (ballO 0 1) :=
  restrictTo (ballO 0 1) (ofCont ⟨harmCut psi13 f, continuous_harmCut psi13_rOut_lt_one hf⟩)

theorem shiftDist_apply (f : ℂ → ℝ) (hf : HarmonicOnNhd f (ball 0 1)) (φ : TestOn (ballO 0 1)) :
    shiftDist f hf φ = ∫ x, (shiftSub f hf).1 x * φ x :=
  restrictTo_ofCont_apply _ _ φ

/-- Fidelity: on `B_{1/3}` the shift is the distribution `φ ↦ ∫ f φ`, i.e. `(h̊ + ψ f)|_{B_{1/3}} =
(h̊ + f)|_{B_{1/3}}`. -/
theorem shiftDist_restrict (f : ℂ → ℝ) (hf : HarmonicOnNhd f (ball 0 1))
    (φ : TestOn (ballO 0 (1 / 3))) :
    GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (shiftDist f hf) φ = ∫ x, f x * φ x := by
  have hBD : ballO 0 (1 / 3) ≤ ballO 0 1 := fun x hx => ball_subset_ball (by norm_num) hx
  show shiftDist f hf (GM.testIncl _ _ φ) = _
  rw [shiftDist_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [GM.coe_testIncl hBD]
  by_cases hx : φ x = 0
  · simp [hx]
  · have hxB : x ∈ ball (0 : ℂ) (1 / 3) := φ.tsupport_subset (subset_tsupport _ hx)
    have : psi13 x = 1 := psi13.one_of_mem_closedBall (ball_subset_closedBall hxB)
    show psi13 x * f x * φ x = f x * φ x
    rw [this, one_mul]

theorem dirichletEnergyOn_nonneg (D : Set ℂ) (f : ℂ → ℝ) : 0 ≤ QuantumZipper.dirichletEnergyOn D f := by
  unfold QuantumZipper.dirichletEnergyOn
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- **The Gaussian majorant** (the analytic input of Lemma 6.5): a measurable `κ ≥ 0` bounding
`|x(ρ_{ψf})|` for all `f ∈ harmClass A` and all `x` simultaneously, a uniform energy bound `c`, and
`E exp κ(h̊) < ∞` for every zero-boundary GFF `h̊` on `𝔻`. -/
structure GaussMajorant (A : ℝ) where
  κ : DistOn (ballO 0 1) → ℝ
  c : ℝ
  measurable_κ : Measurable κ
  κ_nonneg : ∀ x, 0 ≤ κ x
  c_nonneg : 0 ≤ c
  bound : ∀ (f : ℂ → ℝ) (hf : f ∈ harmClass A) (x : DistOn (ballO 0 1)),
    |x (cmTestOn (shiftSub f hf.1))| ≤ κ x
  energy : ∀ (f : ℂ → ℝ) (hf : f ∈ harmClass A),
    QuantumZipper.dirichletEnergyOn ((ballO 0 1 : Opens ℂ) : Set ℂ) (harmCut psi13 f) ≤ c
  integrable : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → DistOn (ballO 0 1)), IsZeroBoundaryGFF (ballO 0 1) g P →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (κ (g ω))) ∂P < ∞

namespace GaussMajorant

variable {A : ℝ} (M : GaussMajorant A)

/-- lower majorant of the Cameron–Martin densities -/
def Vf (x : DistOn (ballO 0 1)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(M.κ x) - M.c / 2))

/-- upper majorant -/
def Uf (x : DistOn (ballO 0 1)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (M.κ x))

theorem measurable_Vf : Measurable M.Vf :=
  ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((M.measurable_κ.neg).sub_const _))

theorem measurable_Uf : Measurable M.Uf :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp M.measurable_κ)

theorem Vf_pos (x : DistOn (ballO 0 1)) : 0 < M.Vf x :=
  ENNReal.ofReal_pos.2 (Real.exp_pos _)

theorem Vf_le_Uf (x : DistOn (ballO 0 1)) : M.Vf x ≤ M.Uf x := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith [M.κ_nonneg x, M.c_nonneg]

theorem Vf_le (f : ℂ → ℝ) (hf : f ∈ harmClass A) (x : DistOn (ballO 0 1)) :
    M.Vf x ≤ ENNReal.ofReal (cmDensityZB (shiftSub f hf.1) x) := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := (abs_le.1 (M.bound f hf x)).1
  have h2 := M.energy f hf
  show _ ≤ x (cmTestOn (shiftSub f hf.1)) - QuantumZipper.dirichletEnergyOn _ (harmCut psi13 f) / 2
  linarith

theorem le_Uf (f : ℂ → ℝ) (hf : f ∈ harmClass A) (x : DistOn (ballO 0 1)) :
    ENNReal.ofReal (cmDensityZB (shiftSub f hf.1) x) ≤ M.Uf x := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := (abs_le.1 (M.bound f hf x)).2
  have h2 := dirichletEnergyOn_nonneg ((ballO 0 1 : Opens ℂ) : Set ℂ) (harmCut psi13 f)
  show x (cmTestOn (shiftSub f hf.1)) - QuantumZipper.dirichletEnergyOn _ (harmCut psi13 f) / 2 ≤ _
  linarith

end GaussMajorant

/-- **Lemma 6.5** (conditional on a `GaussMajorant`; unit scale, `s = s₀ = 1/3`, `r = 1/2`).  For a
zero-boundary GFF `h̊ = g` on `𝔻`, there are measurable `lo ≤ hi` on `𝒟'(B_{1/3})` and, for each
`f ∈ harmClass A`, a measurable version `M f` of the Radon–Nikodym derivative of the law of
`(h̊ + ψf)|_{B_{1/3}} = (h̊ + f)|_{B_{1/3}}` with respect to the law of `h̊|_{B_{1/3}}`, such that
`lo ≤ M f ≤ hi` at every point and for every `f` simultaneously, and `L⁻¹ ≤ lo`, `hi ≤ L` has
probability at least `1 - ε` under the law of `h̊|_{B_{1/3}}` (inequality (6.11), uniform over `F`). -/
theorem lemma_6_5_of_majorant {A : ℝ} (M : GaussMajorant A) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → DistOn (ballO 0 1)}
    (hg : IsZeroBoundaryGFF (ballO 0 1) g P) :
    ∃ (lo hi : DistOn (ballO 0 (1 / 3)) → ℝ≥0∞)
      (Mv : harmClass A → DistOn (ballO 0 (1 / 3)) → ℝ≥0∞),
      Measurable lo ∧ Measurable hi ∧ (∀ f, Measurable (Mv f)) ∧
      (∀ f : harmClass A,
        (P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (g ω)).withDensity (Mv f) =
          P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1)
            (g ω + shiftDist f.1 f.2.1)) ∧
      (∀ f w, lo w ≤ Mv f w ∧ Mv f w ≤ hi w) ∧
      ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ L : ℝ, 1 ≤ L ∧
        (P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (g ω))
          (RN.goodSet lo hi L)ᶜ ≤ ε := by
  have hadm : ZBAdmissible (ballO 0 1) := zbAdmissible_of_isBounded isBounded_ball
  have hne : ((ballO 0 1 : Opens ℂ) : Set ℂ).Nonempty := ⟨0, mem_ball_self one_pos⟩
  have hint : ∫⁻ x, M.Uf x ∂(P.map g) < ∞ := by
    rw [lintegral_map M.measurable_Uf hg.measurable]
    exact M.integrable P g hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := RN.lemma_6_5_abstract (W := DistOn (ballO 0 (1 / 3))) hadm hne hg
    (GM.measurable_distRes (ballO 0 (1 / 3)) (ballO 0 1))
    (fun f : harmClass A => shiftSub f.1 f.2.1) (fun f => shiftDist f.1 f.2.1)
    (fun f φ => shiftDist_apply f.1 f.2.1 φ) M.measurable_Vf M.measurable_Uf M.Vf_pos hint
    M.Vf_le_Uf (fun f x => M.Vf_le f.1 f.2 x) (fun f x => M.le_Uf f.1 f.2 x)
    (P.map fun ω => GM.distRes (ballO 0 (1 / 3)) (ballO 0 1) (g ω))
    (Measure.AbsolutelyContinuous.refl _) (Measure.AbsolutelyContinuous.refl _)
  exact ⟨_, _, fun f => RN.sandVersion _ _ _ _, h3, h4, fun f => RN.measurable_sandVersion _ _ _ _,
    h1, h2, h5⟩

end LQGBallBdyDim
