import LQGBallBdyDim.Internal.Sec6.RN.MajorantGauss

/-!
# Construction of the Gaussian majorant `GaussMajorant A` (packet GM1)

`gaussMajorant_nonempty` proves `Nonempty (GaussMajorant A)` for every `A : ℝ` with the structure
exactly as landed in `Lemma65.lean`.  The data (`MajorantBound`, `MajorantGauss`):

* `κ = kappaMaj A`, `κ(x) = ∑ₙ 18 (A+1) (20/9)ⁿ (|x ρ_{ψ Re zⁿ}| + |x ρ_{ψ Re (i zⁿ)}|)`;
* `c = Ce A²` where `(ψ f, ψ f)_∇ ≤ Ce M²` for `f` harmonic with `|f| ≤ M` on `∂B_{21/50}`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set

namespace LQGBallBdyDim

/-- `harmClass` is monotone in the bound. -/
theorem harmClass_mono {A B : ℝ} (h : A ≤ B) : harmClass A ⊆ harmClass B :=
  fun _ hf => ⟨hf.1, hf.2.1, fun u hu => (hf.2.2 u hu).trans h⟩

/-- **The Gaussian majorant exists** (`A ≥ 0`). -/
theorem gaussMajorant_nonempty_of_nonneg {A : ℝ} (hA : 0 ≤ A) : Nonempty (GaussMajorant A) := by
  obtain ⟨Ce, hCe0, hCe⟩ := exists_energy_harmCut_le
  refine ⟨{
    κ := kappaMaj A
    c := Ce * A ^ 2
    measurable_κ := measurable_kappaMaj hA
    κ_nonneg := kappaMaj_nonneg hA
    c_nonneg := by positivity
    bound := fun f hf x => abs_apply_cmT_le_kappaMaj hA hf x
    energy := fun f hf => ?_
    integrable := fun {Ω} _ P _ g hg => lintegral_exp_kappaMaj_lt_top hA hg }⟩
  exact hCe f A hA (hf.1.mono (closedBall_subset_ball (by norm_num))) fun y hy =>
    hf.2.2 y (mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hy]; norm_num))

/-- **The Gaussian majorant exists** (every `A`; for `A < 0` the class is empty). -/
theorem gaussMajorant_nonempty (A : ℝ) : Nonempty (GaussMajorant A) := by
  by_cases hA : 0 ≤ A
  · exact gaussMajorant_nonempty_of_nonneg hA
  · have hempty : ∀ f, f ∉ harmClass A := fun f hf => by
      have := hf.2.2 0 (mem_ball_self (by norm_num))
      linarith [abs_nonneg (f 0)]
    exact ⟨{
      κ := fun _ => 0
      c := 0
      measurable_κ := measurable_const
      κ_nonneg := fun _ => le_rfl
      c_nonneg := le_rfl
      bound := fun f hf => absurd hf (hempty f)
      energy := fun f hf => absurd hf (hempty f)
      integrable := fun {Ω} _ P _ g hg => by simp }⟩

end LQGBallBdyDim
