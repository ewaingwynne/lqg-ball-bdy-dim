import LQGBallBdyDim.Internal.Sec4.Lemma43Circle
import LQGBallBdyDim.Internal.Sec4.HarmConds
import LQGBallBdyDim.Internal.Sec4.Modes.CircleLocal
import LQGBallBdyDim.Internal.Sec4.Modes.CircleLimit

/-!
# Lemma 4.3 (locality), conditions 8 and 9

Gwynne, arXiv:1909.08588, Lemma 4.3 (`source/paper.txt` L1441-L1457).  Conditions 8 and 9 of `E_{z,j}`
only involve the Fourier modes of `h - h_{ε_{j-1}}(z)` on the two boundary circles `∂B_{ε_j}(z)` and
`∂B_{ε_{j-1}/3}(z)` of the annulus `A_{ε_j,ε_{j-1}/3}(z)` (and the circle average on the outer one).

* `circlePair_centerAt` : the `k`-th circle mode (`k ≥ 1`) of `f - f_ε(z)` is that of `f` (exactly).
* `exists_measurable_mode_annSigma` : a mode at a radius `r ∈ [ε_j, ε_{j-1}/3]` is a.s. equal to a
  `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`-measurable function (collar locality of GT1).
* `aeEventIn_modeSum_le` : an event of the form `∀ u ∈ U, |c + Σ_k w_k(u) (C_k cos + S_k sin)| ≤ A` with
  `U` countable and `c`, `C_k`, `S_k` (`k ≥ 1`) a.s. equal to measurable functions is `AEEventIn`.  (No
  convergence of the mode series is needed: the event is a function of the coefficient sequences.)
* `aeEventIn_cond8`, `aeEventIn_cond9` and `aeEventIn_cond89`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

/-- subtracting a constant does not change the `k`-th circle mode, `k ≥ 1` -/
theorem circlePair_centerAt (ε : ℝ) (z : ℂ) (f : DistC) (b : Bool) {k : ℕ} (hk : 1 ≤ k) (z' : ℂ)
    (r : ℝ) :
    circlePair (centerAt ε z f) z' r (modeW b k) = circlePair f z' r (modeW b k) := by
  unfold circlePair
  congr 1
  funext n
  rw [circlePairN_modeW _ b hk, circlePairN_modeW _ b hk, centerAt_apply]
  have h0 : ∫ x, (circWm b k n z' r) x = 0 := (circWm0 b k n z' r).2
  rw [h0, mul_zero, add_zero]

theorem exists_measurable_mode_annSigma {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}
    (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (epsJ (j - 1) / 3)) (b : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => circlePair (h ω) z r (modeW b k)) =ᵐ[P] F := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hab : epsJ (i + 1) < epsJ (i + 1 - 1) / 3 := by
    have := epsJ_succ_mul_le i; have := epsJ_pos (i + 1)
    simp only [Nat.add_sub_cancel]; linarith
  obtain ⟨F, hF, hae⟩ := exists_measurable_circlePair_closed
    (isWholePlaneGFF_centerAt hh z (epsJ (i + 1 - 1))) z (epsJ_pos _) hab hr b hk
  refine ⟨F, ?_, ?_⟩
  · rw [comap_annSigma_eq]; exact hF
  · refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_) hae
    exact (circlePair_centerAt _ z (h ω) b hk z r).symm

/-- the measurable set of `ω` with `∀ u ∈ U, |c ω * g u + modeSum ..| ≤ A` -/
theorem measurableSet_modeSum_le {X : Type*} [MeasurableSpace X] {U : Set ℂ} (hU : U.Countable)
    (w : ℂ → ℕ → ℝ) (φ g : ℂ → ℝ) (A : ℝ) {c : X → ℝ} {C S : X → ℕ → ℝ} (hc : Measurable c)
    (hC : ∀ k, Measurable fun x => C x k) (hS : ∀ k, Measurable fun x => S x k) :
    MeasurableSet {x | ∀ u ∈ U, |c x * g u + modeSum (w u) (φ u) (C x) (S x)| ≤ A} := by
  have : {x | ∀ u ∈ U, |c x * g u + modeSum (w u) (φ u) (C x) (S x)| ≤ A} =
      ⋂ u ∈ U, {x | |c x * g u + modeSum (w u) (φ u) (C x) (S x)| ≤ A} := by ext x; simp
  rw [this]
  exact MeasurableSet.biInter hU fun u _ => measurableSet_le (continuous_abs.measurable.comp
    ((hc.mul_const _).add (measurable_modeSum _ _ hC hS))) measurable_const

theorem aeEventIn_modeSum_le {Ω : Type} (m : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {U : Set ℂ} (hU : U.Countable) (w : ℂ → ℕ → ℝ) (hw0 : ∀ u, w u 0 = 0) (φ g : ℂ → ℝ) (A : ℝ)
    (c : Ω → ℝ) (C S : Ω → ℕ → ℝ) (hc : ∃ F : Ω → ℝ, Measurable[m] F ∧ c =ᵐ[P] F)
    (hC : ∀ k, 1 ≤ k → ∃ F : Ω → ℝ, Measurable[m] F ∧ (fun ω => C ω k) =ᵐ[P] F)
    (hS : ∀ k, 1 ≤ k → ∃ F : Ω → ℝ, Measurable[m] F ∧ (fun ω => S ω k) =ᵐ[P] F) :
    AEEventIn P m {ω | ∀ u ∈ U, |c ω * g u + modeSum (w u) (φ u) (C ω) (S ω)| ≤ A} := by
  classical
  have hC' : ∀ k, ∃ F : Ω → ℝ, Measurable[m] F ∧ (1 ≤ k → (fun ω => C ω k) =ᵐ[P] F) := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := hC k hk; exact ⟨F, hF, fun _ => e⟩
    · exact ⟨fun _ => 0, @measurable_const ℝ Ω _ m 0, fun h => absurd h hk⟩
  have hS' : ∀ k, ∃ F : Ω → ℝ, Measurable[m] F ∧ (1 ≤ k → (fun ω => S ω k) =ᵐ[P] F) := fun k => by
    by_cases hk : 1 ≤ k
    · obtain ⟨F, hF, e⟩ := hS k hk; exact ⟨F, hF, fun _ => e⟩
    · exact ⟨fun _ => 0, @measurable_const ℝ Ω _ m 0, fun h => absurd h hk⟩
  obtain ⟨Fc, hFc, ec⟩ := hc
  choose FC hFC eC using hC'
  choose FS hFS eS using hS'
  refine ⟨{ω | ∀ u ∈ U, |Fc ω * g u + modeSum (w u) (φ u) (fun k => FC k ω) (fun k => FS k ω)| ≤ A},
    @measurableSet_modeSum_le Ω m U hU w φ g A Fc (fun ω k => FC k ω) (fun ω k => FS k ω) hFc hFC hFS, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ k, 1 ≤ k → C ω k = FC k ω := by
    rw [ae_all_iff]; intro k
    by_cases hk : 1 ≤ k
    · filter_upwards [eC k hk] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  have h2 : ∀ᵐ ω ∂P, ∀ k, 1 ≤ k → S ω k = FS k ω := by
    rw [ae_all_iff]; intro k
    by_cases hk : 1 ≤ k
    · filter_upwards [eS k hk] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun _ h => absurd h hk
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [h1, h2, ec] with ω a1 a2 a3
  have hms : ∀ u, modeSum (w u) (φ u) (C ω) (S ω) =
      modeSum (w u) (φ u) (fun k => FC k ω) (fun k => FS k ω) := by
    intro u
    unfold modeSum
    congr 1
    funext N
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [hw0]
    · have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      rw [a1 k hk', a2 k hk']
  simp only [hms, a3]

theorem epsJ_le_div_three {j : ℕ} (hj : 1 ≤ j) : epsJ j ≤ epsJ (j - 1) / 3 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have := epsJ_succ_mul_le i; have := epsJ_pos (i + 1)
  simp only [Nat.add_sub_cancel]; linarith

section Cond89

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem exists_measurable_cmode_annSigma (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (epsJ (j - 1) / 3)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => cmode (h ω) z r k) =ᵐ[P] F := by
  obtain ⟨F, hF, e⟩ := exists_measurable_mode_annSigma hh z hj hr true hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [e] with ω hω
  rw [circlePair_cos_eq]; simp only [hω]

theorem exists_measurable_smode_annSigma (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (epsJ (j - 1) / 3)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[MeasurableSpace.comap h (annSigma z j)] F ∧
      (fun ω => smode (h ω) z r k) =ᵐ[P] F := by
  obtain ⟨F, hF, e⟩ := exists_measurable_mode_annSigma hh z hj hr false hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [e] with ω hω
  rw [circlePair_sin_eq]; simp only [hω]

variable (p : EvPar)

/-- **Locality of condition 8** -/
theorem aeEventIn_cond8 (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond8 p z j) := by
  have hr : epsJ j ∈ Icc (epsJ j) (epsJ (j - 1) / 3) := ⟨le_rfl, epsJ_le_div_three hj⟩
  have := aeEventIn_modeSum_le (MeasurableSpace.comap h (annSigma z j)) (P := P)
    (countable_ratPts.mono (inter_subset_left : ratPts ∩ ball z (epsJ j / 2) ⊆ ratPts))
    (fun u k => if k = 0 then 0 else (‖u - z‖ / epsJ j) ^ k) (fun u => by simp)
    (fun u => Complex.arg (u - z)) (fun _ => 0) p.A (fun _ => 0)
    (fun ω k => cmode (h ω) z (epsJ j) k) (fun ω k => smode (h ω) z (epsJ j) k)
    ⟨fun _ => 0, @measurable_const ℝ Ω _ _ 0, Filter.EventuallyEq.rfl⟩
    (fun k hk => exists_measurable_cmode_annSigma hh z hj hr hk)
    (fun k hk => exists_measurable_smode_annSigma hh z hj hr hk)
  convert this using 2
  ext ω
  simp [cond8, harmBall]

/-- **Locality of condition 9** (outer half, data on `∂B_{ε_j}(z)`) -/
theorem aeEventIn_cond9Out (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond9Out p z j) := by
  have hr : epsJ j ∈ Icc (epsJ j) (epsJ (j - 1) / 3) := ⟨le_rfl, epsJ_le_div_three hj⟩
  have := aeEventIn_modeSum_le (MeasurableSpace.comap h (annSigma z j)) (P := P)
    (countable_ratPts.mono (inter_subset_left :
      ratPts ∩ (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ) ⊆ ratPts))
    (fun u k => outW (epsJ j / 3) (epsJ j) ‖u - z‖ k) (fun u => by simp [outW])
    (fun u => Complex.arg (u - z)) (fun _ => 0) p.A (fun _ => 0)
    (fun ω k => cmode (h ω) z (epsJ j) k) (fun ω k => smode (h ω) z (epsJ j) k)
    ⟨fun _ => 0, @measurable_const ℝ Ω _ _ 0, Filter.EventuallyEq.rfl⟩
    (fun k hk => exists_measurable_cmode_annSigma hh z hj hr hk)
    (fun k hk => exists_measurable_smode_annSigma hh z hj hr hk)
  convert this using 2
  ext ω
  simp [cond9Out, harmOut]

/-- **Locality of condition 9** (inner half, data on `∂B_{ε_{j-1}/3}(z)`) -/
theorem aeEventIn_cond9In (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond9In p z j) := by
  have hr : epsJ (j - 1) / 3 ∈ Icc (epsJ j) (epsJ (j - 1) / 3) := ⟨epsJ_le_div_three hj, le_rfl⟩
  have := aeEventIn_modeSum_le (MeasurableSpace.comap h (annSigma z j)) (P := P)
    (countable_ratPts.mono (inter_subset_left :
      ratPts ∩ (Blueprint.annulus z (epsJ (j - 1) / 2) (epsJ (j - 1)) : Set ℂ) ⊆ ratPts))
    (fun u k => inW (epsJ (j - 1) / 3) (epsJ (j - 1)) ‖u - z‖ k) (fun u => by simp [inW])
    (fun u => Complex.arg (u - z))
    (fun u => Real.log (epsJ (j - 1) / ‖u - z‖) / Real.log (epsJ (j - 1) / (epsJ (j - 1) / 3))) p.A
    (fun ω => circleAvg (h ω) (epsJ (j - 1) / 3) z - circleAvg (h ω) (epsJ (j - 1)) z)
    (fun ω k => cmode (h ω) z (epsJ (j - 1) / 3) k) (fun ω k => smode (h ω) z (epsJ (j - 1) / 3) k)
    (measurable_centered_circleAvg hh z hj hr)
    (fun k hk => exists_measurable_cmode_annSigma hh z hj hr hk)
    (fun k hk => exists_measurable_smode_annSigma hh z hj hr hk)
  convert this using 2
  ext ω
  simp [cond9In, harmIn]

theorem aeEventIn_cond9 (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' cond9 p z j) := by
  rw [cond9, preimage_inter]
  exact aeEventIn_inter (aeEventIn_cond9Out p hh z hj) (aeEventIn_cond9In p hh z hj)

/-- **Locality of conditions 8 and 9** -/
theorem aeEventIn_cond89 (hh : IsWholePlaneGFF h P) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    AEEventIn P (MeasurableSpace.comap h (annSigma z j)) (h ⁻¹' (cond8 p z j ∩ cond9 p z j)) := by
  rw [preimage_inter]
  exact aeEventIn_inter (aeEventIn_cond8 p hh z hj) (aeEventIn_cond9 p hh z hj)

end Cond89

end LQGBallBdyDim
