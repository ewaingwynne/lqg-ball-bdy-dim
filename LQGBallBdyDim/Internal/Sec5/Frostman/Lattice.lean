import Mathlib

/-!
# Frostman glue (packet D1): lattice cells and lattice points

For a spacing `h > 0` the lattice is `{(a + i b) h : a, b ∈ ℤ}`; the *cell* of a lattice point `z` is the
half-open square `[z.re, z.re + h) × [z.im, z.im + h)` (S3-17(b): half-open squares replace the
overlapping balls `B_{ε_{n-3}}(z)` of (5.55), so that the cells of distinct lattice points are pairwise
disjoint).  `latticeBallFinset h z₀ R` is the finite set of lattice points in `closedBall z₀ R`.

* `latCell_disjoint`, `volume_latCell`: disjointness and area `h²`;
* `exists_latCell_mem`: every point lies in the cell of a lattice point at distance `< 2h`;
* `dist_le_of_mem_latCell`: for distinct lattice points, `‖u - v‖ ≤ 5 ‖z - w‖` for `u, v` in the cells;
* `volume_biUnion_latCell_ge`: the cells of `latticeBallFinset` cover `ball z₀ (R - 2h)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- the half-open square `[z.re, z.re + h) × [z.im, z.im + h)` -/
def latCell (h : ℝ) (z : ℂ) : Set ℂ :=
  {u | z.re ≤ u.re ∧ u.re < z.re + h ∧ z.im ≤ u.im ∧ u.im < z.im + h}

/-- `z` is a point of the lattice `h (ℤ + iℤ)` -/
def IsLatticePt (h : ℝ) (z : ℂ) : Prop := ∃ a b : ℤ, z = ⟨(a : ℝ) * h, (b : ℝ) * h⟩

lemma measurableSet_latCell (h : ℝ) (z : ℂ) : MeasurableSet (latCell h z) := by
  unfold latCell
  have h1 : MeasurableSet {u : ℂ | z.re ≤ u.re} :=
    measurableSet_le measurable_const Complex.measurable_re
  have h2 : MeasurableSet {u : ℂ | u.re < z.re + h} :=
    measurableSet_lt Complex.measurable_re measurable_const
  have h3 : MeasurableSet {u : ℂ | z.im ≤ u.im} :=
    measurableSet_le measurable_const Complex.measurable_im
  have h4 : MeasurableSet {u : ℂ | u.im < z.im + h} :=
    measurableSet_lt Complex.measurable_im measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma latCell_eq_preimage (h : ℝ) (z : ℂ) :
    latCell h z = Complex.measurableEquivRealProd ⁻¹' (Ico z.re (z.re + h) ×ˢ Ico z.im (z.im + h)) := by
  ext u
  simp only [latCell, mem_preimage, mem_prod, mem_Ico, Complex.measurableEquivRealProd]
  exact ⟨fun H => ⟨⟨H.1, H.2.1⟩, H.2.2.1, H.2.2.2⟩, fun H => ⟨H.1.1, H.1.2, H.2.1, H.2.2⟩⟩

lemma volume_latCell (h : ℝ) (_hh : 0 ≤ h) (z : ℂ) : volume (latCell h z) = ENNReal.ofReal h ^ 2 := by
  rw [latCell_eq_preimage, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp [sq]

lemma latCell_subset_ball (h : ℝ) (z : ℂ) : latCell h z ⊆ ball z (2 * h) ∨ h ≤ 0 := by
  by_cases hh : 0 < h
  · left
    intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_ball, dist_eq_norm]
    have := Complex.norm_le_abs_re_add_abs_im (u - z)
    simp only [Complex.sub_re, Complex.sub_im] at this
    rw [abs_of_nonneg (by linarith : 0 ≤ u.re - z.re),
      abs_of_nonneg (by linarith : 0 ≤ u.im - z.im)] at this
    linarith
  · right; exact not_lt.1 hh

lemma dist_lt_of_mem_latCell {h : ℝ} (hh : 0 < h) {z u : ℂ} (hu : u ∈ latCell h z) :
    dist u z < 2 * h := by
  rcases latCell_subset_ball h z with H | H
  · exact mem_ball.1 (H hu)
  · exact absurd hh (not_lt.2 H)

lemma latCell_subset_closedBall {h : ℝ} (hh : 0 < h) (z : ℂ) :
    latCell h z ⊆ closedBall z (2 * h) := fun _ hu => (dist_lt_of_mem_latCell hh hu).le

lemma latCell_disjoint {h : ℝ} (hh : 0 < h) {z w : ℂ} (hz : IsLatticePt h z) (hw : IsLatticePt h w)
    (hne : z ≠ w) : Disjoint (latCell h z) (latCell h w) := by
  rw [Set.disjoint_left]
  intro u huz huw
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨a', b', rfl⟩ := hw
  obtain ⟨h1, h2, h3, h4⟩ := huz
  obtain ⟨h1', h2', h3', h4'⟩ := huw
  simp only at h1 h2 h3 h4 h1' h2' h3' h4'
  have hab : a = a' := by
    have l1 : ((a : ℝ) - a') * h < h := by nlinarith
    have l2 : ((a' : ℝ) - a) * h < h := by nlinarith
    have l1' : (a : ℝ) - a' < 1 := by nlinarith
    have l2' : (a' : ℝ) - a < 1 := by nlinarith
    have : (a : ℤ) - a' < 1 := by exact_mod_cast l1'
    have : (a' : ℤ) - a < 1 := by exact_mod_cast l2'
    omega
  have hbb : b = b' := by
    have l1 : ((b : ℝ) - b') * h < h := by nlinarith
    have l2 : ((b' : ℝ) - b) * h < h := by nlinarith
    have l1' : (b : ℝ) - b' < 1 := by nlinarith
    have l2' : (b' : ℝ) - b < 1 := by nlinarith
    have : (b : ℤ) - b' < 1 := by exact_mod_cast l1'
    have : (b' : ℤ) - b < 1 := by exact_mod_cast l2'
    omega
  exact hne (by subst hab; subst hbb; rfl)

/-- distinct lattice points are at distance at least `h` -/
lemma le_dist_of_isLatticePt {h : ℝ} (hh : 0 < h) {z w : ℂ} (hz : IsLatticePt h z)
    (hw : IsLatticePt h w) (hne : z ≠ w) : h ≤ dist z w := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨a', b', rfl⟩ := hw
  by_cases hab : a = a'
  · have hbb : b ≠ b' := fun hb => hne (by subst hab; subst hb; rfl)
    have : (1 : ℝ) ≤ |(b : ℝ) - b'| := by
      have : (1 : ℤ) ≤ |b - b'| := Int.one_le_abs (sub_ne_zero.2 hbb)
      exact_mod_cast this
    have h1 := Complex.abs_im_le_norm (⟨a * h, b * h⟩ - ⟨a' * h, b' * h⟩ : ℂ)
    rw [dist_eq_norm]
    refine le_trans ?_ h1
    simp only [Complex.sub_im]
    rw [← sub_mul, abs_mul, abs_of_pos hh]
    nlinarith
  · have : (1 : ℝ) ≤ |(a : ℝ) - a'| := by
      have : (1 : ℤ) ≤ |a - a'| := Int.one_le_abs (sub_ne_zero.2 hab)
      exact_mod_cast this
    have h1 := Complex.abs_re_le_norm (⟨a * h, b * h⟩ - ⟨a' * h, b' * h⟩ : ℂ)
    rw [dist_eq_norm]
    refine le_trans ?_ h1
    simp only [Complex.sub_re]
    rw [← sub_mul, abs_mul, abs_of_pos hh]
    nlinarith

lemma dist_le_of_mem_latCell {h : ℝ} (hh : 0 < h) {z w : ℂ} (hz : IsLatticePt h z)
    (hw : IsLatticePt h w) (hne : z ≠ w) {u v : ℂ} (hu : u ∈ latCell h z) (hv : v ∈ latCell h w) :
    dist u v ≤ 5 * dist z w := by
  have h1 := dist_lt_of_mem_latCell hh hu
  have h2 := dist_lt_of_mem_latCell hh hv
  have h3 := le_dist_of_isLatticePt hh hz hw hne
  have := dist_triangle4 u z w v
  rw [dist_comm w v] at this
  linarith

lemma exists_latCell_mem {h : ℝ} (hh : 0 < h) (u : ℂ) :
    ∃ z, IsLatticePt h z ∧ u ∈ latCell h z := by
  refine ⟨⟨(⌊u.re / h⌋ : ℝ) * h, (⌊u.im / h⌋ : ℝ) * h⟩, ⟨_, _, rfl⟩, ?_⟩
  have e1 := Int.floor_le (u.re / h)
  have e2 := Int.lt_floor_add_one (u.re / h)
  have e3 := Int.floor_le (u.im / h)
  have e4 := Int.lt_floor_add_one (u.im / h)
  rw [le_div_iff₀ hh] at e1 e3
  rw [div_lt_iff₀ hh] at e2 e4
  refine ⟨e1, ?_, e3, ?_⟩ <;> simp only <;> nlinarith

open Classical in
/-- the finite set of lattice points of spacing `h` in `closedBall z₀ R` -/
def latticeBallFinset (h : ℝ) (z₀ : ℂ) (R : ℝ) : Finset ℂ :=
  ((Finset.Icc ⌊(z₀.re - R) / h⌋ ⌈(z₀.re + R) / h⌉ ×ˢ
      Finset.Icc ⌊(z₀.im - R) / h⌋ ⌈(z₀.im + R) / h⌉).image
    (fun p : ℤ × ℤ => (⟨(p.1 : ℝ) * h, (p.2 : ℝ) * h⟩ : ℂ))).filter (fun z => z ∈ closedBall z₀ R)

lemma mem_latticeBallFinset {h : ℝ} (hh : 0 < h) {z₀ : ℂ} {R : ℝ} {z : ℂ} :
    z ∈ latticeBallFinset h z₀ R ↔ IsLatticePt h z ∧ dist z z₀ ≤ R := by
  classical
  unfold latticeBallFinset
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists,
    mem_closedBall]
  constructor
  · rintro ⟨⟨a, b, _, rfl⟩, hd⟩
    exact ⟨⟨a, b, rfl⟩, hd⟩
  · rintro ⟨⟨a, b, rfl⟩, hd⟩
    refine ⟨⟨a, b, ?_, rfl⟩, hd⟩
    have h1 := Complex.abs_re_le_norm (⟨a * h, b * h⟩ - z₀ : ℂ)
    have h2 := Complex.abs_im_le_norm (⟨a * h, b * h⟩ - z₀ : ℂ)
    rw [← dist_eq_norm] at h1 h2
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    rw [abs_le] at h1 h2
    have e1 : (z₀.re - R) / h ≤ (a : ℝ) := by rw [div_le_iff₀ hh]; linarith [h1.1]
    have e2 : (a : ℝ) ≤ (z₀.re + R) / h := by rw [le_div_iff₀ hh]; linarith [h1.2]
    have e3 : (z₀.im - R) / h ≤ (b : ℝ) := by rw [div_le_iff₀ hh]; linarith [h2.1]
    have e4 : (b : ℝ) ≤ (z₀.im + R) / h := by rw [le_div_iff₀ hh]; linarith [h2.2]
    exact ⟨⟨Int.cast_le.1 ((Int.floor_le _).trans e1), Int.cast_le.1 (e2.trans (Int.le_ceil _))⟩,
      Int.cast_le.1 ((Int.floor_le _).trans e3), Int.cast_le.1 (e4.trans (Int.le_ceil _))⟩

lemma latCell_subset_ball_of_mem {h : ℝ} (hh : 0 < h) {z₀ : ℂ} {R : ℝ} {z : ℂ}
    (hz : z ∈ latticeBallFinset h z₀ R) : latCell h z ⊆ closedBall z₀ (R + 2 * h) := by
  intro u hu
  have h1 := dist_lt_of_mem_latCell hh hu
  have h2 := ((mem_latticeBallFinset hh).1 hz).2
  rw [mem_closedBall]
  linarith [dist_triangle u z z₀]

/-- the cells of the lattice points in `closedBall z₀ R` cover `ball z₀ (R - 2h)` -/
lemma ball_subset_biUnion_latCell {h : ℝ} (hh : 0 < h) (z₀ : ℂ) (R : ℝ) :
    ball z₀ (R - 2 * h) ⊆ ⋃ z ∈ latticeBallFinset h z₀ R, latCell h z := by
  intro u hu
  obtain ⟨z, hz, huz⟩ := exists_latCell_mem hh u
  have h1 := dist_lt_of_mem_latCell hh huz
  rw [mem_ball] at hu
  simp only [mem_iUnion]
  refine ⟨z, (mem_latticeBallFinset hh).2 ⟨hz, ?_⟩, huz⟩
  linarith [dist_triangle z u z₀, dist_comm z u]

lemma volume_ball_le_sum_latCell {h : ℝ} (hh : 0 < h) (z₀ : ℂ) (R : ℝ) :
    volume (ball z₀ (R - 2 * h)) ≤ ∑ z ∈ latticeBallFinset h z₀ R, volume (latCell h z) :=
  (measure_mono (ball_subset_biUnion_latCell hh z₀ R)).trans (measure_biUnion_finset_le _ _)

end LQGBallBdyDim
