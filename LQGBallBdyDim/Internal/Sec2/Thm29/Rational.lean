import LQGBallBdyDim.Frozen.Defs.GenBdySet
import LQGBallBdyDim.Internal.Sec2.Upper.CoverLemmas

/-!
# The rational construction of `𝒴_s` (S1-36)

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1050-L1060), S1-36.  `genBdySet D s F f` is the union over
`k` of the sets `genLevel D s F f k` of points `z ∈ ∂𝓑_s` such that `F^r(w)` holds for all rational
`r ∈ (0, 1/(k+1))` and all rational points `w ∈ B_r(z)`.  The lattice centres at dyadic scales are rational
points (`exists_ratPt_eq_latticePt`), which is what lets the lattice cover use `F` at the cover points.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- The `k`-th stratum of `𝒴_s`. -/
def genLevel (D : ContMetric) (s : ℝ) (F : ℝ → ℂ → Set DistC) (f : DistC) (k : ℕ) : Set ℂ :=
  {z | z ∈ ballBdy D s ∧ ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < 1 / ((k : ℝ) + 1) → ∀ w : ℚ × ℚ,
    ratPt w ∈ Metric.ball z r → f ∈ F r (ratPt w)}

theorem genBdySet_subset_iUnion (D : ContMetric) (s : ℝ) (F : ℝ → ℂ → Set DistC) (f : DistC) :
    genBdySet D s F f ⊆ ⋃ k : ℕ, genLevel D s F f k := by
  rintro z ⟨hz, ε, hε, H⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.2 ⟨k, hz, fun r hr0 hr1 w hw => H r hr0 (lt_trans hr1 hk) w hw⟩

theorem genLevel_subset_ballBdy (D : ContMetric) (s : ℝ) (F : ℝ → ℂ → Set DistC) (f : DistC) (k : ℕ) :
    genLevel D s F f k ⊆ ballBdy D s := fun _ hz => hz.1

theorem genBdySet_subset_ballBdy (D : ContMetric) (s : ℝ) (F : ℝ → ℂ → Set DistC) (f : DistC) :
    genBdySet D s F f ⊆ ballBdy D s := fun _ hz => hz.1

theorem exists_ratPt_eq_latticePt (m : ℕ) (x : ℤ × ℤ) :
    ∃ w : ℚ × ℚ, ratPt w = latticePt (((1 : ℝ) / 2) ^ m) x := by
  refine ⟨(((1 : ℚ) / 2) ^ (m + 1) * (x.1 : ℚ), ((1 : ℚ) / 2) ^ (m + 1) * (x.2 : ℚ)), ?_⟩
  apply Complex.ext
  · simp only [ratPt, latticePt]; push_cast; ring
  · simp only [ratPt, latticePt]; push_cast; ring

/-- If `y ∈ genLevel … k` and the lattice centre `c` (scale `ε_m = 2^{-m}`) lies within `ε_m` of `y`, with
`2 ε_m < 1/(k+1)`, then `F^{2ε_m}(c)` holds for `f`. -/
theorem mem_F_of_genLevel {D : ContMetric} {s : ℝ} {F : ℝ → ℂ → Set DistC} {f : DistC} {k : ℕ} {y : ℂ}
    (hy : y ∈ genLevel D s F f k) (m : ℕ) (x : ℤ × ℤ)
    (hd : dist (latticePt (((1 : ℝ) / 2) ^ m) x) y < ((1 : ℝ) / 2) ^ m)
    (hsm : 2 * ((1 : ℝ) / 2) ^ m < 1 / ((k : ℝ) + 1)) :
    f ∈ F (2 * ((1 : ℝ) / 2) ^ m) (latticePt (((1 : ℝ) / 2) ^ m) x) := by
  obtain ⟨w, hw⟩ := exists_ratPt_eq_latticePt m x
  have hcast : (((2 * (1 / 2 : ℚ) ^ m : ℚ)) : ℝ) = 2 * ((1 : ℝ) / 2) ^ m := by push_cast; ring
  have hpos : 0 < ((1 : ℝ) / 2) ^ m := by positivity
  have := hy.2 (2 * (1 / 2 : ℚ) ^ m) (by rw [hcast]; positivity) (by rw [hcast]; exact hsm) w
    (by
      rw [Metric.mem_ball, hw, hcast]
      linarith)
  rw [hcast, hw] at this
  exact this

end LQGBallBdyDim

end
