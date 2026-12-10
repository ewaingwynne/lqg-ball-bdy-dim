import LQGBallBdyDim.Internal.Sec2.Thm29.Prop210
import LQGBallBdyDim.Internal.Sec2.Prop27
import LQGBallBdyDim.Internal.Sec2.Thm29.Rational

/-!
# The `α`-grid with the auxiliary events `F^ε(z)` (Theorem 2.9, display (2.44))

Gwynne, arXiv:1909.08588, Theorem 2.9 (paper.txt:L1027-L1072): "follow exactly the argument of Section 2.2",
i.e. Proposition 2.7 with `F`.  With the `α`-uniform rate `rζ` of ruling R7:

* `worstEventF`: `worstEvent ∩ F^ε(z)`, the union over the grid of `E^{α_j}_ε(z) ∩ F^ε(z)`;
* `grid_prop_210`: Proposition 2.10 at all the grid points `α_j` simultaneously (`ε₁` the minimum);
* `deterministic cover`: `lemma_2_7_det` and `mem_F_of_genLevel` give the membership in `worstEventF`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- `⋃_j (E^{α_j}_ε(z) ∩ F^ε(z))`. -/
def worstEventF (γ : ℝ) (Dm : DistC → ContMetric) (s ζ : ℝ) (F : ℝ → ℂ → Set DistC) (z : ℂ) (ε : ℝ) :
    Set DistC :=
  worstEvent γ Dm s ζ z ε ∩ F ε z

theorem measurableSet_worstEventF {γ : ℝ} {Dm : DistC → ContMetric} (hDm : Measurable Dm) (s ζ : ℝ)
    {F : ℝ → ℂ → Set DistC} (hFm : ∀ ε z, MeasurableSet (F ε z)) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (worstEventF γ Dm s ζ F z ε) :=
  (measurableSet_worstEvent hDm s ζ z hε).inter (hFm ε z)

theorem worstEventF_subset_biUnion (γ : ℝ) (Dm : DistC → ContMetric) (s ζ : ℝ) (F : ℝ → ℂ → Set DistC)
    (z : ℂ) (ε : ℝ) :
    worstEventF γ Dm s ζ F z ε ⊆ ⋃ j ∈ Finset.range (gridN γ ζ + 1),
      (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z) := by
  rintro f ⟨hf, hF⟩
  unfold worstEvent at hf
  simp only [Set.mem_iUnion] at hf ⊢
  obtain ⟨j, hj, hjf⟩ := hf
  exact ⟨j, hj, hjf, hF⟩

/-- Proposition 2.10 at every grid point `α_j` (`j ≤ N`), with the `α`-uniform `rζ` (R7). -/
theorem grid_prop_210 {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P)
    (F : ℝ → ℂ → Set DistC) (hFm : ∀ ε z, MeasurableSet (F ε z)) (q : ℝ → ℝ) (rζ : ℝ → ℝ)
    {V K : Set ℂ} (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hKV : K ⊆ V) {ζ : ℝ} (hζ : 0 < ζ)
    (h1V : ∀ α ∈ Icc (-2 : ℝ) 2, ∃ rε : ℝ → ℝ, Tendsto rε (𝓝[>] 0) (𝓝 0) ∧ ∀ z ∈ V, ∀ ε : ℝ, 0 < ε →
      P {ω | h ω ∈ F ε z ∧ supDistBall (Dm (h ω)) z ε ∈
        Icc (ε ^ (xiGamma γ * (Q γ - α) + 2 * ζ)) (ε ^ (xiGamma γ * (Q γ - α) - 2 * ζ))} ≤
        ENNReal.ofReal (ε ^ (α ^ 2 / 2 + q α + rζ (2 * ζ) + rε ε)))
    (h2V : ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ z ∈ V,
      Blueprint.AEEventIn P (Blueprint.fieldSigmaClosed h Uᶜ) (h ⁻¹' F ε z))
    (s : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ z ∈ K, ∀ j ∈ Finset.range (gridN γ ζ + 1),
      P (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)) ≤
        ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - gridAlpha γ ζ j) +
          (gridAlpha γ ζ j ^ 2 / 2 + q (gridAlpha γ ζ j) + rζ (2 * ζ)) - ζ - η)) := by
  have hξ : 0 < xiGamma γ := Params.xi_pos hγ0
  have hex : ∀ j : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ K,
      P (h ⁻¹' (onePointEvent γ Dm s ζ (gridAlpha γ ζ j) z ε ∩ F ε z)) ≤
        ENNReal.ofReal (ε ^ (xiGamma γ * (Q γ - gridAlpha γ ζ j) +
          (gridAlpha γ ζ j ^ 2 / 2 + q (gridAlpha γ ζ j) + rζ (2 * ζ)) - ζ - η)) := fun j =>
    prop_2_10 hγ0 hγ2 hD hh F hFm hK hK0 hKV (α := gridAlpha γ ζ j)
      (c := gridAlpha γ ζ j ^ 2 / 2 + q (gridAlpha γ ζ j) + rζ (2 * ζ)) (ζ' := 2 * ζ) hζ
      (by linarith) (h1V _ ⟨neg_two_le_gridAlpha γ ζ hξ hζ j, gridAlpha_le_two γ ζ j⟩) h2V s hη
  choose ε₀ hε₀0 hε₀ using hex
  refine ⟨(Finset.range (gridN γ ζ + 1)).inf' ⟨0, by simp⟩ ε₀,
    (Finset.lt_inf'_iff _).2 fun j _ => hε₀0 j, fun ε hε hεlt z hz j hj => ?_⟩
  exact hε₀ j ε hε (lt_of_lt_of_le hεlt (Finset.inf'_le _ hj)) z hz

end LQGBallBdyDim

end
