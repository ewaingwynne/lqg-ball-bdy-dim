import LQGBallBdyDim.Frozen.Defs.BallBdy
import LQGBallBdyDim.Frozen.Defs.SupDistBall
import LQGBallBdyDim.Internal.Sec2.Lemma24
import LQGBallBdyDim.Internal.Sec2.Lemma25Det

/-!
# The one-point event `E^α_ε(z)` (2.1), Lemma 2.1, and the Hölder event `𝓗^ε` (2.23)

Gwynne, arXiv:1909.08588, §2.1.

* `onePointEvent γ Dm s ζ α z ε` is the event `E^α_ε(z)` of (2.1), as a **set of fields** `f : DistC`
  (`f ∈ E` means "`E` occurs for the field `f`"), so that it can be evaluated at `h` and at
  `h + x φ` (Lemma 2.6, Prop 2.10).  With `S_ε(z) = supDistBall (Dm f) z ε`:
  `|D_f(0,z) - s| ≤ ε^{ξ(Q-α)-ζ}` and `ε^{ξ(Q-α)+ζ} ≤ S_ε(z) ≤ ε^{ξ(Q-α)-ζ}`.
* `holderEvent γ Dm V ζ ε` is the repaired Hölder event of AUTO-6 / S1-25: for every `z ∈ V`,
  `S_ε(z) ∈ [ε^{ξ(Q+2)+ζ}, ε^{ξ(Q-2)-ζ}]`.
* `lemma_2_1` (S1-12 repair: `B_ε(z) ∩ ∂𝓑_s ≠ ∅`): deterministic, from the triangle inequality and
  `∂𝓑_s ⊆ {D(0,·) = s}`.
* `measurable_supDistBall`: `d ↦ S_ε(z)` is measurable on `ContMetric` (countable dense supremum).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-! ### Basic facts on `supDistBall` -/

theorem bddAbove_dist_ball (D : ContMetric) (z : ℂ) (ε : ℝ) :
    BddAbove (Set.range fun p : Metric.ball z ε × Metric.ball z ε => D.1 ((p.1 : ℂ), (p.2 : ℂ))) := by
  have hc : IsCompact (closedBall z ε ×ˢ closedBall z ε) :=
    (isCompact_closedBall z ε).prod (isCompact_closedBall z ε)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn D.1.continuous.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (le_abs_self _).trans (hM _ ⟨ball_subset_closedBall p.1.2, ball_subset_closedBall p.2.2⟩)

theorem le_supDistBall (D : ContMetric) {z u v : ℂ} {ε : ℝ} (hu : u ∈ Metric.ball z ε)
    (hv : v ∈ Metric.ball z ε) : D.1 (u, v) ≤ supDistBall D z ε := by
  unfold supDistBall
  have h1 : ∀ a : Metric.ball z ε, BddAbove (Set.range fun b : Metric.ball z ε => D.1 ((a : ℂ), (b : ℂ))) := by
    intro a
    obtain ⟨M, hM⟩ := bddAbove_dist_ball D z ε
    exact ⟨M, by rintro _ ⟨b, rfl⟩; exact hM ⟨(a, b), rfl⟩⟩
  have h2 : BddAbove (Set.range fun a : Metric.ball z ε => ⨆ b : Metric.ball z ε, D.1 ((a : ℂ), (b : ℂ))) := by
    obtain ⟨M, hM⟩ := bddAbove_dist_ball D z ε
    have : Nonempty (Metric.ball z ε) := ⟨⟨u, hu⟩⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact ciSup_le fun b => hM ⟨(a, b), rfl⟩
  exact (le_ciSup (h1 ⟨u, hu⟩) (⟨v, hv⟩ : Metric.ball z ε)).trans
    (le_ciSup h2 (⟨u, hu⟩ : Metric.ball z ε))

theorem supDistBall_le_of_forall (D : ContMetric) {z : ℂ} {ε M : ℝ} (hε : 0 < ε)
    (h : ∀ u ∈ Metric.ball z ε, ∀ v ∈ Metric.ball z ε, D.1 (u, v) ≤ M) :
    supDistBall D z ε ≤ M := by
  have : Nonempty (Metric.ball z ε) := ⟨⟨z, mem_ball_self hε⟩⟩
  exact ciSup_le fun a => ciSup_le fun b => h _ a.2 _ b.2

theorem supDistBall_nonneg (D : ContMetric) {z : ℂ} {ε : ℝ} (hε : 0 < ε) : 0 ≤ supDistBall D z ε :=
  (contMetric_nonneg D z z).trans (le_supDistBall D (mem_ball_self hε) (mem_ball_self hε))

/-! ### Measurability of `S_ε(z)` -/

theorem exists_countable_dense_sup (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Set (Metric.ball z ε), T.Countable ∧ Dense T ∧ ∀ d : ContMetric,
      supDistBall d z ε = ⨆ p : T × T, d.1 ((p.1.1 : ℂ), (p.2.1 : ℂ)) := by
  have hbn : Nonempty (Metric.ball z ε) := ⟨⟨z, mem_ball_self hε⟩⟩
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense (Metric.ball z ε)
  refine ⟨T, hTc, hTd, fun d => ?_⟩
  have hne : Nonempty T := by
    obtain ⟨a, ha⟩ := hTd.nonempty
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨M0, hM0⟩ := bddAbove_dist_ball d z ε
  have hbdd : BddAbove (Set.range fun p : T × T => d.1 ((p.1.1 : ℂ), (p.2.1 : ℂ))) :=
    ⟨M0, by rintro _ ⟨p, rfl⟩; exact hM0 ⟨(p.1.1, p.2.1), rfl⟩⟩
  apply le_antisymm
  · have : Nonempty (Metric.ball z ε) := ⟨⟨z, mem_ball_self hε⟩⟩
    refine supDistBall_le_of_forall d hε fun u hu v hv => ?_
    set M := ⨆ p : T × T, d.1 ((p.1.1 : ℂ), (p.2.1 : ℂ))
    let F : Set (Metric.ball z ε × Metric.ball z ε) := {p | d.1 ((p.1 : ℂ), (p.2 : ℂ)) ≤ M}
    have hFc : IsClosed F := by
      refine isClosed_le ?_ continuous_const
      exact d.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have hsub : (T ×ˢ T) ⊆ F := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact le_ciSup hbdd ((⟨a, ha⟩, ⟨b, hb⟩) : T × T)
    have hdense : Dense (T ×ˢ T) := hTd.prod hTd
    have := hdense.closure_eq ▸ closure_minimal hsub hFc
    exact this (mem_univ ((⟨u, hu⟩, ⟨v, hv⟩) : Metric.ball z ε × Metric.ball z ε))
  · exact ciSup_le fun p => le_supDistBall d p.1.1.2 p.2.1.2

theorem measurable_supDistBall (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun d : ContMetric => supDistBall d z ε) := by
  obtain ⟨T, hTc, -, hT⟩ := exists_countable_dense_sup z hε
  have : Countable T := hTc.to_subtype
  have : Countable (T × T) := inferInstance
  simp_rw [hT]
  exact Measurable.iSup fun p => measurable_dist_eval _ _

/-! ### The events -/

/-- The one-point event `E^α_ε(z)` of (2.1) (paper.txt:L486-L494), as a set of fields `f` (the metric is
`Dm f`): `D_f(0,z) ∈ [s - ε^{ξ(Q-α)-ζ}, s + ε^{ξ(Q-α)-ζ}]` and
`S_ε(z) ∈ [ε^{ξ(Q-α)+ζ}, ε^{ξ(Q-α)-ζ}]`. -/
def onePointEvent (γ : ℝ) (Dm : DistC → ContMetric) (s ζ α : ℝ) (z : ℂ) (ε : ℝ) : Set DistC :=
  {f | |(Dm f).1 (0, z) - s| ≤ ε ^ (xiGamma γ * (Q γ - α) - ζ) ∧
      ε ^ (xiGamma γ * (Q γ - α) + ζ) ≤ supDistBall (Dm f) z ε ∧
      supDistBall (Dm f) z ε ≤ ε ^ (xiGamma γ * (Q γ - α) - ζ)}

/-- The repaired Hölder event `𝓗^ε` of (2.23) (AUTO-6, S1-25): for every `z ∈ V`,
`S_ε(z) ∈ [ε^{ξ(Q+2)+ζ}, ε^{ξ(Q-2)-ζ}]`. -/
def holderEvent (γ : ℝ) (Dm : DistC → ContMetric) (V : Set ℂ) (ζ ε : ℝ) : Set DistC :=
  {f | ∀ z ∈ V, ε ^ (xiGamma γ * (Q γ + 2) + ζ) ≤ supDistBall (Dm f) z ε ∧
      supDistBall (Dm f) z ε ≤ ε ^ (xiGamma γ * (Q γ - 2) - ζ)}

theorem measurableSet_onePointEvent {γ : ℝ} {Dm : DistC → ContMetric} (hDm : Measurable Dm)
    (s ζ α : ℝ) (z : ℂ) {ε : ℝ} (hε : 0 < ε) : MeasurableSet (onePointEvent γ Dm s ζ α z ε) := by
  have h1 : Measurable fun f : DistC => (Dm f).1 (0, z) := (measurable_dist_eval 0 z).comp hDm
  have h2 : Measurable fun f : DistC => supDistBall (Dm f) z ε := (measurable_supDistBall z hε).comp hDm
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le (continuous_abs.measurable.comp (h1.sub_const s)) measurable_const
  · exact measurableSet_le measurable_const h2
  · exact measurableSet_le h2 measurable_const

/-! ### Lemma 2.1 -/

/-- The ball boundary lies in the metric sphere (deterministic; no length structure needed). -/
theorem ballBdy_subset_sphere (D : ContMetric) (s : ℝ) :
    ballBdy D s ⊆ {w : ℂ | D.1 (0, w) = s} := by
  have hU : IsOpen {w : ℂ | D.1 (0, w) < s} :=
    isOpen_lt (D.1.continuous.comp (Continuous.prodMk continuous_const continuous_id)) continuous_const
  have hcl : closure {w : ℂ | D.1 (0, w) < s} ⊆ {w : ℂ | D.1 (0, w) ≤ s} :=
    closure_minimal (fun w (hw : D.1 (0, w) < s) => le_of_lt hw)
      (isClosed_le (D.1.continuous.comp (Continuous.prodMk continuous_const continuous_id))
        continuous_const)
  intro w hw
  unfold ballBdy at hw
  rw [frontier, hU.interior_eq] at hw
  exact le_antisymm (hcl hw.1) (not_lt.1 hw.2)

/-- **Lemma 2.1** (S1-12 repair: `B_ε(z) ∩ ∂𝓑_s ≠ ∅`).  If the ball `B_ε(z)` meets `∂𝓑_s(0; D_f)` and
`S_ε(z) ∈ [ε^{ξ(Q-α)+ζ}, ε^{ξ(Q-α)-ζ}]`, then `E^α_ε(z)` occurs.  Deterministic: a boundary point `w` has
`D_f(0,w) = s` (`ballBdy_subset_sphere`), and `|D_f(0,z) - D_f(0,w)| ≤ D_f(z,w) ≤ S_ε(z)`. -/
theorem lemma_2_1 (γ : ℝ) (Dm : DistC → ContMetric) (s ζ α : ℝ) (z : ℂ) {ε : ℝ} (hε : 0 < ε) (f : DistC)
    (hmeet : (Metric.ball z ε ∩ ballBdy (Dm f) s).Nonempty)
    (hS : ε ^ (xiGamma γ * (Q γ - α) + ζ) ≤ supDistBall (Dm f) z ε ∧
      supDistBall (Dm f) z ε ≤ ε ^ (xiGamma γ * (Q γ - α) - ζ)) :
    f ∈ onePointEvent γ Dm s ζ α z ε := by
  obtain ⟨w, hwb, hws⟩ := hmeet
  have hw : (Dm f).1 (0, w) = s := ballBdy_subset_sphere _ _ hws
  have hzb : z ∈ Metric.ball z ε := mem_ball_self hε
  have hzw : (Dm f).1 (z, w) ≤ supDistBall (Dm f) z ε := le_supDistBall _ hzb hwb
  have t1 : (Dm f).1 (0, w) ≤ (Dm f).1 (0, z) + (Dm f).1 (z, w) := (Dm f).2.triangle 0 z w
  have t2 : (Dm f).1 (0, z) ≤ (Dm f).1 (0, w) + (Dm f).1 (w, z) := (Dm f).2.triangle 0 w z
  have hsymm : (Dm f).1 (w, z) = (Dm f).1 (z, w) := (Dm f).2.symm w z
  refine ⟨?_, hS⟩
  rw [abs_le]
  constructor <;> linarith [hS.2]

end LQGBallBdyDim

end
