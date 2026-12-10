import LQGBallBdyDim.Internal.Sec2.Prop27
import LQGBallBdyDim.Internal.Sec2.HolderEventProb
import LQGBallBdyDim.Internal.Sec2.Upper.CoverLemmas

/-!
# Lattice covers and the cover sums of the Theorem 1.1 upper bounds

Gwynne, arXiv:1909.08588, proof of Theorem 1.1 (upper bound) (paper.txt:L853-L908; S1-29 (d), (e)).

* `ae_eventually_holderEvent`: almost surely the repaired Hölder event `𝓗^ε` holds for all small `ε`
  (deterministic from the local Hölder bounds; this replaces `P[𝓗^ε] → 1` and avoids measurability of `𝓗^ε`);
* `activeIdx`, `coverSum`: the active lattice indices at scale `ε` and the sum
  `∑_{z ∈ Z^ε ∩ K} 1_{worstEvent}(z) u_z`; `ballBdy_inter_subset_cover`: on `𝓗^ε(K)` the active balls cover
  `∂𝓑_s ∩ V` (deterministic, `lemma_2_7_det`);
* `measurable_coverSum`, `lintegral_coverSum_le`: measurability and the first-moment bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

/-- A.s. the repaired Hölder event `𝓗^ε` holds for all small `ε` (a deterministic consequence of the local
Hölder bounds; no measurability of `𝓗^ε` is needed). -/
theorem ae_eventually_holderEvent {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) {V : Set ℂ}
    (hV : Bornology.IsBounded V) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᵐ ω ∂P, ∀ᶠ ε : ℝ in 𝓝[>] 0, h ω ∈ holderEvent γ Dm V ζ ε := by
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : ℂ)
  obtain ⟨χ, χ', hχ0, hχ, hχ', hdet⟩ := holder_det hγ0 hγ2 hR hζ
  have hae := LQGMetricKPZ.holder_local_ae_ball hγ0 hγ2 hD P hh hχ0 hχ hχ' (R + 1)
  filter_upwards [hae] with ω ⟨ε, hε, hω⟩
  obtain ⟨ε₂, hε₂pos, hε₂⟩ := hdet ε hε
  filter_upwards [Ioc_mem_nhdsGT hε₂pos] with ε' hε'
  exact fun z hz => hε₂ (Dm (h ω)) hω ε' hε'.1 hε'.2 z hz

open Classical in
/-- Active lattice indices at scale `ε` for the field `f`: lattice points whose centre lies in `K` and for
which the worst-case event occurs. -/
def activeIdx (γ : ℝ) (Dm : DistC → ContMetric) (s ζ : ℝ) (K : Set ℂ) (R ε : ℝ) (f : DistC) :
    Finset (ℤ × ℤ) :=
  (latticeBox ε R).filter fun x => latticePt ε x ∈ K ∧ f ∈ worstEvent γ Dm s ζ (latticePt ε x) ε

open Classical in
/-- `∑_{z ∈ Z^ε ∩ K} 1_{worstEvent(z)}(f) u_z(f)`. -/
def coverSum (γ : ℝ) (Dm : DistC → ContMetric) (s ζ : ℝ) (K : Set ℂ) (R ε : ℝ)
    (u : ℂ → DistC → ℝ≥0∞) (f : DistC) : ℝ≥0∞ :=
  ∑ x ∈ (latticeBox ε R).filter (fun x => latticePt ε x ∈ K),
    (worstEvent γ Dm s ζ (latticePt ε x) ε).indicator (u (latticePt ε x)) f

theorem coverSum_eq_sum_active (γ : ℝ) (Dm : DistC → ContMetric) (s ζ : ℝ) (K : Set ℂ) (R ε : ℝ)
    (u : ℂ → DistC → ℝ≥0∞) (f : DistC) :
    coverSum γ Dm s ζ K R ε u f = ∑ x ∈ activeIdx γ Dm s ζ K R ε f, u (latticePt ε x) f := by
  classical
  unfold coverSum activeIdx
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : latticePt ε x ∈ K <;> by_cases h2 : f ∈ worstEvent γ Dm s ζ (latticePt ε x) ε <;>
    simp [h1, h2]

/-- Deterministic cover: on the Hölder event `𝓗^ε(K)`, the lattice balls with active index cover
`∂𝓑_s ∩ V` (S1-29 (d)). -/
theorem ballBdy_inter_subset_cover {γ : ℝ} (hγ0 : 0 < γ) {Dm : DistC → ContMetric} {s ζ : ℝ}
    {V K : Set ℂ} {R δ : ℝ} (hVR : V ⊆ closedBall 0 R)
    (hVK : ∀ y ∈ V, ∀ z : ℂ, dist y z < δ → z ∈ K) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hεδ : ε ≤ δ)
    (hζ : 0 < ζ) {f : DistC} (hf : f ∈ holderEvent γ Dm K ζ ε) :
    ballBdy (Dm f) s ∩ V ⊆ ⋃ x ∈ activeIdx γ Dm s ζ K R ε f, Metric.ball (latticePt ε x) ε := by
  classical
  rintro y ⟨hyB, hyV⟩
  have hyR : ‖y‖ ≤ R := by simpa using hVR hyV
  obtain ⟨x, hxbox, hxd⟩ := exists_latticePt hε hyR
  have hxK : latticePt ε x ∈ K := hVK y hyV _ (lt_of_lt_of_le hxd hεδ)
  have hyball : y ∈ Metric.ball (latticePt ε x) ε := mem_ball.2 hxd
  have hW : f ∈ worstEvent γ Dm s ζ (latticePt ε x) ε :=
    lemma_2_7_det hγ0 Dm s hζ hε hε1 f ⟨y, hyball, hyB⟩ (hf _ hxK)
  simp only [Set.mem_iUnion]
  exact ⟨x, by simp [activeIdx, hxbox, hxK, hW], hyball⟩

theorem measurable_coverSum {γ : ℝ} {Dm : DistC → ContMetric} (hDm : Measurable Dm) (s ζ : ℝ)
    (K : Set ℂ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) {u : ℂ → DistC → ℝ≥0∞} (hu : ∀ z, Measurable (u z)) :
    Measurable (coverSum γ Dm s ζ K R ε u) := by
  unfold coverSum
  exact Finset.measurable_sum _ fun x _ =>
    (hu _).indicator (measurableSet_worstEvent hDm s ζ _ hε)

theorem lintegral_coverSum_le {γ : ℝ} {Dm : DistC → ContMetric} (hDm : Measurable Dm) (s ζ : ℝ)
    (K : Set ℂ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) {u : ℂ → DistC → ℝ≥0∞} (hu : ∀ z, Measurable (u z))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {h : Ω → DistC} (hh : Measurable h) {B : ℝ≥0∞}
    (hB : ∀ x ∈ latticeBox ε R, latticePt ε x ∈ K →
      ∫⁻ ω, (worstEvent γ Dm s ζ (latticePt ε x) ε).indicator (u (latticePt ε x)) (h ω) ∂P ≤ B) :
    ∫⁻ ω, coverSum γ Dm s ζ K R ε u (h ω) ∂P ≤ ((latticeBox ε R).card : ℝ≥0∞) * B := by
  classical
  unfold coverSum
  have hm : ∀ x ∈ (latticeBox ε R).filter (fun x => latticePt ε x ∈ K),
      Measurable fun ω => (worstEvent γ Dm s ζ (latticePt ε x) ε).indicator (u (latticePt ε x)) (h ω) :=
    fun x _ => ((hu _).indicator (measurableSet_worstEvent hDm s ζ _ hε)).comp hh
  rw [lintegral_finsetSum _ hm]
  calc _ ≤ ∑ x ∈ (latticeBox ε R).filter (fun x => latticePt ε x ∈ K), B :=
        Finset.sum_le_sum fun x hx => hB x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    _ = (((latticeBox ε R).filter (fun x => latticePt ε x ∈ K)).card : ℝ≥0∞) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        have := Finset.card_filter_le (latticeBox ε R) (fun x => latticePt ε x ∈ K)
        gcongr

end LQGBallBdyDim

end
