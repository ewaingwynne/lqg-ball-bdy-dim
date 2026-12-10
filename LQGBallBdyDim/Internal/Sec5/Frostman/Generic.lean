import LQGBallBdyDim.Internal.Sec5.Frostman.PairBound
import LQGBallBdyDim.Internal.Sec5.Frostman.WeakLimitF
import LQGBallBdyDim.Internal.Sec5.Frostman.FirstMoment
import LQGBallBdyDim.Internal.Sec5.Frostman.PerfectSet
import LQGBallBdyDim.Internal.Sec5.Frostman.LatticeSums
import LQGMetricKPZ.Infrastructure.Energy.Method

/-!
# Frostman glue (packet D1): the generic second-moment / Frostman argument of Proposition 5.19

Abstract events `G n z` (`z` in the lattice `Z n = latticeBallFinset (h n) z₀ R`) and `F`, with
* one-point: `P(G n z)⁻¹ ≤ (e n)^{-(a + r n)}`, `r n → 0`;
* two-point: `P(G n z ∩ G n w) ≤ |z - w|^{-(b + ρ |z - w|)} P(G n z) P(G n w)` for `z ≠ w`, `ρ(t) → 0` (`t → 0`),
  `ρ` bounded, `0 < b < 2`, `a ≤ b`;
* first moment: `P(G n z ∩ F) ≥ c₀ P(G n z)`;
* scales: `h n ≤ (e n)^{1-θ}` eventually for every `θ ∈ (0, 1)` (the paper's `ε_{n-3} = ε_n^{1+o(1)}`).

Conclusion (`exists_event_frostman_glue`): for every `Δ < 2 - b` there is a measurable event `E ⊆ F` of positive
probability on which `Δ ≤ dim_H 𝒫` (`perfectSet`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace LQGBallBdyDim

open LQGMetricKPZ

lemma isFiniteMeasure_restrict_closedBall (z₀ : ℂ) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (closedBall z₀ r)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Complex.volume_closedBall]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top

lemma energy_restrict_closedBall_lt_top (z₀ : ℂ) (r : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 2) :
    energy d (volume.restrict (closedBall z₀ r)) < ⊤ := by
  have := isFiniteMeasure_restrict_closedBall z₀ r
  refine energy_lt_top_of_frostman (C := NNReal.pi) (d := 2) hd0 hd ?_
  intro x s hs
  calc volume.restrict (closedBall z₀ r) (closedBall x s) ≤ volume (closedBall x s) :=
        Measure.restrict_le_self _
    _ = _ := by
        rw [Complex.volume_closedBall, ENNReal.rpow_two, mul_comm]

/-- the cells of `Z n` lie in `closedBall z₀ (R + 1)` as soon as `h ≤ 1/2` -/
lemma latCell_subset_closedBall_one {h : ℝ} (hh : 0 < h) (hh2 : h ≤ 1 / 2) {z₀ : ℂ} {R : ℝ} {z : ℂ}
    (hz : z ∈ latticeBallFinset h z₀ R) : latCell h z ⊆ closedBall z₀ (R + 1) :=
  (latCell_subset_ball_of_mem hh hz).trans (closedBall_subset_closedBall (by linarith))

/-- **(5.57)/(5.58), lattice sums.**  For the lattice points of spacing `h ≤ 1/2` in `closedBall z₀ R` and
`0 ≤ κ < 2`, the off-diagonal sum `Σ_{z ≠ w} h⁴ |z - w|^{-κ}` is bounded by the finite constant
`5^κ I_κ(volume|_{closedBall z₀ (R+1)})`, independent of `h` and of the subset `D` of lattice points. -/
theorem lattice_sum_le_const {h : ℝ} (hh : 0 < h) (hh2 : h ≤ 1 / 2) {z₀ : ℂ} {R : ℝ}
    {D : Finset ℂ} (hD : D ⊆ latticeBallFinset h z₀ R) {κ : ℝ} (hκ : 0 ≤ κ) (hκ2 : κ < 2) :
    ∑ z ∈ D, ∑ w ∈ D.erase z, ENNReal.ofReal (h ^ 4 * dist z w ^ (-κ)) ≤
      ENNReal.ofReal (5 ^ κ) * energy κ (volume.restrict (closedBall z₀ (R + 1))) ∧
    ENNReal.ofReal (5 ^ κ) * energy κ (volume.restrict (closedBall z₀ (R + 1))) < ⊤ := by
  have := isFiniteMeasure_restrict_closedBall z₀ (R + 1)
  refine ⟨lattice_sum_le_energy hh (fun z hz => ((mem_latticeBallFinset hh).1 (hD hz)).1) hκ _ ?_,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (energy_restrict_closedBall_lt_top z₀ (R + 1) hκ hκ2)⟩
  intro z hz
  rw [Measure.restrict_apply (measurableSet_latCell _ _),
    inter_eq_left.2 (latCell_subset_closedBall_one hh hh2 (hD hz)), volume_latCell h hh.le]

lemma iInter_cells_subset_perfectSet {h : ℕ → ℝ} (hh0 : ∀ n, 0 < h n) (hht : Tendsto h atTop (𝓝 0))
    {Ω : Type*} (L : ℕ → Finset ℂ) (G : ℕ → ℂ → Set Ω) (ω : Ω) (N₀ : ℕ) :
    (⋂ j : ℕ, closure (⋃ n ∈ Ici (j + N₀), ⋃ z ∈ L n, ⋃ (_ : ω ∈ G n z), latCell (h n) z)) ⊆
      perfectSet L G ω := by
  intro u hu
  refine mem_iInter.2 fun N => ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hht.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4)))
  have hu' := mem_iInter.1 hu (max N M)
  rw [Metric.mem_closure_iff] at hu'
  obtain ⟨v, hv, hd⟩ := hu' (ε / 2) (by linarith)
  simp only [mem_iUnion, mem_Ici] at hv
  obtain ⟨n, hn, z, hz, hωz, hvz⟩ := hv
  have h1 := dist_lt_of_mem_latCell (hh0 n) hvz
  have h2 := hM n (by omega)
  refine ⟨z, mem_iUnion₂.2 ⟨n, by simp only [mem_Ici]; omega, hz, hωz⟩, ?_⟩
  linarith [dist_triangle u v z]

section main

variable {Ω : Type*} [MeasurableSpace Ω]

theorem exists_event_frostman_glue_pos (P : Measure Ω) [IsProbabilityMeasure P]
    (e h : ℕ → ℝ) (he0 : ∀ n, 0 < e n) (hh0 : ∀ n, 0 < h n) (he : Tendsto e atTop (𝓝 0))
    (hhe : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ n in atTop, h n ≤ e n ^ (1 - θ))
    (z₀ : ℂ) {R : ℝ} (hR : 0 < R)
    (G : ℕ → ℂ → Set Ω) (F : Set Ω) (hGm : ∀ n z, MeasurableSet (G n z)) (hFm : MeasurableSet F)
    {a b : ℝ} (hb0 : 0 < b) (hab : a ≤ b) (hb2 : b < 2)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hone : ∀ᶠ n in atTop, ∀ z ∈ latticeBallFinset (h n) z₀ R,
      (P (G n z))⁻¹ ≤ ENNReal.ofReal (e n ^ (-(a + r n))))
    (ρ : ℝ → ℝ) (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0)) (hρB : ∃ B, ∀ t, |ρ t| ≤ B)
    (htwo : ∀ᶠ n in atTop, ∀ z ∈ latticeBallFinset (h n) z₀ R, ∀ w ∈ latticeBallFinset (h n) z₀ R,
      z ≠ w → P (G n z ∩ G n w) ≤
        ENNReal.ofReal (dist z w ^ (-(b + ρ (dist z w)))) * (P (G n z) * P (G n w)))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hfirst : ∀ᶠ n in atTop, ∀ z ∈ latticeBallFinset (h n) z₀ R,
      ENNReal.ofReal c₀ * P (G n z) ≤ P (G n z ∩ F))
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ < 2 - b) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < P E ∧ E ⊆ F ∧
      ∀ ω ∈ E, ENNReal.ofReal Δ ≤
        dimH (perfectSet (fun n => latticeBallFinset (h n) z₀ R) G ω) := by
  classical
  set L : ℕ → Finset ℂ := fun n => latticeBallFinset (h n) z₀ R with hL
  set η : ℝ := (2 - b - Δ) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hκ0 : 0 < b + η := by linarith
  have hκ2 : b + η < 2 := by rw [hη]; linarith
  have hκΔ : b + η + Δ < 2 := by rw [hη]; linarith
  obtain ⟨B, hB⟩ := hρB
  obtain ⟨δ, hδ, hρδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → |ρ t| ≤ η := by
    have := hρ.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hη0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨δ, hδ, H⟩ := this
    refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
    have h1 : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ
    have := H h1 (mem_Ioi.2 ht0)
    rwa [Real.dist_eq, sub_zero] at this
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_real_pair_bound (b := b) (η := η) (δ := min δ 1) (B := B) (R := R)
    hb0 hη0 (lt_min hδ one_pos) (min_le_right _ _) hB
    (fun t ht hlt => hρδ t ht (lt_of_lt_of_le hlt (min_le_left _ _)))
  set C : ℝ := max C₁ (4 ^ (b + η)) with hC
  have hC0 : 0 < C := lt_max_of_lt_left hC₁0
  have hCC : ∀ t s : ℝ, 0 < t → t ≤ 2 * R → 0 < s → s ≤ 5 * t →
      t ^ (-(b + ρ t)) ≤ C * (s ^ (-(b + η)) + 1) := by
    intro t s ht ht2 hs hst
    refine (hC₁ t s ht ht2 hs hst).trans ?_
    have : 0 ≤ s ^ (-(b + η)) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have hC4 : (1 : ℝ) * 4 ^ (b + η) ≤ C := by rw [one_mul]; exact le_max_right _ _
  set θ : ℝ := η / (2 * (b + η)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; linarith
  have hθκ : θ * (b + η) = η / 2 := by rw [hθ]; field_simp
  have hhθ := hhe θ hθ0 hθ1
  have hlim : Tendsto (fun n => e n ^ (1 - θ)) atTop (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0 : ℝ) (1 - θ) (Or.inr (by linarith))).tendsto.comp he
    rw [Real.zero_rpow (by linarith : (1 - θ) ≠ 0)] at this
    exact this
  have hht : Tendsto h atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => (hh0 n).le) hhθ hlim
  have hhsmall : ∀ᶠ n in atTop, h n < min (1 / 2) (R / 4) :=
    hht.eventually (gt_mem_nhds (by positivity))
  have he1 : ∀ᶠ n in atTop, e n < 1 := he.eventually (gt_mem_nhds one_pos)
  have hr1 : ∀ᶠ n in atTop, r n < η / 2 := hr.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hhθ.and (hhsmall.and (he1.and (hr1.and (hone.and (htwo.and hfirst))))))
  set K : Set ℂ := closedBall z₀ (R + 1) with hK
  set μ : Measure ℂ := volume.restrict K with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_closedBall z₀ (R + 1)
  have hμK : μ Kᶜ = 0 := by
    rw [hμ, Measure.restrict_apply measurableSet_closedBall.compl, compl_inter_self, measure_empty]
  have hLpt : ∀ n z, z ∈ L n → IsLatticePt (h n) z ∧ dist z z₀ ≤ R := fun n z hz =>
    (mem_latticeBallFinset (hh0 n)).1 hz
  have hdisj : ∀ n, ((L n : Finset ℂ) : Set ℂ).PairwiseDisjoint (latCell (h n)) := by
    intro n z hz w hw hne
    exact latCell_disjoint (hh0 n) (hLpt n z hz).1 (hLpt n w hw).1 hne
  have hcellK : ∀ n ≥ N, ∀ z ∈ L n, latCell (h n) z ⊆ K := by
    intro n hn z hz
    obtain ⟨_, h2, _⟩ := hN n hn
    exact latCell_subset_closedBall_one (hh0 n) (le_trans h2.le (min_le_left _ _)) hz
  have hμcell : ∀ n ≥ N, ∀ z ∈ L n, μ (latCell (h n) z) = volume (latCell (h n) z) := by
    intro n hn z hz
    rw [hμ, Measure.restrict_apply (measurableSet_latCell _ _), inter_eq_left.2 (hcellK n hn z hz)]
  -- the pair bound and diagonal bound
  have hdiag : ∀ n ≥ N, ∀ z ∈ L n,
      P (G n z) ≠ 0 ∧ (P (G n z))⁻¹ ≤ ENNReal.ofReal (1 * h n ^ (-(b + η))) := by
    intro n hn z hz
    obtain ⟨h1, _, h3, h4, h5, _, _⟩ := hN n hn
    have h6 := h5 z hz
    refine ⟨?_, ?_⟩
    · intro h0
      rw [h0, ENNReal.inv_zero] at h6
      exact absurd h6 (not_le.2 ENNReal.ofReal_lt_top)
    · refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow : (1 - θ) * (b + η) = b + η / 2 := by rw [sub_mul, one_mul, hθκ]; ring
      calc e n ^ (-(a + r n)) ≤ e n ^ (-((1 - θ) * (b + η))) :=
            Real.rpow_le_rpow_of_exponent_ge (he0 n) h3.le (by linarith)
        _ = (e n ^ (1 - θ)) ^ (-(b + η)) := by
            rw [← Real.rpow_mul (he0 n).le]; congr 1; ring
        _ ≤ h n ^ (-(b + η)) :=
            Real.rpow_le_rpow_of_nonpos (hh0 n) h1 (by linarith)
        _ = 1 * h n ^ (-(b + η)) := (one_mul _).symm
  have hP0 : ∀ n ≥ N, ∀ z ∈ L n, P (G n z) ≠ 0 := fun n hn z hz => (hdiag n hn z hz).1
  have hpk : ∀ n ≥ N, PairKernelBound P (G n) (h n) (L n) (b + η) C := by
    intro n hn
    obtain ⟨_, _, _, _, _, h6, _⟩ := hN n hn
    exact pairKernelBound_of_paper (hh0 n) (hLpt n) hb0 hη0 hCC hC0 zero_le_one hC4 h6 (hdiag n hn)
  -- energies of `μ`
  have e1 : energy (b + η) μ < ⊤ := energy_restrict_closedBall_lt_top z₀ (R + 1) hκ0.le hκ2
  have e2 : energy (b + η + Δ) μ < ⊤ :=
    energy_restrict_closedBall_lt_top z₀ (R + 1) (by linarith) hκΔ
  have e3 : energy Δ μ < ⊤ := energy_restrict_closedBall_lt_top z₀ (R + 1) hΔ0.le (by linarith)
  have hμuniv : μ univ < ⊤ := measure_lt_top _ _
  set M₂ : ℝ≥0∞ := ENNReal.ofReal C * (energy (b + η) μ + μ univ ^ 2) with hM₂
  set M₃ : ℝ≥0∞ := ENNReal.ofReal C * (energy (b + η + Δ) μ + energy Δ μ) with hM₃
  have hM₂t : M₂ ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨e1, ENNReal.pow_lt_top hμuniv⟩)).ne
  have hM₃t : M₃ ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨e2, e3⟩)).ne
  have hballpos : 0 < volume (ball z₀ (R / 2)) := Metric.measure_ball_pos _ _ (by linarith)
  set m₀ : ℝ≥0∞ := ENNReal.ofReal c₀ * volume (ball z₀ (R / 2)) with hm₀
  have hm₀0 : m₀ ≠ 0 := mul_ne_zero (by simpa using hc₀) hballpos.ne'
  -- the random measures
  let ν : ℕ → Ω → Measure ℂ := fun m =>
    nuMeasure P (G (m + N)) (latCell (h (m + N))) (L (m + N)) μ
  let Fcl : ℕ → Ω → Set ℂ := fun j ω =>
    closure (⋃ n ∈ Ici (j + N), ⋃ z ∈ L n, ⋃ (_ : ω ∈ G n z), latCell (h n) z)
  have hNm : ∀ m : ℕ, m + N ≥ N := fun m => Nat.le_add_left _ _
  have hSm : ∀ n, ∀ z ∈ L n, MeasurableSet (latCell (h n) z) := fun n z _ => measurableSet_latCell _ _
  have hsumcell : ∀ n ≥ N, ∑ z ∈ L n, μ (latCell (h n) z) ≤ μ univ := by
    intro n hn
    rw [← measure_biUnion_finset (hdisj n) (hSm n)]
    exact measure_mono (subset_univ _)
  obtain ⟨E, hEm, hEP, hEF, hE⟩ := exists_event_weak_limit_of_event (P := P) (K := K)
    (isCompact_closedBall z₀ (R + 1)) (Fcl := Fcl) (fun j ω => isClosed_closure) hΔ0 (F := F) hFm ν
    (fun m ω => isFiniteMeasure_nuMeasure (fun z hz => hP0 _ (hNm m) z hz) (hSm _) ω)
    (fun m => measurable_nuMeasure (fun z _ => hGm _ _) (hSm _))
    (fun m ω => nuMeasure_compl_eq_zero_of_null (hSm _) measurableSet_closedBall hμK ω)
    (fun j m ω hjm => by
      refine nuMeasure_compl_eq_zero_of_support (fun z _ => hGm _ _) (hSm _)
        isClosed_closure.measurableSet ω ?_
      intro z hz hωz
      have hsub : latCell (h (m + N)) z ⊆ Fcl j ω := by
        intro x hx
        refine subset_closure ?_
        simp only [mem_iUnion, mem_Ici]
        exact ⟨m + N, by omega, z, hz, hωz, hx⟩
      have : (Fcl j ω)ᶜ ∩ latCell (h (m + N)) z = ∅ :=
        eq_empty_of_subset_empty fun x hx => hx.1 (hsub hx.2)
      rw [this]; exact measure_empty)
    hm₀0 hM₂t hM₃t
    (fun m => by
      have hn := hNm m
      obtain ⟨_, _, _, _, _, _, h7⟩ := hN _ hn
      refine le_trans ?_ (le_lintegral_indicator_nuMeasure_univ (P := P) (μ := μ) hFm
        (fun z _ => hGm _ _) (hSm _) (fun z hz => hP0 _ hn z hz) h7)
      refine mul_le_mul' le_rfl ?_
      have hh1 : h (m + N) ≤ R / 4 := (hN _ hn).2.1.le.trans (min_le_right _ _)
      calc volume (ball z₀ (R / 2)) ≤ volume (ball z₀ (R - 2 * h (m + N))) :=
            measure_mono (ball_subset_ball (by linarith))
        _ ≤ ∑ z ∈ L (m + N), volume (latCell (h (m + N)) z) :=
            volume_ball_le_sum_latCell (hh0 _) z₀ R
        _ = ∑ z ∈ L (m + N), μ (latCell (h (m + N)) z) :=
            Finset.sum_congr rfl fun z hz => (hμcell _ hn z hz).symm)
    (fun m => by
      have hn := hNm m
      refine ne_top_of_le_ne_top (hμuniv.ne) ?_
      calc ∫⁻ ω, F.indicator (fun ω => ν m ω univ) ω ∂P ≤ ∫⁻ ω, ν m ω univ ∂P :=
            lintegral_mono fun ω => Set.indicator_le_self _ _ ω
        _ = ∑ z ∈ L (m + N), μ (latCell (h (m + N)) z) :=
            lintegral_nuMeasure_univ (fun z _ => hGm _ _) (hSm _) (fun z hz => hP0 _ hn z hz)
        _ ≤ μ univ := hsumcell _ hn)
    (fun m => latNu_second_moment_le (fun z _ => hGm _ _) (fun z hz => hP0 _ (hNm m) z hz)
      (hdisj _) (hpk _ (hNm m)))
    (fun m => latNu_energy_le hΔ0 hκ0 (fun z _ => hGm _ _) (fun z hz => hP0 _ (hNm m) z hz)
      (hdisj _) (hpk _ (hNm m)))
  refine ⟨E, hEm, hEP, hEF, fun ω hω => ?_⟩
  obtain ⟨π, hπ, hπK, hπF, hπE⟩ := hE ω hω
  have hsub : (⋂ j, Fcl j ω) ⊆ perfectSet L G ω := iInter_cells_subset_perfectSet hh0 hht L G ω N
  have hπne : π (perfectSet L G ω) ≠ 0 := by
    have : π (⋂ j, Fcl j ω) ≤ π (perfectSet L G ω) := measure_mono hsub
    rw [hπF] at this
    exact (lt_of_lt_of_le one_pos this).ne'
  exact ofReal_le_dimH_of_energy_lt_top hπne hπE

end main

end LQGBallBdyDim
