import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Cover
import LQGBallBdyDim.Internal.Sec2.Thm12Upper.Lemma28
import LQGBallBdyDim.Internal.Sec2.Prop22
import LQGBallBdyDim.Internal.Foundations.Params
import LQGMetricKPZ.Infrastructure.BallContent

/-!
# Theorem 1.2, Euclidean upper bound for the band sets `T̂^α(δ) ∩ V`

Gwynne, arXiv:1909.08588, "Proof of Theorem 1.2, upper bound", Steps 2-3 (paper.txt:L949-L1010; graph
`thm:1.2#proof-upper-step2`, `-step3-count`, `-euclid`).

* `thickBand γ D α ζ δ`: the set `T̂^α(δ)` of (2.36) (band half-width `ζ/2`);
* `step2_event`: deterministic Step 2: if `B_ε(z)` meets `∂𝓑_s ∩ T̂^α(δ)` (`ε` small, `4ε ≤ δ`) then
  `E^α_{2ε}(z)` occurs (via `lemma_2_1`);
* `ae_cover_active`: a.s., for all large `k`, the active lattice balls at scale `ε_k = 2^{-k}` cover
  `∂𝓑_s ∩ T̂^α(δ) ∩ V` and there are fewer than `ε_k^{-(c + r_ζ + 2η)}` of them, `c = 2 - ξ(Q-α) - α²/2`;
* `ae_dimH_band_le`: a.s. `dim_H ≤ c + r_ζ + 3η` (if positive); `ae_band_empty`: a.s. empty if
  `c + r_ζ + 2η < 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem supDistBall_mono {D : ContMetric} {z z' : ℂ} {r r' : ℝ} (hr : 0 < r)
    (hsub : Metric.ball z r ⊆ Metric.ball z' r') : supDistBall D z r ≤ supDistBall D z' r' :=
  supDistBall_le_of_forall D hr fun _ hu _ hv => le_supDistBall D (hsub hu) (hsub hv)

/-- `T̂^α(δ)` of (2.36), with band half-width `ζ/2`. -/
def thickBand (γ : ℝ) (D : ContMetric) (α ζ δ : ℝ) : Set ℂ :=
  {z | ∀ r : ℝ, 0 < r → r ≤ δ → r ^ (xiGamma γ * (Q γ - α) + ζ / 2) ≤ supDistBall D z r ∧
    supDistBall D z r ≤ r ^ (xiGamma γ * (Q γ - α) - ζ / 2)}

theorem subset_iUnion_thickBand {γ : ℝ} {D : ContMetric} {α : ℝ} {ζ : ℝ} (hζ : 0 < ζ) :
    metricThickPts γ D α ⊆ ⋃ n : ℕ, thickBand γ D α ζ (1 / ((n : ℝ) + 1)) := by
  intro z hz
  have hev := metricThickPts_eventually_band hz (half_pos hζ)
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨u, hu, hsub⟩ := hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < u by simpa using hu)
  exact mem_iUnion.2 ⟨n, fun r hr0 hrδ => hsub ⟨hr0, lt_of_le_of_lt hrδ hn⟩⟩

theorem eventually_small_scale (e ζ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (2 : ℝ) ^ (e + ζ) * ε ^ (ζ / 2) ≤ 1 ∧
      (4 : ℝ) ^ (e - ζ / 2) * ε ^ (ζ / 2) ≤ (2 : ℝ) ^ (e - ζ) := by
  have hc : Tendsto (fun ε : ℝ => ε ^ (ζ / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun y : ℝ => y ^ (ζ / 2)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (half_pos hζ).le)
    have := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Real.zero_rpow (half_pos hζ).ne'] at this
  have h1 : Tendsto (fun ε : ℝ => (2 : ℝ) ^ (e + ζ) * ε ^ (ζ / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.const_mul ((2 : ℝ) ^ (e + ζ))
  have h2 : Tendsto (fun ε : ℝ => (4 : ℝ) ^ (e - ζ / 2) * ε ^ (ζ / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.const_mul ((4 : ℝ) ^ (e - ζ / 2))
  exact ((h1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (h2.eventually (ge_mem_nhds (Real.rpow_pos_of_pos (by norm_num) _))))

/-- Step 2 (deterministic). -/
theorem step2_event {γ : ℝ} {Dm : DistC → ContMetric} {s ζ α δ ε : ℝ} (hε : 0 < ε)
    (hεδ : 4 * ε ≤ δ)
    (hsmall : (2 : ℝ) ^ (xiGamma γ * (Q γ - α) + ζ) * ε ^ (ζ / 2) ≤ 1 ∧
      (4 : ℝ) ^ (xiGamma γ * (Q γ - α) - ζ / 2) * ε ^ (ζ / 2) ≤ (2 : ℝ) ^ (xiGamma γ * (Q γ - α) - ζ))
    (f : DistC) {z : ℂ}
    (hmeet : (Metric.ball z ε ∩ ballBdy (Dm f) s ∩ thickBand γ (Dm f) α ζ δ).Nonempty) :
    f ∈ onePointEvent γ Dm s ζ α z (2 * ε) := by
  obtain ⟨w, ⟨hwz, hwB⟩, hwT⟩ := hmeet
  set e := xiGamma γ * (Q γ - α) with he
  have hwz' : dist w z < ε := mem_ball.1 hwz
  have hsub1 : Metric.ball w ε ⊆ Metric.ball z (2 * ε) := by
    intro u hu
    rw [mem_ball] at hu ⊢
    calc dist u z ≤ dist u w + dist w z := dist_triangle _ _ _
      _ < 2 * ε := by linarith
  have hsub2 : Metric.ball z (2 * ε) ⊆ Metric.ball w (4 * ε) := by
    intro u hu
    rw [mem_ball] at hu ⊢
    calc dist u w ≤ dist u z + dist z w := dist_triangle _ _ _
      _ < 4 * ε := by rw [dist_comm z w]; linarith
  have hε2 : 0 < 2 * ε := by positivity
  have hlow := (hwT ε hε (by linarith)).1
  have hup := (hwT (4 * ε) (by positivity) hεδ).2
  have s1 : supDistBall (Dm f) w ε ≤ supDistBall (Dm f) z (2 * ε) := supDistBall_mono hε hsub1
  have s2 : supDistBall (Dm f) z (2 * ε) ≤ supDistBall (Dm f) w (4 * ε) :=
    supDistBall_mono hε2 hsub2
  refine lemma_2_1 γ Dm s ζ α z hε2 f ⟨w, ?_, hwB⟩ ⟨?_, ?_⟩
  · exact hsub1 (mem_ball_self hε)
  · refine le_trans ?_ (hlow.trans s1)
    have hA : ε ^ (e + ζ) = ε ^ (e + ζ / 2) * ε ^ (ζ / 2) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    rw [Real.mul_rpow (by norm_num) hε.le, hA]
    have hp : 0 ≤ ε ^ (e + ζ / 2) := (Real.rpow_pos_of_pos hε _).le
    calc (2 : ℝ) ^ (e + ζ) * (ε ^ (e + ζ / 2) * ε ^ (ζ / 2))
        = ((2 : ℝ) ^ (e + ζ) * ε ^ (ζ / 2)) * ε ^ (e + ζ / 2) := by ring
      _ ≤ 1 * ε ^ (e + ζ / 2) := mul_le_mul_of_nonneg_right hsmall.1 hp
      _ = _ := one_mul _
  · refine le_trans (s2.trans hup) ?_
    have hA : ε ^ (e - ζ / 2) = ε ^ (e - ζ) * ε ^ (ζ / 2) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    rw [Real.mul_rpow (by norm_num) hε.le, Real.mul_rpow (by norm_num) hε.le, hA]
    have hp : 0 ≤ ε ^ (e - ζ) := (Real.rpow_pos_of_pos hε _).le
    calc (4 : ℝ) ^ (e - ζ / 2) * (ε ^ (e - ζ) * ε ^ (ζ / 2))
        = ((4 : ℝ) ^ (e - ζ / 2) * ε ^ (ζ / 2)) * ε ^ (e - ζ) := by ring
      _ ≤ (2 : ℝ) ^ (e - ζ) * ε ^ (e - ζ) := mul_le_mul_of_nonneg_right hsmall.2 hp

/-- Active lattice indices for the events `E^α_{2ε}(z)`. -/
def activeAt (γ : ℝ) (Dm : DistC → ContMetric) (s ζ α : ℝ) (K : Set ℂ) (R ε : ℝ) (f : DistC) :
    Finset (ℤ × ℤ) :=
  activeSet (fun z => onePointEvent γ Dm s ζ α z (2 * ε)) K R ε f

/-- The exponent `c = 2 - ξ(Q-α) - α²/2` of (2.37). -/
def expC (γ α : ℝ) : ℝ := 2 - xiGamma γ * (Q γ - α) - α ^ 2 / 2

theorem ae_cover_active {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (s : ℝ) {V K : Set ℂ}
    {R δV : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hVR : V ⊆ closedBall 0 R)
    (hδV : 0 < δV) (hVK : ∀ y ∈ V, ∀ z : ℂ, dist y z < δV → z ∈ K) {α : ℝ} (hα2 : α ≤ 2)
    (hα2' : -2 ≤ α) {ζ η δ : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      (ballBdy (Dm (h ω)) s ∩ thickBand γ (Dm (h ω)) α ζ δ ∩ V ⊆
        ⋃ x ∈ activeAt γ Dm s ζ α K R (((1 : ℝ) / 2) ^ k) (h ω),
          Metric.ball (latticePt (((1 : ℝ) / 2) ^ k) x) (((1 : ℝ) / 2) ^ k)) ∧
      (((activeAt γ Dm s ζ α K R (((1 : ℝ) / 2) ^ k) (h ω)).card : ℕ) : ℝ≥0∞) <
        ENNReal.ofReal ((((1 : ℝ) / 2) ^ k) ^ (-(expC γ α + rateZeta γ ζ + 2 * η))) := by
  classical
  obtain ⟨ε₀, hε₀, H⟩ := prop_2_2 hγ0 hγ2 hD hK hK0 s hα2 hα2' hζ hη
  set A : ℝ := xiGamma γ * (Q γ - α) + α ^ 2 / 2 - rateZeta γ ζ - η with hA
  have hcard := ae_card_active_lt P hh.1.measurable
    (EE := fun ε z => onePointEvent γ Dm s ζ α z (2 * ε))
    (fun ε hε z => measurableSet_onePointEvent hD.measurable s ζ α z (by positivity)) (K := K) hR
    (a := A) (C₁ := (2 : ℝ) ^ A) (ε₀ := ε₀ / 2) (by positivity) (by positivity)
    (fun ε hε hεlt z hz => by
      have := H P h hh (2 * ε) (by positivity) (by linarith) z hz
      refine this.trans (le_of_eq ?_)
      rw [Real.mul_rpow (by norm_num) hε.le])
    (τ := η) hη
  have hexp : A - 2 - η = -(expC γ α + rateZeta γ ζ + 2 * η) := by
    simp only [hA, expC]; ring
  rw [hexp] at hcard
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsm := tendsto_half_pow_nhdsWithin.eventually
    (eventually_small_scale (xiGamma γ * (Q γ - α)) ζ hζ)
  have hlt1 : ∀ᶠ k in atTop, ε k < δV := hεlim.eventually (gt_mem_nhds hδV)
  have hlt2 : ∀ᶠ k in atTop, 4 * ε k ≤ δ := by
    have := hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity))
    filter_upwards [this] with k hk
    linarith
  filter_upwards [hcard] with ω hω
  filter_upwards [hω, hsm, hlt1, hlt2] with k hk1 hk2 hk3 hk4
  have hεk : 0 < ε k := by positivity
  refine ⟨?_, hk1⟩
  rintro y ⟨⟨hyB, hyT⟩, hyV⟩
  have hyR : ‖y‖ ≤ R := by simpa using hVR hyV
  obtain ⟨x, hxbox, hxd⟩ := exists_latticePt hεk hyR
  have hxK : latticePt (ε k) x ∈ K := hVK y hyV _ (hxd.trans hk3)
  have hev : h ω ∈ onePointEvent γ Dm s ζ α (latticePt (ε k) x) (2 * ε k) :=
    step2_event hεk hk4 hk2 (h ω) ⟨y, ⟨mem_ball.2 hxd, hyB⟩, hyT⟩
  simp only [mem_iUnion]
  exact ⟨x, Finset.mem_filter.2 ⟨hxbox, hxK, hev⟩, mem_ball.2 hxd⟩

/-- Emptiness when `c + r_ζ + 2η < 0`. -/
theorem ae_band_empty {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (s : ℝ) {V K : Set ℂ}
    {R δV : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hVR : V ⊆ closedBall 0 R)
    (hδV : 0 < δV) (hVK : ∀ y ∈ V, ∀ z : ℂ, dist y z < δV → z ∈ K) {α : ℝ} (hα2 : α ≤ 2)
    (hα2' : -2 ≤ α) {ζ η δ : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hδ : 0 < δ)
    (hneg : expC γ α + rateZeta γ ζ + 2 * η < 0) :
    ∀ᵐ ω ∂P, ballBdy (Dm (h ω)) s ∩ thickBand γ (Dm (h ω)) α ζ δ ∩ V = ∅ := by
  filter_upwards [ae_cover_active hγ0 hγ2 hD P hh s hR hK hK0 hVR hδV hVK hα2 hα2' hζ hη hδ]
    with ω hω
  have hεlim : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, ⟨hcov, hcard⟩, hk1⟩ := (hω.and (hεlim.eventually (gt_mem_nhds one_pos))).exists
  have hεk : 0 < ((1 : ℝ) / 2) ^ k := by positivity
  have hlt : (((1 : ℝ) / 2) ^ k) ^ (-(expC γ α + rateZeta γ ζ + 2 * η)) < 1 :=
    Real.rpow_lt_one hεk.le hk1 (by linarith)
  have h0 : (activeAt γ Dm s ζ α K R (((1 : ℝ) / 2) ^ k) (h ω)).card = 0 := by
    have : (((activeAt γ Dm s ζ α K R (((1 : ℝ) / 2) ^ k) (h ω)).card : ℕ) : ℝ≥0∞) < 1 := by
      refine hcard.trans ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hlt
    exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)
  rw [Finset.card_eq_zero] at h0
  rw [h0] at hcov
  simpa using hcov

theorem ae_dimH_band_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsNormalizedWPGFF h P) (s : ℝ) {V K : Set ℂ}
    {R δV : ℝ} (hR : 0 ≤ R) (hK : IsCompact K) (hK0 : (0 : ℂ) ∉ K) (hVR : V ⊆ closedBall 0 R)
    (hδV : 0 < δV) (hVK : ∀ y ∈ V, ∀ z : ℂ, dist y z < δV → z ∈ K) {α : ℝ} (hα2 : α ≤ 2)
    (hα2' : -2 ≤ α) {ζ η δ : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hδ : 0 < δ)
    (hpos : 0 < expC γ α + rateZeta γ ζ + 3 * η) :
    ∀ᵐ ω ∂P, dimH (ballBdy (Dm (h ω)) s ∩ thickBand γ (Dm (h ω)) α ζ δ ∩ V) ≤
      ENNReal.ofReal (expC γ α + rateZeta γ ζ + 3 * η) := by
  classical
  filter_upwards [ae_cover_active hγ0 hγ2 hD P hh s hR hK hK0 hVR hδV hVK hα2 hα2' hζ hη hδ]
    with ω hω
  set ε : ℕ → ℝ := fun k => ((1 : ℝ) / 2) ^ k with hεdef
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hεlim : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  set cc : ℝ := expC γ α + rateZeta γ ζ + 2 * η with hcc
  set ℓ : ℝ := expC γ α + rateZeta γ ζ + 3 * η with hℓ
  have hℓcc : ℓ = cc + η := by rw [hℓ, hcc]; ring
  refine dimH_le_of_covers_tendsto (ι := ℤ × ℤ) hpos
    (fun k x => if x ∈ activeAt γ Dm s ζ α K R (ε k) (h ω) then Metric.ball (latticePt (ε k) x) (ε k)
      else ∅) (fun k => 2 * ENNReal.ofReal (ε k))
    (fun k => ENNReal.ofReal (2 ^ ℓ * (ε k) ^ η)) ?_ ?_ ?_ ?_ ?_
  · have := (ENNReal.tendsto_ofReal hεlim)
    rw [ENNReal.ofReal_zero] at this
    have h2 := ENNReal.Tendsto.const_mul this (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    rwa [mul_zero] at h2
  · have h1 : Tendsto (fun k : ℕ => 2 ^ ℓ * (ε k) ^ η) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_half_pow hη).const_mul ((2 : ℝ) ^ ℓ)
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this
  · filter_upwards [hω] with k hk
    refine hk.1.trans ?_
    intro y hy
    simp only [Set.mem_iUnion] at hy ⊢
    obtain ⟨x, hx, hyx⟩ := hy
    have hx' : x ∈ activeAt γ Dm s ζ α K R (ε k) (h ω) := hx
    have hyx' : y ∈ Metric.ball (latticePt (ε k) x) (ε k) := hyx
    refine ⟨x, ?_⟩
    show y ∈ (if x ∈ activeAt γ Dm s ζ α K R (ε k) (h ω) then Metric.ball (latticePt (ε k) x) (ε k)
      else ∅)
    simpa only [hx', ite_true] using hyx'
  · refine Eventually.of_forall fun k x => ?_
    split_ifs
    · exact LQGMetricKPZ.ediam_ball_le_two_mul _ _
    · simp
  · filter_upwards [hω] with k hk
    have hεk := hε0 k
    have hℓ0 : 0 < ℓ := hpos
    have hF' := hk.2
    calc ∑' x : ℤ × ℤ, Metric.ediam (if x ∈ activeAt γ Dm s ζ α K R (ε k) (h ω) then
            Metric.ball (latticePt (ε k) x) (ε k) else ∅) ^ ℓ
        = ∑ x ∈ activeAt γ Dm s ζ α K R (ε k) (h ω),
            Metric.ediam (Metric.ball (latticePt (ε k) x) (ε k)) ^ ℓ := by
          rw [tsum_eq_sum (s := activeAt γ Dm s ζ α K R (ε k) (h ω))]
          · refine Finset.sum_congr rfl fun x hx => ?_
            simp [hx]
          · intro x hx
            simp [hx, ENNReal.zero_rpow_of_pos hℓ0]
      _ ≤ ∑ x ∈ activeAt γ Dm s ζ α K R (ε k) (h ω), (2 * ENNReal.ofReal (ε k)) ^ ℓ :=
          Finset.sum_le_sum fun x _ =>
            ENNReal.rpow_le_rpow (LQGMetricKPZ.ediam_ball_le_two_mul _ _) hℓ0.le
      _ = ((activeAt γ Dm s ζ α K R (ε k) (h ω)).card : ℝ≥0∞) * (2 * ENNReal.ofReal (ε k)) ^ ℓ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((ε k) ^ (-cc)) * (2 * ENNReal.ofReal (ε k)) ^ ℓ := by gcongr
      _ = ENNReal.ofReal (2 ^ ℓ * (ε k) ^ η) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hℓ0.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num) hεk.le, mul_left_comm, ← Real.rpow_add hεk]
          congr 2
          rw [hℓcc]
          ring

end LQGBallBdyDim

end
