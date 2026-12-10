import LQGMetricKPZ.Infrastructure.Energy.WeakLimit

/-!
# Frostman glue (packet D1): the weak-limit event with an extra event `F`

`exists_event_weak_limit_of_event`: the argument of the proof of Proposition 5.19 (Paley–Zygmund, Markov,
Prokhorov, Portmanteau) for random measures `ν n` with `E[1_F ν_n(ℂ)] ≥ m₀ > 0` (instead of `E ν_n(ℂ) = 1`),
`E ν_n(ℂ)² ≤ M₂`, `E I_b(ν_n) ≤ M₃`.  It is obtained from `LQGMetricKPZ.exists_event_weak_limit` by
restricting to `F` (replace `ν_n` by `0` off `F`, and the closed sets by `∅` off `F`) and normalising by the
constant `E[1_F ν_n(ℂ)]`.  The exported event `G` is a measurable subset of `F`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace LQGBallBdyDim

open LQGMetricKPZ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- the random measure `ν n` cut off outside the event `F` -/
def cutMeasure (F : Set Ω) [DecidablePred (· ∈ F)] (ν : Ω → Measure ℂ) (ω : Ω) : Measure ℂ :=
  if ω ∈ F then ν ω else 0

theorem exists_event_weak_limit_of_event {P : Measure Ω} [IsProbabilityMeasure P] {K : Set ℂ}
    (hK : IsCompact K) {Fcl : ℕ → Ω → Set ℂ} (hFcl : ∀ j ω, IsClosed (Fcl j ω)) {b : ℝ} (hb : 0 < b)
    {F : Set Ω} (hFm : MeasurableSet F)
    (ν : ℕ → Ω → Measure ℂ) (hfin : ∀ n ω, IsFiniteMeasure (ν n ω))
    (hmeas : ∀ n, Measurable (ν n)) (hsuppK : ∀ n ω, ν n ω Kᶜ = 0)
    (hsuppF : ∀ j n ω, j ≤ n → ν n ω (Fcl j ω)ᶜ = 0)
    {m₀ M₂ M₃ : ℝ≥0∞} (hm₀ : m₀ ≠ 0) (hM₂ : M₂ ≠ ⊤) (hM₃ : M₃ ≠ ⊤)
    (hlow : ∀ n, m₀ ≤ ∫⁻ ω, F.indicator (fun ω => ν n ω Set.univ) ω ∂P)
    (hhigh : ∀ n, ∫⁻ ω, F.indicator (fun ω => ν n ω Set.univ) ω ∂P ≠ ⊤)
    (hsq : ∀ n, ∫⁻ ω, (ν n ω Set.univ) ^ 2 ∂P ≤ M₂)
    (hen : ∀ n, ∫⁻ ω, energy b (ν n ω) ∂P ≤ M₃) :
    ∃ G : Set Ω, MeasurableSet G ∧ 0 < P G ∧ G ⊆ F ∧
      ∀ ω ∈ G, ∃ π : Measure ℂ, IsProbabilityMeasure π ∧ π Kᶜ = 0 ∧ π (⋂ j, Fcl j ω) = 1 ∧
        energy b π < ⊤ := by
  classical
  set m : ℕ → ℝ≥0∞ := fun n => ∫⁻ ω, F.indicator (fun ω => ν n ω Set.univ) ω ∂P with hm
  have hm0 : ∀ n, m n ≠ 0 := fun n =>
    (lt_of_lt_of_le (pos_iff_ne_zero.2 hm₀) (hlow n)).ne'
  have hmt : ∀ n, m n ≠ ⊤ := hhigh
  set ν' : ℕ → Ω → Measure ℂ := fun n ω => (m n)⁻¹ • cutMeasure F (ν n) ω with hν'
  have hinv : ∀ n, (m n)⁻¹ ≤ m₀⁻¹ := fun n => ENNReal.inv_le_inv.2 (hlow n)
  have hinvt : ∀ n, (m n)⁻¹ ≠ ⊤ := fun n => ENNReal.inv_ne_top.2 (hm0 n)
  have hcut_univ : ∀ n ω, cutMeasure F (ν n) ω Set.univ = F.indicator (fun ω => ν n ω Set.univ) ω := by
    intro n ω
    by_cases hω : ω ∈ F <;> simp [cutMeasure, hω]
  have hcut_fin : ∀ n ω, IsFiniteMeasure (cutMeasure F (ν n) ω) := by
    intro n ω
    by_cases hω : ω ∈ F
    · simp only [cutMeasure, hω, ite_true]; exact hfin n ω
    · simp only [cutMeasure, hω, ite_false]; infer_instance
  have hfin' : ∀ n ω, IsFiniteMeasure (ν' n ω) := fun n ω => by
    have := hcut_fin n ω
    exact Measure.smul_finite _ (hinvt n)
  have hmeas' : ∀ n, Measurable (ν' n) := by
    intro n
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have : ∀ ω, ν' n ω s = (m n)⁻¹ * F.indicator (fun ω => ν n ω s) ω := by
      intro ω
      by_cases hω : ω ∈ F <;> simp [hν', cutMeasure, hω]
    simp_rw [this]
    exact (Measure.measurable_coe hs |>.comp (hmeas n) |>.indicator hFm).const_mul _
  -- the closed sets
  set Fj : ℕ → Ω → Set ℂ := fun j ω => if ω ∈ F then Fcl j ω else ∅ with hFj
  have hFj_closed : ∀ j ω, IsClosed (Fj j ω) := fun j ω => by
    by_cases hω : ω ∈ F <;> simp [hFj, hω, hFcl]
  have hν'_univ : ∀ n ω, ν' n ω Set.univ = (m n)⁻¹ * F.indicator (fun ω => ν n ω Set.univ) ω := by
    intro n ω; simp [hν', hcut_univ]
  have hmean : ∀ n, ∫⁻ ω, ν' n ω Set.univ ∂P = 1 := by
    intro n
    simp_rw [hν'_univ]
    rw [lintegral_const_mul' _ _ (hinvt n)]
    exact ENNReal.inv_mul_cancel (hm0 n) (hmt n)
  have hcut_sq : ∀ n ω, (cutMeasure F (ν n) ω Set.univ) ^ 2 ≤ (ν n ω Set.univ) ^ 2 := by
    intro n ω
    by_cases hω : ω ∈ F <;> simp [cutMeasure, hω]
  have hcut_en : ∀ n ω, energy b (cutMeasure F (ν n) ω) ≤ energy b (ν n ω) := by
    intro n ω
    by_cases hω : ω ∈ F
    · simp [cutMeasure, hω]
    · simp [cutMeasure, hω, energy]
  set c₀ : ℝ≥0∞ := m₀⁻¹ * m₀⁻¹ with hc₀
  have hc₀t : c₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm₀) (ENNReal.inv_ne_top.2 hm₀)
  have hsq' : ∀ n, ∫⁻ ω, (ν' n ω Set.univ) ^ 2 ∂P ≤ c₀ * M₂ := by
    intro n
    have : ∀ ω, (ν' n ω Set.univ) ^ 2 ≤ c₀ * (ν n ω Set.univ) ^ 2 := by
      intro ω
      have h1 : ν' n ω Set.univ = (m n)⁻¹ * cutMeasure F (ν n) ω Set.univ := by
        simp [hν']
      rw [h1, mul_pow, hc₀, ← sq]
      exact mul_le_mul' (pow_le_pow_left' (hinv n) 2) (hcut_sq n ω)
    calc _ ≤ ∫⁻ ω, c₀ * (ν n ω Set.univ) ^ 2 ∂P := lintegral_mono this
      _ = c₀ * ∫⁻ ω, (ν n ω Set.univ) ^ 2 ∂P := lintegral_const_mul' _ _ hc₀t
      _ ≤ c₀ * M₂ := by gcongr; exact hsq n
  have hen' : ∀ n, ∫⁻ ω, energy b (ν' n ω) ∂P ≤ c₀ * M₃ := by
    intro n
    have : ∀ ω, energy b (ν' n ω) ≤ c₀ * energy b (ν n ω) := by
      intro ω
      have := hcut_fin n ω
      simp only [hν']
      rw [energy_smul b _ (hinvt n)]
      exact mul_le_mul' (mul_le_mul' (hinv n) (hinv n)) (hcut_en n ω)
    calc _ ≤ ∫⁻ ω, c₀ * energy b (ν n ω) ∂P := lintegral_mono this
      _ = c₀ * ∫⁻ ω, energy b (ν n ω) ∂P :=
          lintegral_const_mul' _ _ hc₀t
      _ ≤ c₀ * M₃ := by gcongr; exact hen n
  have hMt : max (c₀ * M₂) (c₀ * M₃) ≠ ⊤ :=
    (max_lt (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top hc₀t hM₂))
      (lt_top_iff_ne_top.2 (ENNReal.mul_ne_top hc₀t hM₃))).ne
  set M : ℝ≥0 := (max (c₀ * M₂) (c₀ * M₃)).toNNReal with hM
  have hM2 : c₀ * M₂ ≤ M := (le_max_left _ _).trans (ENNReal.coe_toNNReal hMt).ge
  have hM3 : c₀ * M₃ ≤ M := (le_max_right _ _).trans (ENNReal.coe_toNNReal hMt).ge
  obtain ⟨G, hGm, hGP, hG⟩ := exists_event_weak_limit (P := P) hK (F := Fj) hFj_closed hb (M := M) ν'
    hfin' hmeas'
    (fun n ω => by
      by_cases hω : ω ∈ F <;> simp [hν', cutMeasure, hω, hsuppK])
    (fun j n ω hjn => by
      by_cases hω : ω ∈ F
      · simp only [hν', cutMeasure, hω, ite_true, hFj, Measure.smul_apply, smul_eq_mul]
        rw [hsuppF j n ω hjn, mul_zero]
      · simp [hν', cutMeasure, hω, hFj])
    hmean (fun n => (hsq' n).trans hM2) (fun n => (hen' n).trans hM3)
  have hGpos : 0 < P G := lt_of_lt_of_le
    (ENNReal.inv_pos.2 (ENNReal.mul_ne_top (by simp) (by simp))) hGP
  have hGF : G ⊆ F := by
    intro ω hω
    by_contra hnF
    obtain ⟨π, hπ, -, hπF, -⟩ := hG ω hω
    have : (⋂ j, Fj j ω) = ∅ := by simp [hFj, hnF, Set.iInter_const]
    rw [this] at hπF
    simp at hπF
  refine ⟨G, hGm, hGpos, hGF, fun ω hω => ?_⟩
  obtain ⟨π, hπ, hπK, hπF, hπE⟩ := hG ω hω
  have hωF := hGF hω
  refine ⟨π, hπ, hπK, ?_, hπE⟩
  simpa [hFj, hωF] using hπF

end LQGBallBdyDim
