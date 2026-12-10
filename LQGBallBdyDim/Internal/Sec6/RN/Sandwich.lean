import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Simultaneous Radon–Nikodym versions from a measure sandwich

Gwynne, arXiv:1909.08588, proofs of Lemmas 6.4 and 6.5 (`source/paper.txt` L3299-L3377), audit items
S4-05, S2-Q1, S2-G5.  The Radon–Nikodym derivative `M_f` of the law `ρ_f` of `(h̊ + f)|_{B_s}` is only
defined up to an `f`-dependent null set, so the statement `inf_f M_f ≥ L⁻¹`, `sup_f M_f ≤ L` over an
uncountable family needs a fixed simultaneous version.

Here is the measure-theoretic mechanism, independent of the field.  Let `ρ` be a measure on `W` and
`ρ_f ≪ ρ` (`f ∈ ι`) with a *sandwich* `ρlo ≤ ρ_f ≤ ρhi` (two fixed finite measures, both `≪ ρ`).  Put
`lo = dρlo/dρ`, `hi = dρhi/dρ` (two fixed measurable functions on `W`).  Then
`sandVersion ρlo ρhi ρ_f := min hi (max lo (dρ_f/dρ))` is, for each `f`, a measurable version of
`dρ_f/dρ` (`withDensity_sandVersion`), and it satisfies `min lo hi ≤ M_f w ≤ hi w` for *every* `w` and
*every* `f` (`sandLo_le_sandVersion`, `sandVersion_le_sandHi`): the inequalities are pointwise, with no
a.s. caveat.  If `lo > 0` and `hi < ∞` `ρ`-a.e. then for every `ε > 0` there is `L` such that
`ρ {w | ¬ (L⁻¹ ≤ min lo hi ∧ hi ≤ L)} ≤ ε` (`exists_L_measure_compl_le`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace LQGBallBdyDim

namespace RN

variable {W : Type*} [MeasurableSpace W]

/-- Monotonicity of the Radon–Nikodym derivative in the measure, `ρ`-a.e. -/
theorem rnDeriv_ae_le_of_le {ρ μ₁ μ₂ : Measure W} [SigmaFinite ρ] [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (h₁ : μ₁ ≪ ρ) (h₂ : μ₂ ≪ ρ) (h : μ₁ ≤ μ₂) :
    μ₁.rnDeriv ρ ≤ᵐ[ρ] μ₂.rnDeriv ρ := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    fun s hs _ => ?_
  rw [Measure.setLIntegral_rnDeriv h₁, Measure.setLIntegral_rnDeriv h₂]
  exact h s

/-- Lower envelope of the sandwich: `min (dρlo/dρ) (dρhi/dρ)`. -/
def sandLo (ρ ρlo ρhi : Measure W) : W → ℝ≥0∞ :=
  fun w => min (ρlo.rnDeriv ρ w) (ρhi.rnDeriv ρ w)

/-- Upper envelope of the sandwich: `dρhi/dρ`. -/
def sandHi (ρ ρhi : Measure W) : W → ℝ≥0∞ := ρhi.rnDeriv ρ

/-- The simultaneous version of `dρ_f/dρ`: `min hi (max lo (dρ_f/dρ))`. -/
def sandVersion (ρ ρlo ρhi ρf : Measure W) : W → ℝ≥0∞ :=
  fun w => min (ρhi.rnDeriv ρ w) (max (ρlo.rnDeriv ρ w) (ρf.rnDeriv ρ w))

theorem measurable_sandLo (ρ ρlo ρhi : Measure W) : Measurable (sandLo ρ ρlo ρhi) :=
  (Measure.measurable_rnDeriv _ _).min (Measure.measurable_rnDeriv _ _)

theorem measurable_sandHi (ρ ρhi : Measure W) : Measurable (sandHi ρ ρhi) :=
  Measure.measurable_rnDeriv _ _

theorem measurable_sandVersion (ρ ρlo ρhi ρf : Measure W) :
    Measurable (sandVersion ρ ρlo ρhi ρf) :=
  (Measure.measurable_rnDeriv _ _).min
    ((Measure.measurable_rnDeriv _ _).max (Measure.measurable_rnDeriv _ _))

/-- Pointwise lower bound, for every `w` and every `ρ_f`. -/
theorem sandLo_le_sandVersion (ρ ρlo ρhi ρf : Measure W) (w : W) :
    sandLo ρ ρlo ρhi w ≤ sandVersion ρ ρlo ρhi ρf w := by
  unfold sandLo sandVersion
  exact le_min (min_le_right _ _) ((min_le_left _ _).trans (le_max_left _ _))

/-- Pointwise upper bound, for every `w` and every `ρ_f`. -/
theorem sandVersion_le_sandHi (ρ ρlo ρhi ρf : Measure W) (w : W) :
    sandVersion ρ ρlo ρhi ρf w ≤ sandHi ρ ρhi w := min_le_left _ _

variable {ρ ρlo ρhi ρf : Measure W}

/-- Under the sandwich, the simultaneous version is `ρ`-a.e. equal to `dρ_f/dρ`. -/
theorem sandVersion_ae_eq [SigmaFinite ρ] [IsFiniteMeasure ρlo] [IsFiniteMeasure ρhi]
    [IsFiniteMeasure ρf] (hlo : ρlo ≪ ρ) (hhi : ρhi ≪ ρ) (hf : ρf ≪ ρ) (h1 : ρlo ≤ ρf)
    (h2 : ρf ≤ ρhi) : sandVersion ρ ρlo ρhi ρf =ᵐ[ρ] ρf.rnDeriv ρ := by
  filter_upwards [rnDeriv_ae_le_of_le hlo hf h1, rnDeriv_ae_le_of_le hf hhi h2] with w a b
  unfold sandVersion
  rw [max_eq_right a, min_eq_right b]

/-- **The simultaneous version is a Radon–Nikodym derivative** of `ρ_f` with respect to `ρ`. -/
theorem withDensity_sandVersion [SigmaFinite ρ] [IsFiniteMeasure ρlo] [IsFiniteMeasure ρhi]
    [IsFiniteMeasure ρf] (hlo : ρlo ≪ ρ) (hhi : ρhi ≪ ρ) (hf : ρf ≪ ρ) (h1 : ρlo ≤ ρf)
    (h2 : ρf ≤ ρhi) : ρ.withDensity (sandVersion ρ ρlo ρhi ρf) = ρf := by
  rw [withDensity_congr_ae (sandVersion_ae_eq hlo hhi hf h1 h2)]
  exact Measure.withDensity_rnDeriv_eq _ _ hf

/-- The good set `{L⁻¹ ≤ lo, hi ≤ L}` of the sandwich, as a set of `W` (`L : ℝ`). -/
def goodSet (lo hi : W → ℝ≥0∞) (L : ℝ) : Set W :=
  {w | ENNReal.ofReal L⁻¹ ≤ lo w ∧ hi w ≤ ENNReal.ofReal L}

theorem measurableSet_goodSet {lo hi : W → ℝ≥0∞} (hlo : Measurable lo) (hhi : Measurable hi)
    (L : ℝ) : MeasurableSet (goodSet lo hi L) :=
  (measurableSet_le measurable_const hlo).inter (measurableSet_le hhi measurable_const)

theorem goodSet_mono {lo hi : W → ℝ≥0∞} {L L' : ℝ} (h0 : 0 < L) (h : L ≤ L') :
    goodSet lo hi L ⊆ goodSet lo hi L' := by
  rintro w ⟨a, b⟩
  refine ⟨a.trans' (ENNReal.ofReal_le_ofReal ?_), b.trans (ENNReal.ofReal_le_ofReal h)⟩
  exact inv_anti₀ h0 h

/-- **Uniform bounds with high probability.**  If `lo > 0` and `hi < ∞` `ρ`-a.e. (`ρ` finite) then for
every `ε ≠ 0` there is `L ≥ 1` with `ρ ((goodSet lo hi L)ᶜ) ≤ ε`; moreover the same `L'` works for all
larger `L' ≥ L`. -/
theorem exists_L_measure_compl_le [IsFiniteMeasure ρ] {lo hi : W → ℝ≥0∞}
    (hlo : Measurable lo) (hhi : Measurable hi) (hlo0 : ∀ᵐ w ∂ρ, 0 < lo w)
    (hhi0 : ∀ᵐ w ∂ρ, hi w < ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ρ (goodSet lo hi L)ᶜ ≤ ε := by
  set B : ℕ → Set W := fun n => (goodSet lo hi ((n : ℝ) + 1))ᶜ with hB
  have hBa : Antitone B := fun m n hmn => by
    simp only [hB]
    refine compl_subset_compl.2 (goodSet_mono (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hBm : ∀ n, NullMeasurableSet (B n) ρ := fun n =>
    (measurableSet_goodSet hlo hhi _).compl.nullMeasurableSet
  have hnull : ρ {w | ¬ (0 < lo w ∧ hi w < ∞)} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hlo0, hhi0] with w a b
    exact fun h => h ⟨a, b⟩ |>.elim
  have hint : ρ (⋂ n, B n) = 0 := by
    refine measure_mono_null ?_ hnull
    intro w hw
    simp only [mem_iInter, hB, mem_compl_iff] at hw
    rintro ⟨h0, h1⟩
    obtain ⟨n1, hn1⟩ := ENNReal.exists_inv_nat_lt h0.ne'
    obtain ⟨n2, hn2⟩ := ENNReal.exists_nat_gt h1.ne
    apply hw (max n1 n2)
    have hc : (0 : ℝ) < ((max n1 n2 : ℕ) : ℝ) + 1 := by positivity
    refine ⟨?_, ?_⟩
    · have h1' : ENNReal.ofReal (((max n1 n2 : ℕ) : ℝ) + 1)⁻¹ ≤ (n1 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.ofReal_natCast n1, ← ENNReal.ofReal_inv_of_pos (by
          rcases Nat.eq_zero_or_pos n1 with h | h
          · subst h; simp at hn1
          · exact_mod_cast h)]
        refine ENNReal.ofReal_le_ofReal (inv_anti₀ ?_ ?_)
        · rcases Nat.eq_zero_or_pos n1 with h | h
          · subst h; simp at hn1
          · exact_mod_cast h
        · have : (n1 : ℝ) ≤ ((max n1 n2 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
          linarith
      exact h1'.trans hn1.le
    · have : (n2 : ℝ≥0∞) ≤ ENNReal.ofReal (((max n1 n2 : ℕ) : ℝ) + 1) := by
        rw [← ENNReal.ofReal_natCast n2]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (n2 : ℝ) ≤ ((max n1 n2 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
        linarith
      exact (hn2.le).trans this
  have ht := tendsto_measure_iInter_atTop hBm hBa ⟨0, measure_ne_top ρ _⟩
  rw [hint] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  exact ⟨(n : ℝ) + 1, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], hn.le⟩

end RN

end LQGBallBdyDim
