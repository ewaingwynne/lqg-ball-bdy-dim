import LQGBallBdyDim.Internal.Sec4.Events

/-!
# §4.1: measurability of `H^{out}`, `H^{in}`, `E^n_m(z)`, `E^n(z)`

The events involving the metrics `D_{h^{out}_{z,j}}`, `D_{h^{in}_{z,j}}` are Borel only on the set of fields
for which these metrics are length metrics.  `BorelOnGood G E` : `E` agrees with a Borel set on `G`;
`goodSet p z` is the set of fields `g` for which `D g`, `D (fieldOut z j g)`, `D (fieldIn z j g)` are
length metrics (all `j`).  `borelOnGood_En` : `E^n(z)` is Borel on `goodSet p z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open LQGMetric.Blueprint (ballO)
open scoped ENNReal

namespace LQGBallBdyDim

/-- `E` agrees with a Borel set on `G` -/
def BorelOnGood (G E : Set DistC) : Prop :=
  ∃ B : Set DistC, MeasurableSet B ∧ ∀ g ∈ G, (g ∈ E ↔ g ∈ B)

theorem BorelOnGood.of_measurableSet {G E : Set DistC} (hE : MeasurableSet E) : BorelOnGood G E :=
  ⟨E, hE, fun _ _ => Iff.rfl⟩

theorem BorelOnGood.of_borelOnLen {D : DistC → ContMetric} {G E : Set DistC}
    (hE : GM.BorelOnLen D E) (hG : ∀ g ∈ G, D g ∈ LocalEvent.lenSet) : BorelOnGood G E := by
  obtain ⟨B, hB, h⟩ := hE
  exact ⟨B, hB, fun g hg => h g (hG g hg)⟩

theorem BorelOnGood.inter {G E F : Set DistC} (hE : BorelOnGood G E) (hF : BorelOnGood G F) :
    BorelOnGood G (E ∩ F) := by
  obtain ⟨B, hB, hBE⟩ := hE
  obtain ⟨C, hC, hCF⟩ := hF
  exact ⟨B ∩ C, hB.inter hC, fun g hg => and_congr (hBE g hg) (hCF g hg)⟩

theorem BorelOnGood.biInter {G : Set DistC} {ι : Type*} {I : Set ι} (hI : I.Countable)
    {E : ι → Set DistC} (hE : ∀ i ∈ I, BorelOnGood G (E i)) : BorelOnGood G (⋂ i ∈ I, E i) := by
  classical
  choose B hB hBE using hE
  let B' : ι → Set DistC := fun i => if hi : i ∈ I then B i hi else univ
  refine ⟨⋂ i ∈ I, B' i, MeasurableSet.biInter hI fun i hi => ?_, fun g hg => ?_⟩
  · simp only [B', hi, dite_true]; exact hB i hi
  · simp only [mem_iInter]
    refine forall₂_congr fun i hi => ?_
    simp only [B', hi, dite_true]
    exact hBE i hi g hg

variable (p : EvPar)

/-- fields for which `D g`, `D h^{out}_{z,j}`, `D h^{in}_{z,j}` are length metrics (all `j`) -/
def goodSet (z : ℂ) : Set DistC :=
  {g | p.D g ∈ LocalEvent.lenSet ∧ ∀ j, p.D (fieldOut z j g) ∈ LocalEvent.lenSet ∧ p.D (fieldIn z j g) ∈ LocalEvent.lenSet}

theorem borelOnGood_Hout (hD : Measurable p.D) (z : ℂ) (j : ℕ) : BorelOnGood (goodSet p z) (Hout p z j) := by
  refine BorelOnGood.inter (BorelOnGood.of_borelOnLen (D := fun g => p.D (fieldOut z j g)) ?_
    fun g hg => (hg.2 j).1) (BorelOnGood.of_measurableSet (measurableSet_Hout_avg p z j))
  exact borelOnLen_internalDiam_le (hD.comp (measurable_fieldOut z j))
    (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2)).isOpen subset_rfl measurable_const

theorem borelOnGood_Hin (hD : Measurable p.D) (z : ℂ) (j : ℕ) : BorelOnGood (goodSet p z) (Hin p z j) := by
  refine BorelOnGood.inter (BorelOnGood.of_borelOnLen (D := fun g => p.D (fieldIn z j g)) ?_
    fun g hg => (hg.2 j).2) (BorelOnGood.of_measurableSet (measurableSet_Hin_avg p z j))
  exact borelOnLen_internalDiam_le (hD.comp (measurable_fieldIn z j))
    (Blueprint.annulus z (epsJ j / 2) (epsJ j)).isOpen subset_rfl measurable_const

theorem borelOnGood_Ezj (hD : Measurable p.D) (μ : Measure DistC)
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc : MeasurableSet c7) (z : ℂ) (j : ℕ) :
    BorelOnGood (goodSet p z) (Ezj p μ c7 z j) :=
  BorelOnGood.of_borelOnLen (borelOnLen_Ezj p hD μ hc z j) fun _ hg => hg.1

theorem borelOnGood_Enm (hD : Measurable p.D) (μ : Measure DistC)
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc : MeasurableSet c7) (n m : ℕ) (z : ℂ) :
    BorelOnGood (goodSet p z) (Enm p μ c7 n m z) := by
  have : Enm p μ c7 n m z = ⋂ j ∈ (↑(Finset.Icc m n) : Set ℕ),
      (Ezj p μ c7 z j ∩ Hout p z (j - 1) ∩ Hin p z (j - 1)) := by
    ext f; simp [Enm, and_assoc]
  rw [this]
  exact BorelOnGood.biInter (Finset.countable_toSet _) fun j _ =>
    ((borelOnGood_Ezj p hD μ hc z j).inter (borelOnGood_Hout p hD z (j - 1))).inter
      (borelOnGood_Hin p hD z (j - 1))

theorem borelOnGood_En (hD : Measurable p.D) (μ : Measure DistC)
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hc : MeasurableSet c7) (n : ℕ) (z : ℂ) :
    BorelOnGood (goodSet p z) (En p μ c7 n z) :=
  (BorelOnGood.of_measurableSet (measurableSet_Ez0 p μ z)).inter (borelOnGood_Enm p hD μ hc n 1 z)

end LQGBallBdyDim
