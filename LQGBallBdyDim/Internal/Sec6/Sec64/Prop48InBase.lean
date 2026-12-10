import LQGBallBdyDim.Internal.Sec4.Lemma43Harm
import LQGBallBdyDim.Internal.Sec4.Sec42.AeSigma
import LQGBallBdyDim.Internal.Sec6.Sec64.Defs

/-!
# Proposition 4.8: locality of the inner events on `A_{ε_j,6ε_j}(z)`

Gwynne, arXiv:1909.08588, proof of Proposition 4.8.  The independence step needs the inner events
(`E^3`, `E^{in}`) to be a.s. events of the field in the small annulus `A_{ε_j,6ε_j}(z)` (the existing
Lemma 4.3 only gives the larger annulus `A_{ε_j,ε_{j-1}/3}(z)`).  Here `inSig h z j` is
`σ((h - h_{6ε_j}(z))|_{A_{ε_j,6ε_j}(z)})`, and we prove the circle-average / mode / Dirichlet-form
parts (conditions 5, 8, 9-out, item b of `E^{in}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Filter Topology Metric LQGBallBdyDim
open scoped ENNReal
open LQGMetric.Blueprint (annulus fieldSigma AEEventIn)

namespace LQGBallBdyDim

/-- the open annulus `A_{ε_j,6ε_j}(z)` -/
abbrev inV (z : ℂ) (j : ℕ) : TopologicalSpace.Opens ℂ := annulus z (epsJ j) (6 * epsJ j)

/-- `σ((h - h_{6ε_j}(z))|_{A_{ε_j,6ε_j}(z)})` -/
@[instance_reducible] def inSig {Ω : Type} (h : Ω → DistC) (z : ℂ) (j : ℕ) : MeasurableSpace Ω :=
  fieldSigma (fun ω => centerAt (6 * epsJ j) z (h ω)) (inV z j)

theorem epsJ_lt_six (j : ℕ) : epsJ j < 6 * epsJ j := by have := epsJ_pos j; linarith

theorem measurableSet_abs_sub_le {Ω : Type} {m : MeasurableSpace Ω} {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (A : ℝ) : MeasurableSet {ω | |f ω - g ω| ≤ A} :=
  measurableSet_le (continuous_abs.measurable.comp (hf.sub hg)) measurable_const

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC}

theorem measurable_centred_circleAvg_in (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (6 * epsJ j)) :
    ∃ F : Ω → ℝ, Measurable[inSig h z j] F ∧
      (fun ω => circleAvg (h ω) r z - circleAvg (h ω) (6 * epsJ j) z) =ᵐ[P] F := by
  obtain ⟨F, hF, hae⟩ := exists_measurable_circleAvg_closed
    (isWholePlaneGFF_centerAt hh z (6 * epsJ j)) z (epsJ_pos j) (epsJ_lt_six j) hr
  refine ⟨F, hF, ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (epsJ_pos j) hr.1
  filter_upwards [hae, ae_circleAvg_centerAt hh z (6 * epsJ j) hr0] with ω h1 h2
  rw [← h1, h2]

theorem exists_measurable_mode_in (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (6 * epsJ j)) (b : Bool) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[inSig h z j] F ∧
      (fun ω => circlePair (h ω) z r (modeW b k)) =ᵐ[P] F := by
  obtain ⟨F, hF, hae⟩ := exists_measurable_circlePair_closed
    (isWholePlaneGFF_centerAt hh z (6 * epsJ j)) z (epsJ_pos j) (epsJ_lt_six j) hr b hk
  refine ⟨F, hF, ?_⟩
  refine Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_) hae
  exact (circlePair_centerAt _ z (h ω) b hk z r).symm

theorem exists_measurable_cmode_in (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (6 * epsJ j)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[inSig h z j] F ∧ (fun ω => cmode (h ω) z r k) =ᵐ[P] F := by
  obtain ⟨F, hF, e⟩ := exists_measurable_mode_in hh z j hr true hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [e] with ω hω
  rw [circlePair_cos_eq]; simp only [hω]

theorem exists_measurable_smode_in (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) {r : ℝ}
    (hr : r ∈ Icc (epsJ j) (6 * epsJ j)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Ω → ℝ, Measurable[inSig h z j] F ∧ (fun ω => smode (h ω) z r k) =ᵐ[P] F := by
  obtain ⟨F, hF, e⟩ := exists_measurable_mode_in hh z j hr false hk
  refine ⟨fun ω => 2 * F ω, hF.const_mul 2, ?_⟩
  filter_upwards [e] with ω hω
  rw [circlePair_sin_eq]; simp only [hω]

variable (p : EvPar)

theorem aeEventIn_cond8_in (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    AEEventIn P (inSig h z j) (h ⁻¹' cond8 p z j) := by
  have hr : epsJ j ∈ Icc (epsJ j) (6 * epsJ j) := ⟨le_rfl, (epsJ_lt_six j).le⟩
  have := aeEventIn_modeSum_le (inSig h z j) (P := P)
    (countable_ratPts.mono (inter_subset_left : ratPts ∩ ball z (epsJ j / 2) ⊆ ratPts))
    (fun u k => if k = 0 then 0 else (‖u - z‖ / epsJ j) ^ k) (fun u => by simp)
    (fun u => Complex.arg (u - z)) (fun _ => 0) p.A (fun _ => 0)
    (fun ω k => cmode (h ω) z (epsJ j) k) (fun ω k => smode (h ω) z (epsJ j) k)
    ⟨fun _ => 0, @measurable_const ℝ Ω _ _ 0, Filter.EventuallyEq.rfl⟩
    (fun k hk => exists_measurable_cmode_in hh z j hr hk)
    (fun k hk => exists_measurable_smode_in hh z j hr hk)
  convert this using 2
  ext ω
  simp [cond8, harmBall]

theorem aeEventIn_cond9Out_in (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    AEEventIn P (inSig h z j) (h ⁻¹' cond9Out p z j) := by
  have hr : epsJ j ∈ Icc (epsJ j) (6 * epsJ j) := ⟨le_rfl, (epsJ_lt_six j).le⟩
  have := aeEventIn_modeSum_le (inSig h z j) (P := P)
    (countable_ratPts.mono (inter_subset_left :
      ratPts ∩ (Blueprint.annulus z (epsJ j / 3) (epsJ j / 2) : Set ℂ) ⊆ ratPts))
    (fun u k => outW (epsJ j / 3) (epsJ j) ‖u - z‖ k) (fun u => by simp [outW])
    (fun u => Complex.arg (u - z)) (fun _ => 0) p.A (fun _ => 0)
    (fun ω k => cmode (h ω) z (epsJ j) k) (fun ω k => smode (h ω) z (epsJ j) k)
    ⟨fun _ => 0, @measurable_const ℝ Ω _ _ 0, Filter.EventuallyEq.rfl⟩
    (fun k hk => exists_measurable_cmode_in hh z j hr hk)
    (fun k hk => exists_measurable_smode_in hh z j hr hk)
  convert this using 2
  ext ω
  simp [cond9Out, harmOut]

theorem aeEventIn_EinB_in (hh : IsWholePlaneGFF h P) (z : ℂ) (j : ℕ) :
    AEEventIn P (inSig h z j) (h ⁻¹' EinB p z j) := by
  have hmem : ∀ r ∈ ratRadii (epsJ j) (6 * epsJ j), r ∈ Icc (epsJ j) (6 * epsJ j) :=
    fun r hr => ⟨hr.1, hr.2.1⟩
  have hεr : epsJ j ∈ Icc (epsJ j) (6 * epsJ j) := ⟨le_rfl, (epsJ_lt_six j).le⟩
  obtain ⟨F0, hF0, e0⟩ := measurable_centred_circleAvg_in hh z j hεr
  have hch : ∀ r : ratRadii (epsJ j) (6 * epsJ j), ∃ F : Ω → ℝ, Measurable[inSig h z j] F ∧
      (fun ω => circleAvg (h ω) r z - circleAvg (h ω) (6 * epsJ j) z) =ᵐ[P] F := fun r =>
    measurable_centred_circleAvg_in hh z j (hmem r r.2)
  have : Countable (ratRadii (epsJ j) (6 * epsJ j)) := (countable_ratRadii _ _).to_subtype
  choose F hF eF using hch
  let G : Set Ω := ⋂ r : ratRadii (epsJ j) (6 * epsJ j), {ω | |F r ω - F0 ω| ≤ p.A}
  refine ⟨G, ?_, ?_⟩
  · refine @MeasurableSet.iInter _ _ (inSig h z j) _ _ fun r => ?_
    exact measurableSet_abs_sub_le (m := inSig h z j) (hF r) hF0 p.A
  · have hall : ∀ᵐ ω ∂P, ∀ r : ratRadii (epsJ j) (6 * epsJ j),
        circleAvg (h ω) r z - circleAvg (h ω) (6 * epsJ j) z = F r ω := by
      rw [ae_all_iff]; intro r; filter_upwards [eF r] with ω hω using hω
    filter_upwards [hall, e0] with ω h1 h2
    apply propext
    simp only [G, mem_iInter, mem_ofPred_eq, mem_preimage, EinB]
    constructor
    · intro hE r
      have := hE r r.2
      have e : circleAvg (h ω) r z - circleAvg (h ω) (epsJ j) z =
          (circleAvg (h ω) r z - circleAvg (h ω) (6 * epsJ j) z) -
            (circleAvg (h ω) (epsJ j) z - circleAvg (h ω) (6 * epsJ j) z) := by ring
      rw [e, h1 r, h2] at this; exact this
    · intro hG r hr
      have := hG ⟨r, hr⟩
      have e : circleAvg (h ω) r z - circleAvg (h ω) (epsJ j) z =
          (circleAvg (h ω) r z - circleAvg (h ω) (6 * epsJ j) z) -
            (circleAvg (h ω) (epsJ j) z - circleAvg (h ω) (6 * epsJ j) z) := by ring
      rw [e]; rw [h1 ⟨r, hr⟩, h2]; exact this

end

end LQGBallBdyDim
