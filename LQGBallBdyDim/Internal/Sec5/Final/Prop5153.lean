import LQGBallBdyDim.Internal.Sec5.Final.Lemma516
import LQGBallBdyDim.Internal.Sec5.Frostman.Prop519
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Final
import LQGBallBdyDim.Internal.Sec6.Sec64.Meas410Proof
import LQGBallBdyDim.Internal.Sec6.Sec64.HHMarkovFinal

/-!
# Propositions 5.1 and 5.3, unconditionally, in the shapes consumed by `prop_5_19_of_estimates`

Gwynne, arXiv:1909.08588, Propositions 5.1, 5.3 (`source/paper.txt` L2211-L2245), audits S3-01, S3-06, S3-13, S3-17.

* the constants are chosen in the order `(α, γ) → A₀, L₀` (`section4_package`) `→ S` (independent of `C`, as in the paper:
  `S = S_A` comes from Lemma 4.15 alone) `→ C, s > S → K₀`;
* the conclusion also records `∀ p, … A₀ ≤ p.K → Prop48Lower p L₀` (from `section4_package`), the property of `(A₀, L₀)` the
  two-point estimate is consumed with;
* `Prop48Lower` for `p` and `p.withK` is `section4_package` (`A₀ ≤ p.withK.K = A₀`), `Meas410` is `meas410`,
  `HoutHinMarkovAll` is `houtHinMarkovAll`;
* Lemma 5.16 (`lemma_5_16`) discharges the hypothesis `hupper` of `prop_5_3_of_prop48`;
* the centre `z₀ = 7/24` of the lattice `Z_n` (S3-13, S3-17(a)): `|z₀| = 7/24` has distance `1/24 ≥ 1/100 ≥ ε_6` to the
  boundary of `A_{1/4,1/3}(0)`, so `frostmanLattice epsJ z₀ n ⊆ A_{1/4,1/3}(0)` for every `n`
  (`frostmanLattice_subset_annulus`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus ballO)

namespace LQGBallBdyDim

/-- the centre `z₀` of the Frostman lattice, `z₀ = 7/24` (`‖z₀‖ = 7/24`, distance `1/24` to both radii `1/4`, `1/3`) -/
def frostmanCentre : ℂ := ((7 / 24 : ℝ) : ℂ)

theorem norm_frostmanCentre : ‖frostmanCentre‖ = 7 / 24 := by
  unfold frostmanCentre
  rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

theorem epsJ_six_le : epsJ 6 ≤ 1 / 100 := by
  have h1 := epsJ_one_le
  have h2 := epsJ_succ_mul_le 1
  have h3 : epsJ 6 ≤ epsJ 2 := epsJ_strictAnti.antitone (by norm_num)
  linarith

theorem frostmanLattice_subset_annulus (n : ℕ) :
    ∀ z ∈ frostmanLattice epsJ frostmanCentre n, z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ) := by
  intro z hz
  have hz' := ((mem_latticeBallFinset (epsJ_pos _)).1 hz).2
  have h6 := epsJ_six_le
  have hd : ‖z - frostmanCentre‖ ≤ 1 / 100 := by
    rw [← dist_eq_norm]; exact hz'.trans h6
  have hc := norm_frostmanCentre
  have h1 : ‖z‖ ≤ ‖z - frostmanCentre‖ + ‖frostmanCentre‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub z frostmanCentre 0
    simpa using this
  have h2 : ‖frostmanCentre‖ ≤ ‖frostmanCentre - z‖ + ‖z‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub frostmanCentre z 0
    simpa using this
  rw [norm_sub_rev] at h2
  show 1 / 4 < ‖z - 0‖ ∧ ‖z - 0‖ < 1 / 3
  rw [sub_zero]
  constructor <;> linarith

/-- **Propositions 5.1 and 5.3, unconditional.**  For `α < Q`, `β ≥ 0` and `C`: there are `A₀, L₀` (Proposition 4.8) and
`S > 1` such that for every `s > S` there is `K₀` with: for every `p` with `A = A₀`, `K ≥ K₀`, every normalized
whole-plane GFF `h` (law `P`):
* (5.1) for every `ζ > 0`, eventually in `n`, uniformly in `z ∈ A_{1/4,1/3}(0)`: `P[𝒢^n(z)] ≥ ε_n^{α²/2 + β + ζ}`;
* (5.3) `P[𝒢^n(z) ∩ F_C] ≥ c P[𝒢^n(z)]` for all `n ≥ 1`, `z ∈ A_{1/4,1/3}(0)`. -/
theorem prop_5_1_5_3 {γ α β : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hβ : 0 ≤ β) :
    ∃ A₀ L₀ S : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧
      (∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → A₀ ≤ p.K → Prop48Lower p L₀) ∧
      1 < S ∧ ∀ (C s : ℝ), S < s → ∃ K₀ : ℝ,
      ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → K₀ ≤ p.K →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P →
        (∀ ζ : ℝ, 0 < ζ → ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ),
          ENNReal.ofReal (epsJ n ^ (α ^ 2 / 2 + β + ζ)) ≤
            P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z)) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ),
          ENNReal.ofReal c * P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z) ≤
            P (h ⁻¹' (calGn p (P.map h) (Trace.c7can p.A L₀) s β n z ∩ FC p C))) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := section4_package hγ0 hγ2 hD hα
  obtain ⟨S₁, hS₁1, hS₁⟩ := prop_5_1_of_prop48 (γ := γ) (α := α) (A := A₀) (β := β) hγ0 hγ2 hA₀ hα hβ
  obtain ⟨S₃, hS₃1, hS₃⟩ := prop_5_3_of_prop48 (γ := γ) (α := α) (A := A₀) (β := β) hγ0 hγ2 hA₀ hα hβ
  refine ⟨A₀, L₀, max S₁ S₃, hA₀, hL₀,
    fun p hpγ hpD hpα hpA hAK => (H p hpγ hpD hpα hpA hAK).1, lt_max_of_lt_left hS₁1, fun C s hs => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hS₁ s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨K₃, hK₃⟩ := hS₃ C s (lt_of_le_of_lt (le_max_right _ _) hs)
  refine ⟨max (max K₁ K₃) A₀, fun p hpγ hpD hpα hpA hKp Ω _ P _ h hh => ?_⟩
  have hAK : A₀ ≤ p.K := le_trans (le_max_right _ _) hKp
  have hK1 : K₁ ≤ p.K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKp
  have hK3 : K₃ ≤ p.K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKp
  have hDp : IsStrongLQGMetric p.γ p.D := by rw [hpγ, hpD]; exact hD
  have hDγ : IsStrongLQGMetric γ p.D := by rw [hpD]; exact hD
  have hDw : IsStrongLQGMetric p.withK.γ p.withK.D := hDp
  obtain ⟨hP, -, -⟩ := H p hpγ hpD hpα hpA hAK
  obtain ⟨hPw, -, -⟩ := H p.withK hpγ hpD hpα hpA (by show A₀ ≤ p.A; rw [hpA])
  have hL : 0 < L₀ := lt_of_lt_of_le one_pos hL₀
  have hM := meas410 hDp hh (P.map h) L₀
  have hMw := meas410 hDw hh (P.map h) L₀
  have hHH := houtHinMarkovAll hDp hh L₀
  have hHHw := houtHinMarkovAll hDw hh L₀
  refine ⟨?_, ?_⟩
  · intro ζ hζ
    have := hK₁ p hpγ hpα hpA hK1 hDγ hL hP hPw P h hh hM hHH hMw hHHw ζ hζ
    simpa [hpα] using this
  · have hγp : 0 < p.γ := by rw [hpγ]; exact hγ0
    have hγp2 : p.γ < 2 := by rw [hpγ]; exact hγ2
    have hAp : 0 < p.A := by rw [hpA]; exact hA₀
    have hAKp : p.A ≤ p.K := by rw [hpA]; exact hAK
    obtain ⟨C₁, hC₁, hup⟩ := lemma_5_16 hDp hγp hγp2 hAp hAKp hL hPw P h hh hMw hHHw s β
    exact hK₃ p hpγ hpα hpA hK3 hDγ hL hPw P h hh hMw hHHw ⟨C₁, hC₁, hup⟩

/-- **Propositions 5.1 and 5.3 in the `hone` and `hfirst` shapes of `prop_5_19_of_estimates`**, on the Frostman lattice
`Z_n = frostmanLattice epsJ z₀ n` with `ε := epsJ` and `z₀ = frostmanCentre`; here `G n z = h ⁻¹' 𝒢^n(z)` and
`F = h ⁻¹' F_C`.  (`hε0`, `hεs` of `prop_5_19_of_estimates` hold for `epsJ` by `epsJ_zero`, `epsJ_succ`.) -/
theorem prop_5_1_5_3_frostman {γ α β : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hβ : 0 ≤ β) :
    ∃ A₀ L₀ S : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧
      (∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → A₀ ≤ p.K → Prop48Lower p L₀) ∧
      1 < S ∧ ∀ (C s : ℝ), S < s → ∃ K₀ : ℝ,
      ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → K₀ ≤ p.K →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P →
        (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
          ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice epsJ frostmanCentre n,
            (P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z))⁻¹ ≤
              ENNReal.ofReal (epsJ n ^ (-(α ^ 2 / 2 + β) - r n))) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice epsJ frostmanCentre n,
          ENNReal.ofReal c * P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z) ≤
            P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z ∩ h ⁻¹' FC p C)) := by
  obtain ⟨A₀, L₀, S, hA₀, hL₀, hpkg, hS, H⟩ := prop_5_1_5_3 hγ0 hγ2 hD hα hβ
  refine ⟨A₀, L₀, S, hA₀, hL₀, hpkg, hS, fun C s hs => ?_⟩
  obtain ⟨K₀, hK₀⟩ := H C s hs
  refine ⟨K₀, fun p hpγ hpD hpα hpA hKp Ω _ P _ h hh => ?_⟩
  obtain ⟨h1, c, hc, h3⟩ := hK₀ p hpγ hpD hpα hpA hKp P h hh
  refine ⟨?_, c, hc, ?_⟩
  · refine hone_of_one_point (P := P) (G := fun n z => h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z)
      (a := α ^ 2 / 2 + β) (T := fun n => (frostmanLattice epsJ frostmanCentre n : Set ℂ))
      (fun n z hz => frostmanLattice_subset_annulus n z hz) h1
  · filter_upwards [eventually_ge_atTop 1] with n hn z hz
    have := h3 n hn z (frostmanLattice_subset_annulus n z hz)
    rwa [preimage_inter] at this

end LQGBallBdyDim
