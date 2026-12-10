import LQGBallBdyDim.Internal.Sec5.TwoPt.Prop52
import LQGBallBdyDim.Internal.Sec5.TwoPt.Rho
import LQGBallBdyDim.Internal.Sec5.Frostman.Prop519

/-!
# §5.2: `htwo`, the two-point hypothesis of `prop_5_19_of_estimates`

Gwynne, arXiv:1909.08588, Proposition 5.2 in the form (5.45) (`source/paper.txt` L2192-L2200), audit S3-13.

`htwo_of_prop52`: for the lattice `frostmanLattice ε z₀ n = (ε_{n-3} ℤ²) ∩ B̄_{ε_6}(z₀)` there is a single rate
`ρ` (`ρ(d) → 0` as `d → 0⁺`, `ρ` bounded) with

  `P[G_n(z) ∩ G_n(w)] ≤ |z - w|^{-(α²/2 + ξ(Q-α)) - ρ(|z - w|)} P[G_n(z)] P[G_n(w)]`

for all `n` and all `z ≠ w` in the lattice, where `G_n(z) = h⁻¹ 𝒢^n(z)`.  The explicit hypothesis on `z₀` is that
`B̄_{ε_6}(z₀) ⊆ A_{1/4,1/3}(0)`.  No Section 4 hypothesis remains (they are discharged by `section4_package`,
`meas410`, `houtHinMarkovAll` inside `prop_5_2`).  The pair `(z,w)` has `ε_{m+1} ≤ |z-w| ≤ ε_m` with `m ≥ 5`
(diameter `≤ 2ε_6 < ε_5`) and `n ≥ m + 3` (spacing `ε_{n-3} ≤ |z - w|`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (annulus)

namespace LQGBallBdyDim

/-- every pair of distinct points of the lattice has `ε_{m+1} ≤ |z - w| ≤ ε_m` with `5 ≤ m`, `m + 3 ≤ n` -/
theorem exists_scale_of_pair {d : ℝ} {n : ℕ} (hd0 : 0 < d) (hlow : epsJ (n - 3) ≤ d) (hup : d ≤ 2 * epsJ 6) :
    ∃ m : ℕ, 5 ≤ m ∧ m + 2 ≤ n ∧ epsJ (m + 1) ≤ d ∧ d ≤ epsJ m := by
  have hex : ∃ j, epsJ j ≤ d := exists_epsJ_le hd0
  classical
  set j₀ := Nat.find hex with hj₀
  have hspec : epsJ j₀ ≤ d := Nat.find_spec hex
  have h65 : 19 * epsJ 6 ≤ epsJ 5 := epsJ_succ_mul_le 5
  have h6 := epsJ_pos 6
  have hj6 : 6 ≤ j₀ := by
    by_contra hlt
    have hlt' : j₀ ≤ 5 := by omega
    have : epsJ 5 ≤ epsJ j₀ := epsJ_strictAnti.antitone hlt'
    linarith
  refine ⟨j₀ - 1, by omega, ?_, ?_, ?_⟩
  · -- `n - 3 ≥ m`
    have hm : epsJ (j₀ - 1) > d := by
      have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
      exact not_le.1 this
    by_contra hcon
    have hlt : n - 3 < j₀ - 1 := by omega
    have := epsJ_strictAnti hlt
    linarith
  · rw [show j₀ - 1 + 1 = j₀ by omega]; exact hspec
  · have := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
    exact (not_le.1 this).le

theorem htwo_of_prop52_pkg {γ α β A₀ L₀ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hβ : 0 ≤ β) (hA₀ : 0 < A₀) (hL₀ : 1 ≤ L₀)
    (hpkg : ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → A₀ ≤ p.K → Prop48Lower p L₀) :
    ∃ S : ℝ, 1 < S ∧ ∀ s : ℝ, S < s → ∃ R : ℝ, 0 < R ∧
      ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → kZero A₀ γ R ≤ p.K →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → ∀ (ε : ℕ → ℝ), ε 0 = 1 / 3 →
        (∀ j, ε (j + 1) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ))) → ∀ z₀ : ℂ,
        (∀ z : ℂ, dist z z₀ ≤ ε 6 → z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ)) →
        ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧ (∃ B, ∀ t, |ρ t| ≤ B) ∧
          ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n, ∀ w ∈ frostmanLattice ε z₀ n, z ≠ w →
            P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z ∩
                h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w) ≤
              ENNReal.ofReal (dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α)) - ρ (dist z w))) *
                (P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z) *
                  P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w)) := by
  obtain ⟨S, hS1, H⟩ := prop_5_2_of_pkg hγ0 hγ2 hD hα hβ hA₀ hL₀ hpkg
  refine ⟨S, hS1, fun s hs => ?_⟩
  obtain ⟨R, hR, H2⟩ := H s hs
  refine ⟨R, hR, fun p hpγ hpD hpα hpA hK Ω _ P _ h hh ε hε0 hεs z₀ hz₀ => ?_⟩
  have hε : ε = epsJ := by
    funext j
    cases j with
    | zero => exact hε0.trans epsJ_zero.symm
    | succ j => exact (hεs j).trans (epsJ_succ j).symm
  subst hε
  have H3 := H2 p hpγ hpD hpα hpA hK P h hh
  choose! Cf hCf0 hCf using H3
  refine ⟨rhoOf Cf, rhoOf_tendsto Cf, rhoOf_bdd Cf, Eventually.of_forall fun n z hz w hw hne => ?_⟩
  have hpos : 0 < epsJ (n - 3) := epsJ_pos _
  obtain ⟨hz1, hz2⟩ := (mem_latticeBallFinset hpos).1 hz
  obtain ⟨hw1, hw2⟩ := (mem_latticeBallFinset hpos).1 hw
  have hlow : epsJ (n - 3) ≤ dist z w := le_dist_of_isLatticePt hpos hz1 hw1 hne
  have hup : dist z w ≤ 2 * epsJ 6 := by
    have := dist_triangle z z₀ w
    rw [dist_comm z₀ w] at this
    linarith
  have hd0 : 0 < dist z w := dist_pos.2 hne
  obtain ⟨m, hm5, hmn, hd1, hd2⟩ := exists_scale_of_pair hd0 hlow hup
  have h65 : 19 * epsJ 6 ≤ epsJ 5 := epsJ_succ_mul_le 5
  have h66 : epsJ 6 ≤ 1 / 100 := by
    have := epsJ_pos 6
    have h5 : epsJ 5 ≤ epsJ 1 := epsJ_strictAnti.antitone (by norm_num)
    have := epsJ_one_le
    linarith
  have hdhalf : dist z w ≤ 1 / 2 := by linarith
  have hza := hz₀ z hz2
  have hwa := hz₀ w hw2
  obtain ⟨ζ, hζ0, hζ1, hζ⟩ := rhoOf_spec Cf hd0 hdhalf (α ^ 2 / 2 + xiGamma γ * (Q γ - α))
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hs0 : 0 ≤ α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ := by
    have : 0 < xiGamma γ * (Q γ - α) := mul_pos hξ (by linarith)
    positivity
  have hmain := hCf ζ hζ0 z w m n hm5 hmn hza hwa (by rw [dist_eq_norm] at hd1; exact hd1)
    (by rw [dist_eq_norm] at hd2; exact hd2)
  refine hmain.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hC0 : 0 < Cf ζ := hCf0 ζ hζ0
  have hcmp : epsJ m ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ)) ≤
      dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ)) :=
    Real.rpow_le_rpow_of_nonpos hd0 hd2 (by linarith)
  have hdp : 0 < dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ)) := Real.rpow_pos_of_pos hd0 _
  have e1 : (α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ) = α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ := rfl
  calc Cf ζ * epsJ m ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ))
      ≤ max (Cf ζ) 1 * dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ)) :=
        mul_le_mul (le_max_left _ _) hcmp (Real.rpow_pos_of_pos (epsJ_pos m) _).le
          (lt_of_lt_of_le one_pos (le_max_right _ _)).le
    _ ≤ dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + rhoOf Cf (dist z w))) := by
        have := hζ
        rwa [show -(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ) = -(α ^ 2 / 2 + xiGamma γ * (Q γ - α) + ζ) from rfl] at this
    _ = dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α)) - rhoOf Cf (dist z w)) := by
        congr 1; ring


theorem htwo_of_prop52 {γ α β : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hβ : 0 ≤ β) :
    ∃ A₀ L₀ S : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ 1 < S ∧ ∀ s : ℝ, S < s → ∃ R : ℝ, 0 < R ∧
      ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ → kZero A₀ γ R ≤ p.K →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
        IsNormalizedWPGFF h P → ∀ (ε : ℕ → ℝ), ε 0 = 1 / 3 →
        (∀ j, ε (j + 1) = 1 / (100 * (((j + 19).factorial : ℕ) : ℝ))) → ∀ z₀ : ℂ,
        (∀ z : ℂ, dist z z₀ ≤ ε 6 → z ∈ (annulus 0 (1 / 4) (1 / 3) : Set ℂ)) →
        ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧ (∃ B, ∀ t, |ρ t| ≤ B) ∧
          ∀ᶠ n in atTop, ∀ z ∈ frostmanLattice ε z₀ n, ∀ w ∈ frostmanLattice ε z₀ n, z ≠ w →
            P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z ∩
                h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w) ≤
              ENNReal.ofReal (dist z w ^ (-(α ^ 2 / 2 + xiGamma γ * (Q γ - α)) - ρ (dist z w))) *
                (P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n z) *
                  P (h ⁻¹' calGn p (P.map h) (Trace.c7can p.A L₀) s β n w)) := by
  obtain ⟨A₀, L₀, hA₀, hL₀, H⟩ := section4_package hγ0 hγ2 hD hα
  obtain ⟨S, hS1, hS⟩ := htwo_of_prop52_pkg hγ0 hγ2 hD hα hβ hA₀ hL₀ (fun p a b c d e => (H p a b c d e).1)
  exact ⟨A₀, L₀, S, hA₀, hL₀, hS1, hS⟩

end LQGBallBdyDim
