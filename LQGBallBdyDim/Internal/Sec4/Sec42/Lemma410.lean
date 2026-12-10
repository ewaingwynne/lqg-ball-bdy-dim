import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma413
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma49Lower
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma49Upper
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma410Asymp

/-!
# Lemma 4.10 (two-point estimate), conditional on Proposition 4.8

Gwynne, arXiv:1909.08588, Lemma 4.10, with the repairs of the source audit (S2-T5: the ratio
estimate for `E_3^{m-1}` uses `(n, m) = (m-1, 2)` in (4.25); S2-G7: no explicit diagonal is needed
because the one-point bounds are in the `∀ ζ ∃ N` form; S2-G8(i): joint inequalities).

Explicit hypotheses (all named):
* `Meas410` -- the measurability statement (4.10);
* `HoutHinMarkovAll` -- the Markov step (4.18)-(4.22) (needed for (4.25));
* `Prop48Lower` -- (4.11) of Proposition 4.8 (needed for the lower bound of Lemma 4.9).

Main results:
* `lemma_4_10_first`: the first inequality of (4.13);
* `lemma_4_10`: the second inequality of (4.13), in the form
  `P[E^n_{m+3}(z) ∩ E_3^{m-1}(z) ∩ E^n_{m+3}(w) ∩ E_3^{m-1}(w)] ≤ ε_m^{-(α²/2 + ζ')} P[E^n(z)] P[E^n(w)]`
  for all `m ≥ M(ζ')` and all `n` (`M` depends only on `p, L, ζ'`);
* `lemma_4_10_sep`: the separated case `|z - w| ≥ ε_1`:
  `P[E^n(z) ∩ E^n(w)] ≤ C P[E^n(z)] P[E^n(w)]`.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal NNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the Markov step (4.18)-(4.22) for all points of `B_{1/3}(0)` and all scale pairs -/
def HoutHinMarkovAll (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3))))
    (P : Measure Ω) (h : Ω → DistC) : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 / 3 → ∀ m n : ℕ, m + 1 ≤ n → HoutHinMarkov p μ c7 P h z m n

theorem En_anti (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {n n' : ℕ} (h : n ≤ n') : En p μ c7 n' z ⊆ En p μ c7 n z := by
  intro f hf
  exact ⟨hf.1, fun j hj => hf.2 j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
    (Finset.mem_Icc.1 hj).2.trans h⟩)⟩

theorem En_subset_Enm (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    (n m : ℕ) (hm : 1 ≤ m) : En p μ c7 n z ⊆ Enm p μ c7 n m z := by
  intro f hf
  exact fun j hj => hf.2 j (Finset.mem_Icc.2 ⟨hm.trans (Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2⟩)

/-- `E^n(z) ⊂ E^n_{m+3}(z) ∩ E_3^{m-1}(z)` when `m - 1 ≤ n` -/
theorem En_subset_pieces (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    {m n : ℕ} (hmn : m - 1 ≤ n) :
    En p μ c7 n z ⊆ Enm p μ c7 n (m + 3) z ∩ Enm p μ c7 (m - 1) 3 z := by
  refine fun f hf => ⟨En_subset_Enm p μ c7 z n _ (by omega) hf, ?_⟩
  exact fun j hj => hf.2 j (Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hj).1; omega,
    by have := (Finset.mem_Icc.1 hj).2; omega⟩)

/-- the ratio bound `P[E^n_{k+1}(z)] P[E^k(z)] ≤ 4 L P[E^n(z)]` (consequence of (4.25)) -/
theorem enm_succ_mul_le [IsProbabilityMeasure P] {h : Ω → DistC} (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsNormalizedWPGFF h P) (μ : Measure DistC) {L : ℝ}
    (hL1 : 1 ≤ L) (hM : Meas410 p μ (Trace.c7can p.A L) P h) {z : ℂ} (hz : ‖z‖ < 1 / 3) {k n : ℕ}
    (hHH : k + 1 ≤ n → HoutHinMarkov p μ (Trace.c7can p.A L) P h z k n) :
    P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (k + 1) z) * P (h ⁻¹' En p μ (Trace.c7can p.A L) k z) ≤
      4 * ENNReal.ofReal L * P (h ⁻¹' En p μ (Trace.c7can p.A L) n z) := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL1
  by_cases hkn : k + 1 ≤ n
  · have hstep := lemma_4_12_lower_of_markov p hD hh μ L hM hz hkn (hHH hkn)
    have hinv : ENNReal.ofReal L * ENNReal.ofReal L⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hL.le, mul_inv_cancel₀ hL.ne', ENNReal.ofReal_one]
    have h4 : (4 : ℝ≥0∞) * (1 / 4) = 1 := by
      rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    calc _ = 4 * ENNReal.ofReal L * ((1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ *
          P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (k + 1) z) *
          P (h ⁻¹' En p μ (Trace.c7can p.A L) k z)) := by
          have : 4 * ENNReal.ofReal L * ((1 / 4 : ℝ≥0∞) * ENNReal.ofReal L⁻¹ *
            P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (k + 1) z) *
            P (h ⁻¹' En p μ (Trace.c7can p.A L) k z)) =
            (4 * (1 / 4)) * (ENNReal.ofReal L * ENNReal.ofReal L⁻¹) *
              P (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (k + 1) z) *
              P (h ⁻¹' En p μ (Trace.c7can p.A L) k z) := by ring
          rw [this, h4, hinv]; simp
      _ ≤ _ := mul_le_mul' le_rfl hstep
  · have e : Enm p μ (Trace.c7can p.A L) n (k + 1) z = univ := Enm_of_lt p μ _ (by omega) z
    rw [e, preimage_univ, measure_univ, one_mul]
    have h1 : (1 : ℝ≥0∞) ≤ 4 * ENNReal.ofReal L :=
      calc (1 : ℝ≥0∞) ≤ 1 * 1 := by simp
        _ ≤ 4 * ENNReal.ofReal L := mul_le_mul' (by norm_num) (ENNReal.one_le_ofReal.2 hL1)
    calc P (h ⁻¹' En p μ (Trace.c7can p.A L) k z) ≤ P (h ⁻¹' En p μ (Trace.c7can p.A L) n z) :=
          measure_mono (preimage_mono (En_anti p μ _ z (by omega)))
      _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mul_le_mul' h1 le_rfl

/-- a positive lower bound for `P[E^n(z)]` for fixed `n`, from `Prop48Lower` -/
theorem exists_En_lower_const (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) {L : ℝ} (hL : 0 < L)
    (hP : Prop48Lower p L) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P)
      (_hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h) (z : ℂ) (_hz : ‖z‖ < 1 / 3)
      (_hHH : ∀ m, HoutHinMarkov p (P.map h) (Trace.c7can p.A L) P h z m (m + 1)),
      ENNReal.ofReal c ≤ P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) := by
  obtain ⟨b, hb, hbP⟩ := hP 1 one_pos
  refine ⟨b * (L⁻¹ / 4 * b) ^ n * (epsJ n / epsJ 0) ^ (p.α ^ 2 / 2 + 1), ?_, ?_⟩
  · have := epsJ_pos n; have := epsJ_pos 0
    positivity
  · intro Ω _ P _ h hh hM z hz hHH
    obtain ⟨hb0, hbj⟩ := hbP P h hh z hz
    exact chain_lower p hD hh (P.map h) hL hM hz hHH hb hb0 hbj n

/-- **Lemma 4.10, first inequality of (4.13)**. -/
theorem lemma_4_10_first {h : Ω → DistC} (p : EvPar) (μ : Measure DistC) (L : ℝ) {z w : ℂ} {m n : ℕ}
    (hmn : m - 1 ≤ n) :
    P (h ⁻¹' En p μ (Trace.c7can p.A L) n z ∩ h ⁻¹' En p μ (Trace.c7can p.A L) n w) ≤
      P ((h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) (m - 1) 3 w) ∩
        (h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 3) z ∩ h ⁻¹' Enm p μ (Trace.c7can p.A L) n (m + 3) w)) := by
  refine measure_mono ?_
  intro ω hω
  have a1 := En_subset_pieces p μ (Trace.c7can p.A L) z hmn hω.1
  have a2 := En_subset_pieces p μ (Trace.c7can p.A L) w hmn hω.2
  exact ⟨⟨a1.2, a2.2⟩, ⟨a1.1, a2.1⟩⟩

theorem ofReal_const_eq (L : ℝ) (hL : 0 ≤ L) :
    ENNReal.ofReal L ^ 2 * (4 * ENNReal.ofReal L) ^ 3 = ENNReal.ofReal (L ^ 2 * (4 * L) ^ 3) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hL, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by norm_num)]
  simp

/-- **Lemma 4.10, second inequality of (4.13)** (conditional on `Meas410`, `HoutHinMarkovAll` and
`Prop48Lower`).  The event on the left is `E_3^{m-1}(z) ∩ E_3^{m-1}(w) ∩ E^n_{m+3}(z) ∩ E^n_{m+3}(w)`. -/
theorem lemma_4_10 (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) {L : ℝ} (hL1 : 1 ≤ L)
    (hP : Prop48Lower p L) {ζ' : ℝ} (hζ' : 0 < ζ') :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P)
      (_hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h)
      (_hHH : HoutHinMarkovAll p (P.map h) (Trace.c7can p.A L) P h) (z w : ℂ) (_hz : ‖z‖ < 1 / 3)
      (_hw : ‖w‖ < 1 / 3) (_hd1 : epsJ (m + 1) ≤ ‖z - w‖) (_hd2 : ‖z - w‖ ≤ epsJ m),
      P ((h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 z ∩
            h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 w) ∩
          (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) z ∩
            h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) w)) ≤
        ENNReal.ofReal (epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) *
          (P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) *
            P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n w)) := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL1
  obtain ⟨c2, hc2, hc2P⟩ := exists_En_lower_const p hD hL hP 2
  have hCpos : 0 < L ^ 2 * (4 * L) ^ 3 := by positivity
  obtain ⟨ζ, hζ, Ma, hMa⟩ := exists_two_pt_asymp (p.α ^ 2) (sq_nonneg _)
    (L ^ 2 * (4 * L) ^ 3 / c2) (by positivity) hζ'
  obtain ⟨Nu, hNu⟩ := lemma_4_9_upper p hζ
  obtain ⟨Nl, hNl⟩ := lemma_4_9_lower_of_prop48 p hD hL hP hζ
  refine ⟨max (max (Nu + 1) Nl) Ma, fun m hm n Ω _ P _ h hh hM hHH z w hz hw hd1 hd2 => ?_⟩
  have hm1 : Nu + 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : Nl ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : Ma ≤ m := le_trans (le_max_right _ _) hm
  set c7 := Trace.c7can p.A L with hc7
  set μ := P.map h with hμ
  have hx := lemma_4_13 p hD hh μ L hL1 hM hz hw hd1 hd2 (n := n)
  have hS : P (h ⁻¹' Enm p μ c7 (m - 1) 3 z ∩ h ⁻¹' Enm p μ c7 (m - 1) 3 w) ≤
      P (h ⁻¹' Enm p μ c7 (m - 1) 3 z) := measure_mono inter_subset_left
  have r1 : P (h ⁻¹' Enm p μ c7 n (m + 5) z) * P (h ⁻¹' En p μ c7 (m + 4) z) ≤
      4 * ENNReal.ofReal L * P (h ⁻¹' En p μ c7 n z) :=
    enm_succ_mul_le p hD hh μ hL1 hM hz (k := m + 4) (n := n) (fun hkn => hHH z hz (m + 4) n hkn)
  have r1w : P (h ⁻¹' Enm p μ c7 n (m + 5) w) * P (h ⁻¹' En p μ c7 (m + 4) w) ≤
      4 * ENNReal.ofReal L * P (h ⁻¹' En p μ c7 n w) :=
    enm_succ_mul_le p hD hh μ hL1 hM hw (k := m + 4) (n := n) (fun hkn => hHH w hw (m + 4) n hkn)
  have r2 : P (h ⁻¹' Enm p μ c7 (m - 1) 3 z) * P (h ⁻¹' En p μ c7 2 z) ≤
      4 * ENNReal.ofReal L * P (h ⁻¹' En p μ c7 (m - 1) z) :=
    enm_succ_mul_le p hD hh μ hL1 hM hz (k := 2) (n := m - 1) (fun hkn => hHH z hz 2 (m - 1) hkn)
  have hHH1 : ∀ x : ℂ, ‖x‖ < 1 / 3 → ∀ m', HoutHinMarkov p μ c7 P h x m' (m' + 1) :=
    fun x hx m' => hHH x hx m' (m' + 1) le_rfl
  have lb4z := hNl (m + 4) (by omega) P h hh hM z hz (hHH1 z hz)
  have lb4w := hNl (m + 4) (by omega) P h hh hM w hw (hHH1 w hw)
  have lb2 := hc2P P h hh hM z hz (hHH1 z hz)
  have ub := hNu (m - 1) (by omega) P h hh.1 μ c7 z
  -- the product bound
  set X := P ((h ⁻¹' Enm p μ c7 (m - 1) 3 z ∩ h ⁻¹' Enm p μ c7 (m - 1) 3 w) ∩
          (h ⁻¹' Enm p μ c7 n (m + 3) z ∩ h ⁻¹' Enm p μ c7 n (m + 3) w)) with hX
  set Nz := P (h ⁻¹' En p μ c7 n z)
  set Nw := P (h ⁻¹' En p μ c7 n w)
  set Q := P (h ⁻¹' En p μ c7 (m - 1) z)
  set a := P (h ⁻¹' Enm p μ c7 n (m + 5) z)
  set b := P (h ⁻¹' Enm p μ c7 n (m + 5) w)
  set E4z := P (h ⁻¹' En p μ c7 (m + 4) z)
  set E4w := P (h ⁻¹' En p μ c7 (m + 4) w)
  set E2 := P (h ⁻¹' En p μ c7 2 z)
  set Sz := P (h ⁻¹' Enm p μ c7 (m - 1) 3 z)
  have hX1 : X ≤ ENNReal.ofReal L ^ 2 * (a * b) * Sz := hx.trans (mul_le_mul' le_rfl hS)
  have hX2 : X * (E4z * E4w * E2) ≤ ENNReal.ofReal L ^ 2 *
      ((4 * ENNReal.ofReal L * Nz) * (4 * ENNReal.ofReal L * Nw) * (4 * ENNReal.ofReal L * Q)) := by
    calc X * (E4z * E4w * E2) ≤ (ENNReal.ofReal L ^ 2 * (a * b) * Sz) * (E4z * E4w * E2) :=
          mul_le_mul' hX1 le_rfl
      _ = ENNReal.ofReal L ^ 2 * ((a * E4z) * (b * E4w) * (Sz * E2)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' r1 r1w) r2)
  set r4 := epsJ (m + 4) ^ (p.α ^ 2 / 2 + ζ) with hr4
  set u := epsJ (m - 1) ^ (p.α ^ 2 / 2 - ζ) with hu
  have hr4pos : 0 < r4 := Real.rpow_pos_of_pos (epsJ_pos _) _
  have hupos : 0 < u := Real.rpow_pos_of_pos (epsJ_pos _) _
  have hrpos : 0 < r4 * r4 * c2 := by positivity
  have hX3 : X * ENNReal.ofReal (r4 * r4 * c2) ≤
      ENNReal.ofReal (L ^ 2 * (4 * L) ^ 3 * u) * (Nz * Nw) := by
    calc X * ENNReal.ofReal (r4 * r4 * c2) ≤ X * (E4z * E4w * E2) := by
          refine mul_le_mul' le_rfl ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr4pos.le]
          exact mul_le_mul' (mul_le_mul' lb4z lb4w) lb2
      _ ≤ _ := hX2
      _ = ENNReal.ofReal L ^ 2 * (4 * ENNReal.ofReal L) ^ 3 * (Nz * Nw) * Q := by ring
      _ ≤ ENNReal.ofReal L ^ 2 * (4 * ENNReal.ofReal L) ^ 3 * (Nz * Nw) * ENNReal.ofReal u :=
          mul_le_mul' le_rfl ub
      _ = _ := by
          rw [ofReal_const_eq L hL.le, ENNReal.ofReal_mul (p := L ^ 2 * (4 * L) ^ 3) (by positivity)]
          ring
  -- the real inequality
  have hreal : L ^ 2 * (4 * L) ^ 3 * u ≤ (r4 * r4 * c2) * epsJ m ^ (-(p.α ^ 2 / 2 + ζ')) := by
    have h1 := hMa m hm3
    rw [← hr4, ← hu] at h1
    have hpos : 0 < epsJ m ^ (p.α ^ 2 / 2 + ζ') := Real.rpow_pos_of_pos (epsJ_pos _) _
    rw [Real.rpow_neg (epsJ_pos m).le, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have h2 := mul_le_mul_of_nonneg_left h1 hc2.le
    rw [pow_two r4] at h2
    calc L ^ 2 * (4 * L) ^ 3 * u * epsJ m ^ (p.α ^ 2 / 2 + ζ') =
          c2 * (L ^ 2 * (4 * L) ^ 3 / c2 * u * epsJ m ^ (p.α ^ 2 / 2 + ζ')) := by
          field_simp
      _ ≤ c2 * (r4 * r4) := h2
      _ = _ := by ring
  have hX4 : X * ENNReal.ofReal (r4 * r4 * c2) ≤
      (ENNReal.ofReal (epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) * (Nz * Nw)) *
        ENNReal.ofReal (r4 * r4 * c2) := by
    refine hX3.trans ?_
    calc ENNReal.ofReal (L ^ 2 * (4 * L) ^ 3 * u) * (Nz * Nw) ≤
          ENNReal.ofReal ((r4 * r4 * c2) * epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) * (Nz * Nw) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
      _ = _ := by
          rw [ENNReal.ofReal_mul hrpos.le]; ring
  have hinv : ENNReal.ofReal (r4 * r4 * c2) * (ENNReal.ofReal (r4 * r4 * c2))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hrpos).ne' ENNReal.ofReal_ne_top
  calc X = X * ENNReal.ofReal (r4 * r4 * c2) * (ENNReal.ofReal (r4 * r4 * c2))⁻¹ := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ (ENNReal.ofReal (epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) * (Nz * Nw)) *
          ENNReal.ofReal (r4 * r4 * c2) * (ENNReal.ofReal (r4 * r4 * c2))⁻¹ :=
        mul_le_mul' hX4 le_rfl
    _ = _ := by rw [mul_assoc, hinv, mul_one]

theorem ofReal_const_eq' (L : ℝ) (hL : 0 ≤ L) :
    ENNReal.ofReal L ^ 2 * (4 * ENNReal.ofReal L) ^ 2 = ENNReal.ofReal (L ^ 2 * (4 * L) ^ 2) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hL, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_mul (by norm_num)]
  simp

/-- **Lemma 4.10, the separated case** `|z - w| ≥ ε_1` (repair of the source audit): the two events
are almost independent, `P[E^n(z) ∩ E^n(w)] ≤ C P[E^n(z)] P[E^n(w)]`, with `C` depending only on
`p, L` (through `Prop48Lower`). -/
theorem lemma_4_10_sep (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) {L : ℝ} (hL1 : 1 ≤ L)
    (hP : Prop48Lower p L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P)
      (_hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h)
      (_hHH : HoutHinMarkovAll p (P.map h) (Trace.c7can p.A L) P h) (z w : ℂ) (_hz : ‖z‖ < 1 / 3)
      (_hw : ‖w‖ < 1 / 3) (_hd : epsJ 1 ≤ ‖z - w‖),
      P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z ∩ h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n w) ≤
        ENNReal.ofReal C * (P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) *
          P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n w)) := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL1
  obtain ⟨c4, hc4, hc4P⟩ := exists_En_lower_const p hD hL hP 4
  refine ⟨L ^ 2 * (4 * L) ^ 2 / (c4 * c4), by positivity, fun n Ω _ P _ h hh hM hHH z w hz hw hd => ?_⟩
  set c7 := Trace.c7can p.A L with hc7
  set μ := P.map h with hμ
  have hx := lemma_4_13_core p hD hh μ L hL1 hM hz hw (m := 0) (n := n) (by simpa using hd)
    (fun h4 => absurd h4 (by norm_num))
  have e0 : ∀ x, Enm p μ c7 (0 - 1) 3 x = univ := fun x => Enm_of_lt p μ c7 (by omega) x
  rw [e0 z, e0 w] at hx
  simp only [preimage_univ, inter_univ, univ_inter, measure_univ, mul_one] at hx
  have hsub : P (h ⁻¹' En p μ c7 n z ∩ h ⁻¹' En p μ c7 n w) ≤
      P (h ⁻¹' Enm p μ c7 n (0 + 3) z ∩ h ⁻¹' Enm p μ c7 n (0 + 3) w) := by
    refine measure_mono (fun ω hω => ⟨?_, ?_⟩)
    · exact En_subset_Enm p μ c7 z n _ (by omega) hω.1
    · exact En_subset_Enm p μ c7 w n _ (by omega) hω.2
  set X := P (h ⁻¹' En p μ c7 n z ∩ h ⁻¹' En p μ c7 n w) with hX
  set Nz := P (h ⁻¹' En p μ c7 n z)
  set Nw := P (h ⁻¹' En p μ c7 n w)
  set a := P (h ⁻¹' Enm p μ c7 n (0 + 5) z)
  set b := P (h ⁻¹' Enm p μ c7 n (0 + 5) w)
  set E4z := P (h ⁻¹' En p μ c7 4 z)
  set E4w := P (h ⁻¹' En p μ c7 4 w)
  have r1 : a * E4z ≤ 4 * ENNReal.ofReal L * Nz :=
    enm_succ_mul_le p hD hh μ hL1 hM hz (k := 4) (n := n) (fun hkn => hHH z hz 4 n hkn)
  have r1w : b * E4w ≤ 4 * ENNReal.ofReal L * Nw :=
    enm_succ_mul_le p hD hh μ hL1 hM hw (k := 4) (n := n) (fun hkn => hHH w hw 4 n hkn)
  have hHH1 : ∀ x : ℂ, ‖x‖ < 1 / 3 → ∀ m', HoutHinMarkov p μ c7 P h x m' (m' + 1) :=
    fun x hx m' => hHH x hx m' (m' + 1) le_rfl
  have lb4z := hc4P P h hh hM z hz (hHH1 z hz)
  have lb4w := hc4P P h hh hM w hw (hHH1 w hw)
  have hrpos : 0 < c4 * c4 := by positivity
  have hX3 : X * ENNReal.ofReal (c4 * c4) ≤
      ENNReal.ofReal (L ^ 2 * (4 * L) ^ 2) * (Nz * Nw) := by
    calc X * ENNReal.ofReal (c4 * c4) ≤ X * (E4z * E4w) := by
          refine mul_le_mul' le_rfl ?_
          rw [ENNReal.ofReal_mul hc4.le]
          exact mul_le_mul' lb4z lb4w
      _ ≤ (ENNReal.ofReal L ^ 2 * (a * b)) * (E4z * E4w) :=
          mul_le_mul' (hsub.trans hx) le_rfl
      _ = ENNReal.ofReal L ^ 2 * ((a * E4z) * (b * E4w)) := by ring
      _ ≤ ENNReal.ofReal L ^ 2 * ((4 * ENNReal.ofReal L * Nz) * (4 * ENNReal.ofReal L * Nw)) :=
          mul_le_mul' le_rfl (mul_le_mul' r1 r1w)
      _ = ENNReal.ofReal L ^ 2 * (4 * ENNReal.ofReal L) ^ 2 * (Nz * Nw) := by ring
      _ = _ := by rw [ofReal_const_eq' L hL.le]
  have hX4 : X * ENNReal.ofReal (c4 * c4) ≤
      (ENNReal.ofReal (L ^ 2 * (4 * L) ^ 2 / (c4 * c4)) * (Nz * Nw)) * ENNReal.ofReal (c4 * c4) := by
    refine hX3.trans (le_of_eq ?_)
    have : ENNReal.ofReal (L ^ 2 * (4 * L) ^ 2) =
        ENNReal.ofReal (L ^ 2 * (4 * L) ^ 2 / (c4 * c4)) * ENNReal.ofReal (c4 * c4) := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hrpos.ne']
    rw [this]; ring
  have hinv : ENNReal.ofReal (c4 * c4) * (ENNReal.ofReal (c4 * c4))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hrpos).ne' ENNReal.ofReal_ne_top
  calc X = X * ENNReal.ofReal (c4 * c4) * (ENNReal.ofReal (c4 * c4))⁻¹ := by
        rw [mul_assoc, hinv, mul_one]
    _ ≤ (ENNReal.ofReal (L ^ 2 * (4 * L) ^ 2 / (c4 * c4)) * (Nz * Nw)) *
          ENNReal.ofReal (c4 * c4) * (ENNReal.ofReal (c4 * c4))⁻¹ := mul_le_mul' hX4 le_rfl
    _ = _ := by rw [mul_assoc, hinv, mul_one]

end LQGBallBdyDim
