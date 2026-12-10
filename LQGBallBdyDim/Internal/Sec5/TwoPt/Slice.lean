import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma410
import LQGBallBdyDim.Internal.Sec5.Lemma55
import LQGBallBdyDim.Internal.Sec6.Sec64.Meas410Proof
import LQGBallBdyDim.Internal.Sec6.Sec64.HHMarkovFinal

/-!
# §5.2: Lemma 5.12 (measurable replacement of `Ē^{n,m}`)

Gwynne, arXiv:1909.08588, Lemma 5.12 (`source/paper.txt` L2582-L2640), audit S3-09, S3-10.

The paper's event `Ē^{n,m}(z, w)` is defined by an uncountable existential quantifier over auxiliary fields and is not
a priori measurable.  The proof of Lemma 5.11 only uses it through the probability estimate of Lemma 5.12, namely the
Lemma 4.10 skipped-scales bound

  `P[E^{m-1}_3(z) ∩ E^{m-1}_3(w) ∩ E^n_{m+3}(z) ∩ E^n_{m+3}(w)] ≤ C ε_m^{-(α²/2+ζ')} P[E^n(z)] P[E^n(w)]`.

We therefore take the measurable-up-to-null-sets *skipped-scales slice* event
`E^{m-1}_3 ∩ E^n_{m+3}` (at both points) as the replacement of `Ē^{n,m}`; it is a.s. an event of
`σ(h|_{annuli})`, is unchanged (a.s.) by the Cameron-Martin shifts of Lemma 5.13 (`Locality.lean`), and carries the
estimate of Lemma 5.12 for *all* `m ≥ 1` (for the finitely many `m` below the threshold of Lemma 4.10 the constant is
chosen by the fixed-`m` argument `lemma_4_10_fixed`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- the skipped-scales slice event at `z`: `E^{m-1}_3(z) ∩ E^n_{m+3}(z)` -/
def sliceEv (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) (m n : ℕ)
    (z : ℂ) : Set DistC :=
  Enm p μ c7 (m - 1) 3 z ∩ Enm p μ c7 n (m + 3) z

/-- the replacement event for `Ē^{n,m}(z,w)` (Lemma 5.12) -/
def sliceEv2 (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) (m n : ℕ)
    (z w : ℂ) : Set DistC :=
  sliceEv p μ c7 m n z ∩ sliceEv p μ c7 m n w

theorem ofReal_const_eq'' (L : ℝ) (hL : 0 ≤ L) :
    ENNReal.ofReal L ^ 2 * (4 * ENNReal.ofReal L) ^ 2 = ENNReal.ofReal (L ^ 2 * (4 * L) ^ 2) :=
  ofReal_const_eq' L hL

/-- **Lemma 4.10 for a fixed `m`** (finitely many exceptional scales): the slice probability is at most
`C_m P[E^n(z)] P[E^n(w)]` with `C_m` independent of `n`, `P`, `h`, `z`, `w`. -/
theorem lemma_4_10_fixed (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) {L : ℝ} (hL1 : 1 ≤ L)
    (hP : Prop48Lower p L) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P)
      (_hM : Meas410 p (P.map h) (Trace.c7can p.A L) P h)
      (_hHH : HoutHinMarkovAll p (P.map h) (Trace.c7can p.A L) P h) (z w : ℂ) (_hz : ‖z‖ < 1 / 3)
      (_hw : ‖w‖ < 1 / 3) (_hd1 : epsJ (m + 1) ≤ ‖z - w‖) (_hd2 : ‖z - w‖ ≤ epsJ m),
      P ((h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 z ∩
            h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 w) ∩
          (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) z ∩
            h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) w)) ≤
        ENNReal.ofReal C * (P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) *
          P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n w)) := by
  have hL : 0 < L := lt_of_lt_of_le one_pos hL1
  obtain ⟨c4, hc4, hc4P⟩ := exists_En_lower_const p hD hL hP (m + 4)
  refine ⟨L ^ 2 * (4 * L) ^ 2 / (c4 * c4), by positivity,
    fun n Ω _ P _ h hh hM hHH z w hz hw hd1 hd2 => ?_⟩
  set c7 := Trace.c7can p.A L with hc7
  set μ := P.map h with hμ
  have hx := lemma_4_13_core p hD hh μ L hL1 hM hz hw (m := m) (n := n) hd1 (fun _ => hd2)
  set X := P ((h ⁻¹' Enm p μ c7 (m - 1) 3 z ∩ h ⁻¹' Enm p μ c7 (m - 1) 3 w) ∩
          (h ⁻¹' Enm p μ c7 n (m + 3) z ∩ h ⁻¹' Enm p μ c7 n (m + 3) w)) with hX
  set Nz := P (h ⁻¹' En p μ c7 n z)
  set Nw := P (h ⁻¹' En p μ c7 n w)
  set a := P (h ⁻¹' Enm p μ c7 n (m + 5) z)
  set b := P (h ⁻¹' Enm p μ c7 n (m + 5) w)
  set E4z := P (h ⁻¹' En p μ c7 (m + 4) z)
  set E4w := P (h ⁻¹' En p μ c7 (m + 4) w)
  have hS : P (h ⁻¹' Enm p μ c7 (m - 1) 3 z ∩ h ⁻¹' Enm p μ c7 (m - 1) 3 w) ≤ 1 := prob_le_one
  have hX1 : X ≤ ENNReal.ofReal L ^ 2 * (a * b) := by
    refine hx.trans ?_
    calc _ ≤ ENNReal.ofReal L ^ 2 * (a * b) * 1 := mul_le_mul' le_rfl hS
      _ = _ := mul_one _
  have r1 : a * E4z ≤ 4 * ENNReal.ofReal L * Nz :=
    enm_succ_mul_le p hD hh μ hL1 hM hz (k := m + 4) (n := n) (fun hkn => hHH z hz (m + 4) n hkn)
  have r1w : b * E4w ≤ 4 * ENNReal.ofReal L * Nw :=
    enm_succ_mul_le p hD hh μ hL1 hM hw (k := m + 4) (n := n) (fun hkn => hHH w hw (m + 4) n hkn)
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
      _ ≤ (ENNReal.ofReal L ^ 2 * (a * b)) * (E4z * E4w) := mul_le_mul' hX1 le_rfl
      _ = ENNReal.ofReal L ^ 2 * ((a * E4z) * (b * E4w)) := by ring
      _ ≤ ENNReal.ofReal L ^ 2 * ((4 * ENNReal.ofReal L * Nz) * (4 * ENNReal.ofReal L * Nw)) :=
          mul_le_mul' le_rfl (mul_le_mul' r1 r1w)
      _ = ENNReal.ofReal L ^ 2 * (4 * ENNReal.ofReal L) ^ 2 * (Nz * Nw) := by ring
      _ = _ := by rw [ofReal_const_eq'' L hL.le]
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

/-- **Lemma 5.12** (measurable replacement of `Ē^{n,m}`): for every `ζ' > 0` there is `C > 0` such that for all
`m, n`, all normalized whole-plane GFFs, and `z, w ∈ B_{1/3}(0)` with `ε_{m+1} ≤ |z - w| ≤ ε_m`,
`P[slice(z) ∩ slice(w)] ≤ C ε_m^{-(α²/2+ζ')} P[E^n(z)] P[E^n(w)]`. -/
theorem lemma_5_12 (p : EvPar) (hD : IsStrongLQGMetric p.γ p.D) {L : ℝ} (hL1 : 1 ≤ L)
    (hP : Prop48Lower p L) {ζ' : ℝ} (hζ' : 0 < ζ') :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistC) (_hh : IsNormalizedWPGFF h P) (z w : ℂ) (_hz : ‖z‖ < 1 / 3)
      (_hw : ‖w‖ < 1 / 3) (_hd1 : epsJ (m + 1) ≤ ‖z - w‖) (_hd2 : ‖z - w‖ ≤ epsJ m),
      P ((h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 z ∩
            h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) (m - 1) 3 w) ∩
          (h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) z ∩
            h ⁻¹' Enm p (P.map h) (Trace.c7can p.A L) n (m + 3) w)) ≤
        ENNReal.ofReal (C * epsJ m ^ (-(p.α ^ 2 / 2 + ζ'))) *
          (P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n z) *
            P (h ⁻¹' En p (P.map h) (Trace.c7can p.A L) n w)) := by
  obtain ⟨M, hM⟩ := lemma_4_10 p hD hL1 hP hζ'
  have hfix := fun m => lemma_4_10_fixed p hD hL1 hP m
  choose C hC0 hC using hfix
  refine ⟨1 + ∑ m ∈ Finset.range M, C m, by
    have : 0 ≤ ∑ m ∈ Finset.range M, C m := Finset.sum_nonneg fun m _ => (hC0 m).le
    linarith, fun m n Ω _ P _ h hh z w hz hw hd1 hd2 => ?_⟩
  have hs : 0 ≤ p.α ^ 2 / 2 + ζ' := by positivity
  have hone : 1 ≤ epsJ m ^ (-(p.α ^ 2 / 2 + ζ')) := by
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (epsJ_pos m) ?_ (by linarith)
    have := epsJ_le_third m; linarith
  have hmeas := meas410 hD hh (P.map h) L
  have hHH := houtHinMarkovAll hD hh L
  by_cases hmM : M ≤ m
  · refine (hM m hmM n P h hh hmeas hHH z w hz hw hd1 hd2).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have : 0 ≤ ∑ m ∈ Finset.range M, C m := Finset.sum_nonneg fun m _ => (hC0 m).le
    nlinarith [Real.rpow_pos_of_pos (epsJ_pos m) (-(p.α ^ 2 / 2 + ζ'))]
  · have hmM' : m < M := lt_of_not_ge hmM
    refine (hC m n P h hh hmeas hHH z w hz hw hd1 hd2).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h1 : C m ≤ ∑ m ∈ Finset.range M, C m :=
      Finset.single_le_sum (f := C) (fun m _ => (hC0 m).le) (Finset.mem_range.2 hmM')
    nlinarith [Real.rpow_pos_of_pos (epsJ_pos m) (-(p.α ^ 2 / 2 + ζ')), hC0 m]

end LQGBallBdyDim
