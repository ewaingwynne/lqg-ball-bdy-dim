import LQGBallBdyDim.Internal.Sec6.Sec64.Defs

/-!
# §6.4: the deterministic inclusion (6.35), conditions other than 6 and 10

Gwynne, arXiv:1909.08588, §6.4.6 (`source/paper.txt` L3705-L3733).  On `Ẽ_{z,j}(A) = E^3 ∩ E^{in} ∩ E^{out} ∩ E^∘`
(without `E^†`, which is needed only for condition 6, see `Sec64/InclusionCond6.lean`) the field lies in
`H^{out}_{z,j-1}(A) ∩ H^{in}_{z,j-1}(A)` and in conditions 1, 2, 3, 4, 5, 7, 8, 9 of `E_{z,j}(A')` for every `p'`
with the same `(γ, D, α)`, `A' ≥ inclA2 A α` and `K' ≥ inclA2 A α`, where
`inclA2 A α = A + (3A + |α| log 6) / (log 19)^{3/4}` (`log 19 ≤ T_j` for `j ≥ 1`, S2-F1).

* `incl_cond1`: the constant of condition 1 (the paper's `3A` after absorbing `α log 6`);
* `incl_cond2`: condition 2, the three radial ranges `[ε_j, 6ε_j]`, `[6ε_j, ε_{j-1}/3]` (S2-T8 centering of `E^∘`
  at `α log(ε_{j-1}/r)` is as printed), with the constant `inclA2`;
* condition 7 is the item a of `E^{out}` verbatim (same parameter `c7`, S2-P1);
* conditions 3, 4, 5, 8, 9 and `H^{out} ∩ H^{in}` are read off from the items.
Suprema over radii are over rational radii (`ratRadii`), as in the definitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

/-- the constant `A + (3A + |α| log 6)/(log 19)^{3/4}` of the inclusion (conditions 1 and 2) -/
def inclA2 (A α : ℝ) : ℝ := A + (3 * A + |α| * Real.log 6) / Real.log 19 ^ ((3 : ℝ) / 4)

theorem logGap_rpow_ge {j : ℕ} (hj : 1 ≤ j) : Real.log 19 ^ ((3 : ℝ) / 4) ≤ logGap j ^ ((3 : ℝ) / 4) :=
  Real.rpow_le_rpow (Real.log_nonneg (by norm_num)) (logGap_ge j hj) (by norm_num)

theorem logGap_rpow_pos {j : ℕ} (hj : 1 ≤ j) : 0 < logGap j ^ ((3 : ℝ) / 4) :=
  Real.rpow_pos_of_pos (logGap_pos j hj) _

theorem log19_rpow_pos : 0 < Real.log 19 ^ ((3 : ℝ) / 4) :=
  Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _

theorem absorb_const {A c τ x : ℝ} (hτ : 0 < τ) (hx : τ ≤ x) (hc : 0 ≤ c) :
    A * x + c ≤ (A + c / τ) * x := by
  have : c ≤ c / τ * x := by
    calc c = c / τ * τ := by field_simp
      _ ≤ c / τ * x := mul_le_mul_of_nonneg_left hx (div_nonneg hc hτ.le)
  nlinarith

theorem inclA2_ge (A α : ℝ) (hA : 0 ≤ A) : A ≤ inclA2 A α := by
  unfold inclA2
  have : 0 ≤ (3 * A + |α| * Real.log 6) / Real.log 19 ^ ((3 : ℝ) / 4) :=
    div_nonneg (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6); positivity) log19_rpow_pos.le
  linarith

theorem exists_rat_epsJ (j : ℕ) : ∃ q : ℚ, (q : ℝ) = epsJ j := by
  cases j with
  | zero => exact ⟨1 / 3, by norm_num [epsJ]⟩
  | succ j => exact ⟨1 / (100 * ((j + 19).factorial : ℚ)), by rw [epsJ_succ]; push_cast; rfl⟩

theorem mem_ratRadii_of_rat {a b : ℝ} {q : ℚ} (h1 : a ≤ q) (h2 : (q : ℝ) ≤ b) :
    (q : ℝ) ∈ ratRadii a b := ⟨h1, h2, q, rfl⟩

theorem rat_six_epsJ (j : ℕ) : ∃ q : ℚ, (q : ℝ) = 6 * epsJ j := by
  obtain ⟨q, hq⟩ := exists_rat_epsJ j
  exact ⟨6 * q, by push_cast; rw [hq]⟩

theorem rat_epsJ_third (j : ℕ) : ∃ q : ℚ, (q : ℝ) = epsJ (j - 1) / 3 := by
  obtain ⟨q, hq⟩ := exists_rat_epsJ (j - 1)
  exact ⟨q / 3, by push_cast; rw [hq]⟩

variable {p p' : EvPar} {μ : Measure DistC} {c7 : Set (DistOn (ballO 0 (1 / 3)))}

theorem six_epsJ_lt_third {j : ℕ} (hj : 1 ≤ j) : 6 * epsJ j < epsJ (j - 1) / 3 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simpa using six_epsJ_lt i

theorem epsJ_lt_six {j : ℕ} : epsJ j < 6 * epsJ j := by
  have := epsJ_pos j; linarith

theorem log_epsJ_ratio {j : ℕ} (hj : 1 ≤ j) :
    Real.log (epsJ (j - 1) / (6 * epsJ j)) = logGap j - Real.log 6 := by
  have h1 := epsJ_pos j
  have h2 := epsJ_pos (j - 1)
  unfold logGap
  rw [show epsJ (j - 1) / (6 * epsJ j) = (epsJ (j - 1) / epsJ j) / 6 by field_simp,
    Real.log_div (by positivity) (by norm_num)]

/-- the three consequences of `E^{in}_b`, `E^∘`, `E^{out}_b` at the radius `6ε_j` -/
theorem chain_facts {z : ℂ} {j : ℕ} (hj : 1 ≤ j) {f : DistC} (hin : f ∈ EinB p z j)
    (hcirc : f ∈ Ecirc p z j) (hout : f ∈ EoutB p z j) :
    |circleAvg f (6 * epsJ j) z - circleAvg f (epsJ j) z| ≤ p.A ∧
    |circleAvg f (6 * epsJ j) z - circleAvg f (epsJ (j - 1) / 3) z -
      p.α * (logGap j - Real.log 6)| ≤ p.A * logGap j ^ ((3 : ℝ) / 4) ∧
    |circleAvg f (epsJ (j - 1) / 3) z - circleAvg f (epsJ (j - 1)) z| ≤ p.A := by
  obtain ⟨q6, hq6⟩ := rat_six_epsJ j
  have hlt := six_epsJ_lt_third hj
  have hmem1 : (6 * epsJ j) ∈ ratRadii (epsJ j) (6 * epsJ j) :=
    ⟨epsJ_lt_six.le, le_rfl, q6, hq6⟩
  have hmem2 : (6 * epsJ j) ∈ ratRadii (6 * epsJ j) (epsJ (j - 1) / 3) :=
    ⟨le_rfl, hlt.le, q6, hq6⟩
  refine ⟨hin _ hmem1, ?_, hout⟩
  have := hcirc _ hmem2
  rw [log_epsJ_ratio hj] at this
  exact this


theorem abs_sub_four (a b c d : ℝ) : |a + b + c - d| ≤ |a| + |b| + |c| + |d| :=
  (abs_sub _ _).trans (add_le_add_left (abs_add_three a b c) _ |>.trans_eq (by ring))

theorem incl_cond1 {z : ℂ} {j : ℕ} (hj : 1 ≤ j) (hα : p'.α = p.α) (hA : 0 ≤ p.A)
    (hA' : inclA2 p.A p.α ≤ p'.A) {f : DistC} (hin : f ∈ EinB p z j) (hcirc : f ∈ Ecirc p z j)
    (hout : f ∈ EoutB p z j) : f ∈ cond1 p' z j := by
  obtain ⟨F1, F2, F3⟩ := chain_facts hj hin hcirc hout
  show |circleAvg f (epsJ j) z - circleAvg f (epsJ (j - 1)) z - p'.α * logGap j| ≤
    p'.A * logGap j ^ ((3 : ℝ) / 4)
  rw [hα]
  set T := logGap j with hT
  set x := T ^ ((3 : ℝ) / 4) with hx
  have hτ := log19_rpow_pos
  have hxτ := logGap_rpow_ge hj
  have hc : 0 ≤ 2 * p.A + |p.α| * Real.log 6 :=
    add_nonneg (by linarith) (mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num)))
  have hlog6 : |p.α * Real.log 6| = |p.α| * Real.log 6 := by
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6))]
  have key : |circleAvg f (epsJ j) z - circleAvg f (epsJ (j - 1)) z - p.α * T| ≤
      p.A * x + (2 * p.A + |p.α| * Real.log 6) := by
    have e : circleAvg f (epsJ j) z - circleAvg f (epsJ (j - 1)) z - p.α * T =
        -(circleAvg f (6 * epsJ j) z - circleAvg f (epsJ j) z) +
        (circleAvg f (6 * epsJ j) z - circleAvg f (epsJ (j - 1) / 3) z - p.α * (T - Real.log 6)) +
        (circleAvg f (epsJ (j - 1) / 3) z - circleAvg f (epsJ (j - 1)) z) - p.α * Real.log 6 := by ring
    rw [e]
    calc _ ≤ |-(circleAvg f (6 * epsJ j) z - circleAvg f (epsJ j) z)| +
          |circleAvg f (6 * epsJ j) z - circleAvg f (epsJ (j - 1) / 3) z - p.α * (T - Real.log 6)| +
          |circleAvg f (epsJ (j - 1) / 3) z - circleAvg f (epsJ (j - 1)) z| + |p.α * Real.log 6| :=
          abs_sub_four _ _ _ _
      _ ≤ _ := by rw [abs_neg, hlog6]; linarith
  refine key.trans ?_
  have h1 := absorb_const (A := p.A) hτ hxτ (by linarith : 0 ≤ 2 * p.A + |p.α| * Real.log 6)
  have h2 : (p.A + (2 * p.A + |p.α| * Real.log 6) / Real.log 19 ^ ((3 : ℝ) / 4)) * x ≤ p'.A * x := by
    refine mul_le_mul_of_nonneg_right ?_ (le_trans hτ.le hxτ)
    refine le_trans ?_ hA'
    unfold inclA2
    have := div_le_div_of_nonneg_right (by nlinarith [abs_nonneg p.α, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6)] :
      2 * p.A + |p.α| * Real.log 6 ≤ 3 * p.A + |p.α| * Real.log 6) hτ.le
    linarith
  linarith


theorem abs_log_div_le {e r b : ℝ} (he : 0 < e) (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ 6 * r) :
    |Real.log (e / r) - Real.log (e / b)| ≤ Real.log 6 := by
  have h1 : Real.log (e / r) - Real.log (e / b) = Real.log b - Real.log r := by
    rw [Real.log_div he.ne' hr.ne', Real.log_div he.ne' (by linarith : b ≠ 0)]; ring
  have hb0 : 0 < b := lt_of_lt_of_le hr hrb
  have h2 : Real.log b ≤ Real.log (6 * r) := Real.log_le_log hb0 hb
  have h3 : Real.log (6 * r) = Real.log 6 + Real.log r := Real.log_mul (by norm_num) hr.ne'
  have h4 : Real.log r ≤ Real.log b := Real.log_le_log hr hrb
  rw [h1, abs_le]
  constructor <;> linarith

theorem incl_cond2 {z : ℂ} {j : ℕ} (hj : 1 ≤ j) (hα : p'.α = p.α) (hA : 0 ≤ p.A)
    (hA' : inclA2 p.A p.α ≤ p'.kA j) {f : DistC} (hin : f ∈ EinB p z j) (hcirc : f ∈ Ecirc p z j)
    (hout : f ∈ EoutB p z j) : f ∈ cond2 p' z j := by
  obtain ⟨F1, F2, F3⟩ := chain_facts hj hin hcirc hout
  intro r hr
  rw [hα]
  set T := logGap j with hT
  set x := T ^ ((3 : ℝ) / 4) with hx
  have hτ := log19_rpow_pos
  have hxτ : Real.log 19 ^ ((3 : ℝ) / 4) ≤ x := logGap_rpow_ge hj
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hεj := epsJ_pos j
  have hr0 : 0 < r := lt_of_lt_of_le hεj hr.1
  -- the bound with the final constant
  suffices key : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 3 * p.A + |p.α| * Real.log 6 ∧
      |circleAvg f r z - circleAvg f (epsJ (j - 1)) z - p.α * Real.log (epsJ (j - 1) / r)| ≤
        p.A * x + c by
    obtain ⟨c, hc0, hc, hb⟩ := key
    refine hb.trans ?_
    have h1 := absorb_const (A := p.A) hτ hxτ hc0
    have h2 : (p.A + c / Real.log 19 ^ ((3 : ℝ) / 4)) * x ≤ p'.kA j * x := by
      refine mul_le_mul_of_nonneg_right ?_ (le_trans hτ.le hxτ)
      refine le_trans ?_ hA'
      unfold inclA2
      have := div_le_div_of_nonneg_right hc hτ.le
      linarith
    linarith
  rcases le_or_gt (6 * epsJ j) r with h6 | h6
  · refine ⟨p.A, hA, by nlinarith [abs_nonneg p.α, mul_nonneg (abs_nonneg p.α) hlog6], ?_⟩
    have hmem : r ∈ ratRadii (6 * epsJ j) (epsJ (j - 1) / 3) := ⟨h6, hr.2.1, hr.2.2⟩
    have := hcirc r hmem
    have e : circleAvg f r z - circleAvg f (epsJ (j - 1)) z - p.α * Real.log (epsJ (j - 1) / r) =
        (circleAvg f r z - circleAvg f (epsJ (j - 1) / 3) z - p.α * Real.log (epsJ (j - 1) / r)) +
        (circleAvg f (epsJ (j - 1) / 3) z - circleAvg f (epsJ (j - 1)) z) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  · refine ⟨3 * p.A + |p.α| * Real.log 6, by positivity, le_rfl, ?_⟩
    have hmemr : r ∈ ratRadii (epsJ j) (6 * epsJ j) := ⟨hr.1, h6.le, hr.2.2⟩
    have hrr := hin r hmemr
    have hlog := abs_log_div_le (e := epsJ (j - 1)) (r := r) (b := 6 * epsJ j) (by
      have := epsJ_pos (j - 1); exact this) hr0 h6.le (by
        have := hr.1; linarith)
    have e : circleAvg f r z - circleAvg f (epsJ (j - 1)) z - p.α * Real.log (epsJ (j - 1) / r) =
        (circleAvg f r z - circleAvg f (epsJ j) z) -
        (circleAvg f (6 * epsJ j) z - circleAvg f (epsJ j) z) +
        (circleAvg f (6 * epsJ j) z - circleAvg f (epsJ (j - 1) / 3) z -
          p.α * (T - Real.log 6)) +
        (circleAvg f (epsJ (j - 1) / 3) z - circleAvg f (epsJ (j - 1)) z) -
        p.α * (Real.log (epsJ (j - 1) / r) - Real.log (epsJ (j - 1) / (6 * epsJ j))) := by
      rw [← log_epsJ_ratio hj]; ring
    rw [e]
    have hαl : |p.α * (Real.log (epsJ (j - 1) / r) - Real.log (epsJ (j - 1) / (6 * epsJ j)))| ≤
        |p.α| * Real.log 6 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    have habs := abs_sub_four (circleAvg f r z - circleAvg f (epsJ j) z -
        (circleAvg f (6 * epsJ j) z - circleAvg f (epsJ j) z))
      (circleAvg f (6 * epsJ j) z - circleAvg f (epsJ (j - 1) / 3) z - p.α * (T - Real.log 6))
      (circleAvg f (epsJ (j - 1) / 3) z - circleAvg f (epsJ (j - 1)) z)
      (p.α * (Real.log (epsJ (j - 1) / r) - Real.log (epsJ (j - 1) / (6 * epsJ j))))
    have hd := abs_sub (circleAvg f r z - circleAvg f (epsJ j) z) (circleAvg f (6 * epsJ j) z - circleAvg f (epsJ j) z)
    linarith


theorem inclA2_le_kA {A α : ℝ} {j : ℕ} (hA : inclA2 A α ≤ p'.A) (hK : inclA2 A α ≤ p'.K) :
    inclA2 A α ≤ p'.kA j := by
  unfold EvPar.kA; split_ifs <;> assumption

theorem cond4_mono (hγ : p'.γ = p.γ) (hD : p'.D = p.D) (hA0 : 0 < p.A) (hA : p.A ≤ p'.A) {z : ℂ}
    {j : ℕ} {f : DistC} (h : f ∈ cond4 p z j) : f ∈ cond4 p' z j := by
  show ENNReal.ofReal (p'.A⁻¹ * epsJ j ^ (xiGamma p'.γ * Q p'.γ) *
      Real.exp (xiGamma p'.γ * circleAvg f (epsJ j) z)) ≤
    Blueprint.setDist (p'.D f) (sphere z (2 * epsJ j)) (sphere z (3 * epsJ j))
  rw [hγ, hD]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have h1 : p'.A⁻¹ ≤ p.A⁻¹ := inv_anti₀ hA0 hA
  have h2 : 0 < epsJ j ^ (xiGamma p.γ * Q p.γ) * Real.exp (xiGamma p.γ * circleAvg f (epsJ j) z) :=
    mul_pos (Real.rpow_pos_of_pos (epsJ_pos j) _) (Real.exp_pos _)
  nlinarith

theorem cond8_mono (hA : p.A ≤ p'.A) {z : ℂ} {j : ℕ} {f : DistC} (h : f ∈ cond8 p z j) :
    f ∈ cond8 p' z j := fun u hu => (h u hu).trans hA

theorem cond9_mono (hA : p.A ≤ p'.A) {z : ℂ} {j : ℕ} {f : DistC} (h1 : f ∈ cond9Out p z j)
    (h2 : f ∈ cond9In p z j) : f ∈ cond9 p' z j :=
  ⟨fun u hu => (h1 u hu).trans hA, fun u hu => (h2 u hu).trans hA⟩

theorem cond3_congr (hD : p'.D = p.D) {z : ℂ} {j : ℕ} {f : DistC} (h : f ∈ cond3 p z j) :
    f ∈ cond3 p' z j := by
  show Blueprint.internalDiam (p'.D f) _ _ ≤ _ * Blueprint.setDist (p'.D f) _ _
  rw [hD]; exact h

/-- **The deterministic inclusion (6.35), conditions 1-5, 7-9 and `H^{out} ∩ H^{in}`** (everything except
conditions 6 and 10): on `E^3 ∩ E^{in}(A) ∩ E^{out}(A) ∩ E^∘(A)` (same `c7`).  `p'` is any parameter with the
same `(γ, D, α)` and `A', K' ≥ inclA2 A α`. -/
theorem incl_noCond6 {z : ℂ} {j : ℕ} (hj : 1 ≤ j) (hγ : p'.γ = p.γ) (hD : p'.D = p.D)
    (hα : p'.α = p.α) (hA0 : 0 < p.A) (hAA : inclA2 p.A p.α ≤ p'.A) (hKK : inclA2 p.A p.α ≤ p'.K)
    {f : DistC} (h3 : f ∈ cond3 p z j) (hin : f ∈ Ein p μ z j) (hout : f ∈ Eout p μ c7 z j)
    (hcirc : f ∈ Ecirc p z j) :
    f ∈ cond1 p' z j ∧ f ∈ cond2 p' z j ∧ f ∈ cond3 p' z j ∧ f ∈ cond4 p' z j ∧ f ∈ cond5 p' z j ∧
      f ∈ cond7Ev c7 z j ∧ f ∈ cond8 p' z j ∧ f ∈ cond9 p' z j ∧
      f ∈ Hout p z (j - 1) ∧ f ∈ Hin p z (j - 1) := by
  have hAle : p.A ≤ p'.A := (inclA2_ge p.A p.α hA0.le).trans hAA
  have hkA : inclA2 p.A p.α ≤ p'.kA j := inclA2_le_kA hAA hKK
  have hAkA : p.A ≤ p'.kA j := (inclA2_ge p.A p.α hA0.le).trans hkA
  have e5 : f ∈ cond5 p.withK z j := hin.1.1.1.1.2
  refine ⟨incl_cond1 hj hα hA0.le hAA hin.1.1.2 hcirc hout.1.1.1.2,
    incl_cond2 hj hα hA0.le hkA hin.1.1.2 hcirc hout.1.1.1.2, cond3_congr hD h3,
    cond4_mono hγ hD hA0 hAle hin.1.1.1.1.1, ?_, hout.1.1.1.1, cond8_mono hAle hin.1.1.1.2,
    cond9_mono hAle hin.1.2 hout.1.1.2, hout.2.1, hout.2.2⟩
  show |GM.dirInner f (phiZJ z j)| ≤ p'.kA j
  have := e5
  simp only [cond5, mem_ofPred_eq, EvPar.withK_kA] at this
  exact this.trans hAkA

end LQGBallBdyDim
