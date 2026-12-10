import LQGBallBdyDim.Internal.Sec4.ScalesAsymp
import LQGBallBdyDim.Internal.Sec4.Events

/-!
# §4.3: Lemma 4.14 (circle averages are `α`-thick on `E^n(z)`)

Gwynne, arXiv:1909.08588, Lemma 4.14 (`source/paper.txt` L2035-L2100).  Pointwise (deterministic) statements
about a field `f : DistC` in the event `En p μ c7 n z` (no probability).

* `chi414 A α j = (A + |α| log 3 + A Σ_{k≤j} T_k^{3/4}) / log ε_j⁻¹` is the function `χ` of (4.38), with the
  correction `|α| log 3` of audit S2-P2 (the printed `χ` omits it); `chi414_pos`, `tendsto_chi414`.
* `lemma_4_14_scales` : (4.38), for `j ∈ [0, n]`.
* `chiTilde A α K` is the function `χ̃_K` of (4.39), `chiTilde_pos`, `tendsto_chiTilde`;
  `lemma_4_14_radii` : (4.39), for `r ∈ [ε_n, ε_0]`.

Regularity conventions (audit design note `review/plans/S1-events-design.md`, §2):
* The event `Ez0` of S1 does not contain the printed condition 1 of `E_{z,0}` (`|h_{ε_0}(z)| ≤ A`, paper.txt
  L1594).  It is therefore an explicit hypothesis `h0` of both statements (it is `Ez0`'s missing conjunct).
* The suprema over radii in the events are over rational radii (`ratRadii`).  (4.39) asserts a bound for all
  real radii in `[ε_n, ε_0]`, which therefore needs the radial continuity of `r ↦ f_r(z)` there
  (hypothesis `hcont`, true almost surely: continuous circle averages version, `DFGPS.IsCircleAvgVersion`).
  (4.38) involves only the scale radii and needs no regularity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

variable {p : EvPar} {μ : Measure DistC} {c7 : Set (DistOn (ballO 0 (1 / 3)))}

/-! ### Extracting the conditions from `En` -/

section Extract

theorem mem_Ezj_of_En {n : ℕ} {z : ℂ} {f : DistC} (hf : f ∈ En p μ c7 n z) {j : ℕ} (h1 : 1 ≤ j)
    (hn : j ≤ n) : f ∈ Ezj p μ c7 z j :=
  (hf.2 j (Finset.mem_Icc.2 ⟨h1, hn⟩)).1.1

theorem mem_Hout_of_En {n : ℕ} {z : ℂ} {f : DistC} (hf : f ∈ En p μ c7 n z) {j : ℕ} (h1 : 1 ≤ j)
    (hn : j ≤ n) : f ∈ Hout p z (j - 1) :=
  (hf.2 j (Finset.mem_Icc.2 ⟨h1, hn⟩)).1.2

theorem mem_Hin_of_En {n : ℕ} {z : ℂ} {f : DistC} (hf : f ∈ En p μ c7 n z) {j : ℕ} (h1 : 1 ≤ j)
    (hn : j ≤ n) : f ∈ Hin p z (j - 1) :=
  (hf.2 j (Finset.mem_Icc.2 ⟨h1, hn⟩)).2

theorem Ezj_cond1 {z : ℂ} {f : DistC} {j : ℕ} (h : f ∈ Ezj p μ c7 z j) : f ∈ cond1 p z j :=
  h.1.1.1.1.1.1.1.1.1

theorem Ezj_cond2 {z : ℂ} {f : DistC} {j : ℕ} (h : f ∈ Ezj p μ c7 z j) : f ∈ cond2 p z j :=
  h.1.1.1.1.1.1.1.1.2

theorem Ezj_cond3 {z : ℂ} {f : DistC} {j : ℕ} (h : f ∈ Ezj p μ c7 z j) : f ∈ cond3 p z j :=
  h.1.1.1.1.1.1.1.2

theorem Ezj_cond4 {z : ℂ} {f : DistC} {j : ℕ} (h : f ∈ Ezj p μ c7 z j) : f ∈ cond4 p z j :=
  h.1.1.1.1.1.1.2

theorem Ezj_cond6 {z : ℂ} {f : DistC} {j : ℕ} (h : f ∈ Ezj p μ c7 z j) : f ∈ cond6 p z j :=
  h.1.1.1.1.2

theorem Ezj_cond9In {z : ℂ} {f : DistC} {j : ℕ} (h : f ∈ Ezj p μ c7 z j) : f ∈ cond9In p z j :=
  h.1.2.2

theorem Ezj_cond9Out {z : ℂ} {f : DistC} {j : ℕ} (h : f ∈ Ezj p μ c7 z j) : f ∈ cond9Out p z j :=
  h.1.2.1

theorem Ez0_cond9Out {z : ℂ} {f : DistC} (h : f ∈ Ez0 p μ z) : f ∈ cond9Out p z 0 :=
  h.1.2

end Extract

/-! ### The function `χ` and (4.38) -/

/-- `χ(j)` of (4.38) (with the `|α| log 3` correction of S2-P2) -/
def chi414 (A α : ℝ) (j : ℕ) : ℝ := (A + |α| * Real.log 3 + A * Ssum j) / Lscale j

theorem chi414_pos {A : ℝ} (hA : 0 < A) (α : ℝ) (j : ℕ) : 0 < chi414 A α j := by
  unfold chi414
  have := Ssum_nonneg j
  have : 0 ≤ |α| * Real.log 3 := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
  exact div_pos (by nlinarith) (Lscale_pos j)

theorem isLittleL_chi_num (A α : ℝ) : IsLittleL fun j => A + |α| * Real.log 3 + A * Ssum j :=
  ((isLittleL_const (A + |α| * Real.log 3)).add (isLittleL_Ssum.const_mul A))

/-- `χ(j) → 0` as `j → ∞` (`χ` depends only on `A` and `α`, not on `K`) -/
theorem tendsto_chi414 (A α : ℝ) : Tendsto (chi414 A α) atTop (𝓝 0) :=
  (isLittleL_chi_num A α).tendsto_div

/-- the three conditions at the scale endpoints give `|h_{ε_j}(z) - α L_j| ≤ A + |α| log 3 + A S_j` -/
theorem circleAvg_scale_bound {n : ℕ} {z : ℂ} {f : DistC} (hf : f ∈ En p μ c7 n z)
    (h0 : |circleAvg f (epsJ 0) z| ≤ p.A) :
    ∀ j ≤ n, |circleAvg f (epsJ j) z - p.α * Lscale j| ≤ p.A + |p.α| * Real.log 3 + p.A * Ssum j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [Lscale_zero, Ssum_zero]
    have : |p.α * Real.log 3| = |p.α| * Real.log 3 := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]
    calc |circleAvg f (epsJ 0) z - p.α * Real.log 3| ≤ |circleAvg f (epsJ 0) z| + |p.α * Real.log 3| :=
          abs_sub _ _
      _ ≤ _ := by rw [this]; linarith
  | succ j ih =>
    intro hj
    have h1 := Ezj_cond1 (mem_Ezj_of_En hf (by omega) hj)
    have hih := ih (by omega)
    simp only [cond1, mem_ofPred_eq, Nat.add_sub_cancel] at h1
    rw [Lscale_succ, Ssum_succ]
    have e : circleAvg f (epsJ (j + 1)) z - p.α * (Lscale j + logGap (j + 1)) =
        (circleAvg f (epsJ j) z - p.α * Lscale j) +
          (circleAvg f (epsJ (j + 1)) z - circleAvg f (epsJ j) z - p.α * logGap (j + 1)) := by ring
    rw [e]
    calc _ ≤ |circleAvg f (epsJ j) z - p.α * Lscale j| +
          |circleAvg f (epsJ (j + 1)) z - circleAvg f (epsJ j) z - p.α * logGap (j + 1)| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- **Lemma 4.14, (4.38)**: on `E^n(z)` (with `|h_{ε_0}(z)| ≤ A`, the condition 1 of `E_{z,0}`),
`(α - χ(j)) log ε_j⁻¹ ≤ h_{ε_j}(z) ≤ (α + χ(j)) log ε_j⁻¹` for all `j ∈ [0, n]`. -/
theorem lemma_4_14_scales {n : ℕ} {z : ℂ} {f : DistC} (hf : f ∈ En p μ c7 n z)
    (h0 : |circleAvg f (epsJ 0) z| ≤ p.A) :
    ∀ j ≤ n, (p.α - chi414 p.A p.α j) * Real.log (epsJ j)⁻¹ ≤ circleAvg f (epsJ j) z ∧
      circleAvg f (epsJ j) z ≤ (p.α + chi414 p.A p.α j) * Real.log (epsJ j)⁻¹ := by
  intro j hj
  have h := circleAvg_scale_bound hf h0 j hj
  have hL : Real.log (epsJ j)⁻¹ = Lscale j := by rw [Lscale, one_div]
  rw [hL]
  have hLp := Lscale_pos j
  have e : chi414 p.A p.α j * Lscale j = p.A + |p.α| * Real.log 3 + p.A * Ssum j := by
    unfold chi414; field_simp
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

/-! ### Rational radii versus all radii -/

theorem Icc_subset_closure_ratRadii {a b : ℝ} (hab : a < b) : Icc a b ⊆ closure (ratRadii a b) := by
  intro r hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases eq_or_lt_of_le hr.2 with hrb | hrb
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (b - ε) a < b from max_lt (by linarith) hab)
    refine ⟨q, ⟨(le_max_right _ _).trans hq1.le, hq2.le, q, rfl⟩, ?_⟩
    have := lt_of_le_of_lt (le_max_left _ _) hq1
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < min (r + ε) b from lt_min (by linarith) hrb)
    refine ⟨q, ⟨hr.1.trans hq1.le, hq2.le.trans (min_le_right _ _), q, rfl⟩, ?_⟩
    have := lt_of_lt_of_le hq2 (min_le_left _ _)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- a bound valid on the rational radii extends to all radii by continuity -/
theorem le_of_forall_ratRadii {g : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hg : ContinuousOn g (Icc a b))
    (h : ∀ r ∈ ratRadii a b, g r ≤ c) : ∀ r ∈ Icc a b, g r ≤ c := by
  have hT : IsClosed (Icc a b ∩ g ⁻¹' Iic c) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : ratRadii a b ⊆ Icc a b ∩ g ⁻¹' Iic c := fun r hr => ⟨⟨hr.1, hr.2.1⟩, h r hr⟩
  intro r hr
  exact (closure_minimal hsub hT (Icc_subset_closure_ratRadii hab hr)).2

/-! ### Regimes of (4.39) -/

section Radii

variable {n : ℕ} {z : ℂ} {f : DistC}

/-- the three regimes: for `r ∈ [ε_{i+1}, ε_i]` and `i + 1 ≤ n`,
`|h_r - h_{ε_i} - α log (ε_i / r)| ≤ |α| log 3 + 2A + (K or A) T_{i+1}^{3/4}`. -/
theorem circleAvg_regime (hf : f ∈ En p μ c7 n z) (hK : 0 ≤ p.K) (hA : 0 ≤ p.A)
    (hcont : ContinuousOn (fun r => circleAvg f r z) (Icc (epsJ n) (epsJ 0)))
    {i : ℕ} (hi : i + 1 ≤ n) {r : ℝ} (hr : r ∈ Icc (epsJ (i + 1)) (epsJ i)) :
    |circleAvg f r z - circleAvg f (epsJ i) z - p.α * Real.log (epsJ i / r)| ≤
      |p.α| * Real.log 3 + 2 * p.A + p.kA (i + 1) * logGap (i + 1) ^ ((3 : ℝ) / 4) := by
  have hEz := mem_Ezj_of_En hf (by omega : 1 ≤ i + 1) hi
  have hεn : epsJ n ≤ epsJ (i + 1) := epsJ_strictAnti.antitone hi
  have hε0 : epsJ i ≤ epsJ 0 := epsJ_strictAnti.antitone (Nat.zero_le i)
  have hsub : ∀ {a b : ℝ}, epsJ (i + 1) ≤ a → b ≤ epsJ i → Icc a b ⊆ Icc (epsJ n) (epsJ 0) :=
    fun ha hb => Icc_subset_Icc (hεn.trans ha) (hb.trans hε0)
  have hpos1 := epsJ_pos (i + 1)
  have hposi := epsJ_pos i
  have hgap1 := epsJ_succ_mul_le i
  have hl3 : 0 ≤ |p.α| * Real.log 3 := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
  have hkA : 0 ≤ p.kA (i + 1) * logGap (i + 1) ^ ((3 : ℝ) / 4) := by
    refine mul_nonneg ?_ (Real.rpow_nonneg (logGap_pos _ (by omega)).le _)
    unfold EvPar.kA; split_ifs <;> assumption
  -- circle part of `Hout p z i` and `Hin p z i`
  have hHout : ∀ r ∈ ratRadii (epsJ i / 3) (epsJ i / 2), |circleAvg f r z - circleAvg f (epsJ i) z| ≤ p.A := by
    have := (mem_Hout_of_En hf (by omega : 1 ≤ i + 1) hi).2
    simpa only [Nat.add_sub_cancel, mem_ofPred_eq] using this
  have hHin : ∀ r ∈ ratRadii (epsJ i / 2) (epsJ i), |circleAvg f r z - circleAvg f (epsJ i) z -
      (circleAvg f (epsJ i / 3) z - circleAvg f (epsJ i) z) * (Real.log (epsJ i / r) / Real.log 3)| ≤ p.A := by
    have := (mem_Hin_of_En hf (by omega : 1 ≤ i + 1) hi).2
    simpa only [Nat.add_sub_cancel, mem_ofPred_eq] using this
  have hC2 : ∀ r ∈ ratRadii (epsJ (i + 1)) (epsJ i / 3), |circleAvg f r z - circleAvg f (epsJ i) z -
      p.α * Real.log (epsJ i / r)| ≤ p.kA (i + 1) * logGap (i + 1) ^ ((3 : ℝ) / 4) := by
    have := Ezj_cond2 hEz
    simpa only [cond2, Nat.add_sub_cancel, mem_ofPred_eq] using this
  have hcontAvg : ∀ {a b : ℝ}, epsJ (i + 1) ≤ a → b ≤ epsJ i → ContinuousOn (fun r => circleAvg f r z) (Icc a b) :=
    fun ha hb => hcont.mono (hsub ha hb)
  -- (b): `[ε_i/3, ε_i/2]`
  have hb : ∀ r ∈ Icc (epsJ i / 3) (epsJ i / 2), |circleAvg f r z - circleAvg f (epsJ i) z| ≤ p.A := by
    refine le_of_forall_ratRadii (g := fun r => |circleAvg f r z - circleAvg f (epsJ i) z|)
      (by linarith) ?_ hHout
    exact continuous_abs.comp_continuousOn ((hcontAvg (by linarith) (by linarith)).sub continuousOn_const)
  have hl32 : ∀ r ∈ Icc (epsJ i / 3) (epsJ i), 0 ≤ Real.log (epsJ i / r) ∧
      Real.log (epsJ i / r) ≤ Real.log 3 := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by linarith) hr.1
    refine ⟨Real.log_nonneg ?_, Real.log_le_log (by positivity) ?_⟩
    · rw [le_div_iff₀ hr0]; linarith [hr.2]
    · rw [div_le_iff₀ hr0]; linarith [hr.1]
  have hfin : ∀ r ∈ Icc (epsJ i / 3) (epsJ i), |circleAvg f r z - circleAvg f (epsJ i) z| ≤ 2 * p.A := by
    intro r hr
    rcases le_or_gt r (epsJ i / 2) with h2 | h2
    · have := hb r ⟨hr.1, h2⟩; linarith [(abs_nonneg _ : 0 ≤ |circleAvg f r z - circleAvg f (epsJ i) z|)]
    · -- the inner regime `[ε_i/2, ε_i]`
      have hc : ∀ r ∈ Icc (epsJ i / 2) (epsJ i), |circleAvg f r z - circleAvg f (epsJ i) z -
          (circleAvg f (epsJ i / 3) z - circleAvg f (epsJ i) z) * (Real.log (epsJ i / r) / Real.log 3)| ≤ p.A := by
        refine le_of_forall_ratRadii (g := fun r => |circleAvg f r z - circleAvg f (epsJ i) z -
          (circleAvg f (epsJ i / 3) z - circleAvg f (epsJ i) z) * (Real.log (epsJ i / r) / Real.log 3)|)
          (by linarith) ?_ hHin
        refine continuous_abs.comp_continuousOn (((hcontAvg (by linarith) (by linarith)).sub continuousOn_const).sub
          (continuousOn_const.mul ?_))
        refine ContinuousOn.div_const (ContinuousOn.log (continuousOn_const.div continuousOn_id ?_) ?_) _
        · intro x hx; exact (by linarith [hx.1] : 0 < x).ne'
        · intro x hx; have : 0 < x := by linarith [hx.1]
          exact (div_pos hposi this).ne'
      have h1 := hc r ⟨h2.le, hr.2⟩
      have h3 := hb (epsJ i / 3) ⟨le_rfl, by linarith⟩
      have h4 := hl32 r hr
      have hl3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have h5 : Real.log (epsJ i / r) / Real.log 3 ≤ 1 := by
        rw [div_le_one hl3p]; exact h4.2
      have h6 : 0 ≤ Real.log (epsJ i / r) / Real.log 3 := div_nonneg h4.1 hl3p.le
      have h7 : |(circleAvg f (epsJ i / 3) z - circleAvg f (epsJ i) z) * (Real.log (epsJ i / r) / Real.log 3)| ≤ p.A := by
        rw [abs_mul, abs_of_nonneg h6]
        calc _ ≤ p.A * 1 := mul_le_mul h3 h5 h6 hA
          _ = p.A := mul_one _
      calc |circleAvg f r z - circleAvg f (epsJ i) z|
          = |(circleAvg f r z - circleAvg f (epsJ i) z -
            (circleAvg f (epsJ i / 3) z - circleAvg f (epsJ i) z) * (Real.log (epsJ i / r) / Real.log 3)) +
            (circleAvg f (epsJ i / 3) z - circleAvg f (epsJ i) z) * (Real.log (epsJ i / r) / Real.log 3)| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * p.A := by linarith
  -- combine
  rcases le_or_gt r (epsJ i / 3) with h3 | h3
  · -- regime (a)
    have hg : ContinuousOn (fun r => |circleAvg f r z - circleAvg f (epsJ i) z - p.α * Real.log (epsJ i / r)|)
        (Icc (epsJ (i + 1)) (epsJ i / 3)) := by
      refine continuous_abs.comp_continuousOn (((hcontAvg le_rfl (by linarith)).sub continuousOn_const).sub
        (continuousOn_const.mul ?_))
      refine ContinuousOn.log (continuousOn_const.div continuousOn_id ?_) ?_
      · intro x hx; exact (by linarith [hx.1] : 0 < x).ne'
      · intro x hx; have : 0 < x := by linarith [hx.1]
        exact (div_pos hposi this).ne'
    have := le_of_forall_ratRadii (g := fun r => |circleAvg f r z - circleAvg f (epsJ i) z -
      p.α * Real.log (epsJ i / r)|) (by linarith) hg hC2 r ⟨hr.1, h3⟩
    linarith
  · have h4 := hl32 r ⟨h3.le, hr.2⟩
    have h5 := hfin r ⟨h3.le, hr.2⟩
    have h6 : |p.α * Real.log (epsJ i / r)| ≤ |p.α| * Real.log 3 := by
      rw [abs_mul, abs_of_nonneg h4.1]
      exact mul_le_mul_of_nonneg_left h4.2 (abs_nonneg _)
    calc |circleAvg f r z - circleAvg f (epsJ i) z - p.α * Real.log (epsJ i / r)|
        ≤ |circleAvg f r z - circleAvg f (epsJ i) z| + |p.α * Real.log (epsJ i / r)| := abs_sub _ _
      _ ≤ _ := by linarith

end Radii

/-! ### The function `χ̃_K` -/

/-- the index `i` with `r ∈ [ε_{i+1}, ε_i]` (the least `i` with `ε_{i+1} ≤ r`) -/
def jIdx (r : ℝ) : ℕ := by
  classical
  exact if h : ∃ i, epsJ (i + 1) ≤ r then Nat.find h else 0

theorem jIdx_spec {r : ℝ} (hr : 0 < r) : epsJ (jIdx r + 1) ≤ r := by
  classical
  have h : ∃ i, epsJ (i + 1) ≤ r := by
    obtain ⟨i, hi⟩ := exists_epsJ_le hr
    exact ⟨i, (epsJ_succ_lt i).le.trans hi⟩
  simp only [jIdx, h, dite_true]
  exact Nat.find_spec h

theorem jIdx_le_of_epsJ_le {r : ℝ} {m : ℕ} (hm : epsJ (m + 1) ≤ r) : jIdx r ≤ m := by
  classical
  have h : ∃ i, epsJ (i + 1) ≤ r := ⟨m, hm⟩
  simp only [jIdx, h, dite_true]
  exact Nat.find_min' h hm

theorem lt_epsJ_of_lt_jIdx {r : ℝ} {i : ℕ} (hi : i < jIdx r) : r < epsJ (i + 1) := by
  classical
  by_cases h : ∃ i, epsJ (i + 1) ≤ r
  · simp only [jIdx, h, dite_true] at hi
    exact not_le.1 (Nat.find_min h hi)
  · simp only [jIdx, h, dite_false] at hi
    omega

theorem le_epsJ_jIdx {r : ℝ} (hr : r ≤ epsJ 0) : r ≤ epsJ (jIdx r) := by
  rcases Nat.eq_zero_or_pos (jIdx r) with h | h
  · rw [h]; exact hr
  · have := lt_epsJ_of_lt_jIdx (r := r) (i := jIdx r - 1) (by omega)
    rw [Nat.sub_add_cancel h] at this
    exact this.le

theorem tendsto_jIdx : Tendsto jIdx (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [Ioo_mem_nhdsGT (epsJ_pos M)] with r hr
  by_contra hlt
  push Not at hlt
  have h2 := jIdx_spec hr.1
  have h3 : epsJ M ≤ epsJ (jIdx r + 1) := epsJ_strictAnti.antitone (by omega)
  linarith [hr.2]

/-- `ẽ_K(i) = χ(i) + (|α| log 3 + 2A + (K or A) T_{i+1}^{3/4}) / L_i`: the bound of (4.39) on `[ε_{i+1}, ε_i]` -/
def eTilde (A α K : ℝ) (i : ℕ) : ℝ :=
  chi414 A α i + (|α| * Real.log 3 + 2 * A + (if i = 0 then K else A) * logGap (i + 1) ^ ((3 : ℝ) / 4)) /
    Lscale i

/-- the function `χ̃_K` of (4.39) -/
def chiTilde (A α K : ℝ) (r : ℝ) : ℝ := eTilde A α K (jIdx r)

theorem eTilde_pos {A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (α : ℝ) (i : ℕ) : 0 < eTilde A α K i := by
  unfold eTilde
  have h1 := chi414_pos hA α i
  have hl3 : 0 ≤ |α| * Real.log 3 := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
  have h2 : 0 ≤ (if i = 0 then K else A) * logGap (i + 1) ^ ((3 : ℝ) / 4) := by
    refine mul_nonneg ?_ (Real.rpow_nonneg (logGap_pos _ (by omega)).le _)
    split_ifs <;> linarith
  have : 0 ≤ (|α| * Real.log 3 + 2 * A + (if i = 0 then K else A) * logGap (i + 1) ^ ((3 : ℝ) / 4)) /
      Lscale i := div_nonneg (by linarith) (Lscale_pos i).le
  linarith

theorem chiTilde_pos {A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (α : ℝ) (r : ℝ) : 0 < chiTilde A α K r :=
  eTilde_pos hA hK α _

theorem tendsto_eTilde (A α K : ℝ) : Tendsto (eTilde A α K) atTop (𝓝 0) := by
  have h1 := tendsto_chi414 A α
  have hX : IsLittleL fun i : ℕ => |α| * Real.log 3 + 2 * A + (if i = 0 then K else A) *
      logGap (i + 1) ^ ((3 : ℝ) / 4) := by
    refine ((isLittleL_const (|α| * Real.log 3 + 2 * A)).add
      (isLittleL_logGap_rpow_succ.const_mul A)).of_abs_le ⟨1, fun i hi => ?_⟩
    have : i ≠ 0 := by omega
    simp [this]
  have h := h1.add hX.tendsto_div
  rw [add_zero] at h
  exact h

theorem tendsto_chiTilde (A α K : ℝ) : Tendsto (chiTilde A α K) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (tendsto_eTilde A α K).comp tendsto_jIdx

/-- **Lemma 4.14, (4.39)**: on `E^n(z)`, for all `r ∈ [ε_n, ε_0]`,
`(α - χ̃_K(r)) log r⁻¹ ≤ h_r(z) ≤ (α + χ̃_K(r)) log r⁻¹` (needs radial continuity of the circle average,
see the module docstring). -/
theorem lemma_4_14_radii {n : ℕ} {z : ℂ} {f : DistC} (hf : f ∈ En p μ c7 n z)
    (hA : 0 < p.A) (hK : 0 ≤ p.K) (h0 : |circleAvg f (epsJ 0) z| ≤ p.A)
    (hcont : ContinuousOn (fun r => circleAvg f r z) (Icc (epsJ n) (epsJ 0))) :
    ∀ r ∈ Icc (epsJ n) (epsJ 0),
      (p.α - chiTilde p.A p.α p.K r) * Real.log r⁻¹ ≤ circleAvg f r z ∧
      circleAvg f r z ≤ (p.α + chiTilde p.A p.α p.K r) * Real.log r⁻¹ := by
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le (epsJ_pos n) hr.1
  set i := jIdx r with hi
  have hεi : epsJ (i + 1) ≤ r := jIdx_spec hr0
  have hri : r ≤ epsJ i := le_epsJ_jIdx hr.2
  have hlogr : Real.log r⁻¹ = Lscale i + Real.log (epsJ i / r) := by
    rw [Lscale_eq, Real.log_inv, Real.log_div (epsJ_pos i).ne' hr0.ne']; ring
  have hlog_nn : 0 ≤ Real.log (epsJ i / r) :=
    Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)
  have hLi := Lscale_pos i
  have hεpos : 0 < eTilde p.A p.α p.K i := eTilde_pos hA hK p.α i
  -- the bound `|h_r - α log r⁻¹| ≤ ẽ(i) log r⁻¹`
  have key : |circleAvg f r z - p.α * Real.log r⁻¹| ≤ eTilde p.A p.α p.K i * Real.log r⁻¹ := by
    have hG : |circleAvg f (epsJ i) z - p.α * Lscale i| ≤ chi414 p.A p.α i * Lscale i := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · -- `n = 0`: then `i = 0`
        have hr' : r = epsJ 0 := le_antisymm hr.2 (by rw [hn] at hr; exact hr.1)
        have hi0 : i = 0 := by
          have := jIdx_le_of_epsJ_le (r := r) (m := 0) (by rw [hr']; exact (epsJ_succ_lt 0).le)
          omega
        have := circleAvg_scale_bound hf h0 i (by omega)
        unfold chi414
        rw [div_mul_cancel₀ _ hLi.ne']
        exact this
      · have hin : i + 1 ≤ n := by
          have := jIdx_le_of_epsJ_le (r := r) (m := n - 1) (by
            rw [Nat.sub_add_cancel hn]; exact hr.1)
          omega
        have := circleAvg_scale_bound hf h0 i (by omega)
        unfold chi414
        rw [div_mul_cancel₀ _ hLi.ne']
        exact this
    have hB : |circleAvg f r z - circleAvg f (epsJ i) z - p.α * Real.log (epsJ i / r)| ≤
        |p.α| * Real.log 3 + 2 * p.A + (if i = 0 then p.K else p.A) * logGap (i + 1) ^ ((3 : ℝ) / 4) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · -- `n = 0`: `r = ε_0 = ε_i`
        have hr' : r = epsJ 0 := le_antisymm hr.2 (by rw [hn] at hr; exact hr.1)
        have hi0 : i = 0 := by
          have := jIdx_le_of_epsJ_le (r := r) (m := 0) (by rw [hr']; exact (epsJ_succ_lt 0).le)
          omega
        rw [hi0, hr']
        simp only [sub_self, div_self (epsJ_pos 0).ne', Real.log_one, mul_zero, abs_zero]
        have hl3 : 0 ≤ |p.α| * Real.log 3 := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))
        have : 0 ≤ (if (0 : ℕ) = 0 then p.K else p.A) * logGap (0 + 1) ^ ((3 : ℝ) / 4) :=
          mul_nonneg (by simp [hK]) (Real.rpow_nonneg (logGap_pos _ (by omega)).le _)
        linarith
      · have hin : i + 1 ≤ n := by
          have := jIdx_le_of_epsJ_le (r := r) (m := n - 1) (by
            rw [Nat.sub_add_cancel hn]; exact hr.1)
          omega
        have := circleAvg_regime hf hK hA.le hcont hin ⟨hεi, hri⟩
        have hk : p.kA (i + 1) = if i = 0 then p.K else p.A := by
          simp [EvPar.kA]
        rw [hk] at this
        exact this
    have hsplit : circleAvg f r z - p.α * Real.log r⁻¹ =
        (circleAvg f (epsJ i) z - p.α * Lscale i) +
        (circleAvg f r z - circleAvg f (epsJ i) z - p.α * Real.log (epsJ i / r)) := by
      rw [hlogr]; ring
    rw [hsplit]
    calc _ ≤ |circleAvg f (epsJ i) z - p.α * Lscale i| +
          |circleAvg f r z - circleAvg f (epsJ i) z - p.α * Real.log (epsJ i / r)| := abs_add_le _ _
      _ ≤ chi414 p.A p.α i * Lscale i + (|p.α| * Real.log 3 + 2 * p.A +
          (if i = 0 then p.K else p.A) * logGap (i + 1) ^ ((3 : ℝ) / 4)) := add_le_add hG hB
      _ = eTilde p.A p.α p.K i * Lscale i := by
          unfold eTilde; field_simp
      _ ≤ eTilde p.A p.α p.K i * Real.log r⁻¹ := by
          rw [hlogr]; nlinarith
  unfold chiTilde
  rw [abs_le] at key
  constructor <;> nlinarith [key.1, key.2]

/-- **Lemma 4.14** (bundled form): deterministic functions `χ : ℕ → (0,∞)` (depending only on `A`, `α`; not on `K`)
and `χ̃_K : (0,∞) → (0,∞)` (depending on `K, A, α`) with `χ(j) → 0`, `χ̃_K(r) → 0` as `r → 0`, such that on `E^n(z)`
(with `|h_{ε_0}(z)| ≤ A`) (4.38) holds for `j ∈ [0,n]` and (4.39) holds for `r ∈ [ε_n, ε_0]`
(given radial continuity of the circle average there).  The parameters `γ`, `D`, `μ`, `c7` are arbitrary. -/
theorem lemma_4_14 (A α : ℝ) (hA : 0 < A) :
    ∃ χ : ℕ → ℝ, (∀ j, 0 < χ j) ∧ Tendsto χ atTop (𝓝 0) ∧
      (∀ (p : EvPar), p.A = A → p.α = α → ∀ (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3))))
        (n : ℕ) (z : ℂ) (f : DistC), f ∈ En p μ c7 n z → |circleAvg f (epsJ 0) z| ≤ A →
        ∀ j ≤ n, (α - χ j) * Real.log (epsJ j)⁻¹ ≤ circleAvg f (epsJ j) z ∧
          circleAvg f (epsJ j) z ≤ (α + χ j) * Real.log (epsJ j)⁻¹) ∧
      ∀ K : ℝ, 0 ≤ K → ∃ χt : ℝ → ℝ, (∀ r, 0 < χt r) ∧ Tendsto χt (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∀ (p : EvPar), p.A = A → p.α = α → p.K = K → ∀ (μ : Measure DistC)
          (c7 : Set (DistOn (ballO 0 (1 / 3)))) (n : ℕ) (z : ℂ) (f : DistC), f ∈ En p μ c7 n z →
          |circleAvg f (epsJ 0) z| ≤ A →
          ContinuousOn (fun r => circleAvg f r z) (Icc (epsJ n) (epsJ 0)) →
          ∀ r ∈ Icc (epsJ n) (epsJ 0), (α - χt r) * Real.log r⁻¹ ≤ circleAvg f r z ∧
            circleAvg f r z ≤ (α + χt r) * Real.log r⁻¹ := by
  refine ⟨chi414 A α, chi414_pos hA α, tendsto_chi414 A α, ?_, fun K hK => ?_⟩
  · intro p hA' hα' μ c7 n z f hf h0 j hj
    subst hA'; subst hα'
    exact lemma_4_14_scales hf h0 j hj
  · refine ⟨chiTilde A α K, chiTilde_pos hA hK α, tendsto_chiTilde A α K, ?_⟩
    intro p hA' hα' hK' μ c7 n z f hf h0 hcont
    subst hA'; subst hα'; subst hK'
    exact lemma_4_14_radii hf hA hK h0 hcont

end LQGBallBdyDim
