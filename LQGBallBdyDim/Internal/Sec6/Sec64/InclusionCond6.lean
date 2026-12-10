import LQGBallBdyDim.Internal.Sec6.Sec64.Cover
import LQGBallBdyDim.Internal.Sec6.Sec64.Inclusion
import LQGMetricKPZ.Internal.Reduction.Normalize

/-!
# §6.4: condition 6 in the inclusion (6.35)

Gwynne, arXiv:1909.08588, §6.4.6 with the AUTO-4 weakened condition 6.  The deterministic core
(`diam_annJ_le_of_cover`): if for the lateral metric `D' = D_{f+F}` (`F = -H_{|·-z|}(z)` on the annuli) the
cover annuli `A^k` satisfy `diam_{A^k}(D') ≤ A e^{-κ k} B` and the circle averages satisfy the condition 2 type bound
`G(r) ≤ c + α log(ε_{j-1}/r) + C̃`, then `diam_{A_{ε_j,ε_{j-1}/3}}(D_f)` is at most
`A B e^{ξ (c + |α|(log 3 + 1) + C̃)} / (1 - e^{ξ|α|/2 - κ})`, provided `ξ|α|/2 < κ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal

namespace LQGBallBdyDim

theorem log_ratio_le_cover {j k : ℕ} (hj : 1 ≤ j) (hk : k < dagM j) {r : ℝ} (hr : dagA j k < r) :
    Real.log (epsJ (j - 1) / r) ≤ Real.log 3 + 1 + (k : ℝ) / 2 := by
  have hE := epsJ_pos (j - 1)
  have hA := dagA_pos j k
  have hrpos : 0 < r := hA.trans hr
  have h1 : epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)) / Real.exp 1 ≤ dagA j k := by
    unfold dagA
    exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have h2 : epsJ (j - 1) / r ≤ 3 * Real.exp 1 * Real.exp ((k : ℝ) / 2) := by
    rw [div_le_iff₀ hrpos]
    have h3 : epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)) / Real.exp 1 < r := lt_of_le_of_lt h1 hr
    rw [div_lt_iff₀ (Real.exp_pos _)] at h3
    have h4 : Real.exp (-((k : ℝ) / 2)) * Real.exp ((k : ℝ) / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp ((k : ℝ) / 2) := Real.exp_pos _
    have : epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)) * Real.exp ((k : ℝ) / 2) <
        r * Real.exp 1 * Real.exp ((k : ℝ) / 2) := mul_lt_mul_of_pos_right h3 h5
    have e : epsJ (j - 1) / 3 * Real.exp (-((k : ℝ) / 2)) * Real.exp ((k : ℝ) / 2) = epsJ (j - 1) / 3 := by
      rw [mul_assoc, h4]; ring
    nlinarith
  calc Real.log (epsJ (j - 1) / r) ≤ Real.log (3 * Real.exp 1 * Real.exp ((k : ℝ) / 2)) :=
        Real.log_le_log (div_pos hE hrpos) h2
    _ = Real.log 3 + 1 + (k : ℝ) / 2 := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp]

theorem log_ratio_nonneg_cover {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : r ≤ epsJ (j - 1) / 3) (hr0 : 0 < r) :
    0 ≤ Real.log (epsJ (j - 1) / r) := by
  have hE := epsJ_pos (j - 1)
  apply Real.log_nonneg
  rw [le_div_iff₀ hr0]; linarith

/-- the deterministic core: diameter of `A_{ε_j,ε_{j-1}/3}(z)` from the diameters of the lateral metric on the cover. -/
theorem diam_annJ_le_of_cover {ξ A κ α c Ct B : ℝ} (hξ : 0 < ξ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : ξ * |α| / 2 < κ)
    {z : ℂ} {j : ℕ} (hj : 1 ≤ j) {D D' : ContMetric} {F : C(ℂ, ℝ)} {G : ℝ → ℝ}
    (hweyl : ∀ x y : ℂ, ENNReal.ofReal (D'.1 (x, y)) = weylScale ξ F D x y)
    (hF : ∀ k < dagM j, ∀ w ∈ dagAnn z j k, F w = -G ‖w - z‖)
    (hG : ∀ r, epsJ j ≤ r → r ≤ epsJ (j - 1) / 3 →
      G r ≤ c + α * Real.log (epsJ (j - 1) / r) + Ct)
    (hE : ∀ k < dagM j, Blueprint.internalDiam D' (dagAnn z j k : Set ℂ) (dagAnn z j k) ≤
      ENNReal.ofReal (A * Real.exp (-(κ * k)) * B)) :
    Blueprint.internalDiam D (annJ z j) (annJ z j) ≤
      ENNReal.ofReal (A * B * Real.exp (ξ * (c + |α| * (Real.log 3 + 1) + Ct)) /
        (1 - Real.exp (ξ * |α| / 2 - κ))) := by
  set q : ℝ := Real.exp (ξ * |α| / 2 - κ) with hqdef
  have hq1 : q < 1 := by rw [hqdef, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq0 : 0 < q := Real.exp_pos _
  set K0 : ℝ := Real.exp (ξ * (c + |α| * (Real.log 3 + 1) + Ct)) with hK0
  -- per-annulus bound
  have hk : ∀ k < dagM j, Blueprint.internalDiam D (dagAnn z j k : Set ℂ) (dagAnn z j k) ≤
      ENNReal.ofReal (A * B * K0 * q ^ k) := by
    intro k hkM
    set s : ℝ := c + |α| * (Real.log 3 + 1 + (k : ℝ) / 2) + Ct with hs
    have hopen : IsOpen (dagAnn z j k) := (Blueprint.annulus z _ _).isOpen
    have hlow : ∀ x ∈ dagAnn z j k, -(ξ * s) ≤ ξ * F x := by
      intro x hx
      have hx' := mem_dagAnn.1 hx
      rw [hF k hkM x hx]
      have hr1 : epsJ j ≤ ‖x - z‖ := (epsJ_le_dagA j k).trans hx'.1.le
      have hr2 : ‖x - z‖ ≤ epsJ (j - 1) / 3 := hx'.2.le.trans (dagB_le hj k)
      have hr0 : 0 < ‖x - z‖ := lt_of_lt_of_le (epsJ_pos j) hr1
      have hGx := hG _ hr1 hr2
      have hl1 := log_ratio_le_cover hj hkM hx'.1
      have hl0 := log_ratio_nonneg_cover hj hr2 hr0
      have : α * Real.log (epsJ (j - 1) / ‖x - z‖) ≤ |α| * (Real.log 3 + 1 + (k : ℝ) / 2) :=
        calc _ ≤ |α| * Real.log (epsJ (j - 1) / ‖x - z‖) :=
              mul_le_mul_of_nonneg_right (le_abs_self α) hl0
          _ ≤ _ := mul_le_mul_of_nonneg_left hl1 (abs_nonneg α)
      have : G ‖x - z‖ ≤ s := by rw [hs]; linarith
      nlinarith
    have hW := internalDiam_ge_addFun hopen hweyl hlow
    have e1 : ENNReal.ofReal (Real.exp (ξ * s)) * ENNReal.ofReal (Real.exp (-(ξ * s))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    calc Blueprint.internalDiam D (dagAnn z j k : Set ℂ) (dagAnn z j k)
        = ENNReal.ofReal (Real.exp (ξ * s)) * (ENNReal.ofReal (Real.exp (-(ξ * s))) *
            Blueprint.internalDiam D (dagAnn z j k : Set ℂ) (dagAnn z j k)) := by
          rw [← mul_assoc, e1, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (ξ * s)) * ENNReal.ofReal (A * Real.exp (-(κ * k)) * B) :=
          mul_le_mul' le_rfl (hW.trans (hE k hkM))
      _ = ENNReal.ofReal (A * B * K0 * q ^ k) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have e2 : Real.exp (ξ * s) * Real.exp (-(κ * k)) = K0 * q ^ k := by
            rw [hK0, hqdef, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            congr 1; rw [hs]; ring
          calc Real.exp (ξ * s) * (A * Real.exp (-(κ * k)) * B)
              = A * B * (Real.exp (ξ * s) * Real.exp (-(κ * k))) := by ring
            _ = _ := by rw [e2]; ring
  have hcov := internalDiam_le_sum_cover D (fun k => (dagAnn z j k : Set ℂ)) (dagM j)
    (fun k _ => dagAnn_subset hj k) (annJ_subset_cover hj) (fun k _ => dagAnn_overlap k)
  refine hcov.trans ((Finset.sum_le_sum fun k hk' => hk k (Finset.mem_range.1 hk')).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsum : ∑ k ∈ Finset.range (dagM j), A * B * K0 * q ^ k ≤ A * B * K0 / (1 - q) := by
    rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one hq0.le hq1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ (fun k _ => by positivity)
  calc _ ≤ A * B * K0 / (1 - q) := hsum
    _ = _ := by rw [hK0]

/-- the rationals are dense in `[lo, hi]` -/
theorem Icc_subset_closure_ratRadii {lo hi : ℝ} (hlt : lo < hi) :
    Icc lo hi ⊆ closure (ratRadii lo hi) := by
  intro r hr
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have h1 : max lo (r - δ / 2) < min hi (r + δ / 2) := by
    refine max_lt (lt_min hlt (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
  refine ⟨(q : ℝ), ⟨(le_max_left _ _).trans hq1.le, (hq2.le.trans (min_le_left _ _)), q, rfl⟩, ?_⟩
  have a1 := (le_max_right _ _).trans hq1.le
  have a2 := hq2.le.trans (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- extension of the circle-average bound from rational to all radii in `[lo, hi]` by continuity -/
theorem real_radius_bound {Gf : ℝ → ℝ} {lo hi E1 α c Ct : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (hE1 : E1 ≠ 0)
    (hcont : ContinuousOn Gf (Icc lo hi))
    (hrat : ∀ r ∈ ratRadii lo hi, |Gf r - c - α * Real.log (E1 / r)| ≤ Ct) :
    ∀ r ∈ Icc lo hi, |Gf r - c - α * Real.log (E1 / r)| ≤ Ct := by
  have hφ : ContinuousOn (fun r => |Gf r - c - α * Real.log (E1 / r)|) (Icc lo hi) := by
    refine continuous_abs.comp_continuousOn ((hcont.sub continuousOn_const).sub ?_)
    refine continuousOn_const.mul (ContinuousOn.log (continuousOn_const.div continuousOn_id ?_) ?_)
    · intro r hr; exact (hlo.trans_le hr.1).ne'
    · intro r hr; exact div_ne_zero hE1 (hlo.trans_le hr.1).ne'
  have hclosed : IsClosed {r ∈ Icc lo hi | |Gf r - c - α * Real.log (E1 / r)| ≤ Ct} :=
    hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : ratRadii lo hi ⊆ {r ∈ Icc lo hi | |Gf r - c - α * Real.log (E1 / r)| ≤ Ct} :=
    fun r hr => ⟨⟨hr.1, hr.2.1⟩, hrat r hr⟩
  intro r hr
  exact (hclosed.closure_subset_iff.2 hsub (Icc_subset_closure_ratRadii hlt hr)).2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- almost surely, the continuous version `H` agrees with the circle averages at all rational radii
(and at the radius `ε_{j-1}`, which is rational) -/
theorem ae_H_eq_circleAvg_rat (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) (j : ℕ) :
    ∀ᵐ ω ∂P, (∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3), H r z ω = circleAvg (h ω) r z) ∧
      H (epsJ (j - 1)) z ω = circleAvg (h ω) (epsJ (j - 1)) z := by
  have h1 : ∀ᵐ ω ∂P, ∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3), H r z ω = circleAvg (h ω) r z := by
    rw [ae_ball_iff (countable_ratRadii _ _)]
    intro r hr
    exact hH.ae_eq r (lt_of_lt_of_le (epsJ_pos j) hr.1) z
  filter_upwards [h1, hH.ae_eq (epsJ (j - 1)) (epsJ_pos _) z] with ω a b using ⟨a, b⟩

/-- **Condition 6 of the inclusion (6.35)** (AUTO-4), conditional form.  Almost surely, if the lateral
diameters are controlled (`ω ∈ E^†`, parameter `κ` with `ξ|α|/2 < κ`) and the field satisfies condition 2
with constant `Ct` for `p'`, then it satisfies condition 6 for `p'`, provided the numerical constant
`p.A e^{ξ(|α|(log 3+1)+Ct)}/(1-e^{ξ|α|/2-κ}) ≤ c6 p' j` (`hconst`; this is the `c7`-independent
size condition `C e^{ξ Ã T^{3/4}} ≤ c6`).  Regularity hypotheses: `H` is a continuous circle-average version
(a.s. identification at rational radii). -/
theorem incl_cond6_ae {γ : ℝ} {Dm : DistC → ContMetric} (hD : IsStrongLQGMetric γ Dm)
    [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (p p' : EvPar) (hpD : p.D = Dm) (hpγ : p.γ = γ) (hp'D : p'.D = Dm) (hp'γ : p'.γ = γ)
    (hα : p'.α = p.α) (hA : 0 ≤ p.A) (hξ : 0 < xiGamma γ) {κ : ℝ}
    (hκ : xiGamma γ * |p.α| / 2 < κ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j)
    (hconst : p.A * Real.exp (xiGamma γ * (|p.α| * (Real.log 3 + 1) + p'.kA j * logGap j ^ ((3 : ℝ) / 4))) /
      (1 - Real.exp (xiGamma γ * |p.α| / 2 - κ)) ≤ c6 p' j) :
    ∀ᵐ ω ∂P, ω ∈ EdagΩ p κ hH z j → h ω ∈ cond2 p' z j → h ω ∈ cond6 p' z j := by
  have hgp := LQGMetricKPZ.Internal.isGFFPlusCont_of_isWholePlaneGFF' hh
  filter_upwards [hD.weyl P h hgp, ae_H_eq_circleAvg_rat hH z j] with ω hw hHω hE h2
  obtain ⟨hHr, hHE⟩ := hHω
  set ξ := xiGamma γ with hξdef
  set E1 := epsJ (j - 1) with hE1
  have hE1pos : 0 < E1 := epsJ_pos _
  have hlt : epsJ j < E1 / 3 := by
    have h0 : Real.exp 1 * epsJ j ≤ E1 / 3 := exp_one_epsJ_le hj
    have h1 : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have := epsJ_pos j
    nlinarith
  set Ct := p'.kA j * logGap j ^ ((3 : ℝ) / 4) with hCt
  -- real-radius bound
  have hcont : ContinuousOn (fun r => H r z ω) (Icc (epsJ j) (E1 / 3)) :=
    (hH.cont ω).comp (continuousOn_id.prodMk continuousOn_const) (fun r hr =>
      ⟨lt_of_lt_of_le (epsJ_pos j) hr.1, mem_univ _⟩)
  have hrat : ∀ r ∈ ratRadii (epsJ j) (E1 / 3),
      |H r z ω - circleAvg (h ω) E1 z - p.α * Real.log (E1 / r)| ≤ Ct := by
    intro r hr
    rw [hHr r hr]
    have := h2 r hr
    rw [hα] at this
    exact this
  have hreal := real_radius_bound (epsJ_pos j) hlt hE1pos.ne' hcont hrat
  have hG : ∀ r, epsJ j ≤ r → r ≤ E1 / 3 →
      H r z ω ≤ circleAvg (h ω) E1 z + p.α * Real.log (E1 / r) + Ct := by
    intro r h1 h2'
    have := (abs_le.1 (hreal r ⟨h1, h2'⟩)).2
    linarith
  have hweyl : ∀ x y : ℂ, ENNReal.ofReal ((p.D (addFun (h ω) (latF hH z j ω))).1 (x, y)) =
      weylScale ξ (latF hH z j ω) (p.D (h ω)) x y := by
    intro x y
    rw [hpD, hpγ] at *
    exact (hw (latF hH z j ω) x y).symm
  have hdiam := diam_annJ_le_of_cover (D := p.D (h ω)) (D' := p.D (addFun (h ω) (latF hH z j ω)))
    (F := latF hH z j ω) (G := fun r => H r z ω) (c := circleAvg (h ω) E1 z) (Ct := Ct)
    (B := E1 ^ (ξ * Q γ)) (A := p.A) (α := p.α) (κ := κ) (z := z) hξ hA
    (Real.rpow_nonneg hE1pos.le _) hκ hj hweyl
    (fun k _ w hw' => latF_apply_of_mem hj hw') hG
    (fun k hk => by
      have := hE k (Finset.mem_range.2 hk)
      rw [hpγ] at this
      exact this)
  rw [hpD] at hdiam
  show Blueprint.internalDiam (p'.D (h ω)) (annJ z j) (annJ z j) ≤ _
  rw [hp'D, hp'γ]
  refine hdiam.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpos : 0 ≤ E1 ^ (ξ * Q γ) * Real.exp (ξ * circleAvg (h ω) E1 z) :=
    mul_nonneg (Real.rpow_nonneg hE1pos.le _) (Real.exp_pos _).le
  have e0 : Real.exp (ξ * (circleAvg (h ω) E1 z + |p.α| * (Real.log 3 + 1) + Ct)) =
      Real.exp (ξ * (|p.α| * (Real.log 3 + 1) + Ct)) * Real.exp (ξ * circleAvg (h ω) E1 z) := by
    rw [← Real.exp_add]; congr 1; ring
  have e1 : p.A * E1 ^ (ξ * Q γ) * Real.exp (ξ * (circleAvg (h ω) E1 z + |p.α| * (Real.log 3 + 1) + Ct)) /
      (1 - Real.exp (ξ * |p.α| / 2 - κ)) =
      (p.A * Real.exp (ξ * (|p.α| * (Real.log 3 + 1) + Ct)) /
        (1 - Real.exp (ξ * |p.α| / 2 - κ))) * (E1 ^ (ξ * Q γ) * Real.exp (ξ * circleAvg (h ω) E1 z)) := by
    rw [e0]; ring
  rw [e1]
  have := mul_le_mul_of_nonneg_right hconst hpos
  calc _ ≤ c6 p' j * (E1 ^ (ξ * Q γ) * Real.exp (ξ * circleAvg (h ω) E1 z)) := this
    _ = _ := by ring

end LQGBallBdyDim
