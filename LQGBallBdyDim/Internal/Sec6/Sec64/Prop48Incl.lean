import LQGBallBdyDim.Internal.Sec6.Sec64.InclusionCond6
import LQGBallBdyDim.Internal.Sec6.Sec64.InclusionCond10
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma69
import LQGBallBdyDim.Internal.Sec6.Sec64.Edag

/-!
# Proposition 4.8: the deterministic/a.s. inclusion (6.35)

Gwynne, arXiv:1909.08588, end of the proof of Proposition 4.8 (`source/paper.txt` L3705-L3733).

Almost surely, `E^3 ∩ E^{in}(A) ∩ E^{out}(A) ∩ E^† ∩ E^∘ ⊆ E_{z,j}(A') ∩ H^{out}_{z,j-1}(A') ∩ H^{in}_{z,j-1}(A')`
for a target parameter `p` with the same `(γ, D, α)` and `A' ≥ inclA2 A α`, `K' ≥ inclA2 A α` (and the constant of
condition 6 large enough: `hconst`).  The source parameter is `ps` (`ps.A = A`).

* `Hout_mono`, `Hin_mono`, `cond10_mono_ae`: monotonicity of `H^{out}`, `H^{in}` and of condition 10 in `A`;
* `incl_cond6_ae'`: condition 6 from `E^†` with an explicit constant `Ct` for condition 2 (decoupled from the
  `K` of the target parameter, which matters at `j = 1` where `c6 = K` and `kA = K`);
* `prop48_incl_ae`: the assembled inclusion; condition 10 enters through the hypothesis `hC10`
  (the a.s. inclusion `EinD ∩ EoutD ⊆ cond10`, `cond10_ae_of_markov`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

theorem Hout_mono {p p' : EvPar} (hγ : p'.γ = p.γ) (hD : p'.D = p.D) (hA : p.A ≤ p'.A) (z : ℂ) (j : ℕ) :
    Hout p z j ⊆ Hout p' z j := by
  intro f hf
  obtain ⟨h1, h2⟩ := hf
  refine ⟨?_, fun r hr => (h2 r hr).trans hA⟩
  show Blueprint.internalDiam (p'.D (fieldOut z j f)) _ _ ≤
    ENNReal.ofReal (p'.A * epsJ j ^ (xiGamma p'.γ * Q p'.γ))
  rw [hγ, hD]
  refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (epsJ_pos j).le _)

theorem Hin_mono {p p' : EvPar} (hγ : p'.γ = p.γ) (hD : p'.D = p.D) (hA : p.A ≤ p'.A) (z : ℂ) (j : ℕ) :
    Hin p z j ⊆ Hin p' z j := by
  intro f hf
  obtain ⟨h1, h2⟩ := hf
  refine ⟨?_, fun r hr => (h2 r hr).trans hA⟩
  show Blueprint.internalDiam (p'.D (fieldIn z j f)) _ _ ≤
    ENNReal.ofReal (p'.A * epsJ j ^ (xiGamma p'.γ * Q p'.γ))
  rw [hγ, hD]
  refine le_trans h1 (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (epsJ_pos j).le _)

/-- condition 10 is monotone in `A` (almost surely, for the law `μ`) -/
theorem cond10_mono_ae {p p' : EvPar} (μ : Measure DistC) [IsProbabilityMeasure μ] (z : ℂ) (j : ℕ)
    (hγ : p'.γ = p.γ) (hD : p'.D = p.D) (hA : p.A ≤ p'.A)
    (hn : NullMeasurableSet (Hout p z (j - 1) ∩ Hin p z j) μ)
    (hn' : NullMeasurableSet (Hout p' z (j - 1) ∩ Hin p' z j) μ) :
    ∀ᵐ f ∂μ, f ∈ cond10 p μ z j → f ∈ cond10 p' μ z j := by
  have hsub : Hout p z (j - 1) ∩ Hin p z j ⊆ Hout p' z (j - 1) ∩ Hin p' z j :=
    inter_subset_inter (Hout_mono hγ hD hA z _) (Hin_mono hγ hD hA z _)
  have hle : (Hout p z (j - 1) ∩ Hin p z j).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ]
      (Hout p' z (j - 1) ∩ Hin p' z j).indicator (fun _ => (1 : ℝ)) :=
    Filter.Eventually.of_forall fun f =>
      Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) f
  have := condExp_mono (m := annTraceSigma z j) (integrable_indicator_one hn)
    (integrable_indicator_one hn') hle
  filter_upwards [this] with f hf h10
  exact le_trans h10 hf

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- the deterministic core with a general majorant `αp ≥ max α 0` of the exponent: diameter of `A_{ε_j,ε_{j-1}/3}(z)` from the diameters of the lateral metric on the cover. -/
theorem diam_annJ_le_of_cover_gen {ξ A κ α αp c Ct B : ℝ} (hξ : 0 < ξ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hαp : α ≤ αp) (h0αp : 0 ≤ αp)
    (hq : ξ * αp / 2 < κ)
    {z : ℂ} {j : ℕ} (hj : 1 ≤ j) {D D' : ContMetric} {F : C(ℂ, ℝ)} {G : ℝ → ℝ}
    (hweyl : ∀ x y : ℂ, ENNReal.ofReal (D'.1 (x, y)) = weylScale ξ F D x y)
    (hF : ∀ k < dagM j, ∀ w ∈ dagAnn z j k, F w = -G ‖w - z‖)
    (hG : ∀ r, epsJ j ≤ r → r ≤ epsJ (j - 1) / 3 →
      G r ≤ c + α * Real.log (epsJ (j - 1) / r) + Ct)
    (hE : ∀ k < dagM j, Blueprint.internalDiam D' (dagAnn z j k : Set ℂ) (dagAnn z j k) ≤
      ENNReal.ofReal (A * Real.exp (-(κ * k)) * B)) :
    Blueprint.internalDiam D (annJ z j) (annJ z j) ≤
      ENNReal.ofReal (A * B * Real.exp (ξ * (c + αp * (Real.log 3 + 1) + Ct)) /
        (1 - Real.exp (ξ * αp / 2 - κ))) := by
  set q : ℝ := Real.exp (ξ * αp / 2 - κ) with hqdef
  have hq1 : q < 1 := by rw [hqdef, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hq0 : 0 < q := Real.exp_pos _
  set K0 : ℝ := Real.exp (ξ * (c + αp * (Real.log 3 + 1) + Ct)) with hK0
  -- per-annulus bound
  have hk : ∀ k < dagM j, Blueprint.internalDiam D (dagAnn z j k : Set ℂ) (dagAnn z j k) ≤
      ENNReal.ofReal (A * B * K0 * q ^ k) := by
    intro k hkM
    set s : ℝ := c + αp * (Real.log 3 + 1 + (k : ℝ) / 2) + Ct with hs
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
      have : α * Real.log (epsJ (j - 1) / ‖x - z‖) ≤ αp * (Real.log 3 + 1 + (k : ℝ) / 2) :=
        calc _ ≤ αp * Real.log (epsJ (j - 1) / ‖x - z‖) :=
              mul_le_mul_of_nonneg_right hαp hl0
          _ ≤ _ := mul_le_mul_of_nonneg_left hl1 h0αp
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

/-- **Condition 6 of the inclusion (6.35)** with an explicit constant `Ct` for the circle-average bound
(condition 2 at all rational radii with constant `Ct`), as `incl_cond6_ae` but decoupled from `kA`. -/
theorem incl_cond6_ae' {γ : ℝ} {Dm : DistC → ContMetric} (hD : IsStrongLQGMetric γ Dm)
    [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (p p' : EvPar) (hpD : p.D = Dm) (hpγ : p.γ = γ) (hp'D : p'.D = Dm) (hp'γ : p'.γ = γ)
    (hA : 0 ≤ p.A) (hξ : 0 < xiGamma γ) {κ : ℝ} (αp : ℝ) (hαp : p.α ≤ αp) (h0αp : 0 ≤ αp)
    (hκ : xiGamma γ * αp / 2 < κ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) (Ct : ℝ)
    (hconst : p.A * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1) + Ct)) /
      (1 - Real.exp (xiGamma γ * αp / 2 - κ)) ≤ c6 p' j) :
    ∀ᵐ ω ∂P, ω ∈ EdagΩ p κ hH z j →
      (∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3),
        |circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z - p.α * Real.log (epsJ (j - 1) / r)| ≤ Ct) →
      h ω ∈ cond6 p' z j := by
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
  have hcont : ContinuousOn (fun r => H r z ω) (Icc (epsJ j) (E1 / 3)) :=
    (hH.cont ω).comp (continuousOn_id.prodMk continuousOn_const) (fun r hr =>
      ⟨lt_of_lt_of_le (epsJ_pos j) hr.1, mem_univ _⟩)
  have hrat : ∀ r ∈ ratRadii (epsJ j) (E1 / 3),
      |H r z ω - circleAvg (h ω) E1 z - p.α * Real.log (E1 / r)| ≤ Ct := by
    intro r hr
    rw [hHr r hr]
    exact h2 r hr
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
  have hdiam := diam_annJ_le_of_cover_gen (D := p.D (h ω)) (D' := p.D (addFun (h ω) (latF hH z j ω)))
    (F := latF hH z j ω) (G := fun r => H r z ω) (c := circleAvg (h ω) E1 z) (Ct := Ct)
    (B := E1 ^ (ξ * Q γ)) (A := p.A) (α := p.α) (αp := αp) (κ := κ) (z := z) hξ hA
    (Real.rpow_nonneg hE1pos.le _) hαp h0αp hκ hj hweyl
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
  have e0 : Real.exp (ξ * (circleAvg (h ω) E1 z + αp * (Real.log 3 + 1) + Ct)) =
      Real.exp (ξ * (αp * (Real.log 3 + 1) + Ct)) * Real.exp (ξ * circleAvg (h ω) E1 z) := by
    rw [← Real.exp_add]; congr 1; ring
  have e1 : p.A * E1 ^ (ξ * Q γ) * Real.exp (ξ * (circleAvg (h ω) E1 z + αp * (Real.log 3 + 1) + Ct)) /
      (1 - Real.exp (ξ * αp / 2 - κ)) =
      (p.A * Real.exp (ξ * (αp * (Real.log 3 + 1) + Ct)) /
        (1 - Real.exp (ξ * αp / 2 - κ))) * (E1 ^ (ξ * Q γ) * Real.exp (ξ * circleAvg (h ω) E1 z)) := by
    rw [e0]; ring
  rw [e1]
  have := mul_le_mul_of_nonneg_right hconst hpos
  calc _ ≤ c6 p' j * (E1 ^ (ξ * Q γ) * Real.exp (ξ * circleAvg (h ω) E1 z)) := this
    _ = _ := by ring

/-- the auxiliary parameter with `A = K = inclA2 A α`: condition 2 for it has the constant `inclA2 · T^{3/4}` -/
def inclAux (p : EvPar) (A α : ℝ) : EvPar := { p with A := inclA2 A α, K := inclA2 A α, α := α }

theorem inclAux_kA (p : EvPar) (A α : ℝ) (j : ℕ) : (inclAux p A α).kA j = inclA2 A α := by
  unfold EvPar.kA inclAux; split_ifs <;> rfl

/-- **The inclusion (6.35)**, almost surely: `E^3 ∩ E^{in} ∩ E^{out} ∩ E^† ∩ E^∘` (source parameter `ps`,
`ps.A = A`) is contained in `E_{z,j} ∩ H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}` of the target parameter `p`
(same `γ, D, α`; `p.A, p.K ≥ inclA2 A α`; `hconst`: the constant of condition 6 absorbs the diameter bound).
Condition 10 enters through `hC10` (the a.s. inclusion `EinD ∩ EoutD ⊆ cond10` for `ps`). -/
theorem prop48_incl_ae {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hH : DFGPS.IsCircleAvgVersion h P H) (ps p : EvPar) (hsD : ps.D = Dm) (hsγ : ps.γ = γ)
    (hpD : p.D = Dm) (hpγ : p.γ = γ) (hα : p.α = ps.α) (hA0 : 0 < ps.A) (hξ : 0 < xiGamma γ) {κ : ℝ} (αp : ℝ) (hαp : ps.α ≤ αp) (h0αp : 0 ≤ αp)
    (hκ : xiGamma γ * αp / 2 < κ) (hAA : inclA2 ps.A ps.α ≤ p.A) (hKK : inclA2 ps.A ps.α ≤ p.K)
    {j : ℕ} (hj : 1 ≤ j)
    (hconst : ps.A * Real.exp (xiGamma γ * (αp * (Real.log 3 + 1) +
        inclA2 ps.A ps.α * logGap j ^ ((3 : ℝ) / 4))) /
      (1 - Real.exp (xiGamma γ * αp / 2 - κ)) ≤ c6 p j)
    {μ : Measure DistC} (hμ : μ = P.map h) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ)
    (hC10 : ∀ᵐ f ∂μ, f ∈ EinD ps μ z j → f ∈ EoutD ps μ z j → f ∈ cond10 ps μ z j) :
    ∀ᵐ ω ∂P, ω ∈ EdagΩ ps κ hH z j →
      h ω ∈ cond3 ps z j ∩ Ein ps μ z j ∩ Eout ps μ c7 z j ∩ Ecirc ps z j →
      h ω ∈ Ezj p μ c7 z j ∩ Hout p z (j - 1) ∩ Hin p z (j - 1) := by
  have hγs0 : 0 < ps.γ := hsγ ▸ hγ0
  have hγs2 : ps.γ < 2 := hsγ ▸ hγ2
  have hγp0 : 0 < p.γ := hpγ ▸ hγ0
  have hγp2 : p.γ < 2 := hpγ ▸ hγ2
  have hDs : IsStrongLQGMetric ps.γ ps.D := by rw [hsD, hsγ]; exact hD
  have hDp : IsStrongLQGMetric p.γ p.D := by rw [hpD, hpγ]; exact hD
  have hAle : ps.A ≤ p.A := (inclA2_ge ps.A ps.α hA0.le).trans hAA
  have hprob : IsProbabilityMeasure μ := by
    subst hμ; exact ⟨by rw [Measure.map_apply hh.measurable MeasurableSet.univ]; simp⟩
  have hγ' : p.γ = ps.γ := by rw [hpγ, hsγ]
  have hD' : p.D = ps.D := by rw [hpD, hsD]
  have hn1 : NullMeasurableSet (Hout ps z (j - 1) ∩ Hin ps z j) μ := by
    subst hμ
    exact (nullMeasurableSet_map_Hout hh hγs0 hγs2 hDs z (j - 1)).inter
      (nullMeasurableSet_map_Hin hh hγs0 hγs2 hDs z j)
  have hn2 : NullMeasurableSet (Hout p z (j - 1) ∩ Hin p z j) μ := by
    subst hμ
    exact (nullMeasurableSet_map_Hout hh hγp0 hγp2 hDp z (j - 1)).inter
      (nullMeasurableSet_map_Hin hh hγp0 hγp2 hDp z j)
  have hmono := cond10_mono_ae (p := ps) (p' := p) μ z j hγ' hD' hAle hn1 hn2
  have hμP : ∀ᵐ ω ∂P, (h ω ∈ EinD ps μ z j → h ω ∈ EoutD ps μ z j → h ω ∈ cond10 ps μ z j) ∧
      (h ω ∈ cond10 ps μ z j → h ω ∈ cond10 p μ z j) := by
    have hae : ∀ᵐ f ∂μ, (f ∈ EinD ps μ z j → f ∈ EoutD ps μ z j → f ∈ cond10 ps μ z j) ∧
        (f ∈ cond10 ps μ z j → f ∈ cond10 p μ z j) := by
      filter_upwards [hC10, hmono] with f h1 h2 using ⟨h1, h2⟩
    subst hμ
    exact ae_of_ae_map hh.measurable.aemeasurable hae
  have hcirc2 : ∀ ω, h ω ∈ EinB ps z j → h ω ∈ Ecirc ps z j → h ω ∈ EoutB ps z j →
      ∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3),
        |circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z - ps.α * Real.log (epsJ (j - 1) / r)| ≤
          inclA2 ps.A ps.α * logGap j ^ ((3 : ℝ) / 4) := by
    intro ω hin hc hout
    have h2 := incl_cond2 (p := ps) (p' := inclAux p ps.A ps.α) hj rfl hA0.le
      (by rw [inclAux_kA]) hin hc hout
    have h3 : ∀ r ∈ ratRadii (epsJ j) (epsJ (j - 1) / 3),
        |circleAvg (h ω) r z - circleAvg (h ω) (epsJ (j - 1)) z -
          (inclAux p ps.A ps.α).α * Real.log (epsJ (j - 1) / r)| ≤
          (inclAux p ps.A ps.α).kA j * logGap j ^ ((3 : ℝ) / 4) := h2
    rw [inclAux_kA] at h3
    exact h3
  have h6 := incl_cond6_ae' hD hh hH ps p hsD hsγ hpD hpγ hA0.le hξ αp hαp h0αp hκ z hj
    (inclA2 ps.A ps.α * logGap j ^ ((3 : ℝ) / 4)) hconst
  filter_upwards [hμP, h6] with ω ⟨hc10, hc10m⟩ h6' hdag hmem
  obtain ⟨⟨⟨h3, hin⟩, hout⟩, hcirc⟩ := hmem
  have hmain := incl_noCond6 (p := ps) (p' := p) (μ := μ) (c7 := c7) hj (by rw [hpγ, hsγ]) (by rw [hpD, hsD])
    hα hA0 hAA hKK h3 hin hout hcirc
  obtain ⟨e1, e2, e3, e4, e5, e7, e8, e9, eHo, eHi⟩ := hmain
  have e6 : h ω ∈ cond6 p z j := h6' hdag (hcirc2 ω hin.1.1.2 hcirc hout.1.1.1.2)
  have e10 : h ω ∈ cond10 p μ z j := hc10m (hc10 hin.2 hout.1.2)
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, e10⟩, Hout_mono hγ' hD' hAle z _ eHo⟩,
    Hin_mono hγ' hD' hAle z _ eHi⟩

end LQGBallBdyDim
