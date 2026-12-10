import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Step
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Num
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Ez0
import LQGBallBdyDim.Internal.Sec6.Sec64.Prop48Lemma611
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma612
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma68
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma610
import LQGBallBdyDim.Internal.Sec6.Sec64.Lemma613
import LQGBallBdyDim.Internal.Sec4.Sec42.Prop48Def

/-!
# Proposition 4.8 (conditional on three locality statements)

Gwynne, arXiv:1909.08588, Proposition 4.8 (`source/paper.txt` L1638-L1646) in the form `Prop48Lower p L`,
following §6.4 (`source/paper.txt` L3690-L3733).  The constants are chosen in the order
`p₀ → A_src → A₀ → L₀`; the source parameters `ps` (with `ps.A = A_src`) give the events of the independence
argument, the target parameters `p` (with `p.A = A₀ ≥ inclA2 A_src α`) the event `E_{z,j}` itself.

Three locality statements that are not proved in the project so far are explicit, named hypotheses
(`Prop48DagLoc`, `Prop48HHLoc`, `Prop48C10`); each is a statement of the paper (Lemma 6.7 consequence `(6.29)`,
Lemma 4.6, Lemma 4.5/4.6 Markov property) quantified over all probability spaces.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology LQGMetric
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn)

namespace LQGBallBdyDim

/-- **(6.29)**: `E^†_{z,j}` is a.s. an event of the lateral σ-algebra of the rescaled field
`h(ε_{j-1}·+z) - h_{ε_{j-1}}(z)`. -/
def Prop48DagLoc (γ : ℝ) (Dm : DistC → ContMetric) : Prop :=
  ∀ (ps : EvPar), ps.γ = γ → ps.D = Dm → ∀ (κ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC}, IsWholePlaneGFF h P → ∀ {H : ℝ → ℂ → Ω → ℝ}
    (hH : DFGPS.IsCircleAvgVersion h P H) (z : ℂ) (j : ℕ), 1 ≤ j →
      AEEventIn P (latSigma (fun ω => rescaledField (epsJ (j - 1)) z (h ω))) (EdagΩ ps κ hH z j)

/-- **Lemma 4.6** (for normalized fields; `Prop48Lower` only quantifies over normalized fields): `H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}` is a.s. an event of
`σ((h - h_{ε_{j-1}}(z))|_{A_{ε_{j-1}/3,ε_{j-1}}(z)})`. -/
def Prop48HHLoc (γ : ℝ) (Dm : DistC → ContMetric) : Prop :=
  ∀ (ps : EvPar), ps.γ = γ → ps.D = Dm → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC}, IsNormalizedWPGFF h P → ∀ (z : ℂ) (j : ℕ), 1 ≤ j →
      AEEventIn P (outSig h z j) (h ⁻¹' (Hout ps z (j - 1) ∩ Hin ps z (j - 1)))

/-- **Condition 10 from items d** (Markov property, Lemma 4.5/4.6, for normalized fields): a.s. `EinD ∩ EoutD ⊆ cond10`. -/
def Prop48C10 (γ : ℝ) (Dm : DistC → ContMetric) : Prop :=
  ∀ (ps : EvPar), ps.γ = γ → ps.D = Dm → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {h : Ω → DistC}, IsNormalizedWPGFF h P → ∀ {μ : Measure DistC}, μ = P.map h →
      ∀ (z : ℂ) (j : ℕ), 1 ≤ j →
        ∀ᵐ f ∂μ, f ∈ EinD ps μ z j → f ∈ EoutD ps μ z j → f ∈ cond10 ps μ z j

/-- **Proposition 4.8, conditional on `Prop48DagLoc`, `Prop48HHLoc`, `Prop48C10`.** -/
theorem prop_4_8_of_cond10 {γ α : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) {Dm : DistC → ContMetric}
    (hD : IsStrongLQGMetric γ Dm) (hα : α < Q γ) (hDag : Prop48DagLoc γ Dm)
    (hHH : Prop48HHLoc γ Dm) (hC10 : Prop48C10 γ Dm) :
    ∃ A₀ L₀ : ℝ, 0 < A₀ ∧ 1 ≤ L₀ ∧ ∀ p : EvPar, p.γ = γ → p.D = Dm → p.α = α → p.A = A₀ →
      A₀ ≤ p.K → Prop48Lower p L₀ := by
  have hξ : 0 < xiGamma γ := DG.xiGamma_pos hγ0
  have hQ : 0 < Q γ := Q_pos hγ0
  set ξ := xiGamma γ with hξdef
  set αp : ℝ := max α 0 with hαpdef
  have hαp0 : 0 ≤ αp := le_max_right _ _
  have hαpα : α ≤ αp := le_max_left _ _
  have hαpQ : αp < Q γ := max_lt hα hQ
  set κ : ℝ := ξ * (αp + Q γ) / 4 with hκdef
  have hκ1 : ξ * αp / 2 < κ := by rw [hκdef]; nlinarith
  have hκ2 : κ < ξ * Q γ / 2 := by rw [hκdef]; nlinarith
  obtain ⟨p0, hp0, H8⟩ := lemma_6_8 hγ0 hγ2 hD
  obtain ⟨A10, H10⟩ := lemma_6_10 hγ0 hγ2 hD hp0
  obtain ⟨A11, H11⟩ := lemma_6_11_dec hγ0 hγ2 hD hp0
  obtain ⟨A12, hA12, H12⟩ := lemma_6_12 hγ0 hγ2 hD hκ2 (p0 / 100) (by positivity)
  obtain ⟨A13, o, ho, H13⟩ := lemma_6_13 α
  obtain ⟨Az, Hz⟩ := prop48_Ez0_bound hγ0 hγ2 hD
  set As : ℝ := max (max (max (max A10 A11) A12) A13) 1 with hAs
  have hAs0 : 0 < As := lt_of_lt_of_le one_pos (le_max_right _ _)
  set I : ℝ := inclA2 As α with hI
  set q : ℝ := Real.exp (ξ * αp / 2 - κ) with hq
  set Cc : ℝ := As * Real.exp (ξ * (αp * (Real.log 3 + 1))) / (1 - q) with hCc
  set M1 : ℝ := As * Real.exp (ξ * (αp * (Real.log 3 + 1) + I * logGap 1 ^ ((3 : ℝ) / 4))) / (1 - q)
    with hM1
  set A₀ : ℝ := max (max (max (max I Cc) M1) Az) 1 with hA₀
  have hA₀0 : 0 < A₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨L1, H11'⟩ := H11 A₀
  refine ⟨A₀, max L1 1, hA₀0, le_max_right _ _, ?_⟩
  intro p hpγ hpD hpα hpA hK ζ hζ
  set L₀ : ℝ := max L1 1 with hL₀
  let ps : EvPar := ⟨γ, Dm, α, As, As⟩
  have hsD : ps.D = Dm := rfl
  have hsγ : ps.γ = γ := rfl
  have hr0 : ∀ j, 0 < epsJ j / epsJ (j - 1) := fun j => div_pos (epsJ_pos j) (epsJ_pos _)
  have hr1 : ∀ j, 1 ≤ j → epsJ j / epsJ (j - 1) < 1 := fun j hj => by
    rw [div_lt_one (epsJ_pos _)]
    have := epsJ_nineteen hj; have := epsJ_pos j; linarith
  obtain ⟨m, hm, hmabs⟩ := exists_const_absorb_o (r := fun j => epsJ j / epsJ (j - 1)) ho hr0 hr1
    (α ^ 2 / 2) ζ hζ
  refine ⟨min (1 / 2) ((p0 / 2) * m), lt_min (by norm_num) (by positivity), ?_⟩
  intro Ω _ P _ h hn z hz
  have hh := hn.1
  have hAsA10 : A10 ≤ As := (le_max_left A10 A11).trans ((le_max_left _ A12).trans
    ((le_max_left _ A13).trans (le_max_left _ 1)))
  have hAsA11 : A11 ≤ As := (le_max_right A10 A11).trans ((le_max_left _ A12).trans
    ((le_max_left _ A13).trans (le_max_left _ 1)))
  have hAsA12 : A12 ≤ As := (le_max_right _ A12).trans ((le_max_left _ A13).trans (le_max_left _ 1))
  have hAsA13 : A13 ≤ As := (le_max_right _ A13).trans (le_max_left _ 1)
  have hIA : I ≤ A₀ := (le_max_left I Cc).trans ((le_max_left _ M1).trans
    ((le_max_left _ Az).trans (le_max_left _ 1)))
  have hCA : Cc ≤ A₀ := (le_max_right I Cc).trans ((le_max_left _ M1).trans
    ((le_max_left _ Az).trans (le_max_left _ 1)))
  have hMA : M1 ≤ A₀ := (le_max_right _ M1).trans ((le_max_left _ Az).trans (le_max_left _ 1))
  have hAzA : Az ≤ A₀ := (le_max_right _ Az).trans (le_max_left _ 1)
  refine ⟨?_, ?_⟩
  · refine le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    exact Hz p hpD hpγ (by rw [hpA]; exact hAzA) P hn z hz
  · intro j hj
    obtain ⟨H, hH⟩ := DFGPS.exists_isCircleAvgVersion hh
    have h3 := H8 P hh ps hsD z j
    have hIn := (H10 ps hsD hsγ hAsA10 P hh (μ := P.map h) rfl z j).1
    have hOut := (H11' L₀ (le_max_left _ _) ps hsD hsγ hAsA11 P hh (μ := P.map h) rfl z j).1
    have hDagP := H12 P hh hH ps hsD hsγ hAsA12 z j hj
    have hc6 := H13 P hh ps rfl hAsA13 z j hj
    have hHH' := hHH ps hsγ hsD P hn z j hj
    have hDag' := hDag ps hsγ hsD κ P hh hH z j hj
    have hC10' := hC10 ps hsγ hsD P hn rfl z j hj
    have hpA' : p.A = A₀ := hpA
    have hconst := prop48_hconst p (γ := γ) (As := As) (α := α) (αp := αp) (κ := κ) hξ hpγ hAs0 hκ1
      (by rw [hpA']; exact hIA) (by rw [hpA']; exact hCA) (le_trans hMA hK) hj
    have step := prop48_step hγ0 hγ2 hD hh hH ps p hsD hsγ hpD hpγ (by rw [hpα]) hAs0 hξ αp (by simpa [ps] using hαpα) hαp0 hκ1
      (by rw [hpA']; exact hIA) (le_trans hIA hK) hj hconst
      (S := RN.goodSet (Trace.canLo A₀) (Trace.canHi A₀) L₀)
      (RN.measurableSet_goodSet (Trace.measurable_canLo A₀) (Trace.measurable_canHi A₀) L₀) z
      (μ := P.map h) rfl hp0 h3 hIn hOut hDagP hHH' hDag' hC10'
    rw [hpA', hpα]
    have hb : min (1 / 2) ((p0 / 2) * m) * (epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + ζ) ≤
        (p0 / 2) * (epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + o j) := by
      have h1 := hmabs j hj
      have hrp : 0 ≤ (epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + ζ) := Real.rpow_nonneg (hr0 j).le _
      calc _ ≤ ((p0 / 2) * m) * (epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + ζ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hrp
        _ = (p0 / 2) * (m * (epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + ζ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ENNReal.ofReal (min (1 / 2) ((p0 / 2) * m) * (epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + ζ))
        ≤ ENNReal.ofReal ((p0 / 2) * (epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + o j)) :=
          ENNReal.ofReal_le_ofReal hb
      _ = ENNReal.ofReal (p0 / 2) * ENNReal.ofReal ((epsJ j / epsJ (j - 1)) ^ (α ^ 2 / 2 + o j)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (p0 / 2) * P (h ⁻¹' Ecirc ps z j) := mul_le_mul' le_rfl hc6
      _ ≤ _ := step

end LQGBallBdyDim
