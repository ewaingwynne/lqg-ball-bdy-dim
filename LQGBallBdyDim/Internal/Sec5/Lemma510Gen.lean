import LQGBallBdyDim.Internal.Sec5.Lemma55FC
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinDistC
import LQGBallBdyDim.Infrastructure.GFF.CameronMartinRandomShift
import LQGBallBdyDim.Internal.Sec2.Thm29.Invariance

/-!
# Lemma 5.10 (generic form): `P[B ∩ F_C] ≥ c` for events `B` that do not see the annulus `A_{5/6,7/8}(0)`

Gwynne, arXiv:1909.08588, Lemma 5.10 (`source/paper.txt` L2490-L2520), audit S3-07.

The paper deduces `P[E^1(z) ∩ F_C] ≳ 1` from `P[E^1(z)] ≥ c₀` and `P[F_C] > 0` through the Markov property of
the GFF and mutual absolute continuity of the conditional law; as audit S3-07 notes this gives positivity for each
`z` but not a `z`-uniform constant.  We use instead the Cameron-Martin shift `h ↦ h + tψ` (Lemma A.2) by a large
plateau bump `ψ` supported in `{0.81 < |w| < 0.9}` (`plateauPsi`), which gives a constant depending only on `C`, `c₀`
and the law of `(h, D_h)`:

* `B` is a Borel event with `P[h ∈ B] ≥ c₀` that is invariant under `g ↦ g + tψ` (`B ∈ σ(h|_{B_{2/3}(0)})` up to
  null sets, `ψ = 0` there);
* `F_C(h + tψ)` has probability `≥ 1 - η` for `t` large (`ofReal_le_setDist_plateau`, `D_h(∂B_{0.84}, ∂B_{0.86}) > 0`);
* the density `ρ = exp((g, tψ)_∇ - t²(ψ,ψ)_∇/2)` of `law(h + tψ)` w.r.t. `law(h)` is `≤ M` outside a set of
  `law(h + tψ)`-measure `≤ η`;
* hence `c₀ ≤ P[h + tψ ∈ B] ≤ M P[h ∈ B ∩ F_C] + 2η`.

`exists_const_inter_FC` is the result; the constant `c` depends only on `(c₀, C, p)` and `P` through its law.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

theorem exists_nat_measure_le {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {r : X → ℝ} (hr : Measurable r) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ M : ℕ, ν {x | (M : ℝ) < r x} ≤ η := by
  set s : ℕ → Set X := fun M => {x | (M : ℝ) < r x} with hs
  have hsm : ∀ M, MeasurableSet (s M) := fun M => measurableSet_lt measurable_const hr
  have hanti : Antitone s := fun a b hab x (hx : (b : ℝ) < r x) => show (a : ℝ) < r x from lt_of_le_of_lt (Nat.cast_le.2 hab) hx
  have hinter : (⋂ M, s M) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, hs, mem_ofPred_eq, not_lt]
    obtain ⟨M, hM⟩ := exists_nat_ge (r x)
    exact ⟨M, hM⟩
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun M => (hsm M).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hη))).exists
  exact ⟨M, hM.le⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistC} {p : EvPar}

theorem measurable_annulusGap_comp (hD : Measurable p.D) (hh : Measurable h) (c : ℂ) (r ρ : ℝ) :
    Measurable fun ω => annulusGap (p.D (h ω)) c r ρ :=
  ENNReal.measurable_toReal.comp ((GM.measurable_setDist _ _).comp (hD.comp hh))

/-- the shifted field `h + tψ` leaves `F_C` with small probability for large `t` -/
theorem exists_plateau_shift_FC_le [IsProbabilityMeasure P] (hh : IsWholePlaneGFF h P)
    (hD : IsStrongLQGMetric p.γ p.D) (hγ : 0 < p.γ) (C : ℝ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧
      P {ω | addFun (h ω) (t • testCont plateauPsi) ∉ FC p C} ≤ η := by
  have hξ : 0 < xiGamma p.γ := DG.xiGamma_pos hγ
  set κ : Ω → ℝ := fun ω => annulusGap (p.D (h ω)) 0 (21 / 25) (43 / 50) with hκ
  have hκm : Measurable κ := measurable_annulusGap_comp hD.measurable hh.measurable 0 _ _
  have hκpos : ∀ ω, 0 < κ ω := fun ω => annulusGap_pos _ (by norm_num) (by norm_num)
  have hr : Measurable fun ω => C / κ ω := measurable_const.div hκm
  obtain ⟨M, hM⟩ := exists_nat_measure_le P hr hη
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (M : ℝ) + 1 ≤ Real.exp (xiGamma p.γ * k) := by
    have := (Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos hξ).2 tendsto_natCast_atTop_atTop)).eventually_ge_atTop ((M : ℝ) + 1)
    exact this.exists
  refine ⟨k, Nat.cast_nonneg k, le_trans (measure_mono_ae ?_) hM⟩
  filter_upwards [ae_weylAt hD P (GM.Tight.isGFFPlusCont_of_wp hh) p rfl rfl] with ω hW hbad
  have hkk := ofReal_le_setDist_plateau hW (t := (k : ℝ)) (Nat.cast_nonneg k) hξ.le
  by_contra hcon
  apply hbad
  show ENNReal.ofReal C ≤ _
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hkk
  have hκω := hκpos ω
  have h1 : C ≤ (Real.exp (xiGamma p.γ * k) - 1) * κ ω := by
    have h2 : C / κ ω ≤ (M : ℝ) := not_lt.1 hcon
    have h3 : C ≤ (M : ℝ) * κ ω := by rwa [div_le_iff₀ hκω] at h2
    nlinarith
  exact h1


/-- the density bound: `ν(S) ≤ M μ(S) + ν{ρ > M}` for `ν = μ.withDensity ρ` -/
theorem withDensity_le_const_add {X : Type*} [MeasurableSpace X] (μ : Measure X) {ρ : X → ℝ}
    (hρ : Measurable ρ) (M : ℝ) (_hM : 0 ≤ M) {S : Set X} (hS : MeasurableSet S) :
    (μ.withDensity fun g => ENNReal.ofReal (ρ g)) S ≤
      ENNReal.ofReal M * μ S + (μ.withDensity fun g => ENNReal.ofReal (ρ g)) {g | M < ρ g} := by
  have hρ' : Measurable fun g => ENNReal.ofReal (ρ g) := ENNReal.measurable_ofReal.comp hρ
  have hT : MeasurableSet {g | M < ρ g} := measurableSet_lt measurable_const hρ
  rw [withDensity_apply _ hS, withDensity_apply _ hT]
  have hpt : ∀ g, ENNReal.ofReal (ρ g) ≤
      ENNReal.ofReal M + {g | M < ρ g}.indicator (fun g => ENNReal.ofReal (ρ g)) g := by
    intro g
    by_cases hg : M < ρ g
    · rw [indicator_of_mem (show g ∈ {g | M < ρ g} from hg)]; exact le_add_self
    · rw [indicator_of_notMem (show g ∉ {g | M < ρ g} from hg), add_zero]
      exact ENNReal.ofReal_le_ofReal (not_lt.1 hg)
  calc ∫⁻ g in S, ENNReal.ofReal (ρ g) ∂μ
      ≤ ∫⁻ g in S, (ENNReal.ofReal M + {g | M < ρ g}.indicator (fun g => ENNReal.ofReal (ρ g)) g) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal M * μ S + ∫⁻ g in S, {g | M < ρ g}.indicator (fun g => ENNReal.ofReal (ρ g)) g ∂μ := by
        rw [lintegral_add_right _ (hρ'.indicator hT), setLIntegral_const]
    _ ≤ ENNReal.ofReal M * μ S + ∫⁻ g, {g | M < ρ g}.indicator (fun g => ENNReal.ofReal (ρ g)) g ∂μ :=
        add_le_add le_rfl (setLIntegral_le_lintegral _ _)
    _ = _ := by rw [lintegral_indicator hT]

/-- **Lemma 5.10, generic form.** -/
theorem exists_const_inter_FC [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P)
    (hD : IsStrongLQGMetric p.γ p.D) (hγ : 0 < p.γ) (C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : Set DistC, MeasurableSet B →
      (∀ (g : DistC) (t : ℝ), 0 ≤ t → (addFun g (t • testCont plateauPsi) ∈ B ↔ g ∈ B)) →
      ENNReal.ofReal c₀ ≤ P.map h B → ENNReal.ofReal c ≤ P.map h (B ∩ FC p C) := by
  have hη : ENNReal.ofReal (c₀ / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨t, ht0, ht⟩ := exists_plateau_shift_FC_le hh.1 hD hγ C hη
  set φ : TestC := t • plateauPsi with hφdef
  have hφ : Real.circleAverage (testCont φ) 0 1 = 0 :=
    circleAverage_testCont_eq_zero_of_sphere fun x hx => by
      show t * plateauPsi x = 0
      rw [plateauPsi_sphere x hx, mul_zero]
  have hmeas : Measurable fun ω => addFun (h ω) (testCont φ) :=
    (measurable_addFun_left _).comp hh.1.measurable
  set μ : Measure DistC := P.map h with hμ
  set ν : Measure DistC := P.map fun ω => addFun (h ω) (testCont φ) with hν
  have hνd : ν = μ.withDensity fun g => ENNReal.ofReal (cmDensityC φ g) :=
    map_addFun_eq_withDensity hh hφ
  have : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.map_apply hmeas MeasurableSet.univ]; simp⟩
  have hρm : Measurable (cmDensityC φ) := measurable_cmDensityC φ
  obtain ⟨M, hM⟩ := exists_nat_measure_le ν hρm hη
  refine ⟨c₀ / 2 / ((M : ℝ) + 1), by positivity, fun B hB hinv hc => ?_⟩
  have hFC : MeasurableSet (FC p C) := measurableSet_FC hD.measurable C
  have hS : MeasurableSet (B ∩ FC p C) := hB.inter hFC
  -- `ν B = μ B`
  have h1 : ν B = μ B := by
    rw [hν, hμ, Measure.map_apply hmeas hB, Measure.map_apply hh.1.measurable hB]
    congr 1
    ext ω
    simp only [mem_preimage]
    have := hinv (h ω) t ht0
    rw [hφdef, testCont_smul_eq]
    exact this
  -- `ν (FCᶜ) ≤ η`
  have h2 : ν (FC p C)ᶜ ≤ ENNReal.ofReal (c₀ / 4) := by
    rw [hν, Measure.map_apply hmeas hFC.compl]
    refine le_trans (le_of_eq ?_) ht
    congr 1
  have h3 : ν B ≤ ν (B ∩ FC p C) + ν (FC p C)ᶜ := by
    calc ν B = ν (B ∩ FC p C) + ν (B \ FC p C) := (measure_inter_add_sdiff B hFC).symm
      _ ≤ _ := add_le_add le_rfl (measure_mono (fun x hx => hx.2))
  have h4 : ν (B ∩ FC p C) ≤ ENNReal.ofReal (M : ℝ) * μ (B ∩ FC p C) + ν {g | (M : ℝ) < cmDensityC φ g} := by
    have := withDensity_le_const_add μ hρm (M : ℝ) (Nat.cast_nonneg M) hS
    rwa [← hνd] at this
  have h5 : ENNReal.ofReal c₀ ≤ ENNReal.ofReal (M : ℝ) * μ (B ∩ FC p C) + (ENNReal.ofReal (c₀ / 4) + ENNReal.ofReal (c₀ / 4)) := by
    calc ENNReal.ofReal c₀ ≤ μ B := hc
      _ = ν B := h1.symm
      _ ≤ ν (B ∩ FC p C) + ν (FC p C)ᶜ := h3
      _ ≤ (ENNReal.ofReal (M : ℝ) * μ (B ∩ FC p C) + ENNReal.ofReal (c₀ / 4)) + ENNReal.ofReal (c₀ / 4) :=
        add_le_add (h4.trans (add_le_add le_rfl hM)) h2
      _ = _ := by rw [add_assoc]
  have hsplit : ENNReal.ofReal c₀ = ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hq : ENNReal.ofReal (c₀ / 4) + ENNReal.ofReal (c₀ / 4) = ENNReal.ofReal (c₀ / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [hq, hsplit, add_comm (ENNReal.ofReal (M : ℝ) * _)] at h5
  have h6 : ENNReal.ofReal (c₀ / 2) ≤ ENNReal.ofReal (M : ℝ) * μ (B ∩ FC p C) :=
    (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 (by rwa [add_comm] at h5)
  have h7 : ENNReal.ofReal (c₀ / 2) ≤ ENNReal.ofReal ((M : ℝ) + 1) * μ (B ∩ FC p C) :=
    h6.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have : ENNReal.ofReal (c₀ / 2 / ((M : ℝ) + 1)) * ENNReal.ofReal ((M : ℝ) + 1) ≤
      μ (B ∩ FC p C) * ENNReal.ofReal ((M : ℝ) + 1) := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hM1.ne', mul_comm]
    exact h7
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 hM1).ne' ENNReal.ofReal_ne_top).1 this


open LQGMetric.Blueprint (AEEventIn fieldSigma)

/-- **Lemma 5.10, locality form.**  There is `c > 0` (depending only on `C`, `c₀` and the law of `(h, D_h)`) such that
for every open `V ⊆ B_{0.81}(0)` and every event `E` which is a.s. determined by `h|_V` with `P[h ∈ E] ≥ c₀`,
`P[h ∈ E ∩ F_C] ≥ c`.  (The `z`-uniformity of Lemma 5.10: `E = E^1(z)`, `V = A_{ε_1,ε_0}(z)`, `|z| < 1/3`.) -/
theorem exists_const_inter_FC_of_loc [IsProbabilityMeasure P] (hh : IsNormalizedWPGFF h P)
    (hD : IsStrongLQGMetric p.γ p.D) (hγ : 0 < p.γ) (C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : TopologicalSpace.Opens ℂ), (∀ w ∈ (V : Set ℂ), ‖w‖ ≤ 81 / 100) →
      ∀ E : Set DistC, AEEventIn P (fieldSigma h V) (h ⁻¹' E) → ENNReal.ofReal c₀ ≤ P (h ⁻¹' E) →
        ENNReal.ofReal c ≤ P (h ⁻¹' (E ∩ FC p C)) := by
  obtain ⟨c, hc0, hc⟩ := exists_const_inter_FC (P := P) hh hD hγ C hc₀
  refine ⟨c, hc0, fun V hV E hloc hE => ?_⟩
  obtain ⟨F, hF, hEF⟩ := hloc
  obtain ⟨S0, hS0, rfl⟩ := hF
  set B : Set DistC := restrictTo V ⁻¹' S0 with hB
  have hBm : MeasurableSet B := measurable_restrictTo V hS0
  have hpre : (fun ω => restrictTo V (h ω)) ⁻¹' S0 = h ⁻¹' B := rfl
  have hinv : ∀ (g : DistC) (t : ℝ), 0 ≤ t → (addFun g (t • testCont plateauPsi) ∈ B ↔ g ∈ B) := by
    intro g t ht
    have : restrictTo V (addFun g (t • testCont plateauPsi)) = restrictTo V g :=
      restrictTo_addFun_of_zero V g _ fun w hw => by
        show t * plateauPsi w = 0
        rw [plateauPsi_eq_zero_inner (hV w hw), mul_zero]
    show restrictTo V (addFun g (t • testCont plateauPsi)) ∈ S0 ↔ restrictTo V g ∈ S0
    rw [this]
  rw [hpre] at hEF
  have hμB : P (h ⁻¹' E) = P.map h B := by
    rw [Measure.map_apply hh.1.measurable hBm]; exact measure_congr hEF
  have := hc B hBm hinv (hμB ▸ hE)
  rw [Measure.map_apply hh.1.measurable (hBm.inter (measurableSet_FC hD.measurable C))] at this
  refine this.trans (le_of_eq (measure_congr ?_).symm)
  have e : h ⁻¹' (B ∩ FC p C) = h ⁻¹' B ∩ h ⁻¹' FC p C := rfl
  rw [e, preimage_inter]
  exact Filter.EventuallyEqSet.inter hEF.symm (Filter.EventuallyEq.refl _ _) |>.symm

end LQGBallBdyDim
