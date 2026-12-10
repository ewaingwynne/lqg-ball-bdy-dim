import LQGBallBdyDim.Internal.Sec4.Sec42.BallSigma
import LQGBallBdyDim.Internal.Sec4.Sec42.AeSigma
import LQGBallBdyDim.Internal.Sec6.Trace.Canon7

/-!
# §4.2: locality inputs of Lemmas 4.11-4.13 (the measurability statement (4.10))

Gwynne, arXiv:1909.08588, §4.1.3 (`source/paper.txt` L1612-L1620) and the proof of Lemma 4.11.

* `Meas410 p μ c7 P h` is the paper's measurability statement (4.10) (consequence of Lemmas 4.3 and 4.6):
  `E^n_m(z) ∈ σ((h - h_{ε_{m-1}}(z))|_{A_{ε_n,ε_{m-1}}(z)})` for `1 ≤ m` and
  `E^n(z) ∈ σ(h|_{A_{ε_n,ε_0}(z)})` for `1 ≤ n`, as events a.s. (`AEEventIn`).  `E_{z,j}` itself (Lemma 4.3) is
  `Trace.lemma_4_3`; the locality of `H^{out}_{z,j}`, `H^{in}_{z,j}` (Lemma 4.6) is the only part of (4.10) that
  is not yet in the project, and enters as this explicit hypothesis.
* `Ezm p μ c7 z m` : `E_{z,m}` for `m ≥ 1`, `E_{z,0}` for `m = 0`.
* `aeEventIn_Ezm_out`, `aeEventIn_En_out`: `E_{z,m}` and `E^m(z)` are a.s. events of `σ(h|_{ℂ∖B_{ε_m}(z)})`.
* `aeEventIn_X_ball` : `E^n_{m+2}(z) ∩ E_{z,m+1}` is a.s. an event of `σ((h - h_{ε_m}(z))|_{B_{ε_m/3}(z)})`.
-/

set_option warn.classDefReducibility false
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter
open scoped ENNReal
open LQGMetric.Blueprint (AEEventIn fieldSigma fieldSigmaClosed annulus ballO nbhdO)

namespace LQGBallBdyDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

set_option linter.unusedSectionVars false

/-- **(4.10)** as an explicit hypothesis (see the module docstring). -/
structure Meas410 (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (P : Measure Ω)
    (h : Ω → DistC) : Prop where
  enm : ∀ (z : ℂ) (n m : ℕ), 1 ≤ m →
    AEEventIn P (fieldSigma (fun ω => centerAt (epsJ (m - 1)) z (h ω)) (annulus z (epsJ n) (epsJ (m - 1))))
      (h ⁻¹' Enm p μ c7 n m z)
  en : ∀ (z : ℂ) (n : ℕ), 1 ≤ n →
    AEEventIn P (fieldSigma h (annulus z (epsJ n) (epsJ 0))) (h ⁻¹' En p μ c7 n z)

/-- `E_{z,m}`: `E_{z,0}` for `m = 0`, `E_{z,m}` for `m ≥ 1` -/
def Ezm (p : EvPar) (μ : Measure DistC) (c7 : Set (DistOn (ballO 0 (1 / 3)))) (z : ℂ) : ℕ → Set DistC
  | 0 => Ez0 p μ z
  | j + 1 => Ezj p μ c7 z (j + 1)

/-- the open exterior of the closed ball -/
def extO (z : ℂ) (ε : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨(closedBall z ε)ᶜ, isClosed_closedBall.isOpen_compl⟩

theorem fieldSigma_le_outSig {h : Ω → DistC} (z : ℂ) {ε : ℝ} (V : TopologicalSpace.Opens ℂ)
    (hV : (V : Set ℂ) ⊆ ((ballO z ε : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ) :
    fieldSigma h V ≤ Trace.outSig h z ε := by
  unfold Trace.outSig fieldSigmaClosed
  refine le_iInf₂ fun δ hδ => GM.fieldSigma_mono h ?_
  intro w hw
  exact Metric.self_subset_thickening hδ _ (hV hw)

theorem comap_ballSigma_eq (h : Ω → DistC) (z : ℂ) (j : ℕ) :
    MeasurableSpace.comap h (ballSigma z j) =
      fieldSigma (fun ω => centerAt (epsJ (j - 1)) z (h ω)) (ballO z (epsJ (j - 1) / 3)) := by
  unfold ballSigma fieldSigma
  rw [MeasurableSpace.comap_comp]; rfl

theorem annulus_le_extO {z : ℂ} {a b ε : ℝ} (h : ε ≤ a) : annulus z a b ≤ extO z ε := by
  intro w hw
  have : a < ‖w - z‖ := hw.1
  show w ∈ (closedBall z ε)ᶜ
  simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le]
  linarith

theorem extO_le_compl_ball (z : ℂ) (ε : ℝ) :
    ((extO z ε : TopologicalSpace.Opens ℂ) : Set ℂ) ⊆ ((ballO z ε : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ := by
  intro w hw hb
  exact hw (ball_subset_closedBall hb)

/-! ### `E_{z,m}` is outside -/

theorem aeEventIn_Ezj_out {h : Ω → DistC} [IsProbabilityMeasure P] (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (L : ℝ) (z : ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    AEEventIn P (Trace.outSig h z (epsJ m)) (h ⁻¹' Ezj p μ (Trace.c7can p.A L) z m) := by
  have h1 := Trace.lemma_4_3 p hD hh μ L z hm
  rw [comap_annSigma_eq] at h1
  have hlt := epsJ_lt_third hm
  have hn := epsJ_nineteen hm
  have hp := epsJ_pos m
  have hp' := epsJ_pos (m - 1)
  refine aeEventIn_mono (fieldSigma_le_outSig z (extO z (epsJ m)) (extO_le_compl_ball z _)) ?_
  refine aeEventIn_of_le_aeSigma ?_ h1
  refine fieldSigma_centre_le_raw hh z (a := epsJ (m - 1)) (s := epsJ (m - 1) / 2) (t := 2 * epsJ (m - 1))
    (by linarith) (by linarith) (by linarith) _ _ ?_ ?_
  · exact annulus_le_extO le_rfl
  · exact annulus_le_extO (by linarith)

/-- a circle pairing with a continuous weight is measurable for the field outside the ball -/
theorem measurable_circlePair_outside (h : Ω → DistC) (z : ℂ) {ρ : ℝ} (_hρ : 0 < ρ) {w : ℝ → ℝ}
    (hw : Continuous w) :
    Measurable[Trace.outSig h z ρ] fun ω => circlePair (h ω) z ρ w := by
  intro s hs
  unfold Trace.outSig fieldSigmaClosed
  rw [MeasurableSpace.measurableSet_iInf]
  intro ε
  rw [MeasurableSpace.measurableSet_iInf]
  intro hε
  have hsub : sphere z |ρ| ⊆ ((ballO z ρ : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ := by
    intro x hx hxb
    have h1 : dist x z = |ρ| := hx
    have h2 : dist x z < ρ := hxb
    linarith [le_abs_self ρ]
  have hle : nbhdO ε (sphere z |ρ|) ≤ nbhdO ε ((ballO z ρ : TopologicalSpace.Opens ℂ) : Set ℂ)ᶜ :=
    fun _ hx => Metric.thickening_subset_of_subset ε hsub hx
  exact GM.fieldSigma_mono h hle _ (measurable_circlePair_fieldSigma h z ρ hw hε hs)

theorem measurable_trace_outside (h : Ω → DistC) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Measurable[Trace.outSig h z ρ] fun ω =>
      ((circleAvg (h ω) ρ z, fun k => cmode (h ω) z ρ k), fun k => smode (h ω) z ρ k) := by
  letI : MeasurableSpace Ω := Trace.outSig h z ρ
  refine Measurable.prodMk (Measurable.prodMk ?_ (measurable_pi_iff.2 fun k => ?_))
    (measurable_pi_iff.2 fun k => ?_)
  · exact Trace.measurable_circleAvg_outside h z
  · have := measurable_circlePair_outside h z hρ (w := fun θ => Real.cos (k * θ)) (by fun_prop)
    exact this.const_mul 2
  · have := measurable_circlePair_outside h z hρ (w := fun θ => Real.sin (k * θ)) (by fun_prop)
    exact this.const_mul 2

theorem aeEventIn_Ez0_out {h : Ω → DistC} (p : EvPar) (μ : Measure DistC) (z : ℂ) :
    AEEventIn P (Trace.outSig h z (epsJ 0)) (h ⁻¹' Ez0 p μ z) := by
  have hT := measurable_trace_outside h z (epsJ_pos 0)
  obtain ⟨T, hT', e⟩ := measurableSet_Ez0_traceSigma p μ z
  refine ⟨h ⁻¹' Ez0 p μ z, ?_, Filter.EventuallyEq.rfl⟩
  rw [← e]
  exact hT hT'

theorem aeEventIn_Ezm_out {h : Ω → DistC} [IsProbabilityMeasure P] (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (L : ℝ) (z : ℂ)
    (m : ℕ) :
    AEEventIn P (Trace.outSig h z (epsJ m)) (h ⁻¹' Ezm p μ (Trace.c7can p.A L) z m) := by
  cases m with
  | zero => exact aeEventIn_Ez0_out p μ z
  | succ j => exact aeEventIn_Ezj_out p hD hh μ L z (Nat.le_add_left 1 j)

theorem aeEventIn_En_out {h : Ω → DistC} {p : EvPar} {μ : Measure DistC}
    {c7 : Set (DistOn (ballO 0 (1 / 3)))} (hM : Meas410 p μ c7 P h) (z : ℂ) (m : ℕ) :
    AEEventIn P (Trace.outSig h z (epsJ m)) (h ⁻¹' En p μ c7 m z) := by
  cases m with
  | zero => rw [En_zero]; exact aeEventIn_Ez0_out p μ z
  | succ j =>
    exact aeEventIn_mono (fieldSigma_le_outSig z _
      (fun w hw => extO_le_compl_ball z _ (annulus_le_extO (le_refl (epsJ (j + 1))) hw)))
      (hM.en z (j + 1) (by omega))

/-- `E^n_{m+2}(z) ∩ E_{z,m+1}` is a.s. an event of `σ((h - h_{ε_m}(z))|_{B_{ε_m/3}(z)})` -/
theorem aeEventIn_X_ball {h : Ω → DistC} [IsProbabilityMeasure P] (p : EvPar)
    (hD : IsStrongLQGMetric p.γ p.D) (hh : IsWholePlaneGFF h P) (μ : Measure DistC) (L : ℝ)
    (hM : Meas410 p μ (Trace.c7can p.A L) P h) (z : ℂ) (m n : ℕ) :
    AEEventIn P (MeasurableSpace.comap h (ballSigma z (m + 1)))
      (h ⁻¹' (Enm p μ (Trace.c7can p.A L) n (m + 2) z ∩ Ezj p μ (Trace.c7can p.A L) z (m + 1))) := by
  have hε := epsJ_pos m
  have hε1 := epsJ_pos (m + 1)
  have h19 := epsJ_succ_mul_le m
  rw [preimage_inter, comap_ballSigma_eq]
  refine aeEventIn_inter' ?_ ?_
  · have h1 := hM.enm z n (m + 2) (by omega)
    have e : m + 2 - 1 = m + 1 := rfl
    rw [e] at h1
    simp only [Nat.add_sub_cancel]
    refine aeEventIn_of_le_aeSigma ?_ h1
    refine fieldSigma_centre_le hh z (a := epsJ (m + 1)) (b := epsJ m) (s := epsJ (m + 1) / 2)
      (t := epsJ m / 3) (by linarith) (by linarith) (by linarith) (by linarith) _ _ ?_ ?_
    · intro w hw
      have : ‖w - z‖ < epsJ (m + 1) := hw.2
      show w ∈ Metric.ball z (epsJ m / 3)
      rw [mem_ball_iff_norm]
      linarith
    · intro w hw
      have : ‖w - z‖ < epsJ m / 3 := hw.2
      show w ∈ Metric.ball z (epsJ m / 3)
      rwa [mem_ball_iff_norm]
  · have h1 := Trace.lemma_4_3 p hD hh μ L z (j := m + 1) (by omega)
    rw [comap_annSigma_eq] at h1
    simp only [Nat.add_sub_cancel] at h1 ⊢
    refine aeEventIn_mono (GM.fieldSigma_mono _ ?_) h1
    intro w hw
    have : ‖w - z‖ < epsJ m / 3 := hw.2
    show w ∈ Metric.ball z (epsJ m / 3)
    rwa [mem_ball_iff_norm]

end LQGBallBdyDim
