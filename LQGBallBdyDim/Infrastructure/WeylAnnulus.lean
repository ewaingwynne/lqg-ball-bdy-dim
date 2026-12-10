import LQGMetric.Metric.WeylLQG
import LQGMetric.Metric.InternalC
import LQGMetric.Blueprint.M2Defs

/-!
# Weyl scaling across a round annulus: the near-minimizing-path comparison

Deterministic core of Gwynne, arXiv:1909.08588, Lemma 2.5 (route AUTO-5, `lem:2.5#route-nearmin`).
The base defines `weylScale ξ f D z w` (GM (1.6)) as the infimum, over `D`-length-parametrized
paths `P : [0, L] → ℂ` from `z` to `w`, of the weighted length `∫₀ᴸ e^{ξ f (P t)} dt`.  This is the
weighted length of the S1-20 route, so no length measure is needed: a path of the infimum is already
parametrized by `D`-length, and its weighted length is a plain Lebesgue integral on `[0, L]`.

* `exists_annulus_crossing`: a continuous path from the closed disc `{|· - c| ≤ r}` to the
  complement of the open disc `{|· - c| < ρ}` (with `r < ρ`) contains a piece `P|[τ, σ]` inside the
  closed round annulus `{r ≤ |· - c| ≤ ρ}` joining the circle of radius `r` to that of radius `ρ`.
* `weylScale_add_le_annulus`: if `ξ f ≤ ξ g` everywhere, `ξ f ≡ a`, `ξ g ≡ b` on the annulus
  (`a ≤ b`) and `κ` is a lower bound of the `D`-distance between the two boundary circles, then
  `(e^{ξ f}·D)(z, w) + (e^b - e^a) κ ≤ (e^{ξ g}·D)(z, w)` for `z` in the inner closed disc and `w`
  outside the outer open disc.  (With `f = x φ`, `g = y φ`, `φ = 1` on the annulus this is (2.12).)
* `weylScale_le_mul_of_le`: if `ξ g ≤ k + ξ f` then `e^{ξ g}·D ≤ e^k · e^{ξ f}·D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace LQGBallBdyDim

/-- A continuous path from the closed disc of radius `r` around `c` to the complement of the open
disc of radius `ρ > r` has a sub-interval `[τ, σ]` on which it stays in the closed annulus
`{r ≤ |· - c| ≤ ρ}`, starting on the inner circle and ending on the outer circle. -/
theorem exists_annulus_crossing {P : ℝ → ℂ} {L : ℝ} {c : ℂ} {r ρ : ℝ} (hrρ : r < ρ)
    (hL : 0 ≤ L) (hP : ContinuousOn P (Icc 0 L)) (h0 : ‖P 0 - c‖ ≤ r) (h1 : ρ ≤ ‖P L - c‖) :
    ∃ τ σ : ℝ, 0 ≤ τ ∧ τ < σ ∧ σ ≤ L ∧ ‖P τ - c‖ = r ∧ ‖P σ - c‖ = ρ ∧
      ∀ t ∈ Icc τ σ, r ≤ ‖P t - c‖ ∧ ‖P t - c‖ ≤ ρ := by
  set g : ℝ → ℝ := fun t => ‖P t - c‖ with hg
  have hgc : ContinuousOn g (Icc 0 L) := (hP.sub continuousOn_const).norm
  -- first hitting time of the outer circle
  set S : Set ℝ := Icc 0 L ∩ g ⁻¹' Ici ρ with hS
  have hSc : IsClosed S := hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨L, ⟨hL, le_rfl⟩, h1⟩
  have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hσS : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set σ := sInf S with hσ
  have hσL : σ ≤ L := hσS.1.2
  have hσ0 : 0 ≤ σ := hσS.1.1
  have hgσ : ρ ≤ g σ := hσS.2
  have hbefore : ∀ t ∈ Icc 0 σ, g t = ρ → t = σ := by
    intro t ht hgt
    have : t ∈ S := ⟨⟨ht.1, ht.2.trans hσL⟩, hgt.ge⟩
    exact le_antisymm ht.2 (csInf_le hSb this)
  have hgσ' : g σ = ρ := by
    have hmem : ρ ∈ Icc (g 0) (g σ) := ⟨by simpa [hg] using h0.trans hrρ.le, hgσ⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hσ0 (hgc.mono (Icc_subset_Icc le_rfl hσL)) hmem
    rw [← hbefore t ht hgt]; exact hgt
  have hlt : ∀ t ∈ Ico 0 σ, g t < ρ := by
    intro t ht
    by_contra hcon
    have : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hσL⟩, not_lt.1 hcon⟩
    exact absurd ht.2 (not_lt.2 (csInf_le hSb this))
  -- last time before σ at the inner circle
  set T : Set ℝ := Icc 0 σ ∩ g ⁻¹' Iic r with hT
  have hgc' : ContinuousOn g (Icc 0 σ) := hgc.mono (Icc_subset_Icc le_rfl hσL)
  have hTc : IsClosed T := hgc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨0, ⟨le_rfl, hσ0⟩, h0⟩
  have hTb : BddAbove T := ⟨σ, fun x hx => hx.1.2⟩
  have hτT : sSup T ∈ T := hTc.csSup_mem hTne hTb
  set τ := sSup T with hτ
  have hgτ : g τ ≤ r := hτT.2
  have hτσ : τ ≤ σ := hτT.1.2
  have hτ0 : 0 ≤ τ := hτT.1.1
  have hτσ' : τ < σ := by
    refine lt_of_le_of_ne hτσ fun h => ?_
    have : g τ = ρ := h ▸ hgσ'
    linarith
  have hafter : ∀ t ∈ Ioc τ σ, r < g t := by
    intro t ht
    by_contra hcon
    have : t ∈ T := ⟨⟨hτ0.trans ht.1.le, ht.2⟩, not_lt.1 hcon⟩
    exact absurd ht.1 (not_lt.2 (le_csSup hTb this))
  have hgτ' : g τ = r := by
    have hmem : r ∈ Icc (g τ) (g σ) := ⟨hgτ, by rw [hgσ']; exact hrρ.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hτσ (hgc'.mono (Icc_subset_Icc hτ0 le_rfl)) hmem
    have htT : t ∈ T := ⟨⟨hτ0.trans ht.1, ht.2⟩, hgt.le⟩
    have := le_csSup hTb htT
    have htτ : t = τ := le_antisymm this ht.1
    rw [← htτ]; exact hgt
  refine ⟨τ, σ, hτ0, hτσ', hσL, hgτ', hgσ', fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; exact ⟨hgτ'.ge, hgτ'.le.trans hrρ.le⟩
  · refine ⟨(hafter t ⟨h, ht.2⟩).le, ?_⟩
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h']; exact hgσ'.le
    · exact (hlt t ⟨hτ0.trans ht.1, h'⟩).le

/-- Splitting the integral over `[0, L]` at `τ ≤ σ`. -/
theorem lintegral_Icc_split₃ (G : ℝ → ℝ≥0∞) {τ σ L : ℝ} (h0 : 0 ≤ τ) (hτσ : τ ≤ σ)
    (hσL : σ ≤ L) :
    ∫⁻ t in Icc 0 L, G t =
      (∫⁻ t in Icc 0 τ, G t) + (∫⁻ t in Icc τ σ, G t) + ∫⁻ t in Icc σ L, G t := by
  have e : ∀ a b : ℝ, ∫⁻ t in Icc a b, G t = ∫⁻ t in Ioc a b, G t := fun a b =>
    (setLIntegral_congr Ioc_ae_eq_Icc).symm
  have hA : ∫⁻ t in Ioc 0 σ, G t = (∫⁻ t in Ioc 0 τ, G t) + ∫⁻ t in Ioc τ σ, G t := by
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc h0 hτσ]
  have hB : ∫⁻ t in Ioc 0 L, G t = (∫⁻ t in Ioc 0 σ, G t) + ∫⁻ t in Ioc σ L, G t := by
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (h0.trans hτσ) hσL]
  simp only [e]
  rw [hB, hA]

/-- Time-`s`-to-`t` distance along a `D`-unit-speed path is at most `t - s`. -/
theorem dist_le_of_unitSpeed {D : ContMetric} {P : ℝ → ℂ} {L s t : ℝ}
    (hu : HasUnitSpeedOn (D.pt ∘ P) (Icc 0 L)) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    (hst : s ≤ t) : D.1 (P s, P t) ≤ t - s := by
  have h := edist_le_curveLength (D.pt ∘ P) hst
  rw [curveLength_of_hasUnitSpeedOn hu hs ht] at h
  have h2 : edist (D.pt (P s)) (D.pt (P t)) = ENNReal.ofReal (D.1 (P s, P t)) :=
    edist_dist _ _
  simp only [Function.comp_apply] at h
  rw [h2] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h

/-- **Near-minimizing comparison across a round annulus** (paper (2.12), AUTO-5 route, S1-20). -/
theorem weylScale_add_le_annulus (D : ContMetric) {ξ : ℝ} {f g : C(ℂ, ℝ)} {c : ℂ}
    {r ρ a b κ : ℝ} (hrρ : r < ρ) (hfg : ∀ w, ξ * f w ≤ ξ * g w)
    (hf : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → ξ * f w = a)
    (hg : ∀ w, r ≤ ‖w - c‖ → ‖w - c‖ ≤ ρ → ξ * g w = b) (hab : a ≤ b)
    (hκ : ∀ u v : ℂ, ‖u - c‖ = r → ‖v - c‖ = ρ → κ ≤ D.1 (u, v))
    {z w : ℂ} (hz : ‖z - c‖ ≤ r) (hw : ρ ≤ ‖w - c‖) :
    weylScale ξ f D z w + ENNReal.ofReal ((Real.exp b - Real.exp a) * κ) ≤
      weylScale ξ g D z w := by
  rw [← weylScaleOn_univ, ← weylScaleOn_univ]
  refine le_weylScaleOn fun L P hL hc hu h0 h1 _ => ?_
  have hcP : ContinuousOn P (Icc 0 L) := (continuous_weylToC D).comp_continuousOn hc
  obtain ⟨τ, σ, hτ0, hτσ, hσL, hPτ, hPσ, hA⟩ :=
    exists_annulus_crossing hrρ hL hcP (h0 ▸ hz) (h1 ▸ hw)
  have hWf : weylScaleOn ξ f D univ z w ≤
      ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * f (P t))) :=
    weylScaleOn_le hL hc hu h0 h1 (fun _ _ => mem_univ _)
  rw [lintegral_Icc_split₃ _ hτ0 hτσ.le hσL] at hWf ⊢
  set s : ℝ := σ - τ with hs
  have hspos : 0 ≤ s := by rw [hs]; linarith
  have hmidf : ∫⁻ t in Icc τ σ, ENNReal.ofReal (Real.exp (ξ * f (P t))) =
      ENNReal.ofReal (Real.exp a) * ENNReal.ofReal s := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ENNReal.ofReal (Real.exp a))
      (fun t ht => by rw [hf _ (hA t ht).1 (hA t ht).2]), setLIntegral_const, Real.volume_Icc]
  have hmidg : ∫⁻ t in Icc τ σ, ENNReal.ofReal (Real.exp (ξ * g (P t))) =
      ENNReal.ofReal (Real.exp b) * ENNReal.ofReal s := by
    rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ENNReal.ofReal (Real.exp b))
      (fun t ht => by rw [hg _ (hA t ht).1 (hA t ht).2]), setLIntegral_const, Real.volume_Icc]
  have hpt : ∀ t, ENNReal.ofReal (Real.exp (ξ * f (P t))) ≤
      ENNReal.ofReal (Real.exp (ξ * g (P t))) := fun t =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hfg _))
  have h1' : ∫⁻ t in Icc 0 τ, ENNReal.ofReal (Real.exp (ξ * f (P t))) ≤
      ∫⁻ t in Icc 0 τ, ENNReal.ofReal (Real.exp (ξ * g (P t))) := lintegral_mono hpt
  have h3' : ∫⁻ t in Icc σ L, ENNReal.ofReal (Real.exp (ξ * f (P t))) ≤
      ∫⁻ t in Icc σ L, ENNReal.ofReal (Real.exp (ξ * g (P t))) := lintegral_mono hpt
  rw [hmidf] at hWf
  rw [hmidg]
  have hκs : κ ≤ s := by
    have := dist_le_of_unitSpeed hu (s := τ) (t := σ) ⟨hτ0, by linarith⟩ ⟨by linarith, hσL⟩
      hτσ.le
    exact (hκ _ _ hPτ hPσ).trans this
  have hδ : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.2 (Real.exp_le_exp.2 hab)
  have hcs : ENNReal.ofReal ((Real.exp b - Real.exp a) * κ) ≤
      ENNReal.ofReal (Real.exp b - Real.exp a) * ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul hδ]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hκs hδ)
  have hexp : ENNReal.ofReal (Real.exp b) =
      ENNReal.ofReal (Real.exp a) + ENNReal.ofReal (Real.exp b - Real.exp a) := by
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hδ]; congr 1; ring
  set Ag := (∫⁻ t in Icc 0 τ, ENNReal.ofReal (Real.exp (ξ * g (P t)))) +
    ∫⁻ t in Icc σ L, ENNReal.ofReal (Real.exp (ξ * g (P t))) with hAg
  have hWf' : weylScaleOn ξ f D univ z w ≤ Ag + ENNReal.ofReal (Real.exp a) * ENNReal.ofReal s := by
    refine hWf.trans ?_
    calc _ = ((∫⁻ t in Icc 0 τ, ENNReal.ofReal (Real.exp (ξ * f (P t)))) +
          ∫⁻ t in Icc σ L, ENNReal.ofReal (Real.exp (ξ * f (P t)))) +
          ENNReal.ofReal (Real.exp a) * ENNReal.ofReal s := by ring
      _ ≤ _ := add_le_add (add_le_add h1' h3') le_rfl
  calc weylScaleOn ξ f D univ z w + ENNReal.ofReal ((Real.exp b - Real.exp a) * κ)
      ≤ (Ag + ENNReal.ofReal (Real.exp a) * ENNReal.ofReal s) +
        ENNReal.ofReal (Real.exp b - Real.exp a) * ENNReal.ofReal s := add_le_add hWf' hcs
    _ = Ag + ENNReal.ofReal (Real.exp b) * ENNReal.ofReal s := by rw [hexp]; ring
    _ = _ := by rw [hAg]; ring

/-- If `ξ g ≤ k + ξ f` pointwise then `e^{ξ g}·D ≤ e^k · (e^{ξ f}·D)`. -/
theorem weylScale_le_mul_of_le (D : ContMetric) {ξ : ℝ} {f g : C(ℂ, ℝ)} {k : ℝ}
    (hfg : ∀ w, ξ * g w ≤ k + ξ * f w) (z w : ℂ) :
    weylScale ξ g D z w ≤ ENNReal.ofReal (Real.exp k) * weylScale ξ f D z w := by
  have hK0 : ENNReal.ofReal (Real.exp k) ≠ 0 := by
    simpa using Real.exp_pos k
  have hKt : ENNReal.ofReal (Real.exp k) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_le_iff hK0 hKt, ← weylScaleOn_univ, ← weylScaleOn_univ]
  refine le_weylScaleOn fun L P hL hc hu h0 h1 _ => ?_
  have hWg : weylScaleOn ξ g D univ z w ≤
      ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * g (P t))) :=
    weylScaleOn_le hL hc hu h0 h1 (fun _ _ => mem_univ _)
  have hint : ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * g (P t))) ≤
      ENNReal.ofReal (Real.exp k) * ∫⁻ t in Icc 0 L, ENNReal.ofReal (Real.exp (ξ * f (P t))) := by
    rw [← lintegral_const_mul' _ _ hKt]
    refine lintegral_mono fun t => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hfg _)
  calc (ENNReal.ofReal (Real.exp k))⁻¹ * weylScaleOn ξ g D univ z w
      ≤ (ENNReal.ofReal (Real.exp k))⁻¹ *
        (ENNReal.ofReal (Real.exp k) * ∫⁻ t in Icc 0 L,
          ENNReal.ofReal (Real.exp (ξ * f (P t)))) := by gcongr; exact hWg.trans hint
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKt, one_mul]

end LQGBallBdyDim
