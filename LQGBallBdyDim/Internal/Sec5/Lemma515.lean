import LQGBallBdyDim.Internal.Sec5.WeylCompare
import LQGBallBdyDim.Internal.Foundations.Params
import LQGBallBdyDim.Internal.Sec5.Lemma58

/-!
# Lemma 5.15: near-geodesics avoid the second bump

Gwynne, arXiv:1909.08588, Lemma 5.15 (`source/paper.txt` L2612-L2660, Figure 5), audits S3-12, S3-14, ruling AUTO-11.

If `E_{z,m}(h + f₀)` occurs for some continuous `f₀ : ℂ → [-1, 1]` (only the AUTO-11 form of condition 3 is used)
then there is a deterministic `δ > 0` (depending on `h`, not on `g`) such that for every continuous
`g : ℂ → [-1, 1]` and every continuous path from `u ∉ B_{6ε_m}(z)` to `v ∉ B_{6ε_m}(z)` that enters `B_{4ε_m}(z)`,
the `D_{h+g}`-length of the path is at least `D_{h+g}(u, v) + δ`.

* `geo_away_core` is the metric argument of the paper, written with the crossing times obtained by the intermediate
  value theorem on `t ↦ |P(t) - z|` (the path crosses `∂B_{11 ε_m/2}(z)` before reaching `∂B_{5ε_m}(z)` and after
  leaving `∂B_{4ε_m}(z)`, AUTO-11) and the internal-diameter hypothesis on `∂B_{11ε_m/2}(z)` in `A_{5ε_m,6ε_m}(z)`:
  `D(u,v) + D(∂B_{4ε}, ∂B_{5ε}) ≤ len(P) + c · D(∂B_{4ε}, ∂B_{5ε})`;
* `lemma_5_15_det` passes from `D_{h+f₀}` to `D_{h+g}` by Weyl scaling (`e^{4ξ} /100 < 1` because `ξ < 1`; S3-14b).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

variable {p : EvPar}

theorem geo_away_core (D : ContMetric) {z : ℂ} {ε c : ℝ} (hε : 0 < ε)
    (hB : Blueprint.internalDiam D (sphere z (11 * ε / 2)) (Blueprint.annulus z (5 * ε) (6 * ε) : Set ℂ) ≤
      ENNReal.ofReal c * Blueprint.setDist D (sphere z (4 * ε)) (sphere z (5 * ε)))
    {T : ℝ} {P : ℝ → ℂ} (hP : ContinuousOn P (Icc 0 T))
    (hu : 6 * ε ≤ ‖P 0 - z‖) (hv : 6 * ε ≤ ‖P T - z‖) (hent : ∃ t ∈ Icc 0 T, ‖P t - z‖ < 4 * ε) :
    ENNReal.ofReal (D.1 (P 0, P T)) + Blueprint.setDist D (sphere z (4 * ε)) (sphere z (5 * ε)) ≤
      D.len P 0 T + ENNReal.ofReal c * Blueprint.setDist D (sphere z (4 * ε)) (sphere z (5 * ε)) := by
  set g : ℝ → ℝ := fun t => ‖P t - z‖ with hg
  have hgc : ContinuousOn g (Icc 0 T) := (hP.sub continuousOn_const).norm
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := hent
  -- σ with g σ = 4ε
  obtain ⟨σ, hσ, hgσ⟩ : ∃ σ ∈ Icc 0 σ₀, g σ = 4 * ε := by
    have := intermediate_value_Icc' hσ₀.1 (hgc.mono (Icc_subset_Icc le_rfl hσ₀.2))
    exact this ⟨hσ₀'.le, by simp only [hg] at *; linarith⟩
  have hσT : σ ≤ T := hσ.2.trans hσ₀.2
  -- τ with g τ = 5ε, τ ≤ σ
  obtain ⟨τ, hτ, hgτ⟩ : ∃ τ ∈ Icc 0 σ, g τ = 5 * ε := by
    have := intermediate_value_Icc' hσ.1 (hgc.mono (Icc_subset_Icc le_rfl hσT))
    exact this ⟨by rw [hgσ]; linarith, by simp only [hg] at *; linarith⟩
  -- t with g t = 11ε/2, t ≤ τ
  obtain ⟨t, ht, hgt⟩ : ∃ t ∈ Icc 0 τ, g t = 11 * ε / 2 := by
    have := intermediate_value_Icc' hτ.1 (hgc.mono (Icc_subset_Icc le_rfl (hτ.2.trans hσT)))
    exact this ⟨by rw [hgτ]; linarith, by simp only [hg] at *; linarith⟩
  -- s with g s = 11ε/2, s ≥ σ
  obtain ⟨s, hs, hgs⟩ : ∃ s ∈ Icc σ T, g s = 11 * ε / 2 := by
    have := intermediate_value_Icc hσT (hgc.mono (Icc_subset_Icc hσ.1 le_rfl))
    exact this ⟨by rw [hgσ]; linarith, by simp only [hg] at *; linarith⟩
  have hts : t ≤ s := ht.2.trans (hτ.2.trans hs.1)
  have h0t : 0 ≤ t := ht.1
  have hsT : s ≤ T := hs.2
  set gap := Blueprint.setDist D (sphere z (4 * ε)) (sphere z (5 * ε)) with hgap
  -- the three pieces
  have e1 : ENNReal.ofReal (D.1 (P 0, P t)) ≤ D.len P 0 t := by
    rw [← ContMetric.edist_pt]; exact MetricGeometry.edist_le_curveLength (D.pt ∘ P) h0t
  have e3 : ENNReal.ofReal (D.1 (P s, P T)) ≤ D.len P s T := by
    rw [← ContMetric.edist_pt]; exact MetricGeometry.edist_le_curveLength (D.pt ∘ P) hsT
  have e2 : ENNReal.ofReal (D.1 (P t, P s)) ≤ ENNReal.ofReal c * gap := by
    refine le_trans ?_ hB
    rw [← ContMetric.edist_pt]
    refine le_trans (MetricGeometry.edist_le_internalEDist (D.pt '' (Blueprint.annulus z (5 * ε) (6 * ε) : Set ℂ)) _ _) ?_
    refine le_iSup₂_of_le (P t) (by simpa [mem_sphere_iff_norm] using hgt) ?_
    refine le_iSup₂_of_le (P s) (by simpa [mem_sphere_iff_norm] using hgs) ?_
    exact le_rfl
  have hPσ : P σ ∈ sphere z (4 * ε) := mem_sphere_iff_norm.2 hgσ
  have hPτ : P τ ∈ sphere z (5 * ε) := mem_sphere_iff_norm.2 hgτ
  have e4 : gap ≤ D.len P t s := by
    have h1 : gap ≤ ENNReal.ofReal (D.1 (P σ, P τ)) := by
      rw [hgap, setDist_eq_iInf_ofReal]
      exact (iInf₂_le (P σ) hPσ).trans (iInf₂_le (P τ) hPτ)
    have h2 : ENNReal.ofReal (D.1 (P σ, P τ)) ≤ D.len P τ σ := by
      rw [← ContMetric.edist_pt, edist_comm]
      exact MetricGeometry.edist_le_curveLength (D.pt ∘ P) hτ.2
    exact h1.trans (h2.trans (MetricGeometry.curveLength_mono _ ht.2 hs.1))
  have hsplit : D.len P 0 T = D.len P 0 t + D.len P t s + D.len P s T := by
    unfold ContMetric.len
    have a := MetricGeometry.curveLength_add (D.pt ∘ P) h0t hts
    have b := MetricGeometry.curveLength_add (D.pt ∘ P) (h0t.trans hts) hsT
    rw [← b, ← a]
  have htri : ENNReal.ofReal (D.1 (P 0, P T)) ≤
      ENNReal.ofReal (D.1 (P 0, P t)) + ENNReal.ofReal (D.1 (P t, P s)) + ENNReal.ofReal (D.1 (P s, P T)) := by
    simp only [← ContMetric.edist_pt]
    have h1 := edist_triangle (D.pt (P 0)) (D.pt (P t)) (D.pt (P T))
    have h2 := edist_triangle (D.pt (P t)) (D.pt (P s)) (D.pt (P T))
    calc _ ≤ _ := h1
      _ ≤ edist (D.pt (P 0)) (D.pt (P t)) + (edist (D.pt (P t)) (D.pt (P s)) + edist (D.pt (P s)) (D.pt (P T))) := by
        gcongr
      _ = _ := by rw [add_assoc]
  calc ENNReal.ofReal (D.1 (P 0, P T)) + gap
      ≤ (D.len P 0 t + ENNReal.ofReal c * gap + D.len P s T) + gap := by
        gcongr
        exact htri.trans (by gcongr)
    _ ≤ (D.len P 0 t + ENNReal.ofReal c * gap + D.len P s T) + D.len P t s := by gcongr
    _ = D.len P 0 T + ENNReal.ofReal c * gap := by rw [hsplit]; ring


theorem exp_four_lt_hundred {ξ : ℝ} (h : ξ < 1) : Real.exp (4 * ξ) / 100 < 1 := by
  have h1 : Real.exp (4 * ξ) < Real.exp 4 := Real.exp_lt_exp.2 (by linarith)
  have h2 : Real.exp 4 < 100 := by
    have := Real.exp_one_lt_d9
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have h0 := Real.exp_pos 1
    calc Real.exp 1 ^ 4 < 2.7182818286 ^ 4 := by gcongr
      _ < 100 := by norm_num
  rw [div_lt_one (by norm_num)]; linarith

/-- **Lemma 5.15, deterministic form.** -/
theorem lemma_5_15_det {f : DistC} (hW : WeylScalingAt p f) (hξ : 0 < xiGamma p.γ) (hξ1 : xiGamma p.γ < 1)
    (z : ℂ) (m : ℕ) {f₀ : C(ℂ, ℝ)} (hf₀ : ∀ x, |f₀ x| ≤ 1) (h3 : addFun f f₀ ∈ cond3 p z m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : C(ℂ, ℝ), (∀ x, |g x| ≤ 1) → ∀ {T : ℝ} {P : ℝ → ℂ},
      ContinuousOn P (Icc 0 T) → 6 * epsJ m ≤ ‖P 0 - z‖ → 6 * epsJ m ≤ ‖P T - z‖ →
      (∃ t ∈ Icc 0 T, ‖P t - z‖ < 4 * epsJ m) →
      ENNReal.ofReal ((p.D (addFun f g)).1 (P 0, P T) + δ) ≤ (p.D (addFun f g)).len P 0 T := by
  have hε := epsJ_pos m
  set c := Real.exp (4 * xiGamma p.γ) / 100 with hc
  have hc1 : c < 1 := exp_four_lt_hundred hξ1
  have hc0 : 0 < c := by positivity
  set gf := annulusGap (p.D f) z (4 * epsJ m) (5 * epsJ m) with hgf
  have hgf0 : 0 < gf := annulusGap_pos _ (by linarith) (by linarith)
  refine ⟨(1 - c) * (Real.exp (-xiGamma p.γ) * gf), mul_pos (sub_pos.2 hc1) (mul_pos (Real.exp_pos _) hgf0), ?_⟩
  intro g hg T P hP hu hv hent
  set D := p.D (addFun f g) with hD
  set f' := addFun f f₀ with hf'
  have hV : IsOpen (Blueprint.annulus z (5 * epsJ m) (6 * epsJ m) : Set ℂ) := (Blueprint.annulus z (5 * epsJ m) (6 * epsJ m)).isOpen
  -- Step 1: the internal-diameter hypothesis for D
  have hset : Blueprint.setDist (p.D f') (sphere z (4 * epsJ m)) (sphere z (5 * epsJ m)) ≤
      ENNReal.ofReal (Real.exp (2 * xiGamma p.γ)) * Blueprint.setDist D (sphere z (4 * epsJ m)) (sphere z (5 * epsJ m)) :=
    setDist_le_mul (p.D f') D (Real.exp_pos _) (fun u v => dist_shift_le hW (g := f₀) (g' := g) (k := 2 * xiGamma p.γ)
      (fun w => by
        have h1 := (abs_le.1 (hf₀ w)).2
        have h2 := (abs_le.1 (hg w)).1
        nlinarith [mul_le_mul_of_nonneg_left h1 hξ.le, mul_le_mul_of_nonneg_left h2 hξ.le]) u v) _ _
  have hdiam : Blueprint.internalDiam D (sphere z (11 * epsJ m / 2))
      (Blueprint.annulus z (5 * epsJ m) (6 * epsJ m) : Set ℂ) ≤
      ENNReal.ofReal (Real.exp (2 * xiGamma p.γ)) * Blueprint.internalDiam (p.D f') (sphere z (11 * epsJ m / 2))
        (Blueprint.annulus z (5 * epsJ m) (6 * epsJ m) : Set ℂ) := by
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    have := internal_shift_le hW (g := g) (g' := f₀) (k := 2 * xiGamma p.γ) hV (fun w _ => by
      have h1 := (abs_le.1 (hg w)).2
      have h2 := (abs_le.1 (hf₀ w)).1
      nlinarith [mul_le_mul_of_nonneg_left h1 hξ.le, mul_le_mul_of_nonneg_left h2 hξ.le]) x y
    refine this.trans ?_
    gcongr
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  have hB : Blueprint.internalDiam D (sphere z (11 * epsJ m / 2))
      (Blueprint.annulus z (5 * epsJ m) (6 * epsJ m) : Set ℂ) ≤
      ENNReal.ofReal c * Blueprint.setDist D (sphere z (4 * epsJ m)) (sphere z (5 * epsJ m)) := by
    have h3' : Blueprint.internalDiam (p.D f') (sphere z (11 * epsJ m / 2))
        (Blueprint.annulus z (5 * epsJ m) (6 * epsJ m) : Set ℂ) ≤
        ENNReal.ofReal (1 / 100) * Blueprint.setDist (p.D f') (sphere z (4 * epsJ m)) (sphere z (5 * epsJ m)) := h3
    calc _ ≤ _ := hdiam
      _ ≤ ENNReal.ofReal (Real.exp (2 * xiGamma p.γ)) * (ENNReal.ofReal (1 / 100) *
          (ENNReal.ofReal (Real.exp (2 * xiGamma p.γ)) *
            Blueprint.setDist D (sphere z (4 * epsJ m)) (sphere z (5 * epsJ m)))) := by
          gcongr
          exact h3'.trans (by gcongr)
      _ = ENNReal.ofReal c * Blueprint.setDist D (sphere z (4 * epsJ m)) (sphere z (5 * epsJ m)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity), hc]
          congr 2
          have : Real.exp (4 * xiGamma p.γ) = Real.exp (2 * xiGamma p.γ) * Real.exp (2 * xiGamma p.γ) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
  -- Step 2: the core inequality
  have hcore := geo_away_core D hε hB hP hu hv hent
  -- Step 3: the gap of D
  set GD := Blueprint.setDist D (sphere z (4 * epsJ m)) (sphere z (5 * epsJ m)) with hGD
  have hGDfin : GD ≠ ⊤ := setDist_sphere_ne_top D (by linarith) (by linarith)
  have hgapD : Real.exp (-xiGamma p.γ) * gf ≤ GD.toReal := by
    have hle : ∀ u v, (p.D f).1 (u, v) ≤ Real.exp (xiGamma p.γ * 1) * D.1 (u, v) :=
      fun u v => dist_le_shift hW (g := g) (L := 1) (fun w => (abs_le.1 (hg w)).1.trans_eq' (by ring)) hξ.le u v
    have h1 := annulusGap_le_mul (Real.exp_pos (xiGamma p.γ * 1)) hle z (r := 4 * epsJ m) (ρ := 5 * epsJ m)
      (by linarith) (by linarith)
    have h2 : annulusGap D z (4 * epsJ m) (5 * epsJ m) = GD.toReal := rfl
    rw [h2, mul_one] at h1
    rw [hgf, Real.exp_neg]
    rw [← hgf] at h1
    have := Real.exp_pos (xiGamma p.γ)
    rw [inv_mul_le_iff₀ this]
    exact h1
  -- Step 4: arithmetic
  have hGpos : 0 < Real.exp (-xiGamma p.γ) * gf := mul_pos (Real.exp_pos _) hgf0
  obtain ⟨G, hG⟩ : ∃ G : ℝ, GD = ENNReal.ofReal G := ⟨GD.toReal, (ENNReal.ofReal_toReal hGDfin).symm⟩
  have hGt : GD.toReal = G := by
    rw [hG, ENNReal.toReal_ofReal]
    by_contra hneg
    rw [hG, ENNReal.ofReal_of_nonpos (not_le.1 hneg).le, ENNReal.toReal_zero] at hgapD
    linarith
  rw [hGt] at hgapD
  have hG0 : 0 ≤ G := by linarith
  rw [hG] at hcore
  set l := (D.len P 0 T) with hl
  by_cases hlt : l = ⊤
  · rw [hlt]; exact le_top
  · have hl' : l = ENNReal.ofReal l.toReal := (ENNReal.ofReal_toReal hlt).symm
    have hDuv := contMetric_nonneg D (P 0) (P T)
    rw [hl', ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_add hDuv hG0, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by positivity)] at hcore
    have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcore
    rw [hl', ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
    have h2 : (1 - c) * (Real.exp (-xiGamma p.γ) * gf) ≤ (1 - c) * G :=
      mul_le_mul_of_nonneg_left hgapD (sub_pos.2 hc1).le
    nlinarith

end LQGBallBdyDim
