import LQGBallBdyDim.Internal.Sec5.TwoPt.Geometry
import LQGBallBdyDim.Internal.Sec5.TwoPt.Sublevel
import LQGBallBdyDim.Internal.Sec5.TwoPt.Identity
import LQGBallBdyDim.Internal.Sec4.Sec42.Lemma410
import LQGBallBdyDim.Internal.Foundations.Params

/-!
# §5.2: Lemma 5.13, deterministic (pointwise in the field) part

Gwynne, arXiv:1909.08588, proof of Lemma 5.13 (`source/paper.txt` L2640-L2745), audit S3-11, S3-12.

For a field `f` with Weyl scaling and a point `xb ∈ [0,1]²` with `f + ψ_{xb} ∈ E^n(z) ∩ E^n(w)` the Lebesgue measure of
`{x ∈ [0,1]² : f + ψ_x ∈ G_{z,n} ∩ G_{w,n}}` is at most `c₁ c₂` with
`c₁ = C ε_n^β ε_1^{-ξ(Q-α)-ξχ(1)}`, `c₂ = C ε_n^β ε_{m+2}^{-ξ(Q-α)-ξχ(m+2)}`:

* for `G_{w,n}` and fixed `x₁` this is Lemma 5.14 with offset `x₁φ_{z,1}` (`lemma_5_14_off_full`);
* for `G_{z,n}`, `D_{f+ψ_x}(0, B_{ε_n}(z)) = D_{f+x₁φ_{z,1}}(0, B_{ε_n}(z))` by the identity (5.32)
  (`dist_addFun_add_eq`, with Lemma 5.15 supplying the path-length bound), so the `x₂`-dependence drops out and
  Lemma 5.14 with `m = 1` applies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal

namespace LQGBallBdyDim

/-- Lebesgue measure on `[0,1]²` -/
def unitSq : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))

theorem setDist_congr_on {D₁ D₂ : ContMetric} {A B : Set ℂ}
    (h : ∀ u ∈ A, ∀ v ∈ B, D₁.1 (u, v) = D₂.1 (u, v)) :
    Blueprint.setDist D₁ A B = Blueprint.setDist D₂ A B := by
  rw [setDist_eq_iInf_ofReal, setDist_eq_iInf_ofReal]
  refine iInf_congr fun u => iInf_congr fun hu => iInf_congr fun v => iInf_congr fun hv => ?_
  rw [h u hu v hv]

theorem distOB_congr {p : EvPar} {f g : DistC} {z : ℂ} {n : ℕ}
    (h : ∀ v ∈ Metric.ball z (epsJ n), (p.D f).1 (0, v) = (p.D g).1 (0, v)) :
    distOB p f z n = distOB p g z n := by
  unfold distOB
  rw [setDist_congr_on (D₁ := p.D f) (D₂ := p.D g) (A := {0}) (B := Metric.ball z (epsJ n))]
  intro u hu v hv
  rw [mem_singleton_iff.1 hu]
  exact h v hv

/-- condition 5 at any scale `1 ≤ j ≤ n` -/
theorem abs_cmTest_le_of_En_j (p : EvPar) (μ : Measure DistC)
    (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {z : ℂ}
    {g : DistC} (hg : g ∈ En p μ c7 n z) : |g (cmTest (phiZJ z j))| ≤ p.kA j := by
  have h2 := mem_Ezj_of_En hg hj hjn
  have h3 : g ∈ cond5 p z j := h2.1.1.1.1.1.2
  simpa [cond5, GM.dirInner] using h3

theorem testCont_psi2_split (z w : ℂ) (m : ℕ) (x : ℝ × ℝ) :
    testCont (psi2 z w m x) = x.1 • testCont (phiZJ z 1) + x.2 • testCont (phiZJ w (m + 2)) :=
  testCont_psi2_eq z w m x

theorem lemma_5_13_det {γ α A : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (hA : 0 < A) :
    ∃ χ : ℕ → ℝ, (∀ j, 0 < χ j) ∧ Tendsto χ atTop (𝓝 0) ∧
      ∀ p : EvPar, p.γ = γ → p.α = α → p.A = A → Measurable p.D → ∀ (μ : Measure DistC)
        (c7 : Set (DistOn (Blueprint.ballO 0 (1 / 3)))) (f : DistC), WeylScalingAt p f →
        ∀ {z w : ℂ} {m n : ℕ}, 2 ≤ m → m + 2 ≤ n → 1 / 4 < ‖z‖ → 1 / 4 < ‖w‖ →
        epsJ (m + 1) ≤ ‖z - w‖ → ‖z - w‖ ≤ epsJ m → CircReg f z (epsJ 1) → CircReg f w (epsJ (m + 2)) →
        ∀ s β : ℝ, ∀ xb : ℝ × ℝ, xb.1 ∈ Icc (0 : ℝ) 1 → xb.2 ∈ Icc (0 : ℝ) 1 →
        addFun f (testCont (psi2 z w m xb)) ∈ En p μ c7 n z →
        addFun f (testCont (psi2 z w m xb)) ∈ En p μ c7 n w →
        unitSq {x : ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 ∧
            addFun f (testCont (psi2 z w m x)) ∈ Gzn p s β z n ∧
            addFun f (testCont (psi2 z w m x)) ∈ Gzn p s β w n} ≤
          ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β * epsJ 1 ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)) *
            ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
              epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2))) := by
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := lemma_5_14_off_full (α := α) (L₀ := 1) hγ0 hA
  refine ⟨χ, hχ0, hχ1, fun p hγ hα hA' hDm μ c7 f hW z w m n hm hmn hz hw hd1 hd2 hcz hcw s β xb hx1 hx2
    hFz hFw => ?_⟩
  have hξp : 0 < xiGamma p.γ := by rw [hγ]; exact DG.xiGamma_pos hγ0
  have hξ1 : xiGamma p.γ < 1 := by rw [hγ]; exact Params.xi_lt_one hγ0 hγ2
  have hpb : ∀ u, |testCont (psi2 z w m xb) u| ≤ 1 := abs_psi2_le (by omega) hd2 hx1 hx2
  -- the two bounds
  have hZ : volume {x₁ : ℝ | 0 ≤ x₁ ∧ x₁ ≤ 1 ∧
      addFun f ((0 : C(ℂ, ℝ)) + x₁ • testCont (phiZJ z 1)) ∈ Gzn p s β z n} ≤
      ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β * epsJ 1 ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)) :=
    hχ p hγ hα hA' μ c7 f hW hz le_rfl (by omega) hpb (En_anti p μ c7 z (by omega) hFz) hcz
      (a₀ := 0) (fun _ _ _ => rfl) s β
  have hWb : ∀ x₁ : ℝ, volume {x₂ : ℝ | 0 ≤ x₂ ∧ x₂ ≤ 1 ∧
      addFun f (x₁ • testCont (phiZJ z 1) + x₂ • testCont (phiZJ w (m + 2))) ∈ Gzn p s β w n} ≤
      ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
        epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2))) := by
    intro x₁
    refine hχ p hγ hα hA' μ c7 f hW hw (m := m + 2) (by omega) hmn hpb (En_anti p μ c7 w hmn hFw) hcw
      (a₀ := x₁ • testCont (phiZJ z 1)) (fun u h1 h2 => ?_) s β
    have : ‖u - w‖ ≤ 7 * epsJ (m + 2) / 2 := by
      have := epsJ_pos (m + 2); linarith
    show x₁ * phiZJ z 1 u = 0
    rw [phiZ1_zero_of_near (by omega) hd2 this, mul_zero]
  -- identity (5.32)
  have hcond3 : addFun f (testCont (psi2 z w m xb)) ∈ cond3 p w (m + 2) :=
    Ezj_cond3 (mem_Ezj_of_En hFw (by omega) hmn)
  obtain ⟨δ, hδ0, hδ⟩ := lemma_5_15_det hW hξp hξ1 w (m + 2) hpb hcond3
  have e1 := epsJ_pos (m + 2)
  have e2 : epsJ (m + 2) ≤ epsJ 1 := epsJ_strictAnti.antitone (by omega)
  have e3 := epsJ_one_le
  have e4 : 19 * epsJ (m + 2) ≤ epsJ (m + 1) := epsJ_succ_mul_le _
  have e5 : epsJ n ≤ epsJ (m + 2) := epsJ_strictAnti.antitone hmn
  have hkey : ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 → x.2 ∈ Icc (0 : ℝ) 1 →
      distOB p (addFun f (testCont (psi2 z w m x))) z n =
        distOB p (addFun f ((0 : C(ℂ, ℝ)) + x.1 • testCont (phiZJ z 1))) z n := by
    intro x hx1' hx2'
    have ha : ∀ u, |(x.1 • testCont (phiZJ z 1)) u| ≤ 1 := by
      intro u
      show |x.1 * phiZJ z 1 u| ≤ 1
      have := phiZJ_nonneg z 1 u
      have := phiZJ_le_one z 1 u
      rw [abs_le]; constructor <;> nlinarith [hx1'.1, hx1'.2]
    have hb0 : ∀ u, 0 ≤ (x.2 • testCont (phiZJ w (m + 2))) u := fun u => by
      show 0 ≤ x.2 * phiZJ w (m + 2) u
      exact mul_nonneg hx2'.1 (phiZJ_nonneg w (m + 2) u)
    have hbv : ∀ u, 4 * epsJ (m + 2) ≤ ‖u - w‖ → (x.2 • testCont (phiZJ w (m + 2))) u = 0 := by
      intro u hu
      show x.2 * phiZJ w (m + 2) u = 0
      rw [phiW_zero_of_far (by linarith), mul_zero]
    have h515 : ∀ {T : ℝ} {P : ℝ → ℂ}, ContinuousOn P (Icc 0 T) → 6 * epsJ (m + 2) ≤ ‖P 0 - w‖ →
        6 * epsJ (m + 2) ≤ ‖P T - w‖ → (∃ t ∈ Icc 0 T, ‖P t - w‖ < 4 * epsJ (m + 2)) →
        ENNReal.ofReal ((p.D (addFun f (x.1 • testCont (phiZJ z 1)))).1 (P 0, P T) + δ) ≤
          (p.D (addFun f (x.1 • testCont (phiZJ z 1)))).len P 0 T :=
      fun hP hu hv hent => hδ _ ha hP hu hv hent
    rw [testCont_psi2_split]
    refine distOB_congr fun v hv => ?_
    have hv' : ‖v - z‖ < epsJ n := by simpa [dist_eq_norm] using hv
    have hzw : ‖z - w‖ ≤ ‖v - w‖ + ‖v - z‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub z v w
      rw [norm_sub_rev z v] at this; linarith
    have h0w : 6 * epsJ (m + 2) ≤ ‖(0 : ℂ) - w‖ := by
      rw [zero_sub, norm_neg]; linarith
    have hvw : 6 * epsJ (m + 2) ≤ ‖v - w‖ := by linarith
    rw [zero_add]
    exact dist_addFun_add_eq hW hξp.le hb0 hbv hδ0 h515 h0w hvw
  -- the set is contained in `{x₁ ∈ Z, x₂ ∈ W x₁}`
  set Z : Set ℝ := {x₁ : ℝ | 0 ≤ x₁ ∧ x₁ ≤ 1 ∧
      addFun f ((0 : C(ℂ, ℝ)) + x₁ • testCont (phiZJ z 1)) ∈ Gzn p s β z n} with hZdef
  set Wf : ℝ → Set ℝ := fun x₁ => {x₂ : ℝ | 0 ≤ x₂ ∧ x₂ ≤ 1 ∧
      addFun f (x₁ • testCont (phiZJ z 1) + x₂ • testCont (phiZJ w (m + 2))) ∈ Gzn p s β w n} with hWdef
  set T : Set (ℝ × ℝ) := {x | x.1 ∈ Z ∧ x.2 ∈ Wf x.1} with hTdef
  have hgm : Measurable fun x : ℝ × ℝ => addFun f (x.1 • testCont (phiZJ z 1) + x.2 • testCont (phiZJ w (m + 2))) :=
    (measurable_addFun.comp (measurable_const.prodMk
      (by fun_prop : Continuous fun x : ℝ × ℝ => x.1 • testCont (phiZJ z 1) + x.2 • testCont (phiZJ w (m + 2))).measurable))
  have hg1 : Measurable fun x₁ : ℝ => addFun f ((0 : C(ℂ, ℝ)) + x₁ • testCont (phiZJ z 1)) :=
    measurable_addFun.comp (measurable_const.prodMk
      (by fun_prop : Continuous fun x₁ : ℝ => (0 : C(ℂ, ℝ)) + x₁ • testCont (phiZJ z 1)).measurable)
  have hZm : MeasurableSet Z :=
    (measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_le measurable_id measurable_const).inter (hg1 (measurableSet_Gzn hDm s β z n)))
  have hTm : MeasurableSet T := by
    refine (hZm.preimage measurable_fst).inter ?_
    exact (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter (hgm (measurableSet_Gzn hDm s β w n)))
  have hsub : {x : ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 ∧
      addFun f (testCont (psi2 z w m x)) ∈ Gzn p s β z n ∧
      addFun f (testCont (psi2 z w m x)) ∈ Gzn p s β w n} ⊆ T := by
    rintro x ⟨hx1', hx2', hgz, hgw⟩
    refine ⟨⟨hx1'.1, hx1'.2, ?_⟩, hx2'.1, hx2'.2, ?_⟩
    · have := hkey x hx1' hx2'
      simp only [Gzn, mem_ofPred_eq] at hgz ⊢
      rw [← this]; exact hgz
    · rw [testCont_psi2_split] at hgw; exact hgw
  refine (measure_mono hsub).trans ?_
  unfold unitSq
  rw [Measure.prod_apply hTm]
  have hsec : ∀ x₁ : ℝ, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk x₁ ⁻¹' T) ≤
      Z.indicator (fun _ => ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
        epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2)))) x₁ := by
    intro x₁
    by_cases hx : x₁ ∈ Z
    · rw [indicator_of_mem hx]
      have : Prod.mk x₁ ⁻¹' T = Wf x₁ := by ext y; simp [hTdef, hx]
      rw [this]
      exact (Measure.restrict_apply_le _ _).trans (hWb x₁)
    · rw [indicator_of_notMem hx]
      have : Prod.mk x₁ ⁻¹' T = ∅ := by ext y; simp [hTdef, hx]
      rw [this]; simp
  calc ∫⁻ x₁, (volume.restrict (Icc (0 : ℝ) 1)) (Prod.mk x₁ ⁻¹' T) ∂(volume.restrict (Icc (0 : ℝ) 1))
      ≤ ∫⁻ x₁, Z.indicator (fun _ => ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
        epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2)))) x₁
          ∂(volume.restrict (Icc (0 : ℝ) 1)) := lintegral_mono hsec
    _ = ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
        epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2))) *
          (volume.restrict (Icc (0 : ℝ) 1)) Z := lintegral_indicator_const hZm _
    _ ≤ ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
        epsJ (m + 2) ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ (m + 2))) *
          ENNReal.ofReal (C514 γ A 1 * epsJ n ^ β *
            epsJ 1 ^ (-(xiGamma γ * (Q γ - α)) - xiGamma γ * χ 1)) :=
        mul_le_mul' le_rfl ((Measure.restrict_apply_le _ _).trans hZ)
    _ = _ := mul_comm _ _

end LQGBallBdyDim
