import LQGMetric.Blueprint.M2Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lemma 6.2, deterministic part: chaining along rays and the middle circle

Gwynne, arXiv:1909.08588, Lemma 6.2 (`source/paper.txt` L3155-L3205; audit S4-G3).  Let `A = A_{a,1}(0)`
and `D` a continuous metric.  Suppose, for some `0 < ε`, `0 < χ ≤ 1`, the Hölder-type chaining hypothesis
`ChainHyp D ε χ` (the first display of DFGPS Lemma 3.20 at `𝕣 = 1`, `K = cl 𝔻`, after normalisation):
`D(u, v; B_{2|u-v|}(u)) ≤ |u-v|^χ` for `u ≠ v` in `cl 𝔻` with `|u-v| ≤ ε`.  Then, for `4 ε ≤ 1 - a`,
`D(u, v; A) ≤ (9 + 2 c_χ) ε^{χ-1}` for all `u, v ∈ A` (`internal_le_of_chainHyp`).

Route (a variant of the paper's chaining by maximal dyadic squares, using the two-point first display of
Lemma 3.20 instead of the square display): chain along the radial segment from `u` to the middle circle
with steps `min(ε, δ/4)`, where `δ` is the distance to `∂A` (so the ball `B_{2·step}` stays in `A`),
controlled by the potential `ε^χ + ε^{χ-1}(d_m - d) + c_χ (d_m^χ - d^χ)` (geometric sum near `∂A`,
linear sum away from it), then along the middle circle in steps of Euclidean length `≤ ε`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric LQGMetric LQGMetric.MetricGeometry
open scoped ENNReal

namespace LQGBallBdyDim

/-- the open annulus `{a < |w| < 1}` as a set -/
def annSet (a : ℝ) : Set ℂ := {w | a < ‖w‖ ∧ ‖w‖ < 1}

/-- distance from radius `ρ` to the boundary radii `a`, `1` -/
def annDelta (a ρ : ℝ) : ℝ := min (ρ - a) (1 - ρ)

theorem chain_internal_mono (D : ContMetric) {U V : Set ℂ} (h : U ⊆ V) (z w : ℂ) :
    D.internal V z w ≤ D.internal U z w :=
  internalEDist_anti (Set.image_mono h) _ _

theorem chain_internal_triangle (D : ContMetric) (U : Set ℂ) (x y z : ℂ) :
    D.internal U x z ≤ D.internal U x y + D.internal U y z :=
  internalEDist_triangle _ _ _ _

theorem chain_internal_self (D : ContMetric) {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    D.internal U z z = 0 :=
  internalEDist_self ⟨z, hz, rfl⟩

theorem ball_subset_annSet {a ρ r : ℝ} {p : ℂ} (hp : ‖p‖ = ρ) (hr : r ≤ annDelta a ρ) :
    ball p r ⊆ annSet a := by
  intro w hw
  rw [mem_ball_iff_norm] at hw
  have hmin1 : annDelta a ρ ≤ ρ - a := min_le_left _ _
  have hmin2 : annDelta a ρ ≤ 1 - ρ := min_le_right _ _
  have h1 : ‖p‖ - ‖w‖ ≤ ‖w - p‖ := by
    rw [← norm_neg (w - p), neg_sub]; exact norm_sub_norm_le p w
  have h2 : ‖w‖ - ‖p‖ ≤ ‖w - p‖ := norm_sub_norm_le w p
  exact ⟨by linarith, by linarith⟩

/-- the chaining hypothesis (Lemma 3.20, first display, at `𝕣 = 1`, `K = cl 𝔻`, normalised) -/
def ChainHyp (D : ContMetric) (ε χ : ℝ) : Prop :=
  ∀ u ∈ closedBall (0 : ℂ) 1, ∀ v ∈ closedBall (0 : ℂ) 1, u ≠ v → ‖u - v‖ ≤ ε →
    D.internal (ball u (2 * ‖u - v‖)) u v ≤ ENNReal.ofReal (‖u - v‖ ^ χ)

theorem chainLink {D : ContMetric} {ε χ a : ℝ} (hE : ChainHyp D ε χ) {p q : ℂ} {ρ : ℝ}
    (hp : ‖p‖ = ρ) (hpA : p ∈ annSet a) (hqA : q ∈ annSet a) (hq : ‖p - q‖ ≤ ε)
    (h2 : 2 * ‖p - q‖ ≤ annDelta a ρ) :
    D.internal (annSet a) p q ≤ ENNReal.ofReal (‖p - q‖ ^ χ) := by
  by_cases hpq : p = q
  · subst hpq; rw [chain_internal_self D hpA]; exact bot_le
  · refine le_trans (chain_internal_mono D (ball_subset_annSet hp h2) p q) ?_
    exact hE p (mem_closedBall_zero_iff.2 hpA.2.le) q (mem_closedBall_zero_iff.2 hqA.2.le) hpq hq


theorem chain_down_induction {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (Cl : ℝ → Prop)
    (hmono : ∀ s t, s ≤ t → Cl s → Cl t) (h0 : Cl m)
    (hstep : ∀ t, 0 < t → t ≤ m → Cl t → Cl (t - min ε (t / 6))) :
    ∀ t, 0 < t → t ≤ m → Cl t := by
  intro t0 ht0 ht0m
  by_contra hcon
  set S : Set ℝ := {t | 0 < t ∧ t ≤ m ∧ Cl t} with hS
  have hne : S.Nonempty := ⟨m, hm, le_rfl, h0⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.le⟩
  have hlow : ∀ s ∈ S, t0 < s := by
    intro s hs
    by_contra hle
    exact hcon (hmono s t0 (not_lt.1 hle) hs.2.2)
  have hts : t0 ≤ sInf S := le_csInf hne fun s hs => (hlow s hs).le
  set ts := sInf S with hts_def
  have htspos : 0 < ts := lt_of_lt_of_le ht0 hts
  set η := min ε (ts / 6) / 2 with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨s, hsS, hslt⟩ := exists_lt_of_csInf_lt hne (show sInf S < ts + η by linarith)
  have hs' : s - min ε (s / 6) ∈ S := by
    refine ⟨?_, ?_, hstep s hsS.1 hsS.2.1 hsS.2.2⟩
    · have : min ε (s / 6) ≤ s / 6 := min_le_right _ _
      linarith [hsS.1]
    · have : 0 ≤ min ε (s / 6) := le_min hε.le (by linarith [hsS.1])
      linarith [hsS.2.1]
  have hge : ts ≤ s - min ε (s / 6) := csInf_le hbdd hs'
  have hsge : ts ≤ s := csInf_le hbdd hsS
  have hmin : min ε (ts / 6) ≤ min ε (s / 6) := min_le_min le_rfl (by linarith)
  linarith


/-- the constant of the geometric part of the chain chainPotential -/
def cχ (χ : ℝ) : ℝ := (1 / 4 : ℝ) ^ χ / ((5 / 4 : ℝ) ^ χ - 1)

theorem cχ_nonneg {χ : ℝ} (hχ : 0 < χ) : 0 ≤ cχ χ := by
  unfold cχ
  have : (1 : ℝ) < (5 / 4 : ℝ) ^ χ := Real.one_lt_rpow (by norm_num) hχ
  have : 0 ≤ (1 / 4 : ℝ) ^ χ := by positivity
  positivity

theorem chainStepIneq {ε χ d s : ℝ} (hχ : 0 < χ) (hε : 0 < ε) (hd : 0 < d) (hs : 0 < s)
    (hcase : (s = ε ∧ ε ≤ d / 4) ∨ (s = d / 4 ∧ d / 4 ≤ ε)) :
    s ^ χ ≤ ε ^ (χ - 1) * s + cχ χ * ((d + s) ^ χ - d ^ χ) := by
  have hc0 := cχ_nonneg hχ
  have hmono : d ^ χ ≤ (d + s) ^ χ := Real.rpow_le_rpow hd.le (by linarith) hχ.le
  rcases hcase with ⟨hse, h⟩ | ⟨hse, h⟩
  · have : ε ^ (χ - 1) * s = s ^ χ := by
      rw [hse, Real.rpow_sub_one hε.ne']; field_simp
    rw [this]
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 hmono)]
  · have hκ : (1 : ℝ) < (5 / 4 : ℝ) ^ χ := Real.one_lt_rpow (by norm_num) hχ
    have h5 : (d + d / 4) ^ χ = (5 / 4 : ℝ) ^ χ * d ^ χ := by
      rw [← Real.mul_rpow (by norm_num) hd.le]; congr 1; ring
    have hq : (d / 4) ^ χ = (1 / 4 : ℝ) ^ χ * d ^ χ := by
      rw [← Real.mul_rpow (by norm_num) hd.le]; congr 1; ring
    have hne : (5 / 4 : ℝ) ^ χ - 1 ≠ 0 := by linarith
    have hcc : cχ χ * ((5 / 4 : ℝ) ^ χ - 1) = (1 / 4 : ℝ) ^ χ := by
      unfold cχ; field_simp
    subst hse
    have hnn : 0 ≤ ε ^ (χ - 1) * (d / 4) := by positivity
    rw [hq]; rw [h5] at *
    have : cχ χ * ((5 / 4 : ℝ) ^ χ * d ^ χ - d ^ χ) = (1 / 4 : ℝ) ^ χ * d ^ χ := by
      rw [← hcc]; ring
    rw [this] at *
    linarith

/-- the chain chainPotential -/
def chainPotential (a ε χ d : ℝ) : ℝ :=
  ε ^ χ + ε ^ (χ - 1) * ((1 - a) / 2 - d) + cχ χ * (((1 - a) / 2) ^ χ - d ^ χ)

/-- Claim: radial chains reach the middle circle with cost at most the chainPotential -/
def RadClaim (D : ContMetric) (a ε χ t : ℝ) : Prop :=
  ∀ e : ℂ, ‖e‖ = 1 → ∀ ρ : ℝ, a < ρ → ρ < 1 → t ≤ annDelta a ρ →
    D.internal (annSet a) ((ρ : ℂ) * e) (((a + 1) / 2 : ℝ) * e) ≤
      ENNReal.ofReal (chainPotential a ε χ (annDelta a ρ))

theorem RadClaim.mono {D : ContMetric} {a ε χ s t : ℝ} (hst : s ≤ t) (h : RadClaim D a ε χ s) :
    RadClaim D a ε χ t :=
  fun e he ρ h1 h2 h3 => h e he ρ h1 h2 (hst.trans h3)

theorem chain_norm_ofReal_mul {ρ : ℝ} {e : ℂ} (he : ‖e‖ = 1) (hρ : 0 ≤ ρ) : ‖(ρ : ℂ) * e‖ = ρ := by
  rw [norm_mul, he, Complex.norm_real, Real.norm_of_nonneg hρ, mul_one]


theorem chain_delta_add_abs (a ρ : ℝ) : annDelta a ρ + |(a + 1) / 2 - ρ| = (1 - a) / 2 := by
  unfold annDelta
  rcases le_total ρ ((a + 1) / 2) with h | h
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring

theorem annDelta_le (a ρ : ℝ) : annDelta a ρ ≤ (1 - a) / 2 := by
  have := chain_delta_add_abs a ρ
  have := abs_nonneg ((a + 1) / 2 - ρ)
  linarith

theorem chain_delta_step {a ρ s : ℝ} (haρ : a < ρ) (hρ1 : ρ < 1) (hs0 : 0 ≤ s)
    (hs : s ≤ |(a + 1) / 2 - ρ|) :
    ∃ ρ', a < ρ' ∧ ρ' < 1 ∧ |ρ' - ρ| = s ∧ annDelta a ρ' = annDelta a ρ + s ∧
      (s = |(a + 1) / 2 - ρ| → ρ' = (a + 1) / 2) := by
  rcases le_total ρ ((a + 1) / 2) with h | h
  · rw [abs_of_nonneg (by linarith)] at hs
    refine ⟨ρ + s, by linarith, by linarith, by rw [abs_of_nonneg (by linarith)]; ring, ?_, ?_⟩
    · unfold annDelta
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · intro h'; rw [abs_of_nonneg (by linarith)] at h'; linarith
  · rw [abs_of_nonpos (by linarith)] at hs
    refine ⟨ρ - s, by linarith, by linarith, by rw [abs_of_nonpos (by linarith)]; ring, ?_, ?_⟩
    · unfold annDelta
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · intro h'; rw [abs_of_nonpos (by linarith)] at h'; linarith


theorem chainPotential_nonneg {a ε χ d : ℝ} (hχ : 0 < χ) (hε : 0 < ε) (hd0 : 0 ≤ d)
    (hdm : d ≤ (1 - a) / 2) : 0 ≤ chainPotential a ε χ d := by
  unfold chainPotential
  have h1 : 0 ≤ ε ^ χ := by positivity
  have h2 : 0 ≤ ε ^ (χ - 1) * ((1 - a) / 2 - d) :=
    mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ cχ χ * (((1 - a) / 2) ^ χ - d ^ χ) :=
    mul_nonneg (cχ_nonneg hχ) (sub_nonneg.2 (Real.rpow_le_rpow hd0 hdm hχ.le))
  linarith

theorem chain_rad_step {D : ContMetric} {a ε χ t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε)
    (hχ0 : 0 < χ) (hE : ChainHyp D ε χ) (ht0 : 0 < t) (htm : t ≤ (1 - a) / 2)
    (hC : RadClaim D a ε χ t) : RadClaim D a ε χ (t - min ε (t / 6)) := by
  intro e he ρ haρ hρ1 hρt
  have hdpos : 0 < annDelta a ρ := lt_min (by linarith) (by linarith)
  by_cases htd : t ≤ annDelta a ρ
  · exact hC e he ρ haρ hρ1 htd
  replace htd := not_le.1 htd
  set d := annDelta a ρ with hd
  have hadd := chain_delta_add_abs a ρ
  rw [← hd] at hadd
  set r := |(a + 1) / 2 - ρ| with hr
  have hrpos : 0 < r := by linarith
  set s0 := min ε (d / 4) with hs0
  have hs0pos : 0 < s0 := lt_min hε (by linarith)
  have hs0ε : s0 ≤ ε := min_le_left _ _
  have hs0d : s0 ≤ d / 4 := min_le_right _ _
  set s := min s0 r with hs
  have hspos : 0 < s := lt_min hs0pos hrpos
  have hss0 : s ≤ s0 := min_le_left _ _
  have hsr : s ≤ r := min_le_right _ _
  obtain ⟨ρ', hρ'a, hρ'1, hρ's, hδ', hmid⟩ := chain_delta_step haρ hρ1 hspos.le hsr
  have hp : ‖(ρ : ℂ) * e‖ = ρ := chain_norm_ofReal_mul he (by linarith)
  have hq : ‖(ρ' : ℂ) * e‖ = ρ' := chain_norm_ofReal_mul he (by linarith)
  have hdiff : ‖(ρ : ℂ) * e - (ρ' : ℂ) * e‖ = s := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, he, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, hρ's, mul_one]
  have hlink : D.internal (annSet a) ((ρ : ℂ) * e) ((ρ' : ℂ) * e) ≤ ENNReal.ofReal (s ^ χ) := by
    have := chainLink (a := a) hE hp ⟨by rw [hp]; exact haρ, by rw [hp]; exact hρ1⟩
      ⟨by rw [hq]; exact hρ'a, by rw [hq]; exact hρ'1⟩ (by rw [hdiff]; linarith)
      (by rw [hdiff]; linarith)
    rwa [hdiff] at this
  rcases min_choice s0 r with hsc | hsc
  · -- interior step
    have hsc' : s = s0 := hsc
    have hcase : (s = ε ∧ ε ≤ d / 4) ∨ (s = d / 4 ∧ d / 4 ≤ ε) := by
      rcases le_total ε (d / 4) with h | h
      · left; refine ⟨?_, h⟩; rw [hsc', hs0, min_eq_left h]
      · right; refine ⟨?_, h⟩; rw [hsc', hs0, min_eq_right h]
    have htds : t ≤ d + s := by
      have h1 : t - min ε (t / 6) ≤ d := hρt
      have h2 : min ε (t / 6) ≤ ε := min_le_left _ _
      have h3 : min ε (t / 6) ≤ t / 6 := min_le_right _ _
      rcases hcase with ⟨hse, _⟩ | ⟨hse, _⟩
      · linarith
      · linarith
    have hC' := hC e he ρ' hρ'a hρ'1 (by rw [hδ']; exact htds)
    rw [hδ'] at hC'
    have hpn := chainPotential_nonneg (a := a) (ε := ε) (d := d + s) hχ0 hε (by linarith)
      (by rw [← hδ']; exact annDelta_le a ρ')
    calc D.internal (annSet a) ((ρ : ℂ) * e) (((a + 1) / 2 : ℝ) * e)
        ≤ D.internal (annSet a) ((ρ : ℂ) * e) ((ρ' : ℂ) * e) +
          D.internal (annSet a) ((ρ' : ℂ) * e) (((a + 1) / 2 : ℝ) * e) :=
          chain_internal_triangle D _ _ _ _
      _ ≤ ENNReal.ofReal (s ^ χ) + ENNReal.ofReal (chainPotential a ε χ (d + s)) := add_le_add hlink hC'
      _ = ENNReal.ofReal (s ^ χ + chainPotential a ε χ (d + s)) :=
          (ENNReal.ofReal_add (by positivity) hpn).symm
      _ ≤ ENNReal.ofReal (chainPotential a ε χ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := chainStepIneq hχ0 hε hdpos hspos hcase
          unfold chainPotential
          linarith
  · -- the step lands on the middle circle
    have hsc' : s = r := hsc
    have hρ'm : ρ' = (a + 1) / 2 := hmid hsc'
    rw [hρ'm] at hlink
    refine hlink.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : s ^ χ ≤ ε ^ χ := Real.rpow_le_rpow hspos.le (hss0.trans hs0ε) hχ0.le
    have := chainPotential_nonneg (a := a) (ε := ε) (d := d) hχ0 hε hdpos.le (by rw [hd]; exact annDelta_le a ρ)
    unfold chainPotential at this ⊢
    have h2 : 0 ≤ ε ^ (χ - 1) * ((1 - a) / 2 - d) :=
      mul_nonneg (by positivity) (by have := annDelta_le a ρ; rw [← hd] at this; linarith)
    have h3 : 0 ≤ cχ χ * (((1 - a) / 2) ^ χ - d ^ χ) :=
      mul_nonneg (cχ_nonneg hχ0) (sub_nonneg.2 (Real.rpow_le_rpow hdpos.le
        (by have := annDelta_le a ρ; rw [← hd] at this; exact this) hχ0.le))
    linarith


theorem chain_radial_all {D : ContMetric} {a ε χ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε)
    (hχ0 : 0 < χ) (hE : ChainHyp D ε χ) {e : ℂ} (he : ‖e‖ = 1) {ρ : ℝ} (haρ : a < ρ)
    (hρ1 : ρ < 1) :
    D.internal (annSet a) ((ρ : ℂ) * e) (((a + 1) / 2 : ℝ) * e) ≤
      ENNReal.ofReal (chainPotential a ε χ (annDelta a ρ)) := by
  have hdm : 0 < (1 - a) / 2 := by linarith
  have key : ∀ t, 0 < t → t ≤ (1 - a) / 2 → RadClaim D a ε χ t := by
    refine chain_down_induction hdm hε (RadClaim D a ε χ) (fun s t hst h => h.mono hst) ?_
      (fun t ht0 htm h => chain_rad_step ha0 ha1 hε hχ0 hE ht0 htm h)
    intro e he ρ haρ hρ1 hρt
    have hadd := chain_delta_add_abs a ρ
    have : |(a + 1) / 2 - ρ| = 0 := by
      have := abs_nonneg ((a + 1) / 2 - ρ); linarith
    have hρm : ρ = (a + 1) / 2 := by
      have := abs_eq_zero.1 this; linarith
    subst hρm
    have hmem : (((a + 1) / 2 : ℝ) : ℂ) * e ∈ annSet a :=
      ⟨by rw [chain_norm_ofReal_mul he (by linarith)]; linarith,
        by rw [chain_norm_ofReal_mul he (by linarith)]; linarith⟩
    rw [chain_internal_self D hmem]
    exact bot_le
  exact key (annDelta a ρ) (lt_min (by linarith) (by linarith)) (annDelta_le a ρ) e he ρ haρ hρ1
    le_rfl

theorem internal_chain_le (D : ContMetric) (U : Set ℂ) (p : ℕ → ℂ) (hp0 : p 0 ∈ U)
    (B : ℝ≥0∞) (n : ℕ) (h : ∀ k < n, D.internal U (p k) (p (k + 1)) ≤ B) :
    D.internal U (p 0) (p n) ≤ n * B := by
  induction n with
  | zero => simp [chain_internal_self D hp0]
  | succ n ih =>
    have h1 := ih fun k hk => h k (Nat.lt_succ_of_lt hk)
    have h2 := h n (Nat.lt_succ_self n)
    calc D.internal U (p 0) (p (n + 1)) ≤ D.internal U (p 0) (p n) + D.internal U (p n) (p (n + 1)) :=
          chain_internal_triangle D _ _ _ _
      _ ≤ n * B + B := add_le_add h1 h2
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * B := by push_cast; ring


theorem annDelta_mid (a : ℝ) : annDelta a ((a + 1) / 2) = (1 - a) / 2 := by
  have := chain_delta_add_abs a ((a + 1) / 2)
  simp at this; linarith

theorem chain_arc {D : ContMetric} {a ε χ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε)
    (hε4 : 2 * ε ≤ (1 - a) / 2) (hχ0 : 0 < χ) (hE : ChainHyp D ε χ) {e : ℂ} (he : ‖e‖ = 1) {φ : ℝ}
    (hφ : |φ| ≤ Real.pi) {n : ℕ} (hn0 : 0 < n) (hn : Real.pi ≤ n * ε) :
    D.internal (annSet a) (((a + 1) / 2 : ℝ) * e)
        (((a + 1) / 2 : ℝ) * (e * Complex.exp (Complex.I * (φ : ℂ)))) ≤
      n * ENNReal.ofReal (ε ^ χ) := by
  set m : ℝ := (a + 1) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hm1 : m < 1 := by rw [hm]; linarith
  set p : ℕ → ℂ := fun k => (m : ℂ) * (e * Complex.exp (Complex.I * ((φ * k / n : ℝ) : ℂ))) with hp
  have hnorm : ∀ k : ℕ, ‖p k‖ = m := by
    intro k
    simp only [hp, norm_mul, he, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hm0.le]
  have hmem : ∀ k : ℕ, p k ∈ annSet a := fun k =>
    ⟨by rw [hnorm]; rw [hm]; linarith, by rw [hnorm]; exact hm1⟩
  have hp0 : p 0 = (m : ℂ) * e := by simp [hp]
  have hpn : p n = (m : ℂ) * (e * Complex.exp (Complex.I * (φ : ℂ))) := by
    simp only [hp]
    have : φ * (n : ℝ) / n = φ := by field_simp
    rw [this]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hstep : ∀ k < n, D.internal (annSet a) (p k) (p (k + 1)) ≤ ENNReal.ofReal (ε ^ χ) := by
    intro k _
    have hdiff : ‖p k - p (k + 1)‖ ≤ ε := by
      have h1 : p k - p (k + 1) = (m : ℂ) * (e * Complex.exp (Complex.I * ((φ * k / n : ℝ) : ℂ))) *
          (1 - Complex.exp (Complex.I * ((φ / n : ℝ) : ℂ))) := by
        simp only [hp]
        have : Complex.exp (Complex.I * ((φ * ((k + 1 : ℕ) : ℝ) / n : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((φ * k / n : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((φ / n : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      rw [h1, norm_mul]
      have hk : ‖(m : ℂ) * (e * Complex.exp (Complex.I * ((φ * k / n : ℝ) : ℂ)))‖ = m := hnorm k
      rw [hk, norm_sub_rev]
      have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := φ / n) -- ‖exp - 1‖ ≤ ‖φ/n‖
      have h3 : ‖φ / n‖ ≤ ε := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
        nlinarith
      calc m * ‖Complex.exp (Complex.I * ((φ / n : ℝ) : ℂ)) - 1‖ ≤ 1 * ε := by
            apply mul_le_mul hm1.le (h2.trans h3) (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    have hl := chainLink (a := a) hE (hnorm k) (hmem k) (hmem (k + 1)) hdiff
      (by rw [hm, annDelta_mid]; linarith)
    refine hl.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Real.rpow_le_rpow (norm_nonneg _) hdiff hχ0.le
  have := internal_chain_le D (annSet a) p (hmem 0) _ n hstep
  rwa [hp0, hpn] at this


theorem chainPotential_le {a ε χ d : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) (hd0 : 0 ≤ d) (hdm : d ≤ (1 - a) / 2) :
    chainPotential a ε χ d ≤ (2 + cχ χ) * ε ^ (χ - 1) := by
  unfold chainPotential
  have hneg : ε ^ (0 : ℝ) ≤ ε ^ (χ - 1) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  rw [Real.rpow_zero] at hneg
  have h1 : ε ^ χ ≤ ε ^ (χ - 1) := by
    have : ε ^ χ = ε ^ (χ - 1) * ε := by
      rw [Real.rpow_sub_one hε.ne']; field_simp
    rw [this]; nlinarith [Real.rpow_pos_of_pos hε (χ - 1)]
  have h2 : ε ^ (χ - 1) * ((1 - a) / 2 - d) ≤ ε ^ (χ - 1) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : ((1 - a) / 2) ^ χ - d ^ χ ≤ 1 := by
    have : ((1 - a) / 2) ^ χ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hχ0.le
    have : 0 ≤ d ^ χ := by positivity
    linarith
  have h4 : cχ χ * (((1 - a) / 2) ^ χ - d ^ χ) ≤ cχ χ * ε ^ (χ - 1) :=
    (mul_le_mul_of_nonneg_left h3 (cχ_nonneg hχ0)).trans (by nlinarith [cχ_nonneg hχ0])
  nlinarith

theorem internal_le_of_chainHyp {D : ContMetric} {a ε χ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) (hε4 : 4 * ε ≤ 1 - a) (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) (hE : ChainHyp D ε χ)
    {u v : ℂ} (hu : u ∈ annSet a) (hv : v ∈ annSet a) :
    D.internal (annSet a) u v ≤ ENNReal.ofReal ((9 + 2 * cχ χ) * ε ^ (χ - 1)) := by
  have hε1 : ε ≤ 1 := by linarith
  have hε4' : 2 * ε ≤ (1 - a) / 2 := by linarith
  have hrad : ∀ w ∈ annSet a, ∃ e : ℂ, ‖e‖ = 1 ∧
      D.internal (annSet a) w (((a + 1) / 2 : ℝ) * e) ≤ ENNReal.ofReal ((2 + cχ χ) * ε ^ (χ - 1)) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h] at hw; have := hw.1; simp at this; linarith
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
    refine ⟨w / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self hnw]
    · have hwe : w = ((‖w‖ : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) := by
        have : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnw
        field_simp
      have he1 : ‖w / (‖w‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self hnw]
      have := chain_radial_all ha0 ha1 hε hχ0 hE he1 hw.1 hw.2
      rw [← hwe] at this
      refine this.trans (ENNReal.ofReal_le_ofReal ?_)
      exact chainPotential_le ha0 ha1 hε hε1 hχ0 hχ1 (lt_min (by linarith [hw.1]) (by linarith [hw.2])).le
        (annDelta_le a _)
  obtain ⟨eu, heu, hu1⟩ := hrad u hu
  obtain ⟨ev, hev, hv1⟩ := hrad v hv
  -- arc part
  set w : ℂ := ev / eu with hw
  have heu0 : eu ≠ 0 := by intro h; rw [h] at heu; simp at heu
  have hwn : ‖w‖ = 1 := by rw [hw, norm_div, heu, hev, div_one]
  have hwexp : ev = eu * Complex.exp (Complex.I * ((Complex.arg w : ℝ) : ℂ)) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hwn, Complex.ofReal_one, one_mul] at this
    rw [mul_comm Complex.I, this, hw]; field_simp
  set n : ℕ := ⌈Real.pi / ε⌉₊ with hn
  have hnpi : Real.pi / ε ≤ n := Nat.le_ceil _
  have hn0 : 0 < n := by
    have : 0 < Real.pi / ε := by positivity
    exact Nat.ceil_pos.2 this
  have hnε : Real.pi ≤ n * ε := by
    have := mul_le_mul_of_nonneg_right hnpi hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at this
  have harc := chain_arc ha0 ha1 hε hε4' hχ0 hE heu (φ := Complex.arg w)
    (by rw [abs_le]; exact ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩) hn0 hnε
  rw [← hwexp] at harc
  have hnb : (n : ℝ) * ε ^ χ ≤ 5 * ε ^ (χ - 1) := by
    have h1 : (n : ℝ) ≤ Real.pi / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : ε ^ χ = ε ^ (χ - 1) * ε := by
      rw [Real.rpow_sub_one hε.ne']; field_simp
    have hpos : 0 < ε ^ (χ - 1) := Real.rpow_pos_of_pos hε _
    have hneg : ε ^ (0 : ℝ) ≤ ε ^ (χ - 1) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
    rw [Real.rpow_zero] at hneg
    calc (n : ℝ) * ε ^ χ ≤ (Real.pi / ε + 1) * ε ^ χ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.pi * ε ^ (χ - 1) + ε ^ (χ - 1) * ε := by rw [h2]; field_simp
      _ ≤ 5 * ε ^ (χ - 1) := by nlinarith [Real.pi_le_four]
  have harc' : D.internal (annSet a) (((a + 1) / 2 : ℝ) * eu) (((a + 1) / 2 : ℝ) * ev) ≤
      ENNReal.ofReal (5 * ε ^ (χ - 1)) := by
    refine harc.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hnb
  have hv1' : D.internal (annSet a) (((a + 1) / 2 : ℝ) * ev) v ≤
      ENNReal.ofReal ((2 + cχ χ) * ε ^ (χ - 1)) := by
    rw [show D.internal (annSet a) (((a + 1) / 2 : ℝ) * ev) v = D.internal (annSet a) v (((a + 1) / 2 : ℝ) * ev) from
      internalEDist_comm _ _ _]
    exact hv1
  have hpos : 0 ≤ (2 + cχ χ) * ε ^ (χ - 1) := by
    have := cχ_nonneg hχ0; positivity
  calc D.internal (annSet a) u v
      ≤ D.internal (annSet a) u (((a + 1) / 2 : ℝ) * eu) +
        D.internal (annSet a) (((a + 1) / 2 : ℝ) * eu) v := chain_internal_triangle D _ _ _ _
    _ ≤ D.internal (annSet a) u (((a + 1) / 2 : ℝ) * eu) +
        (D.internal (annSet a) (((a + 1) / 2 : ℝ) * eu) (((a + 1) / 2 : ℝ) * ev) +
          D.internal (annSet a) (((a + 1) / 2 : ℝ) * ev) v) :=
        add_le_add le_rfl (chain_internal_triangle D _ _ _ _)
    _ ≤ ENNReal.ofReal ((2 + cχ χ) * ε ^ (χ - 1)) +
        (ENNReal.ofReal (5 * ε ^ (χ - 1)) + ENNReal.ofReal ((2 + cχ χ) * ε ^ (χ - 1))) :=
        add_le_add hu1 (add_le_add harc' hv1')
    _ = ENNReal.ofReal ((9 + 2 * cχ χ) * ε ^ (χ - 1)) := by
        have h5 : 0 ≤ 5 * ε ^ (χ - 1) := by positivity
        rw [← ENNReal.ofReal_add h5 hpos, ← ENNReal.ofReal_add hpos (by positivity)]
        congr 1; ring

end LQGBallBdyDim
