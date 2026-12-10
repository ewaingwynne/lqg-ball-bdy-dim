import LQGBallBdyDim.Internal.Sec4.Lemma415Aux

/-!
# §4.3: Lemma 4.15, the layer bounds and the upper bound (4.46)

Gwynne, arXiv:1909.08588, Lemma 4.15, proof of the upper bound (paper.txt L2125-L2185), pointwise for a field
`f ∈ E^n(z)` (no probability).  Regularity hypotheses on `f` (all hold almost surely; see the report):

* `hW` : Weyl scaling at `f`, `weylScale ξ g (D f) = D (f + g)` for every continuous `g` (the conclusion of
  `IsStrongLQGMetric.weyl`);
* `hconv i` : the Fourier series of the harmonic parts `𝔥^{out}_{z,i}`, `𝔥^{in}_{z,i}` converge in `C(ℂ, ℝ)`
  (so that the continuous extensions `harmOutExt`, `harmInExt` of `HarmExt.lean` agree with the harmonic parts).

Main results: `layer_bound` (the three terms of (4.49) at scale `i` are at most
`C_i ε_i^{ξQ} e^{ξ h_{ε_i}(z)}`), `bandDiam_le_sum` (the chain (4.49)), `upper_exp` (using (4.38)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set LQGMetric Metric Filter Topology
open scoped ENNReal
open LQGMetric.Blueprint (ballO)

namespace LQGBallBdyDim

/-- the weight `C_i = c₆(i+1) + 2 A e^{ξ A}` multiplying `ε_i^{ξQ} e^{ξ h_{ε_i}(z)}` in the layer `i`
(as a function of the parameters `γ, A, K` only) -/
def C415par (γ A K : ℝ) (i : ℕ) : ℝ :=
  (if i + 1 = 1 then K else A * Real.exp (xiGamma γ * A * logGap (i + 1) ^ ((3 : ℝ) / 4))) +
    2 * (A * Real.exp (xiGamma γ * A))

/-- `C_i` for the parameters `p` -/
def C415 (p : EvPar) (i : ℕ) : ℝ := C415par p.γ p.A p.K i

theorem c6_nonneg {p : EvPar} (hA : 0 ≤ p.A) (hK : 0 ≤ p.K) (j : ℕ) : 0 ≤ c6 p j := by
  unfold c6
  split_ifs
  · exact hK
  · positivity

theorem C415par_pos {γ A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (i : ℕ) : 0 < C415par γ A K i := by
  unfold C415par
  have : 0 ≤ (if i + 1 = 1 then K else A * Real.exp (xiGamma γ * A * logGap (i + 1) ^ ((3 : ℝ) / 4))) := by
    split_ifs
    · exact hK
    · positivity
  have : 0 < A * Real.exp (xiGamma γ * A) := by positivity
  linarith

variable {p : EvPar} {μ : Measure DistC} {c7 : Set (DistOn (ballO 0 (1 / 3)))} {n : ℕ} {z : ℂ} {f : DistC}

/-- the Weyl-scaling hypothesis at the field `f` -/
abbrev WeylScalingAt (p : EvPar) (f : DistC) : Prop :=
  ∀ (g : C(ℂ, ℝ)) (x y : ℂ), weylScale (xiGamma p.γ) g (p.D f) x y =
    ENNReal.ofReal ((p.D (addFun f g)).1 (x, y))

/-- non-vacuity: for a strong LQG metric the Weyl hypothesis holds almost surely -/
theorem ae_weylAt {γ : ℝ} {D : DistC → ContMetric} (hD : IsStrongLQGMetric γ D) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistC} (hh : IsGFFPlusCont h P)
    (p : EvPar) (hp : p.γ = γ) (hpD : p.D = D) : ∀ᵐ ω ∂P, WeylScalingAt p (h ω) := by
  filter_upwards [hD.weyl P h hh] with ω hw
  subst hp; subst hpD
  exact hw

theorem addFun_addFun_eq (h : DistC) (f g : C(ℂ, ℝ)) : addFun (addFun h f) g = addFun h (f + g) :=
  DFGPS.T12.addFun_addFun' h f g

/-- the inner annulus piece of (4.51) -/
theorem piece_in (hf : f ∈ En p μ c7 n z) (hξ : 0 < xiGamma p.γ) (hW : WeylScalingAt p f)
    {i : ℕ} (hin : i < n)
    (hconv : ∃ g, Tendsto (partIn f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) :
    Blueprint.internalDiam (p.D f) (Blueprint.annulus z (epsJ i / 2) (epsJ i) : Set ℂ)
        (Blueprint.annulus z (epsJ i / 2) (epsJ i) : Set ℂ) ≤
      ENNReal.ofReal (Real.exp (xiGamma p.γ * (circleAvg f (epsJ i) z + p.A)) *
        (p.A * epsJ i ^ (xiGamma p.γ * Q p.γ))) := by
  have hHin : f ∈ Hin p z i := mem_Hin_of_En hf (j := i + 1) (by omega) (by omega)
  have hc9 : f ∈ cond9In p z (i + 1) := Ezj_cond9In (mem_Ezj_of_En hf (by omega) (by omega))
  have hc9' : ∀ u ∈ ratPts ∩ (Blueprint.annulus z (epsJ i / 2) (epsJ i) : Set ℂ),
      |harmIn f z (epsJ i / 3) (epsJ i) u| ≤ p.A := hc9
  have hext := abs_harmInExt_le (m := epsJ i / 2) (by have := epsJ_pos i; positivity) hconv hc9'
  set ext := harmInExt f z (epsJ i / 3) (epsJ i) (epsJ i / 2) with hext_def
  set a := circleAvg f (epsJ i) z with ha
  have hfield : addFun f (ContinuousMap.const ℂ (-a) + -ext) = fieldIn z i f := by
    unfold fieldIn centerAt addConst
    rw [addFun_addFun_eq]
  have key := internalDiam_le_of_weyl hW (Blueprint.annulus z (epsJ i / 2) (epsJ i)).isOpen
    (ContinuousMap.const ℂ (-a) + -ext) (b := xiGamma p.γ * (a + p.A)) (by
      intro x hx
      have := (abs_le.1 (hext x hx)).2
      have h2 : -ext x ≥ -p.A := by linarith [(abs_le.1 (hext x hx)).1]
      show -(xiGamma p.γ * (a + p.A)) ≤ xiGamma p.γ * ((ContinuousMap.const ℂ (-a) + -ext) x)
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.neg_apply]
      nlinarith)
  rw [hfield] at key
  refine key.trans ?_
  have := hHin.1
  have h2 : Blueprint.internalDiam (p.D (fieldIn z i f)) (Blueprint.annulus z (epsJ i / 2) (epsJ i) : Set ℂ)
      (Blueprint.annulus z (epsJ i / 2) (epsJ i) : Set ℂ) ≤
      ENNReal.ofReal (p.A * epsJ i ^ (xiGamma p.γ * Q p.γ)) := this
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr

theorem mem_cond9Out_of_En (hf : f ∈ En p μ c7 n z) {i : ℕ} (hin : i < n) : f ∈ cond9Out p z i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Ez0_cond9Out hf.1
  · exact Ezj_cond9Out (mem_Ezj_of_En hf hi hin.le)

/-- the outer annulus piece (third sum of (4.49)) -/
theorem piece_out (hf : f ∈ En p μ c7 n z) (hξ : 0 < xiGamma p.γ) (hW : WeylScalingAt p f)
    {i : ℕ} (hin : i < n)
    (hconv : ∃ g, Tendsto (partOut f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) :
    Blueprint.internalDiam (p.D f) (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ)
        (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ) ≤
      ENNReal.ofReal (Real.exp (xiGamma p.γ * (circleAvg f (epsJ i) z + p.A)) *
        (p.A * epsJ i ^ (xiGamma p.γ * Q p.γ))) := by
  have hHout : f ∈ Hout p z i := mem_Hout_of_En hf (j := i + 1) (by omega) (by omega)
  have hc9 : f ∈ cond9Out p z i := mem_cond9Out_of_En hf hin
  have hc9' : ∀ u ∈ ratPts ∩ (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ),
      |harmOut f z (epsJ i / 3) (epsJ i) u| ≤ p.A := hc9
  have hext := abs_harmOutExt_le (m := epsJ i / 2) (by have := epsJ_pos i; positivity) hconv hc9'
  set ext := harmOutExt f z (epsJ i / 3) (epsJ i) (epsJ i / 2) with hext_def
  set a := circleAvg f (epsJ i) z with ha
  have hfield : addFun f (ContinuousMap.const ℂ (-a) + -ext) = fieldOut z i f := by
    unfold fieldOut centerAt addConst
    rw [addFun_addFun_eq]
  have key := internalDiam_le_of_weyl hW (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2)).isOpen
    (ContinuousMap.const ℂ (-a) + -ext) (b := xiGamma p.γ * (a + p.A)) (by
      intro x hx
      have h2 : -ext x ≥ -p.A := by linarith [(abs_le.1 (hext x hx)).1, (abs_le.1 (hext x hx)).2]
      show -(xiGamma p.γ * (a + p.A)) ≤ xiGamma p.γ * ((ContinuousMap.const ℂ (-a) + -ext) x)
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.neg_apply]
      nlinarith)
  rw [hfield] at key
  refine key.trans ?_
  have := hHout.1
  have h2 : Blueprint.internalDiam (p.D (fieldOut z i f)) (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ)
      (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ) ≤
      ENNReal.ofReal (p.A * epsJ i ^ (xiGamma p.γ * Q p.γ)) := this
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr

/-- the three terms of the layer `i` (the `i`-th summands of (4.49)) -/
theorem layer_bound (hf : f ∈ En p μ c7 n z) (hA : 0 < p.A) (hK : 0 ≤ p.K) (hξ : 0 < xiGamma p.γ)
    (hW : WeylScalingAt p f) {i : ℕ} (hin : i < n)
    (hconvO : ∃ g, Tendsto (partOut f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g))
    (hconvI : ∃ g, Tendsto (partIn f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) :
    Blueprint.internalDiam (p.D f) (Blueprint.annulus z (epsJ (i + 1)) (epsJ i / 3) : Set ℂ)
        (Blueprint.annulus z (epsJ (i + 1)) (epsJ i / 3) : Set ℂ) +
      Blueprint.internalDiam (p.D f) (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ)
        (Blueprint.annulus z (epsJ i / 3) (epsJ i / 2) : Set ℂ) +
      Blueprint.internalDiam (p.D f) (Blueprint.annulus z (epsJ i / 2) (epsJ i) : Set ℂ)
        (Blueprint.annulus z (epsJ i / 2) (epsJ i) : Set ℂ) ≤
    ENNReal.ofReal (C415 p i * (epsJ i ^ (xiGamma p.γ * Q p.γ) *
      Real.exp (xiGamma p.γ * circleAvg f (epsJ i) z))) := by
  have h6 : f ∈ cond6 p z (i + 1) := Ezj_cond6 (mem_Ezj_of_En hf (by omega) (by omega))
  have h6' : Blueprint.internalDiam (p.D f) (Blueprint.annulus z (epsJ (i + 1)) (epsJ i / 3) : Set ℂ)
      (Blueprint.annulus z (epsJ (i + 1)) (epsJ i / 3) : Set ℂ) ≤
      ENNReal.ofReal (c6 p (i + 1) * epsJ i ^ (xiGamma p.γ * Q p.γ) *
        Real.exp (xiGamma p.γ * circleAvg f (epsJ i) z)) := h6
  have h2 := piece_out hf hξ hW hin hconvO
  have h3 := piece_in hf hξ hW hin hconvI
  have hε := epsJ_pos i
  set P := epsJ i ^ (xiGamma p.γ * Q p.γ) with hP
  set E := Real.exp (xiGamma p.γ * circleAvg f (epsJ i) z) with hE
  have hP0 : 0 < P := Real.rpow_pos_of_pos hε _
  have hE0 : 0 < E := Real.exp_pos _
  have hex : Real.exp (xiGamma p.γ * (circleAvg f (epsJ i) z + p.A)) * (p.A * P) =
      p.A * Real.exp (xiGamma p.γ * p.A) * (P * E) := by
    rw [mul_add, Real.exp_add]; ring
  rw [hex] at h2 h3
  have hc6 := c6_nonneg hA.le hK (i + 1)
  have hq : 0 ≤ p.A * Real.exp (xiGamma p.γ * p.A) := by positivity
  calc _ ≤ ENNReal.ofReal (c6 p (i + 1) * P * E) +
        ENNReal.ofReal (p.A * Real.exp (xiGamma p.γ * p.A) * (P * E)) +
        ENNReal.ofReal (p.A * Real.exp (xiGamma p.γ * p.A) * (P * E)) := by gcongr
    _ = ENNReal.ofReal (C415 p i * (P * E)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold C415 C415par c6; ring

/-! ### The chain (4.49) and the exponent bound -/

theorem bandDiam_le_sum (hf : f ∈ En p μ c7 n z) (hA : 0 < p.A) (hK : 0 ≤ p.K) (hξ : 0 < xiGamma p.γ)
    (hW : WeylScalingAt p f) {m : ℕ} (hmn : m < n)
    (hconv : ∀ i, m ≤ i → i < n →
      (∃ g, Tendsto (partOut f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) ∧
      ∃ g, Tendsto (partIn f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) :
    bandDiam (p.D f) (cband z (epsJ n) (epsJ m)) ≤ ∑ i ∈ Finset.Ico m n,
      ENNReal.ofReal (C415 p i * (epsJ i ^ (xiGamma p.γ * Q p.γ) *
        Real.exp (xiGamma p.γ * circleAvg f (epsJ i) z))) := by
  refine (bandDiam_layers_le (p.D f) z m n hmn).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_Ico.1 hi
  exact layer_bound hf hA hK hξ hW hi'.2 (hconv i hi'.1 hi'.2).1 (hconv i hi'.1 hi'.2).2

/-- the open annulus `A_{ε_n, ε_m}(z)` lies in the closed band -/
theorem annulus_subset_cband (z : ℂ) (n m : ℕ) :
    (Blueprint.annulus z (epsJ n) (epsJ m) : Set ℂ) ⊆ cband z (epsJ n) (epsJ m) :=
  fun _ hw => ⟨hw.1.le, hw.2.le⟩

/-- `G_i = A + |α| log 3 + A S_i` -/
def G415par (A α : ℝ) (i : ℕ) : ℝ := A + |α| * Real.log 3 + A * Ssum i

/-- the exponent `W_i = log C_i + ξ G_i` -/
def W415par (γ α A K : ℝ) (i : ℕ) : ℝ := Real.log (C415par γ A K i) + xiGamma γ * G415par A α i

theorem term_le_exp {γ α A K : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hξ : 0 < xiGamma γ) {i : ℕ} {a : ℝ}
    (ha : |a - α * Lscale i| ≤ G415par A α i) :
    C415par γ A K i * (epsJ i ^ (xiGamma γ * Q γ) * Real.exp (xiGamma γ * a)) ≤
      Real.exp (W415par γ α A K i - xiGamma γ * (Q γ - α) * Lscale i) := by
  have hC := C415par_pos (γ := γ) hA hK i
  have h1 : a ≤ α * Lscale i + G415par A α i := by linarith [(abs_le.1 ha).2]
  have h2 : epsJ i ^ (xiGamma γ * Q γ) = Real.exp (-(xiGamma γ * Q γ) * Lscale i) := epsJ_rpow i _
  rw [h2, ← Real.exp_add]
  calc C415par γ A K i * Real.exp (-(xiGamma γ * Q γ) * Lscale i + xiGamma γ * a)
      ≤ C415par γ A K i * Real.exp (-(xiGamma γ * Q γ) * Lscale i +
          xiGamma γ * (α * Lscale i + G415par A α i)) := by
        gcongr
    _ = Real.exp (W415par γ α A K i - xiGamma γ * (Q γ - α) * Lscale i) := by
        have : ∀ X : ℝ, C415par γ A K i * Real.exp X = Real.exp (Real.log (C415par γ A K i) + X) := by
          intro X; rw [Real.exp_add, Real.exp_log hC]
        rw [this]
        congr 1
        unfold W415par
        ring

theorem isLittleL_log_C415par {γ A K : ℝ} (hA : 0 < A) (hξ : 0 < xiGamma γ) :
    IsLittleL fun i => Real.log (C415par γ A K i) := by
  set q₀ := 2 * (A * Real.exp (xiGamma γ * A)) with hq₀
  set q₁ := A + 2 * (A * Real.exp (xiGamma γ * A)) with hq₁
  have hq₀p : 0 < q₀ := by positivity
  have hq₁p : 0 < q₁ := by positivity
  refine ((isLittleL_const (|Real.log q₀| + |Real.log q₁|)).add
    (isLittleL_logGap_rpow_succ.const_mul (xiGamma γ * A))).of_abs_le ⟨1, fun i hi => ?_⟩
  have hne : i + 1 ≠ 1 := by omega
  have ht : 0 ≤ logGap (i + 1) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (logGap_pos _ (by omega)).le _
  set t := logGap (i + 1) ^ ((3 : ℝ) / 4) with htdef
  have hC : C415par γ A K i = A * Real.exp (xiGamma γ * A * t) + q₀ := by
    unfold C415par; simp only [hne, ↓reduceIte]; rfl
  have hex1 : 1 ≤ Real.exp (xiGamma γ * A * t) := Real.one_le_exp (by positivity)
  have hlow : q₀ ≤ C415par γ A K i := by rw [hC]; nlinarith [Real.exp_pos (xiGamma γ * A * t)]
  have hup : C415par γ A K i ≤ q₁ * Real.exp (xiGamma γ * A * t) := by
    rw [hC, hq₁]
    have : q₀ ≤ q₀ * Real.exp (xiGamma γ * A * t) := by nlinarith
    nlinarith
  have hCp : 0 < C415par γ A K i := lt_of_lt_of_le hq₀p hlow
  have l1 : Real.log q₀ ≤ Real.log (C415par γ A K i) := Real.log_le_log hq₀p hlow
  have l2 : Real.log (C415par γ A K i) ≤ Real.log q₁ + xiGamma γ * A * t := by
    calc _ ≤ Real.log (q₁ * Real.exp (xiGamma γ * A * t)) := Real.log_le_log hCp hup
      _ = _ := by rw [Real.log_mul hq₁p.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hY : 0 ≤ |Real.log q₀| + |Real.log q₁| + xiGamma γ * A * t := by positivity
  rw [abs_of_nonneg hY]
  rw [abs_le]
  constructor <;> nlinarith [neg_abs_le (Real.log q₀), le_abs_self (Real.log q₁), abs_nonneg (Real.log q₀),
    abs_nonneg (Real.log q₁), le_abs_self (Real.log q₀), neg_abs_le (Real.log q₁), mul_nonneg (mul_nonneg hξ.le hA.le) ht]

theorem isLittleL_W415par {γ α A K : ℝ} (hA : 0 < A) (hξ : 0 < xiGamma γ) :
    IsLittleL (W415par γ α A K) := by
  have h := (isLittleL_log_C415par (γ := γ) (K := K) hA hξ).add
    ((isLittleL_const (xiGamma γ * (A + |α| * Real.log 3))).add (isLittleL_Ssum.const_mul (xiGamma γ * A)))
  have e : W415par γ α A K = fun i => Real.log (C415par γ A K i) +
      (xiGamma γ * (A + |α| * Real.log 3) + xiGamma γ * A * Ssum i) := by
    funext i; unfold W415par G415par; ring
  rw [e]
  exact h

/-- **(4.49)–(4.52)** in exponential form: for `m < n` and `f ∈ E^n(z)` (with `|h_{ε_0}(z)| ≤ A`),
`sup_{u,v ∈ cl A_{ε_n,ε_m}(z)} D_h(u,v) ≤ Σ_{m ≤ i < n} exp (W_i - ξ(Q-α) L_i)`. -/
theorem bandDiam_le_exp (hf : f ∈ En p μ c7 n z) (hA : 0 < p.A) (hK : 0 ≤ p.K) (hξ : 0 < xiGamma p.γ)
    (h0 : |circleAvg f (epsJ 0) z| ≤ p.A) (hW : WeylScalingAt p f) {m : ℕ} (hmn : m < n)
    (hconv : ∀ i, m ≤ i → i < n →
      (∃ g, Tendsto (partOut f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) ∧
      ∃ g, Tendsto (partIn f z (epsJ i / 3) (epsJ i) (epsJ i / 2)) atTop (𝓝 g)) :
    bandDiam (p.D f) (cband z (epsJ n) (epsJ m)) ≤ ∑ i ∈ Finset.Ico m n,
      ENNReal.ofReal (Real.exp (W415par p.γ p.α p.A p.K i -
        xiGamma p.γ * (Q p.γ - p.α) * Lscale i)) := by
  refine (bandDiam_le_sum hf hA hK hξ hW hmn hconv).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_Ico.1 hi
  refine ENNReal.ofReal_le_ofReal ?_
  exact term_le_exp (γ := p.γ) (α := p.α) (A := p.A) (K := p.K) hA hK hξ
    (circleAvg_scale_bound hf h0 i hi'.2.le)

end LQGBallBdyDim
