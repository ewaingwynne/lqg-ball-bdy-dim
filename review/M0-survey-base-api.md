# M0 survey S-A: base API map for GFF and metric tools (read-only)

Project: Lean formalization of E. Gwynne, *The dimension of the boundary of an LQG metric ball*
(arXiv:1909.08588). Survey worker S-A, 2026-12-09. Brief: `briefs/M0-S-A-base-api.md`.

Paper numbering follows the PDF (Lemma 4.3 = `lem-E-msrble`, 4.4 = `lem-rn-msrble`, 4.5 = `lem-in-out-ind`,
4.6 = `lem-H-msrble`, 6.2 = `lem-internal-diam`, 6.3 = `lem-meanzero-diam`, 6.4 = `lem-rn-sup-plane`,
6.5 = `lem-rn-sup`, 6.6 = `lem-harmonic-sup`, 6.7 = `lem-gff-split`, A.1 = `lem-whole-plane-markov`,
A.2 = `lem-gff-abs-cont`). TeX lines are cited as `tex:Lx`.

Prior work reused, not redone: `~/lqg-metric-kpz/review/M0-survey-base-api.md` (statement layer, parameter facts,
strong => weak `GM.gm_eq1_15`, DFGPS chain, W1 verdict on `circleAvg`). Everything below marked VERIFIED was
re-checked here by a Lean probe (`lake env lean`, imports only, no rebuild). Probes were deleted afterwards.

## 0. Conventions, build status, headline findings

Status words. FOUND = usable as is. PARTIAL = a usable fragment, or a form that needs a short derivation or
discharge. MISSING = nothing usable. "Unconditional" means: no open `Prop`-node hypothesis, or all such
hypotheses are discharged by exhibited named terms (given below, VERIFIED to have axioms
`[propext, Classical.choice, Quot.sound]`). Paths are relative to
`.lake/packages/lean-formalizations/` (the base) unless they start with `LQGMetricKPZ` (then
`.lake/packages/lqg-metric-kpz/`). Namespaces are given in the fully qualified names.

**Build status of the base (important).** I compared `.lean` sources with `.olean` files in
`.lake/packages/lean-formalizations/.lake/build/lib/lean`:

| library | sources | built | consequence |
|---|---|---|---|
| `LQGMetric` | 2362 | 2362 | everything in `LQGMetric/` is importable |
| `QuantumZipper` | 2846 | 931 | the modules `LQGMetric` imports are built (e.g. `Proofs/LQG/WedgeToolkit`, `Proofs/GFF/LateralGerm`, `Proofs/Probability/CameronMartin`, `Proofs/GFF/K3/DualExistence`); the rest is source only |
| `LQGDimension` | 115 | 107 | gaussian/chaining files built; `Existence/*` and `Sanity` not |
| `BrownianMotion` | 16 | 16 | built |
| `MatedCRTHarmonic`, `SmallGammaGeodesics`, `GaussianLQG`, `SupercriticalLQGUniqueness`, `HigherDim*`, `InteractingSLE`, ... | | 0 | **not built, not importable** (`import SmallGammaGeodesics...` fails: "unknown module prefix"). Their sources are readable templates only; using them means copying (needs orchestrator approval, `PROVENANCE.md`) or a rebuild (forbidden for S-A). |

So the survey separates **IMPORTABLE** from **SOURCE ONLY** items. Items of `SmallGammaGeodesics`/`MatedCRTHarmonic` listed
below as templates are SOURCE ONLY.

**Docstring caveat.** Several module docstrings advertise declarations that do not exist in this pin:
`Field/CameronMartin.lean` (`lawPair0_addFun_le_sqrt`, `integral_cmDensity_sq`, `abs_lawPair0_addFun_sub_le`,
`integral_comp_addFun`, `rnDeriv_lawPair0_addFun`: absent; only `lawPair0_addFun_eq_withDensity`,
`lawPair0_addFun_ac`, `lawPair0_ac_addFun` exist), `Field/ZeroBoundary.lean` (`exists_isZBGFFProcess`,
`isZBGFFProcess_of_isZeroBoundaryGFFOn`: absent), `Field/MarkovFinal.lean` (`lmLem2_1_bdd`: absent; the bounded
case is `MarkovAsm.lmLem2_1AE_bdd`, `Field/MarkovAsm.lean:114`). Every name below was grepped or probed.

### Headline findings

1. **Markov property (A.1): FOUND for every use I could find in the paper.** `DFGPS.markov_normAt` (any whole-plane GFF
   normalized at any circle `∂B_r(z)`, any open `V` disjoint from that circle, bounded or not) and
   `HarmExist.exists_isHarmPart` (any additive constant, bounded open `U`) are unconditional. V meeting the
   normalization circle ("zero-boundary GFF minus its average over `∂𝔻 ∩ V`") is MISSING; the paper's applications
   (Lemmas 4.4, 4.5, 4.6, 6.4, 6.5, tex:L1273, L1502, L1639, L2064, L2886, L2993) all use `V` disjoint from the
   normalizing circle as far as I checked (not read line by line).
2. **Cameron–Martin (A.2): PARTIAL.** Only for smooth compactly supported `φ ∈ TestC`, only as a law on the mean-zero
   pairings `TestC0 → ℝ` (`lawPair0`), not on `DistC` and not for restrictions to `B_s`. For the
   zero-boundary GFF and harmonic shifts (cut-off) the Miller–Qian machinery gives mutual AC with moment bounds of the
   restricted RN derivatives, `MQ.mqLem4_1Gen`, unconditional. Continuous `f` with finite Dirichlet energy: MISSING (all
   paper uses I found are smooth bumps or `ψ·𝔣`, which are smooth).
3. **Uniform RN bounds over a harmonic family (6.4, 6.5): MISSING** (the hardest gap). Ingredients exist (`MQ.exists_cutoff_harm`,
   `MQ.norm_fderiv_le_of_harmonic`, `SupTail.borellTIS_iSup_continuous`, Mathlib Poisson/Harnack) but the
   `sup/inf` over an uncountable family inside a conditional expectation is not there.
4. **Radial/lateral independence (6.7): MISSING for the whole plane.** Base has the half-plane free GFF version
   (`QuantumZipper.WedgeTK.indepFun_radialProc_lateralPart`, built) and the local `CircleAvgIndep.indepFun_circleAvg_restrict`.
   The circle-average process is a continuous standard Brownian motion for every centre (FOUND, unconditional).
5. **σ-algebra API (4.3, 4.5, 4.6, Thm 2.9 cond. 2): mostly FOUND** (`fieldSigma`, `fieldSigmaClosed` = `⋂_ε σ(h|_{B_ε(K)})`,
   `AEEventIn`, measurability of circle averages w.r.t. the germ σ-algebra, `CondIndepEv`, locality of `D_h`).
6. **Metric inputs: FOUND, unconditional**, with discharge terms `LM.lmLem3_1a`, `LQGMetricKPZ.Base.dgThm1_5KU`,
   `LQGMetricKPZ.Base.dgProp3_21` (VERIFIED): DFGPS Props 3.1, 3.9, Lemmas 3.19, 3.20 (both displays, squares included),
   3.21, 3.22, Prop 3.18, a.s. existence of geodesics between all pairs (`GM.gm_S1_1`), a.s. uniqueness for fixed pairs
   (`MQ.mqThm1_2Weak`). The paper's Hölder event 𝓗^ε (2.20) with `P → 1` is not stated; it follows from Prop 3.18 or from
   KPZ's `holder_local_ae_ball` in a few lines. **(2.20) as printed is false for `u = v`** (see §G7).
7. **Not in any library:** metric thick points `T̂^α`, metric ball boundary `∂𝓑_s` objects/dimensions, esssup (1.4), a generic Frostman
   measure from one/two-point estimates ([MWW16 Prop 4.8]; KPZ has a thick-point-specific instance), the
   `h + Xφ` product-space plumbing (only the Fubini pattern `MQ.measure_pair0_eq_zero_of_shift_null`).

---

## G1. Whole-plane Markov property (Lemma A.1 = [GMS19 Lemma 2.2])

### G1.1 Markov decomposition, normalized field, `V` disjoint from `∂𝔻` — FOUND, unconditional (VERIFIED)
`LQGMetric.MarkovFinal.lmLem2_1 : Blueprint.LMLem2_1`, `Field/MarkovFinal.lean:44`, axioms standard. The Prop:
`Blueprint/LMResults.lean:82`

```
def LMLem2_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC),
    IsNormalizedWPGFF h P → ∀ V : TopologicalSpace.Opens ℂ,
      Disjoint (V : Set ℂ) (Metric.sphere (0 : ℂ) 1) →
    ∃ hh hz : Ω → DistC, (∀ ω, h ω = hh ω + hz ω) ∧
      (∀ᵐ ω ∂P, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (V : Set ℂ) ∧
        ∀ φ : TestOn V, restrictTo V (hh ω) φ = ∫ x, g x * φ x) ∧
      (∃ G : Ω → DistC, @Measurable Ω DistC (fieldSigmaClosed h (V : Set ℂ)ᶜ) _ G ∧ hh =ᵐ[P] G) ∧
      IndepFun hh hz P ∧
      IsZeroBoundaryGFF V (fun ω => restrictTo V (hz ω)) P ∧
      (∀ ω, restrictTo (toOpens (closure (V : Set ℂ))ᶜ isClosed_closure.isOpen_compl) (hz ω) = 0) ∧
      Indep (MeasurableSpace.comap hz inferInstance) (fieldSigmaClosed h (V : Set ℂ)ᶜ) P
```
`V` arbitrary open (bounded or not). Harmonic clause is a.s. (not every `ω`; this is D61 in the base, matches the paper
where distributions are a.s. objects). Paper use: Lemma A.1; wrapper for everything below.

### G1.2 Markov decomposition at an arbitrary normalization circle — FOUND, unconditional (VERIFIED)
`LQGMetric.DFGPS.markov_normAt`, `Papers/DFGPS/MarkovNorm.lean:170`:
```
theorem markov_normAt (hLM : LMLem2_1) (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsWholePlaneGFF h P) (hr : 0 < r) (z : ℂ)
    (hn : ∀ᵐ ω ∂P, circleAvg (h ω) r z = 0) (V : Opens ℂ)
    (hV : Disjoint (V : Set ℂ) (sphere z r)) :
    ∃ hh hz : Ω → DistC, <same 7 clauses as G1.1 with fieldSigmaClosed h Vᶜ>
```
Unconditional via `DFGPS.markov_normAt MarkovFinal.lmLem2_1`. This is the form needed after scale/translation reduction
`h(ε_{j-1}·+z) − h_{ε_{j-1}}(z) =_d h` (paper (Lemmas 4.4–4.6, 4.8, 6.4–6.5)).
Variants (all `Papers/…`, built):
* `LQGMetric.DFGPS.markov_zb_coupling` (`Papers/DFGPS/L2_8Couple.lean:34`): any whole-plane GFF `h` (any additive constant), bounded `V`
  disjoint from `∂B_r(z)`: decomposition of `addConst (h ω) (-circleAvg (h ω) r z) = hh ω + hz ω`, plus coupling with the process
  `Xh : BddOn V → Ω → ℝ`.
* `LQGMetric.CONF.markov_normAt_ext` (`Papers/CONF/S3D112M2.lean:62`): bounded `V`, same plus `IsZBExtField V hz P`
  (law of `h̊` extended by zero on `DistC`; `IsZBExtField` at `Papers/CONF/S3D108K1.lean:55`).
* `LQGMetric.CONF.markov_harmPart_dec` (`Papers/CONF/S3L35B8.lean:29`): arbitrary open `U` (not nec. bounded) disjoint from `∂B_ρ(w)`,
  gives a *raw* harmonic part `H : Ω → ℂ → ℝ` (`HarmLoc.IsHarmPartRaw`) with the decomposition `g = G + hz` and `G ⫫ hz`, `G|_U = ∫ H ·`.

### G1.3 Existence of the harmonic part for any additive constant, bounded `U` — FOUND, unconditional (VERIFIED)
`LQGMetric.HarmExist.exists_isHarmPart`, `Field/HarmExistB.lean:41`:
```
theorem exists_isHarmPart {h : Ω → DistC} (hh : IsWholePlaneGFF h P) {U : Set ℂ}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) : ∃ H, Blueprint.IsHarmPart P h U H
```
`Blueprint.IsHarmPart` (`Blueprint/CONFDefs.lean:99`): `∀ ω, HarmonicOnNhd (H ω) U` and for `φ` supported in `U`, `ψ` supported off `cl U`, `∫ψ = 1`:
`P[h(φ − (∫φ)ψ) | fieldSigmaClosed0 h Uᶜ] =ᵐ (∫ H φ) − (∫φ) h(ψ)` (conditioning mod additive constants, `fieldSigmaClosed0`).
Also `HarmExist.isHarmPart_ae_eq` (`Field/HarmExistB.lean:105`, a.s. uniqueness on `U`), `HarmExist.harmPart_addConst_ae` (`:144`,
`𝔥^U_{h+a} = 𝔥^U_h + a`), `Blueprint.harmPart` (chosen version, junk 0 if none). Paper use: harmonic parts `𝔥_{z,j}`,
`𝔥^{in/out}_{z,j}` in the definition of `E_{z,j}` (§4.1), conditions 7–11; Lemma 4.5 (conditional independence).
Caveat: `IsHarmPart` is a conditional-expectation characterization; measurability of `(ω,u) ↦ H ω u` is not packaged
(KPZ-style `p412j_harmPart_completion`, `Papers/GM/S4/P412jComp.lean:112`, only transfers it to the completion).

### G1.4 General open `V` meeting the normalization circle ("zero-boundary GFF minus its average over `∂𝔻 ∩ V`") — MISSING
No statement for `V ∩ ∂𝔻 ≠ ∅` (first sentence of Lemma A.1). Only needed if the paper applies it to such `V` (not found; see headline 1). If needed:
derive from G1.2 by decomposing with a different normalization circle.

### G1.5 Zero-boundary GFF on `V` as an object — FOUND (VERIFIED for law uniqueness)
* `LQGMetric.IsZBGFFProcess` (`Field/ZeroBoundary.lean:51`): measurable centred Gaussian process indexed by `TestOn U` with
  `cov[X φ, X ψ; P] = zeroGFFTestCov U φ ψ` (dual Dirichlet form; kernel the Green function `G_U`).
* `LQGMetric.IsZeroBoundaryGFF` (`Field/ZeroBoundary.lean:59`): `structure (U : Opens ℂ) (g : Ω → DistOn U) (P) : Prop` with `measurable`, `process`.
* Law uniqueness: `LQGMetric.IsZeroBoundaryGFF.map_eq` (`Field/ZeroBoundaryLaw.lean:152`):
  `IsZeroBoundaryGFF U g P → IsZeroBoundaryGFF U g' P' → Measure.map g P = Measure.map g' P'` (axioms standard).
  So "the zero-boundary part is a zero-boundary GFF" is by definition plus law uniqueness. Any two have the same law on `𝒟'(U)`.
* Affine invariance: `LQGMetric.IsZeroBoundaryGFF.affine` (`Field/ZeroBoundaryField.lean:61`, `h̊^{rU+z}(r·+z) ~ h̊^U`), `IsZBGFFProcess.affine`.
* Monotonicity in the domain: `zeroGFFTestCov_self_mono` (`Field/ZeroBoundaryVar.lean:94`); admissibility for bounded `U`:
  `zbAdmissible_of_isBounded` (`Field/ZeroBoundaryAffine.lean:247`).
* Existence: no standalone `∃ IsZeroBoundaryGFF U g P` theorem. It is obtained from `GFFExist.exists_normalizedWPGFF`
  (`Field/ExistGFF.lean:83`) plus `markov_normAt` (for `V = B_r(z)` rescaled), or via QZ `K3.exists_zeroGFFOn`
  (`QuantumZipper/Proofs/GFF/K3/DualExistence.lean:73`) with the bridge for the extended process (`Field/ZeroBoundaryExt.lean`).
  Needed for non-vacuity lemmas of any `Prop` package mentioning a zero-boundary GFF.

---

## G2. Absolute continuity / Cameron–Martin (Lemma A.2 = [MS17 Prop 2.9]; Lemmas 6.4–6.5)

### G2.1 Whole-plane Cameron–Martin for test functions — PARTIAL (VERIFIED, unconditional for its class)
`LQGMetric.lawPair0_addFun_eq_withDensity`, `Field/CameronMartin.lean:137`:
```
theorem lawPair0_addFun_eq_withDensity (hh : IsWholePlaneGFF h P) (φ : TestC) :
    lawPair0 (fun ω => addFun (h ω) (testCont φ)) P =
      (lawPair0 h P).withDensity fun ξ => ENNReal.ofReal (cmDensity φ ξ)
```
with `cmDensity φ ξ = Real.exp (ξ (cmTest0 φ) - gradEnergy φ / 2)`, `gradEnergy φ = (2π)⁻¹ ∫ ‖fderiv ℝ φ z‖²`,
`cmTest0 φ = −Δφ/(2π)` (so `ξ (cmTest0 φ)` is `(h, φ)_∇`). Mutual AC: `lawPair0_addFun_ac` (`:156`), `lawPair0_ac_addFun` (`:161`).
Class of `f`: **only `TestC = 𝓓(ℂ,ℝ)`** (smooth, compactly supported), not continuous `f` with finite Dirichlet energy.
`lawPair0 h P = P.map (fun ω => pair0 (h ω))` lives on `TestC0 → ℝ` (pairings with *mean-zero* test functions only). Gaps against Lemma A.2:
* the law on `DistC` (h normalized by `h_1(0) = 0`, `∫_{∂𝔻} f = 0`) is not stated; the transfer uses `GFFLaw.map_eq_of_normalized`-style recentering
  (`Field/GFFLaw.lean:135`: `map_eq_of_normalized`, laws of normalized fields coincide; not a CM statement);
* the RN derivative of the law of `h` w.r.t. that of `h + f` (the second display of A.2) follows from the first with `−f`, `exp(−(h+f,f)_∇+½(f,f)_∇)`, a one-line algebra but not stated;
* restriction to a sub-domain `B_s` is not there for the whole-plane field.
Related unconditional pieces: `QuantumZipper.CameronMartin.map_tiltMeasure_path`, `abs_measureReal_shift_sub_le` (built).
Paper use: Lemma A.2 (used at tex:L536, L736, L1943, L2105, L2360, L2625 with `f = x·φ` a smooth bump). For smooth `f` this suffices after the `DistC`-level transfer.

### G2.2 Fubini pattern for a uniform random multiple of a bump — FOUND (VERIFIED)
`LQGMetric.MQ.measure_pair0_eq_zero_of_shift_null`, `Papers/MQ/ShiftNull.lean:37`:
`IsWholePlaneGFF h P → ∀ φ : TestC, ∀ {C}, MeasurableSet C → (∀ᵐ ω ∂P, volume {a | a ∈ Icc 0 1 ∧ pair0 (addFun (h ω) (testCont (a • φ))) ∈ C} = 0) → P {ω | pair0 (h ω) ∈ C} = 0`.
A template for "condition on `h`, vary `X` uniform" (paper §2.1, Lemmas 2.4–2.6, Prop 2.2). Not the general product-space API (see G8).

### G2.3 Zero-boundary Cameron–Martin, shift by `F ∈ C_c^∞(U)` — FOUND (VERIFIED)
`LQGMetric.MQ.map_tiltMeasure_cmSigma`, `Papers/MQ/ZBCM.lean:63`:
`ZBAdmissible U → U.Nonempty → IsZBGFFProcess U X P → ∀ f : zsSub U, Measure.map (fun ω j => X j ω) (tiltMeasure X P (cmSigma f)) = Measure.map (fun ω j => X j ω + ∫ f x * j x) P`
(`exp(X(ρ_F) − (F,F)_∇/2)`-tilt). `MQ.lintegral_rnDeriv_tilt_rpow` (`:73`): `∫⁻ (dQ/dP)^q dP = ofReal (exp (q(q−1) covNorm / 2))`.
Paper: "zero-boundary GFF analog of Lemma A.2" (tex:L2836, L2886, proof of Lemmas 6.4–6.5).

### G2.4 Restriction to a sub-disc, harmonic shift, moments of the RN derivatives — FOUND, unconditional (VERIFIED)
`LQGMetric.MQ.mqLem4_1Gen : Blueprint.MQLem4_1Gen`, `Papers/MQ/Lem41.lean:49`, axioms standard. The Prop
(`Blueprint/MQGeodesic.lean`):
```
def MQLem4_1Gen : Prop :=
  ∀ ρ₁ ρ₂, 0 < ρ₁ → ρ₁ < ρ₂ → ρ₂ < 1 → ∀ M, 0 < M → ∀ p : ℝ, ∃ c, 0 < c ∧
    ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ {Ω : Type} [MeasurableSpace Ω] (P) [IsProbabilityMeasure P] (ht : Ω → DistC),
      Measurable ht → IsZeroBoundaryGFF (ballO z r) (fun ω => restrictTo (ballO z r) (ht ω)) P →
    ∀ g : ℂ → ℝ, HarmonicOnNhd g (ball z r) → ∀ a : ℝ, (∀ w ∈ ball z (ρ₂ * r), |g w - a| ≤ M) →
    ∀ G : DistC, (∀ φ : TestOn (ballO z r), restrictTo (ballO z r) G φ = ∫ x, (g x - a) * φ x) →
      let μ₀ := P.map fun ω => restrictTo (ballO z (ρ₁ * r)) (ht ω)
      let μg := P.map fun ω => restrictTo (ballO z (ρ₁ * r)) (ht ω + G)
      μg ≪ μ₀ ∧ μ₀ ≪ μg ∧ ∫⁻ x, (μg.rnDeriv μ₀ x)^p ∂μ₀ ≤ ofReal c ∧ ∫⁻ x, (μ₀.rnDeriv μg x)^p ∂μg ≤ ofReal c
```
This is the *per-function* statement: law of `(h̊ + 𝔣)|_{B_{ρ₁ r}}` vs `h̊|_{B_{ρ₁ r}}`, constants uniform in `z, r`, the field, and in all harmonic `g` with `|g − a| ≤ M` on `B(z,ρ₂ r)`.
Supporting: `MQ.exists_cutoff_harm` (`Papers/MQ/Cutoff.lean:34`: `F ∈ zeroSpace (ball z r)`, `F = g − a` on `B(z,ρ₁ r)`, `dirichletEnergyOn ≤ K₀`),
`MQ.norm_fderiv_le_of_harmonic` (`Papers/MQ/HarmGrad.lean:33`: `‖Dg(w)‖ ≤ 8M/s` for `|g−a| ≤ M` on `B(w,s)`),
`MQ.lintegral_rnDeriv_map_rpow_le` / `rnDeriv_map_moments_le` (`Papers/MQ/RNMoment.lean:40, 119`, Jensen/data processing for restrictions).
Paper use: Lemma 6.5 for one fixed `𝔣`; Lemma 4.8/Prop 4.8 one-scale RN bounds (condition 7 of `E_{z,j}`, `𝔉_{z,j}`), Lemma 6.8–6.13 per fixed function.
What it does **not** give: the *simultaneous* `inf/sup` over the whole family `𝔉(A,r)` (6.4–6.5), and the whole-plane `h` in place of `h̊` (see G2.5).

### G2.5 Uniform RN bounds over a harmonic family (Lemmas 6.4, 6.5, 6.6) — MISSING
Needed: `P[inf_{𝔣∈𝔉} M^s_𝔣 ≥ L⁻¹ ∧ sup_{𝔣∈𝔉} M^s_𝔣 ≤ L] ≥ p`, `M^s_𝔣` the RN derivative of `law((h̊+𝔣)|_{B_s})` w.r.t. `law(h̊|_{B_s})`.
Ingredients present: (i) `M̃_𝔣 = exp((h̊,ψ𝔣)_∇ − ½(ψ𝔣,ψ𝔣)_∇)` for the *smooth* `ψ𝔣` (G2.3); (ii) first-derivative sup bound `norm_fderiv_le_of_harmonic`
(Lemma 6.6 needs all derivatives: by the paper's induction using `∂_k𝔣` harmonic; higher derivatives not in the base); Mathlib has the Poisson integral formula and kernel
bounds (`Mathlib/Analysis/Complex/Harmonic/Poisson.lean`, `HarmonicOnNhd.circleAverage_poissonKernel_smul`; `Mathlib/Analysis/Complex/Poisson.lean`,
`re_herglotzRieszKernel_le`, `le_re_herglotzRieszKernel`); (iii) Borell–TIS for continuous Gaussian processes on a compact index (G6).
Missing: (a) `M^s_𝔣 = E[M̃_𝔣 | h̊|_{B_s}]` (RN derivative of a restriction is the conditional expectation of the full RN derivative; only the Jensen inequality is present);
(b) a.s. finiteness/continuity of `𝔣 ↦ (h̊, ψ𝔣)_∇` over the family `𝔉(A,r)` (a distribution is continuous in `C^∞_c` seminorms; base has Mathlib's `TestFunction` topology
but no packaged "sup over a bounded set of test functions is a.s. finite"); (c) Borell–TIS/exp-moment of the sup over `𝔉` (needs a compact index and continuous paths);
(d) the whole-plane version 6.4 from 6.5 via the Markov property (law of `h̊|_{B_s}` AC w.r.t. `h|_{B_s}`, product of RN derivatives).
This is the project's Fable candidate (PLAN §6, front G).

### G2.6 Whole-plane CM transfer (source-only templates)
`MatedCRTHarmonic/GMSCM/Normalized.lean` (local CM for a normalized whole-plane GFF, "L² density on every restricted-field space") and
`SmallGammaGeodesics/Lower/TV.lean` (`abs_lawPair0_addFun_sub_le`, TV bound) are SOURCE ONLY (libraries not built).

---

## G3. Radial/lateral decomposition (Lemma 6.7, [DMS14 Lemma 4.9])

### G3.1 `t ↦ h_{e^{-t}}(z)` is a standard Brownian motion, any centre — FOUND, unconditional (VERIFIED)
`LQGMetric.CircleAvg.isPreBrownianReal_circleAvg`, `Field/CircleAvgBridge.lean:156`:
```
theorem isPreBrownianReal_circleAvg (hh : IsWholePlaneGFF h P) (z : ℂ) :
    ∃ B, IsPreBrownianReal B P ∧ (∀ ω, Continuous fun t => B t ω) ∧
      ∀ t : ℝ≥0, (fun ω => B t ω) =ᵐ[P] fun ω => circleAvg (h ω) (Real.exp (-t)) z - circleAvg (h ω) 1 z
```
A continuous-path modification of `t ↦ h_{e^{-t}}(z) − h_1(z)` (any whole-plane GFF, any `z`). The time-reversed `t ∈ ℝ` two-sided version needs
`h_{e^{-t}}(z)` for `t < 0`, i.e. a second application with radii `≥ 1`, or `exists_isGFFCircleAverage_normalized` (`:127`) with the joint continuous version `H`.
Supporting laws (all VERIFIED): `CircleAvg.map_cInc` (`Field/CircleAvgProc.lean:72`, `h_r(z) − h_s(w)` centred Gaussian of variance `incCov`),
`CircleAvg.covariance_cInc` (`:95`), `CircleAvg.variance_cInc_one` (`Var(h_r(z) − h_1(z)) = |log r|`), `CircleAvg.isGaussianProcess_incProc` (`Field/CircleAvgGP.lean`),
the continuous version `CircleAvg.exists_continuous_version_circleAvg` (`Field/CircleAvgKolm.lean:173`) and
`DFGPS.exists_isCircleAvgVersion : IsWholePlaneGFF h P → ∃ H, DFGPS.IsCircleAvgVersion h P H` (`Papers/DFGPS/L2_3Tail.lean:47`; fields `cont`, `ae_eq`).
Scale/translation invariance: `CircleAvg.map_affine_sub_circleAvg` (`Field/CircleAvgAffine.lean:214`): for a normalized `h`, `r > 0`, `z`:
`P.map (fun ω => addConst (affineComp r z (h ω)) (-circleAvg (h ω) r z)) = P.map h`; `CircleAvg.map_eq_of_isNormalizedWPGFF` (`Field/CircleAvgLaw.lean:32`);
`GFFLaw.map_affine_normalized` (`Field/GFFLaw.lean:154`); `CircleAvg.ae_circleAvg_affineComp` (`Field/CircleAvgAffine.lean:194`: `(h(r·+z))_1(0) = h_r(z)` a.s.).
Warning (W1, from the KPZ survey): the pointwise `circleAvg` is junk-valued off an a.s. set per `(r,z)`. Suprema over `r ∈ [a,b]` (events `E°_{z,j}`, `H^{out/in}_{z,j}`, tex:L3071, L1355) must go through a version `H` (`IsCircleAvgVersion`). The paper's circle-average clauses then hold for `H`, equal a.s. to `circleAvg` at each fixed `(r,z)`.

### G3.2 Independence of the radial and lateral parts on the whole plane — MISSING
Nothing states: `{h_r(0) − h_b(0)}_{r∈[a,b]}`, `{h_r(0)}_{r≥b}`, `{h_r(0)−h_a(0)}_{r≤a}` independent of `h − h_{|·|}(0)`, nor the four-way independence of Lemma 6.7.
Nearest items:
* `CircleAvgIndep.indepFun_circleAvg_restrict` (`Field/CircleAvgIndep2.lean:156`, VERIFIED, unconditional):
```
IsWholePlaneGFF h P → ∀ z {ρ r}, 0 < ρ → ρ ≤ r → ∀ U : Opens ℂ, ↑U ⊆ closedBall z ρ →
  IndepFun (fun ω => circleAvg (h ω) ρ z - circleAvg (h ω) r z)
           (fun ω => restrictTo U (addConst (h ω) (-circleAvg (h ω) ρ z))) P
```
  (increment `h_ρ − h_r` independent of `(h − h_ρ(z))|_{B̄_ρ(z)}`; a scalar increment, local piece only.) Proof idea reusable: jointly Gaussian + zero covariance via Newton's theorem `CircleAvg.circLog_eq`.
* `QuantumZipper.WedgeTK.indepFun_radialProc_lateralPart` (`QuantumZipper/Proofs/LQG/WedgeToolkit.lean:1979`, built): for `IsFreeGFFModConstH X P` (free GFF on the **upper half plane**, semicircle averages) the radial process `A` is independent of the full coordinates of `lateralPart X`. Template (cross-covariance via rotation invariance, `D3Plus.kernelCov2_latFam_radPair`), not a whole-plane statement.
* `MatedCRTHarmonic.MatedCRT.lateralPart h := h - ofFunC (radialAvg h)` (`MatedCRTHarmonic/Frozen/MatedCRTLateralPart.lean`) and the cone files take the independence as a *hypothesis* or work on half-plane/wedge. SOURCE ONLY (not built).
Needed: a Gaussian-process proof on the whole plane (family `{h_r(0) − h_s(0)} ∪ {⟨h, φ − radSmear φ⟩}` jointly Gaussian with zero cross-covariance), plus the continuity-of-paths packaging to talk about the process `{h_r(0)−h_b(0)}_{r∈[a,b]}` as a random continuous function. Also the definition of `h − h_{|·|}(0)` as a distribution (`ofFunC` of a radial function with a log singularity at 0, integrable).

---

## G4. σ-algebras of field restrictions; measurability

### G4.1 Definitions — FOUND
* `LQGMetric.Blueprint.fieldSigma (h : Ω → DistC) (V : Opens ℂ) : MeasurableSpace Ω := comap (fun ω => restrictTo V (h ω)) inferInstance` — `σ(h|_V)` (`Blueprint/M2Defs.lean:119`).
* `Blueprint.fieldSigmaClosed (h) (K : Set ℂ) := ⨅ (ε) (_ : 0 < ε), fieldSigma h (nbhdO ε K)` — `σ(h|_K) := ⋂_ε σ(h|_{B_ε(K)})` (`:123`; matches the paper's definition, tex:L3190).
* `Blueprint.fieldSigma0On`, `fieldSigmaClosed0` (`:105, :110`): same modulo additive constants (the "viewed modulo additive constant" clauses of Lemma 4.6).
* `Blueprint.AEEventIn P m E := ∃ F, MeasurableSet[m] F ∧ E =ᵐ[P] F` (`:160`): "a.s. determined by". `LQGMetric.AEDeterminedBy` (`Statement/Metric.lean`).
* `Blueprint.annulus z r₁ r₂`, `ballO z r`, `nbhdO ε K`, `toOpens U hU` (`M2Defs.lean:43–55`), `internalDiam`, `setDist`, `ballM` (`:61–69`).

### G4.2 Basic lemmas — FOUND (names verified by source; signatures quoted)
* measurability of `restrictTo`: `LQGMetric.measurable_restrictTo (U) : Measurable (restrictTo U)` (`Field/Measurable.lean:53`); `fieldSigma h V ≤ mΩ`: `GM.gm_fieldSigma_le_of_measurable` (`Papers/GM/S4/Iterate4Meas.lean:38`); `fieldSigmaClosed h K ≤ mΩ`: `HarmLocB.fieldSigmaClosed_le` / `GM.fieldSigmaClosed_le` (`Field/HarmLocB.lean:70`, `Papers/GM/S2/BilipLocal.lean:144`).
* monotonicity: `GM.fieldSigma_mono (h) {V W} (hVW : V ≤ W) : fieldSigma h V ≤ fieldSigma h W` (`Papers/GM/S2/SpatialIndepCirc.lean:29`); `GM.gm_fieldSigma_le_fieldSigmaClosed (h) {U C} (hUC : ↑U ⊆ C) : fieldSigma h U ≤ fieldSigmaClosed h C` (`Papers/GM/S4/L47InputsA.lean:49`; also `DFGPS.fieldSigma_le_fieldSigmaClosed_of_subset`, `Papers/DFGPS/L2_17CoreSt.lean:30`).
* pairings: `GM.measurable_pair_fieldSigma (h) {V} (φ : TestC) (hφ : tsupport φ ⊆ V) : Measurable[fieldSigma h V] fun ω => h ω φ` (`:43`).
* "a.s. event is `σ(h|_K)`-measurable if it is `σ(h|_{B_{1/(n+1)}(K)})`-measurable for each `n`": `GM.gm_aeEventIn_fieldSigmaClosed` (`Papers/GM/S4/L46Meas.lean:44`). With `ae_fieldSigmaClosed` (`Papers/LM/L3_1Filt.lean:73`) for a.s. modifications of the field.
* a functional of the field that only depends on `h|_O` is `σ(h|_O)`-measurable: `DFGPS.comap_le_fieldSigma_of_local` (`Papers/DFGPS/L2_17CoreB.lean:53`: `hΦ : Measurable Φ → (∀ g g', restrictTo O g = restrictTo O g' → Φ g = Φ g') → comap (Φ ∘ Y) ≤ fieldSigma Y O`).
* translation/dilation: `LM.fieldSigma_transl`, `fieldSigmaClosed_transl` (`Papers/LM/L4_Trans.lean:58, 67`), `DFGPS.fieldSigmaClosed_affineComp_le` (`Papers/DFGPS/MarkovNorm.lean:106`); recentring: `HarmExist.fieldSigmaClosed_addConst_le` (`Field/HarmExistA.lean:51`), `GM.gm_fieldSigma_circleAvg_le` (`Papers/GM/S4/Iterate3E.lean:32`: `A ≤ W → sphere z |ρ| ⊆ W → fieldSigma (fun ω => addConst (h ω) (-circleAvg (h ω) ρ z)) A ≤ fieldSigma h W`) — this is exactly the bridge for "determined by `(h − h_{ε_{j-1}}(z))|_{A_{…}}`" in Lemma 4.3.
* circle averages are germ-measurable: `GM.measurable_circleAvg_fieldSigma (h) (r) (z) {ε} (hε : 0 < ε) : Measurable[fieldSigma h (nbhdO ε (sphere z |r|))] fun ω => circleAvg (h ω) r z` and
  `GM.measurable_circleAvg_fieldSigmaClosed (h r z) {K} (hK : sphere z |r| ⊆ K) : Measurable[fieldSigmaClosed h K] …` (`Papers/GM/S2/SpatialIndepCirc.lean:92, 108`). Joint measurability `measurable_circleAvg`, `measurable_circleAvg_left` (`Field/MeasurableAvg.lean:99, 116`).
* conditional independence: `LQGMetric.CondIndepEv G A B μ` (`Prob/CondIndepEv.lean:37`), with `condExp_sup_eq_of_condIndepEv` and converse; regular conditional laws via `condDistrib` (`Prob/CondLaw.lean`), conditionally i.i.d. copies `Prob/CondCopies.lean`.

### G4.3 Locality of `D_h` and measurability of metric functionals — PARTIAL
* Locality as an axiom: `IsStrongLQGMetric.locality` (`Statement/LQGMetric.lean:36`): for every `P, h` with `IsGFFPlusCont h P` and every open `U`, `∃ F : DistOn U → ℂ → ℂ → ℝ≥0∞, Measurable F ∧ ∀ᵐ ω, ∀ z ∈ U, w ∈ U, (D (h ω)).internal U z w = F (restrictTo U (h ω)) z w`. `F` depends on `(P,h)`; its range is `ℂ → ℂ → ℝ≥0∞` with the product σ-algebra, so only countable families of `(u,v)` are measurable for free.
* Closing the gap from countable to uncountable `sup_{u,v∈A} D(u,v;V)`: `ContMetric.continuousOn_internal (D) (hD : D.IsLength) {V} (hV : IsOpen V) : ContinuousOn (fun p => D.internal V p.1 p.2) (V ×ˢ V)` (`Metric/InternalC.lean:84`, LM Lemma 1.1) so sups over subsets of `V × V` equal countable sups on a dense subset; `GM.borelOnLen_forall_internalDiam` (`Papers/GM/S5/Event5Dense.lean:108`) packages `{g | ∀ i ∈ I, internalDiam (D g) (V i) (V i) ≤ hi g}` for countable families `V i`; `GM.measurable_setDist (A B) : Measurable fun d : ContMetric => setDist d A B` (`Papers/GM/S3/GoodAnnulusMeas4a.lean:175`) and `measurable_setDist_singleton`.
* `DFGPS.L319.indepFun_internalDiam` (`Papers/DFGPS/L3_19Proof.lean:34`, VERIFIED): for a weak LQG metric, `A ⊆ ball z ρ` nonempty, `ρ ≤ r`: `∃ Y measurable, IndepFun (h_ρ(z) − h_r(z)) Y ∧ Y =ᵐ ofReal (exp (−ξ h_ρ(z))) * internalDiam (D (h ω)) A (ball z ρ)`. This packages locality + the Gaussian independence of G3.2-type for annulus diameters (paper Lemmas 4.3, 6.2–6.3 style).
* Missing as such: the statement "`E_{z,j}` is `σ((h − h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}(z)})`-measurable" (Lemma 4.3) is a *composition* of the pieces above (conditions on `D`-distances, harmonic parts via `RNMsrble`, thick-point sup via version `H`), none of which is packaged; the harmonic-part/RN condition 7 needs G2.5/G8 (conditional-law machinery); "`D_{h−h_{|·−z|}(z)}`" as a metric of a non-GFF-plus-continuous distribution requires the Weyl lemma below with a modified radial function.

---

## G5. Harmonic functions

* Harmonic part on `V` as a harmonic function: in `markov_normAt` the clause `∃ g, HarmonicOnNhd g V ∧ ∀ φ : TestOn V, restrictTo V (hh ω) φ = ∫ g φ` (a.s.), and `IsHarmPart`'s `∀ ω, HarmonicOnNhd (H ω) U` (G1). Mean-value/point-value tools: `HarmLoc.unitBump`, `HarmLoc.integral_unitBump`, `GM.radBump`, `GM.pair_radBump_of_harmonic` (`Papers/GM/S2/SpatialIndepRad.lean`, `Field/HarmLocA.lean`) give measurable point evaluations of the harmonic part from pairings.
* Gradient bound: `MQ.norm_fderiv_le_of_harmonic` (`Papers/MQ/HarmGrad.lean:33`) — FOUND (VERIFIED, standard axioms): `0 < s → 0 < M → HarmonicOnNhd g (ball w s) → (∀ y ∈ ball w s, |g y − a| ≤ M) → ‖fderiv ℝ g w‖ ≤ 8 * M / s`.
* Cutoff with Dirichlet energy bound: `MQ.exists_cutoff_harm` (`Papers/MQ/Cutoff.lean:34`, VERIFIED).
* Higher derivatives (paper Lemma 6.6 for all multi-indices): MISSING; induction as in the paper (`∂_k𝔣` is harmonic, product of two gradient estimates). Harmonicity of partial derivatives: via `HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq` (Mathlib `Analysis/Complex/Harmonic/Analytic.lean`).
* Poisson kernel / harmonic extension: **not in LQGMetric** (only `poissonKernelH` on the half-plane in the unbuilt `InteractingSLE`). Mathlib (this pin) has `InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul`, `circleAverage_re_herglotzRieszKernel_smul` (`Mathlib/Analysis/Complex/Harmonic/Poisson.lean:42, 92`), bounds `re_herglotzRieszKernel_le`, `le_re_herglotzRieszKernel` (`Mathlib/Analysis/Complex/Poisson.lean:102, 135`), mean value property `HarmonicOnNhd.circleAverage_eq`, Liouville and Borel–Carathéodory. No harmonic extension operator on a Jordan domain `U ⊂ 𝔻` (Lemma 4.4 for a general Jordan domain uses the Markov property only, so the extension operator is not needed in the proof as written).
* Lemma 4.4 (RN derivative of `law((h̊+𝔣)|_U)` w.r.t. `law(h|_U)` is a.s. determined by `h|_{∂U}`): MISSING; see G8 (conditional laws). Needed objects: Markov property for `U \ ∂^ε U` conditioned on `h|_{∂^ε U}`, which the base only has in the "independent zero-boundary part" form.

---

## G6. Gaussian tools

* Borell–TIS: `LQGMetric.SupTail.borellTIS_iSup_continuous` (`Gaussian/SupTailField.lean:80`, VERIFIED, standard axioms):
  `IsGaussianProcess X P → (∀ t, ∫ X t = 0) → (∀ ω, Continuous fun t => X t ω) → Integrable (fun ω => ⨆ t, X t ω) P → ∀ {σ}, (∀ t, variance (X t) P ≤ σ^2) → ∀ {u}, 0 ≤ u → P.real {ω | u ≤ (⨆ t, X t ω) − ∫ ⨆ t, X t ω'} ≤ exp (−u^2/(2σ^2))` for compact separable `T`.
  Tails: `SupTail.tail_iSup_le`, `tail_iSup_abs_le`, `tail_iSup_abs_le_gaussian` (`:96, :117, :150`: `P.real {x ≤ ⨆ t, |X t|} ≤ 2 exp(M²/2σ²) exp(−x²/(4σ²))` given `E sup ≤ M`, `E sup(−X) ≤ M`). Countable index version `SupTail.borellTIS_iSup_seq` (`Gaussian/SupTailBorell.lean:195`); finite `GaussConc.borellTIS_finiteMax` (`Gaussian/ConcentrationDZZ.lean`).
* Expected suprema (Dudley/Fernique): `SupTail.integral_iSup_family_le` (`Gaussian/FerniqueFinite.lean:111`: for a finite family with `E(X_i−X_j)² ≤ L²‖p i − p j‖`, `p : T → Fin d → ℝ`, diam `≤ a`: `E max_i X_{t i} ≤ 20 √5 L √((d+1) a)`); the box form `SupTail.dzz_lemma23_continuous` (`Gaussian/FerniqueDZZ.lean:82`, [DZZ Lemma 2.3], `E max ≤ ferniqueCF`) and `SupTail.dzz_lemma23` (existence of a continuous version, `Gaussian/FerniqueKolm.lean:96`). This is the [AT07 Thm 2.1.1] and Fernique/Dudley input of the project; "[AT07 Thm 2.1.1]" for Lemma 6.5 requires a *compact* index with continuous paths (see G2.5).
* Gaussian tails for circle averages: `CircleAvg.map_cInc`/`variance_cInc_one` (G3.1): `h_r(z) − h_1(z)` is exactly `N(0, |log r|)` (`gaussianReal`). Sup over `r ∈ [a,b]`: via the continuous version / `isPreBrownianReal_circleAvg` and `tail_iSup_abs_le_gaussian` (no BM reflection/maximal inequality with drift found: KPZ's `Internal/Thick/BM*` has Brownian-tube estimates, S-B domain).
* Independence of increments across disjoint annuli: from `isPreBrownianReal_circleAvg` (independent increments of the pre-Brownian motion, Mathlib `IsPreBrownianReal`); and `CircleAvgIndep.indepFun_circleAvg_restrict` (G3.2). Independence of circle averages for different *centres* is not needed.
* `GaussConc.dzz_lemma21_gram` (`Gaussian/ConcentrationDZZ.lean:85`): the DFGPS Lemma 4.2 form.

---

## G7. Metric tools

### G7.1 Weyl scaling for non-constant continuous `f`; monotonicity — FOUND (VERIFIED signatures)
* Axiom III in the structure: `IsStrongLQGMetric.weyl`: `∀ᵐ ω, ∀ f : C(ℂ,ℝ), ∀ z w, weylScale (xiGamma γ) f (D (h ω)) z w = ENNReal.ofReal ((D (addFun (h ω) f)).1 (z,w))` for `IsGFFPlusCont h P`.
* Two-sided bounds from `a ≤ ξ f ≤ b`: `dist_addFun_mem_Icc_of_weyl` (`Metric/WeylLQG.lean:49`): `(Dm h).IsLength → (∀ f z w, weylScale ξ f (Dm h) z w = ofReal (Dm (addFun h f)) (z,w)) → (∀ x, a ≤ ξ f x) → (∀ x, ξ f x ≤ b) → ∀ z w, exp a * Dm h (z,w) ≤ Dm (addFun h f) (z,w) ∧ … ≤ exp b * …`. Monotonicity in `f`: `weylScale_mono_of_le (hξ : 0 ≤ ξ) (hfg : ∀ x, f x ≤ g x)` and `weylScaleOn_mono`, `weylScaleOn_anti` (`Metric/WeylBasic.lean:103–129`), so `f ≤ g ⇒ D_{h+f} ≤ D_{h+g}` is two rewrites with the Weyl identity (paper Lemma 2.5 monotonicity of `θ`).
* Constants: `IsStrongLQGMetric.ae_dist_addConst` (`Metric/WeylLQG.lean:70`): a.s. `∀ c z w, D(addConst (h ω) c)(z,w) = exp(ξ c) * D(h ω)(z,w)`.
* Internal metrics: `IsStrongLQGMetric.ae_internal_addFun_of_eq_const` (`:87`): a.s. `∀ f U c, IsOpen U → (∀ x ∈ U, ξ f x = c) → ∀ z w, (D (addFun (h ω) f)).internal U z w = ofReal (exp c) * (D (h ω)).internal U z w`; `CONF.internal_addFun_eq_of_eqOn` (`Papers/CONF/S3D108P2.lean:117`); `weylScaleOn_eq_internal` (`Metric/WeylLength.lean:238`): `D' = e^{ξf}·D ⇒ weylScaleOn ξ f D U z w = D'.internal U z w` for open `U` (the Weyl infimum over paths in `U`, needed for `D_{h − h_{|·|}(0)}` with the non-continuous-at-0 radial function: cut off near `0` using locality; Lemma 6.3).
* Non-GFF-plus-continuous `h`: note `IsGFFPlusCont` is required in all axioms; `h − h_{|·−z|}(z)` is *not* of this form globally (log singularity), so Lemmas 6.3, 4.3 conditions on `D_{h−h_{|·−z|}(z)}` need the restriction to the annulus (`ae_internal_addFun_of_eq_const`/`weylScaleOn` on the open annulus after replacing the radial function outside by a continuous extension).

### G7.2 Geodesics — FOUND, unconditional (VERIFIED, composed here)
Discharge chain (all standard axioms): `sc : DFGPSScaling := DFGPS.dfgpsScaling_of_lem3_6 LM.lmLem3_1a (DFGPS.L36.lem3_6_of_DG LQGMetricKPZ.Base.dgThm1_5KU LQGMetricKPZ.Base.dgProp3_21)`;
`l38 : DFGPSLem3_8 := DFGPS.dfgpsLem3_8_of sc LM.lmLem3_1a` (DFGPS Lemma 3.8, `Papers/DFGPS/L3_8.lean:246`: a.s. `D(K, ∂B_r) → ∞` and closed bounded sets compact);
`MQ.mqThm1_2Weak l38 : MQThm1_2Weak` (`Papers/MQ/SphereMain.lean:173`).
Existence of geodesics between all pairs: `GM.gm_S1_1 l38 hγ hγ2 (GM.gm_eq1_15 hγ hD) P h hh : ∀ᵐ ω ∂P, ∀ z w, ∃ η, Blueprint.IsGeod01 (D (h ω)) z w η` (`Papers/GM/S2/Geodesics.lean:114`; any `IsWholePlaneGFF h P`; `IsGeod01 D z w η := η 0 = z ∧ η 1 = w ∧ ∀ s t, D (η s, η t) = |t − s| * D (z,w)`). Uniqueness for fixed `z ≠ w`: `GM.gm_S1_2` (`:125`).
(`SmallGammaGeodesics.ae_exists_geod01_all` is the same statement but is in the unbuilt library.)
Geodesics between compact sets `K₁, K₂`: not stated. Route: `IsCompact.exists_setEDist_eq_edist` (`Metric/SetDist.lean:81`: attained pair) + geodesic between the closest pair (`IsGeodesicCurveBetween`, `Metric/SetDist.lean:91`, is the "geodesic from `A` to `B`" predicate of CONF, with `IsGeodesicCurveBetween.isGeodesicCurve`). Used by Lemma 2.5's proof (θ derivative) and Lemmas 5.11–5.13.

### G7.3 Set distances, annuli, internal metrics — FOUND (definitions) / PARTIAL
`Blueprint.setDist D A B` (`M2Defs.lean:61`), `DFGPS.setDistIn D A B V := ⨅ u∈A, ⨅ v∈B, D.internal V u v` (`Papers/DFGPS/Defs.lean:31`), `Blueprint.internalDiam D A V := ⨆ u∈A, ⨆ v∈A, D.internal V u v` (`:65`), `Blueprint.annulus z r₁ r₂ : Opens ℂ` (`:46`, open annulus), `ContMetric.internal` (`Statement/Metric.lean`, `ℝ≥0∞`-valued, GM (1.5)), `ContMetric.internal_univ_of_isLength` (`Metric/WeylBasic.lean:193`).
`D_h(∂_in A, ∂_out A)` across an annulus: `setDist (D g) (sphere z r₁) (sphere z r₂)`; DFGPS Lemma 3.21 gives it for `ball z (ε𝕣)` vs `sphere z (2ε𝕣)`.

### G7.4 DFGPS inputs — FOUND, unconditional with the discharge below (VERIFIED, standard axioms)
Discharge terms: `LM.lmLem3_1a`, `LQGMetricKPZ.Base.dgThm1_5KU`, `LQGMetricKPZ.Base.dgProp3_21` (from `LQGMetricKPZ/Internal/BaseInputs.lean`, a re-creation of the base's `GMInputs` wrappers, `dzzInputsDGForm` rooted at `l53HbadBAll_proved`). All five exhibited as `theorem t_i : <Prop> := …`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`:

| item | Lean term (VERIFIED) | statement |
|---|---|---|
| Prop 3.1 | `DFGPS.prop3_1 LM.lmLem3_1a : DFGPS.Prop3_1` (`Papers/DFGPS/T1_5Asm.lean:21`) | `K₁,K₂ ⊆ U` connected compact disjoint, non-singleton: `SuperPolyHighProbA` for `A⁻¹ scaleFac ≤ setDistIn ≤ A scaleFac` |
| Prop 3.9 | `DFGPS.prop3_9_of (prop3_1 …) sc : DFGPS.Prop3_9` (`Papers/DFGPS/P3_10TailMain.lean:302`) | moments of `(scaleFac)⁻¹ internalDiam (scaleSet 𝕣 0 K) (scaleSet 𝕣 0 U)` for `p < 4 dGamma γ/γ²` (paper Lemma 2.3, 6.2, 6.3) |
| Lemma 3.19 | `DFGPS.lem3_19U LM.lmLem3_1a dgThm1_5KU dgProp3_21 : DFGPS.Lem3_19U` (`Papers/DFGPS/DFGPSM2Asm.lean:23`) | `internalDiam (D g) (ball z (ε𝕣)) (ball z (2ε𝕣)) ≤ ofReal (ε^s scaleFac …)` except prob `ε^{(ξQ−s)²/(2ξ²) − ζ}`, `0<s<ξQ` |
| Lemma 3.21 | `DFGPS.lem3_21U … : DFGPS.Lem3_21U` (`Papers/DFGPS/DFGPSM2Asm2.lean:23`) | `ofReal (ε^s scaleFac) ≤ setDist (D g) (ball z (ε𝕣)) (sphere z (2ε𝕣))`, `s > ξQ` |
| Lemma 3.20 | `DFGPS.dfgpsLem3_20_cited LM.lmLem3_1a dgThm1_5KU dgProp3_21 : Blueprint.DFGPSLem3_20` (`Papers/DFGPS/DFGPSM2Asm.lean:34`) | (i) `scaleFac⁻¹ D_h(u,v; B_{2|u−v|}(u)) ≤ |(u−v)/𝕣|^χ` for `u≠v` in `𝕣K`, `|u−v| ≤ ε𝕣`; (ii) **squares**: `∀ k m`, `(gridSquare (2⁻ᵏ ε 𝕣) m ∩ scaleSet 𝕣 0 K).Nonempty → ofReal(scaleFac⁻¹) * internalDiam (D g) S S ≤ ofReal ((2⁻ᵏ ε)^χ)`, both `PolyHighProbU` — paper Lemmas 6.2–6.3's input; constants uniform over normalized GFFs |
| Lemma 3.22 | `DFGPS.L322.dfgpsLem3_22_of (lem3_21U …) : DFGPSLem3_22` (`Papers/DFGPS/L3_22Main.lean:26`) | inverse Hölder |
| Prop 3.18 | `LQGMetricKPZ.Base.dfgpsProp3_18 : DFGPSProp3_18` (`LQGMetricKPZ/Internal/BaseInputs.lean:36`, = `DFGPS.dfgpsProp3_18_cited …`) | `|(u−v)/𝕣|^{χ'} ≤ 𝔠_𝕣⁻¹ e^{−ξh_𝕣(0)} D_h(u,v) ≤ |(u−v)/𝕣|^χ` for `u,v ∈ 𝕣K`, `|u−v| ≤ ε𝕣`, `PolyHighProbU` (`χ ∈ (0,ξ(Q−2))`, `χ' > ξ(Q+2)`) |
| strong ⇒ weak | `GM.gm_eq1_15 hγ0 hD : IsWeakLQGMetric γ D (fun r => r^(ξQ))` (`Papers/GM/S1/Eq115.lean:28`) | with `c_𝕣 = 𝕣^{ξQ}`; so `scaleFac ξ c h r z = r^{ξQ} exp(ξ circleAvg h r z)` |

Paper use: Lemma 2.3 = [DFG+19 Prop 3.9] (Prop3_9); (2.20) and Lemma 2.8's truncation = Prop 3.18 / KPZ Hölder; Lemmas 6.2, 6.3 = Lemma 3.20(ii) plus G7.1; Lemma 4.15/5.x distance bounds = Props 3.1, 3.9, Lemma 3.21; Lemma 6.1 uses Prop 3.1.

### G7.5 DFGPS Thm 1.7 / Hölder event 𝓗^ε (2.20) — PARTIAL, short derivation
No theorem-level `Thm 1.7` in the base. KPZ (importable, VERIFIED to elaborate) has, for a *strong* metric and `IsNormalizedWPGFF`:
`LQGMetricKPZ.holder_local_ae_ball` (`LQGMetricKPZ/Internal/Holder/Pathwise.lean:21`):
```
∀ᵐ ω ∂P, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ closedBall 0 R, ∀ v ∈ closedBall 0 R, ‖u − v‖ ≤ ε → ‖u − v‖^χ' ≤ (D (h ω)).1 (u, v) ∧ (D (h ω)).1 (u, v) ≤ ‖u − v‖^χ
```
(`0 < χ < ξ(Q−2)`, `ξ(Q+2) < χ'`), and `holder_upper_ae`, `holder_lower_ae`, `holder_local_ae` (`Internal/Holder/Pathwise.lean`, `Internal/Holder/Deterministic.lean`). The paper's `P[𝓗^ε] → 1` follows either from the base Prop 3.18 (PolyHighProbU gives `P[𝓗^ε]^c ≤ C ε^p`, directly) or from the a.s. statement by continuity of measure.
**Source note (2.20), tex:L773.** As printed, `𝓗^ε := {D_h(u,v) ∈ [ε^{ξ(Q+2)+ζ}, ε^{ξ(Q−2)−ζ}] ∀ u,v ∈ B_{2ε}(V) with |u−v| ≤ 2ε}` is false for `u = v` (`D_h(u,u) = 0`) and at fine scales `|u−v| ≪ ε` (`D_h(u,v) < ε^{ξ(Q+2)+ζ}` is expected there). Its use (tex:L795) is only `sup_{u,v∈B_ε(z)} D_h(u,v) ∈ [ε^{ξ(Q+2)+ζ}, ε^{ξ(Q−2)−ζ}]`; the correct formalizable form is the sup-form on `B_ε(z)` for `z ∈ V` (lower bound by two points at distance `≈ ε`, upper bound by Hölder). Recommend an AUTO erratum.

### G7.6 `D_h` induces the Euclidean topology — FOUND (by definition)
`IsContinuousMetric` (`Statement/Metric.lean:44`): metric axioms, `d ∈ C(ℂ×ℂ,ℝ)` (so `id : (ℂ,eucl) → (ℂ,D)` continuous) and `euclidean_of_small : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, d(x,y) < δ → ‖x−y‖ < ε` (the converse). `ContMetric.Space D := ℂ` carries the metric `D` (`MetricSpace D.Space` instance). `ContMetric.isOpen_image_pt`, `D.continuous_pt` exist (used in `Metric/InternalC.lean`). Frontier of `𝓑_s` is therefore the Euclidean frontier of `ballM D 0 s`.

### G7.7 Scale/translation invariance of the law of `D_h` — PARTIAL
* Axiom IV as stated: `IsStrongLQGMetric.coord`: a.s. `D_h(r u + z, r v + z) = D_{addConst (affineComp r z h) (Q γ * log r)}(u,v)`; translation `IsStrongLQGMetric.translation` (`Papers/GM/S1/StrongWeak.lean:131`: `D (affineComp 1 z (h ω)) (u,v) = D (h ω) (u+z, v+z)` a.s., `IsGFFPlusCont h P`).
* Law of the field: `CircleAvg.map_affine_sub_circleAvg` (G3.1).
* Combined form `D_h(ru+z, rv+z) = r^{ξQ} e^{ξ h_r(z)} D_{h̃}(u,v)` with `h̃ := h(r·+z) − h_r(z) =_d h`: a three-step derivation (coord, `ae_dist_addConst`, `ae_circleAvg_affineComp`) that is inside the proof of `GM.gm_eq1_15`; not stated as a lemma. The statement "the law of `D_{h − h_{|·−z|}(z)}`-quantities is independent of `z, r` after scaling" (Lemma 6.3) additionally needs the distributional scale invariance of the lateral part (missing with G3.2). `DFGPS.L319.moment_eps` (`Papers/DFGPS/L3_19Fin.lean:37`, general centre `z`) already does the `r^{ξQ}e^{ξh_r(z)}` normalization for moments.

---

## G8. Other items

* **Metric balls and their boundaries.** `Blueprint.ballM D z s := {w | D.1 (z,w) < s}` (`M2Defs.lean:69`), `Blueprint.filledBall`, `filledBallE` (`Blueprint/CONFDefs.lean:181`), `IsBdyArc`, `hitSet` (CONF-specific). No `∂𝓑_s = {D(0,·) = s}` lemma, no dimension statements for ball boundaries, no `ballBdy` (planned in PLAN §5). MISSING for this paper.
* **Metric thick points `T̂^α`, (1.10): MISSING.** KPZ has the circle-average `T^α` (`LQGMetricKPZ.thickPts`, `DFGPS.IsCircleAvgVersion`); `T̂^α` is a new definition.
* **Frostman from one-/two-point estimates ([MWW16 Prop 4.8]): MISSING as a generic lemma.** KPZ (importable) has: the Frostman lemma for Borel sets (`LQGMetricKPZ.Infrastructure.Frostman.*`, `frostman_borel`, `frostman_compact`, `le_dimH_of_frostman`), the energy method (`ofReal_le_dimH_of_energy_lt_top`, `Infrastructure/Energy/Method.lean`), the abstract random measures `ν_n = Σ 1_{E z}/P(E z) μ|_{S z}` with second-moment formulas (`Internal/Thick/Nu.lean`), and the thick-point instance `LQGMetricKPZ.exists_event_perfect_measure` (`Internal/Thick/LowerPosAbs.lean:42`: from `hone : ofReal (ε_n^c) ≤ P (perfEn H α n z)` and the two-point bound `hpair` with `rieszKernel c (x − y) + 1`, gives a measurable `G` with `0 < P G` and measures `π` on the perfect points with finite energy). S-B covers the details. Prop 5.19 needs the *same shape* for the paper's events `𝓖^n(z)` (with `P[𝓖^n(z)]` one-point and two-point bounds from Props 5.1–5.3): the template is directly adaptable.
* **Essential suprema, (1.4): MISSING.** Mathlib's `essSup` is a.e. sup of a measurable function; the paper's `esssup X = sup{x : P[X ≥ x] > 0}` with outer probability needs the planned `esssupP` (PLAN §5; Q2).
* **Conditional laws given `h`.** `condDistrib` is available (mathlib), with standard Borel instances for `ContMetric`/`DistOn V` (`Prob/CondLaw.lean`: `map_field_metric_eq_compProd` etc.), conditionally independent copies `Prob/CondCopies.lean` (`condCopyMeasure`, `condCopyMeasure_map_triple`, `condIndepEv_condCopy`), `CondIndepEv` and Markov form `condExp_sup_eq_of_condIndepEv`. For `h + Xφ` with `X` uniform independent of `h`: use the product space `(Ω × ℝ, P ⊗ Leb|[0,1])` (the base quantifies `∀ {Ω : Type}` so universe-0 product spaces are fine); only the Fubini pattern G2.2 exists. Statements like "`P[· | h]` is the law of `D_{h+xφ}`" (paper §2.1, Lemma 2.4: bounded density of `D_{h+Xφ}(0,z)` w.r.t. Lebesgue in `X`) are MISSING and sit on top of G2.1.
* **Lemma 4.4-type claims (RN derivative a.s. determined by `h|_{∂U}`): MISSING** (needs the conditional-law formalism of the Markov property: conditional law of `h|_U` given `h|_{∂^ε U}`).
* **Weyl/θ-derivative (Lemma 2.5): MISSING as stated;** ingredients G7.1–G7.2 (monotone `θ`, `D_{h+xφ}(K₁,K₂)` realized by a geodesic of `D_h` for the derivative lower bound).
* **`dGamma`/`ξ` parameter facts** (`ξ(Q−2) > 0`, `Q > 2`): `GM.gm_Q_sub_two_pos` and KPZ `Base.Q_sub_two_pos`, `Base.xiGamma_pos` (S-B).

---

## Open-input inventory (rule 13)

Base theorems that take `Prop`-node hypotheses and what discharges them (VERIFIED where marked):
* `DFGPS.dfgpsLem3_20_cited`, `lem3_19U`, `lem3_21U`, `dfgpsProp3_18_cited`: hypotheses `LMLem3_1a`, `DGThm1_5KU`, `DGProp3_21`, discharged by `LM.lmLem3_1a`, `LQGMetricKPZ.Base.dgThm1_5KU`, `LQGMetricKPZ.Base.dgProp3_21` (VERIFIED).
* `DFGPS.markov_normAt`, `markov_zb_coupling`: hypothesis `LMLem2_1`, discharged by `MarkovFinal.lmLem2_1` (VERIFIED).
* `GM.gm_S1_1`: `DFGPSLem3_8`, discharged by `DFGPS.dfgpsLem3_8_of sc LM.lmLem3_1a` (VERIFIED, `sc` above); `MQ.mqThm1_2Weak`: `DFGPSLem3_8`, same.
* `DFGPS.prop3_9_of`: `Prop3_1`, `DFGPSScaling`, discharged by `prop3_1 LM.lmLem3_1a` and `sc` (VERIFIED).
* **Open in the base (do not use unless discharged):** `CONF.CONFHarmPartLink` (`Papers/CONF/S3D112L3.lean`, link between the Markov harmonic part and `Blueprint.harmPart`, "open input D110 P3"); `CONFHarmLowZB`, `CONFFKGFrozenEU` in the same CONF files (CONF-specific; I did not need them).

## Ranked list of gaps to build (largest first)

1. **Uniform RN bounds over the harmonic family `𝔉(A,r)`** (Lemmas 6.4, 6.5, 6.6): a.s. finiteness/continuity of `𝔣 ↦ (h̊, ψ𝔣)_∇`, Borell–TIS over the compact family, RN of a restriction = conditional expectation of the full RN, higher-derivative harmonic estimate, whole-plane comparison. Fable candidate. Builds on `MQ.mqLem4_1Gen` (per-function), `MQ.map_tiltMeasure_cmSigma`, `SupTail.*`.
2. **Whole-plane Cameron–Martin on `DistC` for the normalized field** (Lemma A.2), including the second RN formula, restriction to `B_s(0)` (needed in Lemmas 2.4, 2.6, 5.x, §6.4 positions), and conditional-on-`X` product-space version with `X` uniform. Builds on `lawPair0_addFun_eq_withDensity`, `GFFLaw.map_eq_of_normalized`.
3. **Radial/lateral independence on the whole plane** (Lemma 6.7): Gaussian cross-covariance zero, path-level independence of `{h_r(0) − h_b(0)}_{r∈[a,b]}`, `{h_r(0)}_{r≥b}`, `{h_r(0)−h_a(0)}_{r≤a}` and `h − h_{|·|}(0)`; definition of the lateral part as a distribution. Templates: `WedgeTK.indepFun_radialProc_lateralPart` (half-plane, built), `CircleAvgIndep.indepFun_circleAvg_restrict`, `isPreBrownianReal_circleAvg`.
4. **Conditional-law / "determined by `h|_{∂U}`" API for RN derivatives** (Lemmas 4.4, 4.3 condition 7, 4.5 conditional independence given `h|_{∂B}`, Lemma 4.6). Pieces: `CondIndepEv`, `condDistrib`, `markov_normAt` (independent zero-boundary part), `gm_aeEventIn_fieldSigmaClosed`; missing: Markov property in conditional form on `U \ ∂^ε U`.
5. **Measurability of the events `E_{z,j}`, `H^{in/out}_{z,j}`, `𝓔^n(z)`** w.r.t. the right σ-algebras (Lemma 4.3 as a whole), including events defined through a version `H` of the circle averages and through `D_{h−h_{|·−z|}(z)}` (needs the Weyl-on-annulus lemma with a continuous extension of the radial function, G7.1).
6. **Frostman measure from one-/two-point estimates** (Prop 5.19), generic or instantiated for `𝓖^n(z)`; template `exists_event_perfect_measure`, `Nu.lean`.
7. **Metric objects of the statement layer:** `ballBdy`, `metricThickPts`, `esssupP`, `∂𝓑_s = {D(0,·)=s}` a.s. (PLAN §5).
8. **Hölder event 𝓗^ε** with `P → 1` in sup-form on `B_ε(z)` (short, from base Prop 3.18 or KPZ `holder_local_ae_ball`); fix (2.20) typo (AUTO erratum).
9. **Geodesics between compact sets / Weyl derivative lemma** (Lemma 2.5, §5): `IsCompact.exists_setEDist_eq_edist` + `gm_S1_1`; Weyl monotonicity in `x` for `D_{h+xφ}(K₁,K₂)`.
10. **Scale/translation reduction of `D_h` in the form `r^{ξQ} e^{ξh_r(z)} D_{h̃}`** (three-line derivation) and the same for `D_{h−h_{|·−z|}(z)}` (needs G3.2).
11. **Higher-derivative harmonic sup estimates** (Lemma 6.6), harmonic estimate infrastructure on Jordan subdomains of `𝔻` (Mathlib Poisson/Harnack available).
12. **Existence (non-vacuity) lemma for zero-boundary GFFs** `∃ g, IsZeroBoundaryGFF V g P` (from `exists_normalizedWPGFF` + `markov_normAt`), needed for every `Prop` package naming `h̊`.

Cheap/AUTO items noted: general-`V`-meeting-the-circle Markov property (only if a use is found), `2 < dGamma γ` (S-B), `IsZeroBoundaryGFF` docstring ghosts (do not trust docstrings).

## Verification log
Probes run with `lake env lean .lake/probes/<file>` (imports only, no builds; each took 1–2 s; all five probe files I created, `a1..a7`, were deleted; `kz1.lean`, `kz2.lean`, `kz3.lean`, `Wire.lean` in `.lake/probes/` pre-existed and were not touched):
`#print axioms` standard for: `MarkovFinal.lmLem2_1`, `DFGPS.markov_normAt`, `HarmExist.exists_isHarmPart`, `lawPair0_addFun_eq_withDensity`, `IsZeroBoundaryGFF.map_eq`, `MQ.mqLem4_1Gen`, `MQ.map_tiltMeasure_cmSigma`, `MQ.norm_fderiv_le_of_harmonic`, `CircleAvg.isPreBrownianReal_circleAvg`, `CircleAvgIndep.indepFun_circleAvg_restrict`, `SupTail.borellTIS_iSup_continuous`, `SupTail.dzz_lemma23_continuous`, `GM.gm_eq1_15`, `LQGMetricKPZ.Base.dfgpsProp3_18`, `DFGPS.dfgpsLem3_20_cited`, and for the composed terms `t1 … t6` (Lem3_20, Lem3_19U, Lem3_21U, Prop3_1, Lem3_22, Prop3_9), `sc`, `l38`, `mq`, `geo` (a.s. all-pairs geodesic existence, composed here). `SmallGammaGeodesics.*` fails to import (library not built).
