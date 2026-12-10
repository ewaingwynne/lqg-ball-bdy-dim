# S1 design note: §4.1 short-range events in Lean (worker S1)

Files (all under `LQGBallBdyDim/Internal/Sec4/`): `Scales`, `CircleConds`, `MetricConds`, `HarmPart`, `HarmConds`,
`Events` (+ later files for Lemmas 4.3-4.6, see the report). Consumers: S2.. (Lemmas 4.9-4.15, §5, §6.4).

## 1. Carrier
Every event is a `Set DistC` (`f ∈ E` means "E occurs for the field f"), exactly the pattern of `Sec2/OnePointEvent`.
The metric is a *variable*: `EvPar.D : DistC → ContMetric` (to be an `IsStrongLQGMetric γ D`), `EvPar` bundles
`(γ, D, α, A, K)`; `L` is carried by `c7` (below).  `h + xφ` is handled by evaluating the same set at `addFun h (xφ)`;
null sets are preserved by mutual absolute continuity (`map_addFun_absolutelyContinuous`).
`Ezj`, `Hout`, `Hin`, `Enm`, `En` take `z : ℂ`, `j : ℕ`; scales `epsJ` (AUTO-3: `ε₀ = 1/3`, `ε_j = 1/(100 (j+18)!)`).

## 2. How each condition reads a field `f`
* Circle averages: base `circleAvg f r z` (junk 0 off its a.s. convergence set).  Suprema over `r ∈ [a,b]`
  (cond 2, `H` circle parts) are `∀ r ∈ ratRadii a b` (rational radii).  For fields with continuous circle
  averages (a.s., `DFGPS.IsCircleAvgVersion`) this is the supremum over all radii; the events are thus a.s.-equal to
  the paper's, which is all that S2-Q1 asks (they are only used up to `P_h`-null sets).
* cond 1, 2: as printed (`T_j = log(ε_{j-1}/ε_j)`, constant `K` at `j = 1`, else `A`).
* cond 3 (AUTO-11): `internalDiam (D f) ∂B_{11ε/2} (A_{5ε,6ε}) ≤ (1/100) setDist (D f) ∂B_{4ε} ∂B_{5ε}`.
* cond 4: `ofReal (A⁻¹ ε^{ξQ} e^{ξ f_ε(z)}) ≤ setDist (D f) ∂B_{2ε} ∂B_{3ε}`.
* cond 5: `|dirInner f φ_{z,j}| ≤ K or A` (`dirInner f φ = f(-Δφ/2π)` = Dirichlet inner product; `φ_{z,j} = testAffinePull ε z φ`,
  `φ = bumpPhi42`).
* cond 6 (AUTO-4): `internalDiam (D f) A_{ε_j,ε_{j-1}/3} A_{ε_j,ε_{j-1}/3} ≤ c6 · ε_{j-1}^{ξQ} e^{ξ f_{ε_{j-1}}(z)}`,
  `c6 = K (j=1)`, `A exp(ξ A T_j^{3/4}) (j ≥ 2)`.
* cond 7: parameter `c7 : Set (DistOn (ballO 0 (1/3)))`; event `{f | (h(ε_{j-1}·+z) - h_{ε_{j-1}}(z))|_{B_{1/3}} ∈ c7}`.
  Instantiated by `RN.cond7 lo hi L` (measurable good set of Lemma 6.4's simultaneous RN versions); **a sub-event** of the
  paper's condition 7.  Consumers: lower bounds on P(E) need `P(c7)` large (given by Lemma 6.4/`exists_L_measure_compl_le`);
  the conditional comparison (4.17) needs `G' ⊆ c7` (given by `comparison_4_17`); upper bounds are not hurt by a sub-event
  (Lemma 4.11 (4.14)/(4.15) use `G' ⊆ cond7`).  So both directions are served; there is *no* superset anywhere.
  `c7` replaces the parameter `L` of the paper (the pair `(A, L)` is encoded in `c7 = cond7 lo hi L` for the class `harmClass A`).
* cond 8, 9: the harmonic parts as explicit measurable functionals (`HarmPart`): `circlePair` (weighted circle
  pairing, limit of mollified pairings exactly as `circleAvg`), Fourier modes `cmode/smode`, `modeSum` (limit of partial
  sums), `harmBall` (ball), `harmOut`, `harmIn` (annulus, data `f - f_b(z)` on the outer resp. inner circle; the inner one
  includes the `k = 0` mode `(f_a - f_b) log(b/ρ)/log(b/a)`). Suprema over `u` are over rational points `ratPts`
  (a.s. = sup, the harmonic parts are a.s. continuous).  (S2-T3 typo `𝔥(z)` read as `𝔥(u)`.)
* `H^{out}`, `H^{in}` (4.6): metric part uses `D (f - f_ε(z) - 𝔥ext)`, where `𝔥ext : C(ℂ,ℝ)` is a continuous extension
  (`extRad`, `extOf`) of the harmonic part from the relevant annulus; by locality and Weyl scaling this is `D_{h^{out}}`
  on that annulus (S2-G3).  Circle part: `(h^{out})_r(z) = h_r - h_ε` (the harmonic part has zero circle averages) and
  `(h^{in})_r = h_r - h_ε - (h_{ε/3} - h_ε) log(ε/r)/log 3`.
* cond 10 (S2-Q1/G12): `3/4 ≤ μ[1_{H^{out}_{z,j-1} ∩ H^{in}_{z,j}} | annSigma z j]` for a probability measure `μ` on `DistC`
  (the law of the whole-plane GFF), with the canonical strongly measurable version of `condExp`; hence it is automatically
  `annSigma`-measurable (`annSigma z j = σ((f - f_{ε_{j-1}})|_{A_{ε_j,ε_{j-1}/3}})`) and measurable.  `E_{z,0}` conditions on
  `traceSigma z ε_0` (circle average and all Fourier modes: the circle-trace σ-algebra of S2-G2).

## 3. Measurability / replaced events
* Sets proved `MeasurableSet`: cond1, 2, 4, 5, 7 (if `c7` is), 8, 9, 10, `Ez0`, and the circle part of `H`.
* `GM.BorelOnLen D E` (Borel on the Borel set of length metrics; hence null-measurable for the law of any field with `D_h` a
  length metric a.s.): cond 3, 6, `Ezj16`, `Ezj`.  This is the pattern of the base GM Lemma 5.9.
* Replaced events: cond 7 (sub-event, above); cond 3 (AUTO-11), cond 6 (AUTO-4); suprema over rational radii/points
  (a.s. equal).  No superset is used.
* Lemma 4.3 (locality) is stated as `AEEventIn P (annSigma-σ-algebra of h)`: the event is a.s. equal to an event of
  `σ((h - h_{ε_{j-1}}(z))|_{A_{ε_j,ε_{j-1}/3}})` (the form §4.2 and §5 consume: independence of `E` from the field outside).
  Condition 7 is local only through Lemma 4.4 (boundary determination of the RN derivative), see the report.

## Status at end of S1 worker run

Landed (all build, no sorry, axioms = propext/Classical.choice/Quot.sound):
Scales, CircleConds, MetricConds, HarmPart, HarmConds, Events, Lemma43Circle (conds 1,2,5,10 locality),
Lemma43Metric (conds 3,4,6 locality), Lemma43 (`lemma_4_3_of_rest`: conditional helper whose hypothesis
`hrest` is the AEEventIn for cond7Ev ∩ cond8 ∩ cond9; `measurableSet_Ez0_traceSigma` = (4.8)).

Not done: locality of cond 7 / Lemma 4.4, locality of conds 8/9 (needs radial continuity of Fourier
modes), Lemmas 4.5 and 4.6, measurability of harmOutExt/harmInExt and hence BorelOnLen for Hout/Hin/Enm/En
(metric part; circle parts done).

## Follow-up run (after S1 commit 6cadabb)

Landed: `HarmExt.lean` (harmOutExt/harmInExt redefined as `limUnder` in `C(ℂ,ℝ)` of continuous partial-sum
extensions `partOut`/`partIn`, with `dirVec`/`clampR`; measurable; agree with `harmOut`/`harmIn` on the annulus
whenever the series converges in `C(ℂ,ℝ)`), `EventsMeas.lean` (`BorelOnGood`, `goodSet`, Hout/Hin/Ezj/Enm/En are
Borel on `goodSet`), `Lemma43Ball.lean` (cond 7 is measurable w.r.t. the field on the ball `B_{ε_{j-1}/3}` for any
measurable `c7`).

Blocking facts for the remainder:
* conds 8, 9 (and Lemma 4.6, 4.5) need the a.s. radial continuity (L² suffices) of the Fourier modes
  `circlePair f z r (cos kθ / sin kθ)`; no analogue of `exists_isCircleAvgVersion` exists for modes, and the
  base machinery (`CircleAvgAffine/Cov/Var/Limit`, ~2600 lines) is specific to radial bumps.
* cond 7 in the annulus (Lemma 4.4) is not provable for the sandwich set `cond7 lo hi L` of G3: `lo`, `hi` are built
  from Gaussian majorants of interior pairings and are not boundary-determined.
