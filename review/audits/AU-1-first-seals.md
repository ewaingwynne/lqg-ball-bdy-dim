# AU-1: fresh seal audit (xi_gamma_mem_interval, thm_1_5, hypotheses_satisfiable)

Auditor: fresh, refute-first, Sonnet. Commit under audit 5df7bc3. Edited only this file (a scratch compile file was
created outside the project and deleted).

## Common checks
- `tools/check.sh --quick`: "FROZEN-ANCHOR GUARD OK ... ALL CHECKS PASSED".
- `git show 5df7bc3 -- LQGBallBdyDim/Frozen`: exactly 3 files, 1 line each: `by sorry` -> `by exact LQGBallBdyDim.Internal.<name> γ hγ0 hγ2`.
  Manifest: all three `state: SEALED`, provider exports `LQGBallBdyDim.Internal.<name>`, prefix/suffix hashes present (guard recomputes them: OK).
- Quarantine grep (`Internal.Anchors.<n>` / `Internal.<n>` over *.lean and json outside .lake/packages): only the own anchor file
  and the manifest mention each provider. No other module imports a provider.
- Transient compile (scratch file, deleted): for each target, `example` at the independently re-typed statement with body
  exact `LQGBallBdyDim.<name> γ h0 h2` compiles with no error. Producers checked with `#print axioms`: KPZ `thm_1_3`,
  KPZ `hypotheses_satisfiable`, `Internal.exists_normalized_version`, `Internal.Cor.two_lt_dGamma` all
  [propext, Classical.choice, Quot.sound] (no sorryAx, no Prop hypotheses left open: hard rule 13 OK).
- Axioms (`tools/leanprobe.py axioms`): all three anchors: propext, Classical.choice, Quot.sound only; nonstandard = [].

## Target 1: thm.xi_gamma_mem_interval.v1
Source: paper.txt L342-L352 (interval (ξ ± sqrt(4-2ξQ+ξ²)); maximisers α=ξ, α=γ). Not a source theorem (non-degeneracy).
- Bytes: PASS (proof body only).
- Binder table (γ, hγ0, hγ2): γ : ℝ TYPING; hγ0 : 0<γ SOURCE (γ in (0,2), source standing range, paper Thm 1.2 setting);
  hγ2 : γ<2 SOURCE. Counts: SOURCE 2, STANDING 0, TYPING 1, RULED 0, EXCESS 0. PASS.
- Statement vs source: PASS. Conclusion is the conjunction ξ ∈ I and γ ∈ I with I the open interval of Thm 1.2, same radicand
  4-2ξQ+ξ² as the source. `Q γ = 2/γ+γ/2` (base Basic.lean), `xiGamma γ = γ/dGamma γ`, `dGamma = 2/chiDZZ` (base Dimension.lean).
  Note (not a failure): `chiDZZ` has a junk 1/2 fallback in the base layer; the proof uses the proved `two_lt_dGamma`
  (and `xiGamma*Q<2`) so the claim is about the real exponent; ruled by CLAUDE rule 13 (base layer reused).
- Provider: PASS. Uses `Cor.two_lt_dGamma`, `Cor.xiGamma_mul_Q_lt_two` (unconditional, clean axioms); my reading of the algebra:
  (γ-ξ)² < radicand iff (4-γ²)(1-1/d)>0, true since d>2. Correct.
- Axioms PASS. Quarantine PASS.
- OVERALL: ACCEPT.

## Target 2: thm.thm_1_5.v1
Source: paper.txt L423-L426 / tex L397-L400, S1-13b deviation (whole plane, real dilation/translation coordinate change only,
i.e. exactly the [GM19c] statement per tex L402-L403) recorded and approved with R5 (M1-M2 packet).
- Bytes: PASS.
- Binder table: γ : ℝ TYPING; hγ0, hγ2 SOURCE (γ in (0,2)). Counts: SOURCE 2, STANDING 0, TYPING 1, RULED 0, EXCESS 0.
  Inner binders (not logical inputs of the theorem, quantified in the conclusion): D, D' with IsStrongLQGMetric (SOURCE: "two such
  metrics"), Ω/P/h with IsGFFPlusCont (SOURCE: "whenever h is a GFF plus a continuous function"). No EXCESS. PASS.
- Quantifier order: ∃ D (existence) ∧ ∀ D D', strong D, D' → ∃ C>0, ∀ Ω P h, ... a.s. D'_h-vs-D_h relation. C is chosen after D, D'
  and before Ω, P, h: deterministic constant. Matches source. Relation `D_h(u,v) = C * D'_h(u,v)` in the source is `\wt D_h = C D_h`;
  the Lean has the roles of D and D' swapped relative to the printed formula, which is immaterial since D, D' range universally
  and C>0 (take C⁻¹). PASS (noted).
- Definitions read: `IsStrongLQGMetric` (measurable; length a.s.; locality over every open U with measurable F; Weyl scaling
  with ξ=xiGamma γ for all continuous f; coordinate change for real r>0, z∈ℂ) - faithful to GM Axioms I-IV for the whole-plane,
  real-affine scope (S1-13b); `IsGFFPlusCont` = measurable and ∃ measurable random continuous f with h - f a whole-plane GFF
  (`IsWholePlaneGFF`: Gaussian process, centered, covariance logCov on mean-zero test functions) - genuine. `ContMetric` =
  continuous metrics inducing the Euclidean topology. PASS.
- Provider: PASS: body is `LQGMetricKPZ.thm_1_3 γ hγ0 hγ2`, a sealed unconditional anchor (statement printed and identical).
- Axioms PASS. Quarantine PASS.
- OVERALL: ACCEPT (with the recorded S1-13b whole-plane scope, which is author-approved and weaker than the literal "all U"
  reading; reported visibly here).

## Target 3: thm.hypotheses_satisfiable.v1
Not a source result (non-vacuity).
- Bytes: PASS.
- Binder table: γ TYPING; hγ0, hγ2 SOURCE (range of γ). SOURCE 2, TYPING 1, EXCESS 0. PASS.
- Statement: ∃ strong γ-LQG metric D, and a probability space with h : Ω → DistC, `IsNormalizedWPGFF h P` and a continuous
  circle-average version H. It does not link D to h in the statement (not needed: IsStrongLQGMetric is itself a ∀-statement over
  GFF-plus-continuous fields). PASS.
- Strength: PASS. `IsNormalizedWPGFF` = whole-plane GFF (Gaussian, centered, covariance logCov) and circleAvg h 1 0 = 0 a.s.
  (GM l.223-224 normalization); `DFGPS.IsCircleAvgVersion` = H continuous on (0,∞)×ℂ and a.e.-equal to circleAvg for every (r,z).
  Neither predicate is trivially satisfiable (the covariance is nondegenerate, logCov; strong metric requires the four axioms for
  all GFF+cont fields). The strong metric is the one from sealed KPZ `hypotheses_satisfiable` / base existence (axioms clean).
- Provider: PASS. Obtains (D, h, H) from KPZ `hypotheses_satisfiable` (IsGFFPlusCont, not yet normalized) and applies
  `Internal.exists_normalized_version` (statement printed: yields normalized g with circle-average version Hg on the same Ω, P)
  to get the normalized field; both unconditional with clean axioms; composition compiles.
- Axioms PASS. Quarantine PASS.
- OVERALL: ACCEPT.

## Summary
- xi_gamma_mem_interval: ACCEPT
- thm_1_5: ACCEPT (scope note S1-13b)
- hypotheses_satisfiable: ACCEPT
No failures. Minor observations only: D/D' orientation of the constant is swapped relative to the printed formula (harmless);
`chiDZZ` has a junk fallback in the base layer (not exercised, since `two_lt_dGamma` is proved).
