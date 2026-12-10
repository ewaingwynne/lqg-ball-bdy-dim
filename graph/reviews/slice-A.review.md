# Slice A topology review (reviewer-A/sonnet)

REVIEWER: reviewer-A/sonnet

**Scope.** Slice A (`EXTRACTOR: extractor-A/sonnet`): 37 node records (asm:setting; 4 definition anchors; 23 theorem roots; 4 steps; 5 externals) and 49 coverage items, taken from `graph/packets/slice-A.md`. Slices B, C, D, E read only as context (B: `thm:1.1#proof-upper{,-euclid,-quantum}`, `thm:1.2#proof-upper{,-euclid-total,-quantum}`, `thm:1.2.empty#proof`; D: `thm:1.1#proof-lower{,-euclid,-quantum,-monotone}`, `thm:1.2#proof-lower{,-euclid,-quantum,-event,-alpha-range}`).

**Spans re-read.** `source/paper.txt` L169-L476 in full (TeX formulas via the audit and the frozen statements); `ERRATA.md` (R1-R7, AUTO-1..8); `review/source-audit/S1.md` (S1-01, -03, -04, -05, -06, -07, -08, -10, -10b, -11, -13b, conventions); `graph/EXTRACTION_SPEC.md`; `graph/INVENTORY.md` slice-A rows; `graph/anchor-table.md`; the statements of all 23 frozen theorem files under `LQGBallBdyDim/Frozen/Anchors/` owned by A and the 4 files under `Frozen/Defs/`.

**Mechanical checks (script).** All 27 FROZEN_FILE / FROZEN_DECL / FROZEN_ANCHOR_ID / FROZEN_ABI_SHA256 / CONTRACT_ID / CONTRACT_VERSION fields equal `graph/anchor-table.md`. Every DEPS entry has exactly one EDGE and conversely. All 37 slice-A inventory IDs have a coverage item; 12 further items are extractor additions (all in the allowed KIND list).

**Tally.** Nodes: 21 PASS, 16 FAIL (37). Coverage: 48 PASS, 1 FAIL (49). Fixes F1-F17.

**Statement fields vs frozen files.** Reconstructed independently for all 23 roots; quantifier order (H before alpha before Delta before E), open vs closed interval (ae-le on the closed interval, lower/ess sup on the open one, emptiness outside the closed one including |alpha| > 2 via B's `thm:1.2.empty#large-alpha`), values, `esssupP`, `dimH`/`dimQ`, hypothesis `dGamma (sqrt(8/3)) = 4` (R3), and the C-before-(Omega,P,h) scope of `thm:1.5` all match. The only field-level defects are `aux:esssup-of-bounds` (F13) and the external `ext:base-circleavg-version` (F16).

**Topology findings (summary).**
1. (F1-F12) Euclid/quantum split. As flagged by the slice-B reviewer, every `.ae-le` root consumes the combined upper assembly, and every `.lower` root consumes the combined lower assembly (`thm:1.1#proof-lower` / `thm:1.2#proof-lower`), so a Euclidean root inherits the quantum argument (Lemma 2.8, `ext:gp19b-prop2.5`, `thm:1.2#proof-lower-alpha-range`, `aux:xi-mem-interval`'s d_gamma - 1 half) and conversely. Each root is repointed at the matching sub-assembly. For the `.lower` roots the Euclidean sub-step already carries the measurable event (`thm:1.2#proof-lower-event`) required by R2, and the quantum sub-step depends on the Euclidean one, so closure is unchanged. **Orchestrator note:** after these fixes nothing in A consumes the four combined assemblies `thm:1.1#proof-upper`, `thm:1.2#proof-upper`, `thm:1.1#proof-lower`, `thm:1.2#proof-lower`; they become unreachable from any root and must be dropped (with their coverage mapping moved to the sub-assemblies) or deliberately kept as documented non-root assemblies.
2. (F10, F12) The `both.lower` roots had a direct edge to `aux:thickpts-version`; the version transfer is performed (and its edge owned) by D's `thm:1.2#proof-lower-event`, so the direct edge is transitive. `aux:thickpts-version` stays reachable through that step. The `metric.lower` roots correctly keep `aux:thick-mono` and `ext:base-circleavg-version` (an H must exist to instantiate the event).
3. (F13) `aux:esssup-of-bounds` is correct for the outer-measure `esssupP` (a.s. bound gives an outer-null set; the measurable event E gives {Delta <= Y} a positive-outer-measure subset; Y need not be measurable), but its hypothesis c in [0,inf) is not discharged by the roots (the value is passed through `ENNReal.ofReal` and may be non-positive for degenerate data). Restating with c real and `ofReal` removes the premise.
4. (F14-F15) `aux:nonvacuity` listed both GFF existence and normalized-GFF existence.
5. (F17) Coverage ID slug mismatch.
6. Checked and passing: `aux:thick-mono` (used for both-upper from metric-upper and metric-lower from both-lower); `thm:1.1.sqrt83` DEPS (two Thm 1.1 ess sup roots plus the arithmetic step; d_gamma = 4 is a statement hypothesis, gamma = sqrt(8/3) in (0,2) is trivial); arithmetic checked (xi^2 = 1/6, xi Q = 5/6, 2 - 5/6 + 1/12 = 5/4); `thm:1.5` DEPS (single external leaf; statement has D = C D' where the source has D~ = C D, equivalent since the quantifier over (D, D') is symmetric); `aux:xi-mem-interval` (r > 0 and gamma in I both follow from d_gamma > 1, supplied by d_gamma > 2; no asm:setting, correct); `thm:1.2.empty` (the |alpha| > 2 case is carried by B's assembly, not by this root).

## 1. Node verdicts

PASS asm:setting
PASS def:ballBdy
PASS def:esssupP
PASS def:supDistBall
PASS def:metricThickPts
FAIL thm:1.1.euclid.ae-le: depends on the full assembly thm:1.1#proof-upper (includes the quantum half); Euclidean root must consume thm:1.1#proof-upper-euclid (Fix F1)
FAIL thm:1.1.euclid.lower: depends on the combined assembly thm:1.1#proof-lower (includes the quantum step); must consume thm:1.1#proof-lower-euclid (Fix F3)
PASS thm:1.1.euclid
FAIL thm:1.1.quantum.ae-le: depends on the full assembly thm:1.1#proof-upper (includes the Euclidean half); quantum root must consume thm:1.1#proof-upper-quantum (Fix F2)
FAIL thm:1.1.quantum.lower: depends on the combined assembly thm:1.1#proof-lower; must consume thm:1.1#proof-lower-quantum (Fix F4)
PASS thm:1.1.quantum
PASS thm:1.1.sqrt83#arith
PASS thm:1.1.sqrt83
FAIL thm:1.2.euclid.metric.ae-le: depends on thm:1.2#proof-upper (includes Lemma 2.8 quantum part); must consume thm:1.2#proof-upper-euclid-total (Fix F5)
FAIL thm:1.2.euclid.metric.lower: depends on thm:1.2#proof-lower (includes quantum step); must consume thm:1.2#proof-lower-euclid (which carries the measurable-event step) (Fix F9)
PASS thm:1.2.euclid.metric
FAIL thm:1.2.euclid.both.ae-le: same as F5 (plus the monotonicity edge is fine) (Fix F6)
FAIL thm:1.2.euclid.both.lower: depends on thm:1.2#proof-lower assembly; must consume thm:1.2#proof-lower-euclid; direct edge to aux:thickpts-version is merely transitive (the version transfer is owned by thm:1.2#proof-lower-event, consumed through the step) (Fix F10)
PASS thm:1.2.euclid.both
FAIL thm:1.2.quantum.metric.ae-le: depends on thm:1.2#proof-upper; must consume thm:1.2#proof-upper-quantum (Fix F7)
FAIL thm:1.2.quantum.metric.lower: depends on thm:1.2#proof-lower; must consume thm:1.2#proof-lower-quantum (Fix F11)
PASS thm:1.2.quantum.metric
FAIL thm:1.2.quantum.both.ae-le: same as F7 (Fix F8)
FAIL thm:1.2.quantum.both.lower: same as F11 and F10 (transitive aux:thickpts-version edge) (Fix F12)
PASS thm:1.2.quantum.both
PASS thm:1.2.empty
FAIL aux:esssup-of-bounds: SOURCE_HYPOTHESES require c in [0,inf), a premise no consumer discharges (roots use ofReal of the value); restate with c real and ofReal (Fix F13)
PASS aux:thick-mono
PASS aux:thickpts-version
PASS thm:1.5
FAIL aux:nonvacuity: direct edge to ext:base-gff-existence is merely transitive: the normalized-GFF existence external already subsumes it (Fix F14)
PASS aux:xi-mem-interval
PASS ext:kpz-thm1.3
PASS ext:dg-dgamma-gt-two
PASS ext:base-gff-existence
FAIL ext:base-normalized-wpgff: (companion of F14) normalized existence is obtained from GFF existence by subtracting the unit-circle average; record that as its DEPS (Fix F15)
FAIL ext:base-circleavg-version: SOURCE_HYPOTHESES "any random distribution with circle averages defined a.s." is too weak a premise for a continuous version; restrict to the whole-plane GFF (normalized) (Fix F16)

## 2. Coverage verdicts

PASS inv:heading:L169
PASS inv:eq:1.3
PASS inv:eq:1.4
PASS inv:cite:L186:MP10
PASS inv:eq:1.5
PASS inv:theorem:1.1
PASS inv:eq:1.6
PASS inv:figure:1
PASS inv:cite:L271:DG18
PASS inv:cite:L286:DG18
PASS inv:eq:1.7
PASS inv:eq:1.8
PASS inv:cite:L295:GP19b
PASS inv:heading:L297
PASS inv:cite:L299:HMP10
PASS inv:eq:1.9
PASS inv:eq:1.10
PASS inv:theorem:1.2
PASS inv:eq:1.11
PASS inv:cite:L356:GP19b
PASS inv:eq:1.12
PASS inv:heading:L369
PASS inv:definition:1.3
PASS inv:eq:1.13
PASS inv:definition:1.4
PASS inv:eq:1.14
PASS inv:eq:1.15
PASS inv:cite:L422:DDDF19
PASS inv:theorem:1.5
PASS inv:cite:L427:DDDF19
PASS inv:cite:L427:GM19c
PASS inv:cite:L428:GM19d
PASS inv:cite:L431:GM19c
PASS inv:cite:L433:GM19b
PASS inv:heading:L441
PASS inv:heading:L454
PASS inv:eq:1.16
PASS inv:L187:setting-normalization
PASS inv:L190:dimension-definitions
PASS inv:L195:ball
PASS inv:L207:esssup-remark
PASS inv:L282:sqrt83
PASS inv:L294:kpz-remark
FAIL inv:L309:thick-heuristic: ID slug line (L309) does not match the SOURCE range L321-L324 (Fix F17)
PASS inv:L338:thm1.2-empty-clause
PASS inv:L342:interval-remark
PASS inv:L347:maximizers
PASS inv:L361:expect-T-version
PASS inv:L435:multiplicative-constant

## 3. Fixes

### F1 thm:1.1.euclid.ae-le

delete the EDGE line(s) to `thm:1.1#proof-upper`

```
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-upper-euclid
EDGE: thm:1.1#proof-upper-euclid | source/paper.txt#thm1.1-proof-upper@L861-L880 | the a.s. Euclidean upper bound (2.28) is the content of this sub-assembly (owned by slice B); the quantum half is not used
```

### F2 thm:1.1.quantum.ae-le

delete the EDGE line(s) to `thm:1.1#proof-upper`

```
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-upper-quantum
EDGE: thm:1.1#proof-upper-quantum | source/paper.txt#thm1.1-proof-upper@L885-L908 | the a.s. quantum upper bound d_gamma - 1 is the content of this sub-assembly (owned by slice B); the Euclidean half is not used
```

### F3 thm:1.1.euclid.lower

delete the EDGE line(s) to `thm:1.1#proof-lower`

```
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-lower-euclid
EDGE: thm:1.1#proof-lower-euclid | source/paper.txt#thm1.1-proof-lower@L3118-L3120 | the Euclidean lower bound is Thm 1.2 at alpha = xi (measurable event of positive probability), owned by slice D
```

### F4 thm:1.1.quantum.lower

delete the EDGE line(s) to `thm:1.1#proof-lower`

```
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-lower-quantum
EDGE: thm:1.1#proof-lower-quantum | source/paper.txt#thm1.1-proof-lower@L3119-L3121 | the quantum lower bound is Thm 1.2 at alpha = gamma (measurable event of positive probability), owned by slice D
```

### F5 thm:1.2.euclid.metric.ae-le

delete the EDGE line(s) to `thm:1.2#proof-upper`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-euclid-total
EDGE: thm:1.2#proof-upper-euclid-total | source/paper.txt#thm1.2-proof-upper@L951-L1011 | the Euclidean upper bound (2.35)/(2.37) for dim0_H(boundary of B_s cap T-hat^alpha), alpha in the closed interval, owned by slice B
```

### F6 thm:1.2.euclid.both.ae-le

delete the EDGE line(s) to `thm:1.2#proof-upper`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-euclid-total, aux:thick-mono
EDGE: thm:1.2#proof-upper-euclid-total | source/paper.txt#thm1.2-proof-upper@L951-L1011 | the Euclidean upper bound for the metric thick set T-hat^alpha, which contains the both-set (owned by slice B)
```

(The existing `EDGE: aux:thick-mono ...` line stays unchanged.)

### F7 thm:1.2.quantum.metric.ae-le

delete the EDGE line(s) to `thm:1.2#proof-upper`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-quantum
EDGE: thm:1.2#proof-upper-quantum | source/paper.txt#thm1.2-proof-upper@L949-L950 | the quantum upper bound for dimQ(boundary of B_s cap T-hat^alpha) via Lemma 2.8 from the Euclidean bound (sub-assembly owned by slice B)
```

### F8 thm:1.2.quantum.both.ae-le

delete the EDGE line(s) to `thm:1.2#proof-upper`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-quantum, aux:thick-mono
EDGE: thm:1.2#proof-upper-quantum | source/paper.txt#thm1.2-proof-upper@L949-L950 | the quantum upper bound for the metric thick set T-hat^alpha, which contains the both-set (owned by slice B)
```

(The existing `EDGE: aux:thick-mono ...` line stays unchanged.)

### F9 thm:1.2.euclid.metric.lower

delete the EDGE line(s) to `thm:1.2#proof-lower`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-euclid, aux:thick-mono, ext:base-circleavg-version
EDGE: thm:1.2#proof-lower-euclid | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | Prop 5.20 in measurable-event form for T^alpha cap T-hat^alpha (any continuous version H), owned by slice D
```

(The existing `aux:thick-mono` and `ext:base-circleavg-version` EDGE lines stay unchanged.)

### F10 thm:1.2.euclid.both.lower

delete the EDGE line(s) to `thm:1.2#proof-lower` and `aux:thickpts-version`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-euclid
EDGE: thm:1.2#proof-lower-euclid | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | Prop 5.20 in measurable-event form for T^alpha cap T-hat^alpha with any continuous version H (the version transfer aux:thickpts-version is consumed inside thm:1.2#proof-lower-event), owned by slice D
```

### F11 thm:1.2.quantum.metric.lower

delete the EDGE line(s) to `thm:1.2#proof-lower`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-quantum, aux:thick-mono, ext:base-circleavg-version
EDGE: thm:1.2#proof-lower-quantum | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | [GP19b, Prop 2.5] applied pathwise to X = boundary of B_s cap T-hat^alpha on the measurable event of the Euclidean bound, owned by slice D
```

(The existing `aux:thick-mono` and `ext:base-circleavg-version` EDGE lines stay unchanged.)

### F12 thm:1.2.quantum.both.lower

delete the EDGE line(s) to `thm:1.2#proof-lower` and `aux:thickpts-version`

```
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-quantum
EDGE: thm:1.2#proof-lower-quantum | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | [GP19b, Prop 2.5] on the measurable event of the Euclidean lower bound, for any continuous version H (version transfer consumed inside thm:1.2#proof-lower-event), owned by slice D
```

### F13 aux:esssup-of-bounds

```
SOURCE_HYPOTHESES: Y : Ω → [0,∞] an arbitrary function (not assumed measurable); c a real number; a.s. Y ≤ ofReal c; for every real Δ < c there is a measurable E with P[E] > 0 and ofReal Δ ≤ Y on E
SOURCE_QUANTIFIERS: ∀ P probability measure; ∀ Y; ∀ c real
SOURCE_CONCLUSION: esssupP P Y = ofReal c (outer-measure esssupP; for c ≤ 0 both sides are 0 and the lower hypothesis is vacuous)
```

### F14 aux:nonvacuity

delete the EDGE line(s) to `ext:base-gff-existence`

```
DEPS: thm:1.5, ext:base-normalized-wpgff, ext:base-circleavg-version
```

### F15 ext:base-normalized-wpgff

```
DEPS: ext:base-gff-existence
EDGE: ext:base-gff-existence | source/paper.txt#setting@L187-L189 | a normalized whole-plane GFF is obtained from a whole-plane GFF by adding the constant that makes the unit-circle average zero
NOTE: See S1 'K1.5 gap' note: audit records that this witness may need to be supplied; Lean orchestration, not a graph gap. Depends on plain GFF existence plus the normalization constant.
```

### F16 ext:base-circleavg-version

```
SOURCE_HYPOTHESES: h a normalized whole-plane GFF on a probability space (Ω, P) (base IsNormalizedWPGFF)
SOURCE_CONCLUSION: there exists H : ℝ → ℂ → Ω → ℝ with DFGPS.IsCircleAvgVersion h P H, i.e. H jointly continuous on (0,∞) × C and H(ε,z) = h_ε(z) a.s. for each fixed (ε,z)
```

### F17 inv:L309:thick-heuristic

```
ITEM: inv:L321:thick-heuristic
KIND: proof-region
SOURCE: source/paper.txt#thick-heuristic@L321-L324
DISPOSITION: EXCLUDED
REASON: heuristic comparison of T^α and T̂^α (heavy tail, sets differ, similar properties expected); exposition feeding no root (spec section 7 lists L321-L324)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
```
