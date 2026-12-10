# Slice B topology review

REVIEWER: reviewer-B/sonnet (fresh; did not extract this slice)

**Scope.** All 95 node records and all 82 coverage records of `graph/packets/slice-B.md` (EXTRACTOR `extractor-B/sonnet`), i.e. §2 of the paper.

**Spans re-read.**
- `source/paper.txt` L477-L1099 in full.
- `review/source-audit/S1.md` in full.
- `graph/EXTRACTION_SPEC.md`, `ERRATA.md` (R1-R7, AUTO-1 to AUTO-8) and `graph/anchor-table.md` (rows `thm:2.9.alpha`, `thm:2.9.full`, `aux:thm2.9-nonvacuity`, `def:genBdySet`, `thm:1.2.empty`).
- Statements only of the frozen files `thm_2_9_alpha`, `thm_2_9_full`, `thm_2_9_hyp_satisfiable`, `thm_1_2_empty` and `Frozen/Defs/GenBdySet.lean`.
- `graph/inventory.json` (71 slice-B items; all 71 are covered; 11 items are added by the extractor).
- DFGPS tex L453-L457, L1414-L1421, L1747-L1754 (identification of `ext:dfg19-*`).
- Cross-slice context: slice A (consumption of `thm:1.1#proof-upper`, `thm:1.2#proof-upper`, `thm:1.2.empty#proof`) and slice D (consumption of `lem:2.5`).
- A script check: all DEPS targets are defined (only `lem:A.2`, owned by slice E, is pending); EDGE lines equal DEPS plus ROUTES for every slice-B node.

**Tally.**
- Nodes: 74 PASS, 21 FAIL (of 95).
- Coverage: 78 PASS, 4 FAIL (of 82).
- 4 new nodes proposed: `lem:2.8#recentre`, `prop:2.10#rn-transfer`, `thm:2.9#grid-containment`, `thm:2.9#quantum-moment-F`.
- Fixes F1-F24.

**Frozen identity.** The `FROZEN_*` fields of `thm:2.9.alpha`, `thm:2.9.full`, `aux:thm2.9-nonvacuity` and `def:genBdySet` equal the anchor table. The source-statement fields of the three theorem roots and of `def:genBdySet` match the frozen Lean statements (hypothesis (1) with the quantifier order α → rζ → ζ → V → rε → z, ε; hypothesis (2) with the germ σ-algebra; the conclusions with `max 0`, the sup over `Icc (-2) 2`, and the single α-independent rζ for `full`).

## 1. Node verdicts

PASS eq:2.1
PASS lem:2.1
PASS lem:2.1#bdy-point
FAIL lem:2.1#triangle: the proof uses S_eps(z) and the metric triangle inequality directly, but DEPS lists only bdy-point (Fix F1)
FAIL def:bump-phi: the S1-19 repair (O must be a disc) and the Thm 2.9 variant (phi supported in a compact subset of B_rho(0), closure in U) are only in NOTE; CONSTANT_SCOPE contains a garbled clause (Fix F2)
PASS lem:2.3
PASS lem:2.3#diam-moment
PASS lem:2.3#independence
FAIL lem:2.3#moment-2.6: NOTE states the inequality in the wrong direction ("internal metric <= D_h"; the true relation is D_h(u,v) <= D_h(u,v;B_2eps)), misleading for the Lean note (Fix F3)
PASS lem:2.3#moment-holder
PASS lem:2.3#chebyshev
PASS lem:2.3#lower-tail
FAIL lem:2.4: hypotheses take an arbitrary open O, but the application of Lemma 2.5 (A = cl(O minus B_r(0)) a round annulus, z in the unbounded component) needs O = B_rho(0) (S1-19); lem:2.5 and lem:2.1 record their repairs in the fields, this node must too (Fix F4)
PASS lem:2.4#derivative-bound
PASS lem:2.4#inverse-bound
PASS lem:2.4#conditional-prob
PASS lem:2.5
PASS lem:2.5#weyl-monotone
PASS lem:2.5#limit-derivative
PASS lem:2.5#route-paper
PASS lem:2.5#paper-geodesic
FAIL lem:2.5#paper-first-last: reproduces (2.11) "sigma-tau >= D_{h+y phi}(inner,outer) = e^{xi y} D_h(inner,outer)"; the middle equality is false for global distances (phi<=1 off A gives only D_{h+y phi} <= e^{xi y} D_h; equality holds for the internal metric on A); the true chain is via the length of the piece P_y|[tau,sigma]. Not in S1; needs a SOURCE_GAP note (Fix F5)
PASS lem:2.5#paper-length-comparison
PASS lem:2.5#paper-quotient
PASS lem:2.5#route-nearmin
PASS lem:2.5#nearmin-weighted-length
PASS lem:2.5#nearmin-split
FAIL lem:2.5#nearmin-quotient: "theta(x) <= L_{x phi}(P)" uses the weighted-length characterisation directly, but only nearmin-split is a dependency (Fix F6)
PASS lem:2.6
FAIL lem:2.6#G-bound: (a) uses 0<=X phi<=1 and X in [0,1] (def:bump-phi) without the edge; (b) "Lemma 2.3 applied with alpha +- zeta/xi" is outside Lemma 2.3's range for alpha in (2-zeta/xi, 2] (needs alpha+zeta/xi>2 for the upper tail, while the lower tail needs alpha-zeta/xi<0); the source does not address it and the NOTE records a different case. SOURCE_GAP missing (Fix F7)
PASS lem:2.6#conditional-density
PASS lem:2.6#holder-q
PASS prop:2.2
PASS prop:2.2#rn-density
PASS prop:2.2#rn-holder
PASS prop:2.2#jensen
PASS eq:2.23
PASS eq:2.23#prob-one
PASS prop:2.7
PASS prop:2.7#discretize
PASS prop:2.7#exponent-min
PASS prop:2.7#bound-2.24
PASS prop:2.7#bound-2.25
PASS thm:1.1#proof-upper-reduce
PASS thm:1.1#proof-upper-cover-Z
PASS thm:1.1#proof-upper-subsequence
PASS thm:1.1#proof-upper-euclid-count
FAIL thm:1.1#proof-upper-euclid-markov: concludes that boundary of B_s intersect V is covered by the counted balls, which needs the covering property of Z^eps (cover-Z) (Fix F8)
PASS thm:1.1#proof-upper-euclid-dim
PASS thm:1.1#proof-upper-euclid
PASS thm:1.1#proof-upper-quantum-sum
FAIL thm:1.1#proof-upper-quantum-p-choice: letting p -> (d_gamma-1)+ inside the admissible range [0, 2/xi-1] of (2.25) uses d_gamma-1 >= 0; the node has no dependency or note on this (S1-41 claims no upper-bound proof needs d_gamma>1, which is incorrect for the quantum part) (Fix F9)
FAIL thm:1.1#proof-upper-quantum-markov: same missing cover-Z (Fix F8)
PASS thm:1.1#proof-upper-quantum-dim
PASS thm:1.1#proof-upper-quantum
PASS thm:1.1#proof-upper
PASS lem:2.8
PASS lem:2.8#X-alpha-delta
FAIL lem:2.8#cover-estimate: folds the source's asserted bridge "we can arrange that each B_j is centered at a point of X^alpha(delta)" (re-centring, radii doubled, radii <= delta) into the estimate; spec step threshold (covering construction, carrier change) requires its own step (Fix F10, new node lem:2.8#recentre)
PASS lem:2.8#limit
PASS thm:1.2#interval-in-range
PASS thm:1.2#proof-upper-reduce
PASS thm:1.2#proof-upper-step2
FAIL thm:1.2#proof-upper-step3-count: scoped to alpha in I-bar and depends on interval-in-range (an AND dependency), yet the same node is consumed by thm:1.2.empty#no-points for alpha in [-2,2] outside I-bar, where interval-in-range is false. The premise alpha in [-2,2] must be a hypothesis of the step and be discharged at each consumer (Fix F11)
FAIL thm:1.2#proof-upper-euclid: must now discharge alpha in [-2,2] (edge to interval-in-range) and uses cover-Z (Fix F12)
FAIL thm:1.2#proof-upper-quantum: Lemma 2.8 is stated for alpha in [-2,2] and Borel X; neither premise is discharged (no edge to interval-in-range, none to def:ballBdy for X = boundary of B_s) (Fix F13)
PASS thm:1.2#proof-upper-euclid-total
PASS thm:1.2#proof-upper
PASS thm:1.2.empty#positive-exponent
PASS thm:1.2.empty#no-points
PASS thm:1.2.empty#large-alpha
PASS thm:1.2.empty#proof
PASS def:genBdySet
FAIL prop:2.10: reuses prop:2.2#jensen, whose premise is lem:2.6 (an F-free statement), so the F-version is not discharged (needs prop:2.10#long-range) and lem:2.6 enters Prop 2.10's closure unnecessarily; prop:2.2#rn-holder/jensen are written for the event E only (Fix F14, new node prop:2.10#rn-transfer)
PASS prop:2.10#short-range
PASS prop:2.10#F-invariance
PASS prop:2.10#long-range
PASS thm:2.9#reductions
FAIL thm:2.9#step2-rational: uses the set Y_s^(k) defined in thm:2.9#reductions without depending on it (Fix F15)
FAIL thm:2.9#fixed-alpha-euclid: sums (2.45) over Z^eps and uses #Z^eps <= O(eps^-2) without the edge to cover-Z (Fix F16)
PASS thm:2.9#fixed-alpha-quantum
PASS thm:2.9#alpha-large
FAIL thm:2.9#sup-grid-euclid: depends on thm:2.9#step2-rational (premise: fixed alpha, T-hat^alpha(delta), scale 2eps), which does not apply to the grid argument (no thickness restriction; scale eps, with H^eps). The containment "ball meets Y_s^(k) on H^eps implies E_{alpha_j}^eps(z) and F^eps(z)" is supplied by no node (Fix F17, new node thm:2.9#grid-containment)
FAIL thm:2.9#sup-grid-quantum: (i) depends on sup-grid-euclid and prop:2.7#bound-2.25 as "patterns" (the Euclidean conclusion is not a premise; bound-2.25 carries neither F nor q); the NOTE admits this; (ii) the F, q moment sum and the choice of p, which is the real content, is hidden in a node with only SOURCE_GAP text (Fix F18, new node thm:2.9#quantum-moment-F)
FAIL thm:2.9#proof: lists lem:2.8 and thm:2.9#step2-rational (both specific to the fixed-alpha statement (2.43), T-hat^alpha), so thm:2.9.full depends on results its proof never uses (Fix F19)
PASS thm:2.9.alpha
PASS thm:2.9.full
FAIL aux:thm2.9-nonvacuity#h1-from-lem2.3: inherits the unrecorded gap of G-bound for alpha in (2-zeta/xi, 2], and its NOTE records the wrong boundary case (Fix F20)
PASS aux:thm2.9-nonvacuity#h2-trivial
PASS aux:thm2.9-nonvacuity
PASS ext:dfg19-prop3.9
PASS ext:dfg19-prop3.1
PASS ext:dfg19-thm1.7
PASS ext:standard-hausdorff-covering
PASS ext:standard-lebesgue-differentiation

### Notes supporting individual PASS verdicts (spans re-read)

- `lem:2.5` and both routes (L655-L693, S1-19, S1-20).
  - Each route's DEPS reaches every part of the printed conclusion: `weyl-monotone` gives non-decreasing and locally Lipschitz; `limit-derivative` (with the route's quotient node) gives the a.e. derivative bound; strictness comes from the same quotient bound with c = D_h(inner, outer) > 0.
  - The shared leaf `limit-derivative` has its premises (2.13), local Lipschitz and c > 0 discharged at the routes. This is acceptable, because both routes list `weyl-monotone`, the quotient node and `asm:setting`.
  - The statement field records the round-annulus restriction of AUTO-5; slice D uses round annuli only (Lemma 5.8).
  - `route-paper` is OR-alternative to `route-nearmin`; both are routes of `lem:2.5` and `lem:2.5` has no DEPS (correct for an OR node).
  - `route-paper` needs the correction F5. `route-nearmin` is topologically sound, apart from F6. Its (2.11) analogue `L_{y phi}(P|[tau,sigma]) = e^{xi y} len >= e^{xi y} D_h(inner, outer)` is the correct chain.
- `eq:2.23` and `eq:2.23#prob-one` (L797-L801, S1-25).
  - The sup form `S_eps(z) in [eps^{xi(Q+2)+zeta}, eps^{xi(Q-2)-zeta}] for all z in V` is exactly what Prop 2.7 uses (L822-L826), and the NOTE for AUTO-6 is present.
  - `prob-one` is a correctly flagged bridge: DFG+19 Thm 1.7 (tex L453-L457) is a.s. local Hölder, not a probability statement.
- Thm 2.9 roots.
  - The source-statement fields were reconstructed from L1027-L1070 and compared with the frozen statements: the quantifier order α → rζ → ζ → V → rε → z, ε is right (for `full`: rζ before α); (2) is the germ σ-algebra version; the conclusions have `max 0`; `full` has the sup over `Icc (-2) 2`.
  - `thm:2.9.full` does not mention `def:metricThickPts`, consistent with the frozen file's imports.
  - The theorem hypotheses (1), (2) are carried in SOURCE_HYPOTHESES of the roots and are not DEPS of Prop 2.10. This is consistent with the convention that a conditional statement carries its premises; Prop 2.10 is consumed only by the two roots.
  - `thm:2.9.alpha` and `thm:2.9.full` pass as records, and their closures are repaired by F14-F19.
- `thm:1.2.empty#proof` (|alpha| > 2).
  - The case split alpha in [-2,2] outside I-bar, and |alpha| > 2, is modelled as AND of two disjoint cases (both are needed for the statement).
  - `large-alpha` honestly exposes S1-11/S1-07 (no source argument; Prop 2.2 has alpha in [-2,2]). Its use of the a.s. local Hölder bounds (`ext:dfg19-thm1.7`) is a valid repair: a limit of log S_eps/log eps = xi(Q-alpha) with |alpha| > 2 is incompatible with S_eps <= C eps^chi, chi < xi(Q-2), and with S_eps >= c eps^{chi'}, chi' > xi(Q+2).
  - Premise discharge works only after F11. The no-points case is then alpha in [-2,2] outside I-bar.
  - Slice A consumes this assembly correctly (`thm:1.2.empty` DEPS: asm, ballBdy, metricThickPts, `thm:1.2.empty#proof`).
- `lem:2.3#independence`.
  - Passes as a source-gap step (S1-17). The spec's externals `ext:ds11-circleavg` (slice C) and `ext:dms14-lem4.9` are not invoked by the source here. I recommend the orchestrator decide whether to add an edge to `ext:ds11-circleavg` for the Gaussian variance log((2 eps)^-1); this is not a topology failure.
- Cross-slice (informational, no slice-B record changes). The finer sub-assemblies of slice B are the right consumption points for slice A: A's `thm:1.1.euclid.ae-le` and `thm:1.2.euclid.*.ae-le` roots currently depend on the full `thm:1.1#proof-upper` and `thm:1.2#proof-upper`, which include the quantum halves (Lemma 2.8, the d_gamma-1 range). They should consume `thm:1.1#proof-upper-euclid` and `thm:1.2#proof-upper-euclid-total`, and the quantum roots `thm:1.1#proof-upper-quantum` and `thm:1.2#proof-upper-quantum` (to be raised in slice A's review).

## 2. Coverage verdicts

PASS inv:heading:L477
PASS inv:heading:L482
PASS inv:eq:2.1
PASS inv:lemma:2.1
PASS inv:proof:L500
PASS inv:proposition:2.2
PASS inv:eq:2.2
PASS inv:lemma:2.3
PASS inv:eq:2.3
PASS inv:eq:2.4
PASS inv:proof:L558
PASS inv:eq:2.5
PASS inv:eq:2.7
PASS inv:eq:2.8
PASS inv:lemma:2.4
PASS inv:eq:2.9
PASS inv:figure:2
PASS inv:lemma:2.5
PASS inv:eq:2.10
PASS inv:proof:L665
PASS inv:eq:2.11
PASS inv:eq:2.12
PASS inv:eq:2.13
PASS inv:proof:L695
PASS inv:eq:2.14
PASS inv:lemma:2.6
PASS inv:eq:2.15
PASS inv:proof:L722
PASS inv:eq:2.16
PASS inv:eq:2.17
PASS inv:eq:2.18
PASS inv:eq:2.19
PASS inv:proof:L764
PASS inv:eq:2.20
PASS inv:eq:2.21
PASS inv:eq:2.22
PASS inv:heading:L796
PASS inv:eq:2.23
PASS inv:proposition:2.7
PASS inv:eq:2.24
PASS inv:eq:2.25
PASS inv:proof:L819
PASS inv:eq:2.26
PASS inv:eq:2.27
PASS inv:proof:L853
PASS inv:eq:2.28
PASS inv:proof:L861
PASS inv:eq:2.29
PASS inv:proof:L885
PASS inv:lemma:2.8
PASS inv:eq:2.31
FAIL inv:proof:L918: must also map the new step lem:2.8#recentre (Fix F21)
PASS inv:eq:2.32
PASS inv:eq:2.33
PASS inv:eq:2.34
PASS inv:proof:L949
PASS inv:eq:2.35
PASS inv:eq:2.36
PASS inv:eq:2.37
PASS inv:eq:2.38
PASS inv:eq:2.39
PASS inv:eq:2.40
PASS inv:heading:L1018
PASS inv:theorem:2.9
PASS inv:eq:2.41
PASS inv:eq:2.42
PASS inv:eq:2.43
PASS inv:eq:2.44
PASS inv:proposition:2.10
PASS inv:eq:2.45
FAIL inv:proof:L1089: must also map the new step prop:2.10#rn-transfer (Fix F22)
PASS inv:L522:proof-idea
FAIL inv:L541:lem2.3-usage: the item ID encodes L541, but the source span is L614-L616 (the intro at L541-L542 is a different sentence); rename to inv:L614:lem2.3-usage (Fix F23)
PASS inv:L583:eq-2.6
PASS inv:L620:bump-choice
PASS inv:L801:holder-prob-one
PASS inv:L888:eq-2.30
PASS inv:L893:quantum-p-choice
PASS inv:L952:interval-range
PASS inv:L1011:emptiness
PASS inv:L1073:thm2.9-adaptation
FAIL inv:L1096:thm2.9-conclusion: must map the new steps thm:2.9#grid-containment and thm:2.9#quantum-moment-F (Fix F24)

Completeness check: all 71 inventory items of slice B are present. No substantive claim or proof paragraph of L477-L1099 lacks a node or reasoned exclusion, after the new nodes (F10, F14, F17, F18). The four EXCLUDED headings, Figure 2 (its content is fully in the text and in the route nodes) and the idea paragraph L522-L540 have valid reasons.

## 3. Fixes

Every fix below that changes DEPS lists the full new DEPS line and the EDGE lines to add. EDGE lines of unchanged entries are retained unless stated.

### F1 lem:2.1#triangle

```
DEPS: lem:2.1#bdy-point, def:supDistBall, asm:setting
EDGE: def:supDistBall | source/paper.txt#proof-lem-2.1@L501-L505 | S_eps(z) bounds D_h(u,v) for u,v in B_eps(z), in particular D_h(z,w) and the sup of the diameter
EDGE: asm:setting | source/paper.txt#proof-lem-2.1@L501-L505 | triangle inequality for the metric D_h
```

### F2 def:bump-phi

```
SOURCE_HYPOTHESES: V bounded open with 0 not in closure(V) (as in Section 2.1); [S1-19 repair, unique: O = B_rho(0) with rho < min(1, dist(0, closure V)), so that cl(O minus B_r(0)) is a round closed annulus and every z in V lies in its unbounded complementary component]
CONSTANT_SCOPE: O and phi are chosen depending only on V (and, in the application to Theorem 2.9, on the open set U of hypothesis (2): phi supported in a compact subset of B_rho(0) with closure of B_rho(0) in U and rho<1, S1-35); not on z, eps, zeta, alpha
```

### F3 lem:2.3#moment-2.6

```
NOTE: Uses D_h(u,v) <= D_h(u,v;B_{2eps}(z)) (the internal metric on B_{2eps}(z) dominates D_h, since it takes the infimum over fewer paths) to pass from the internal metric to D_h in the first factor. Corresponds to display (2.6) (no separate inventory item; mapped to this node).
```

### F4 lem:2.4

```
SOURCE_HYPOTHESES: delta>0, z in V, s>0; phi, O, X as in def:bump-phi, with the S1-19 repair O = B_rho(0), rho < min(1, dist(0, closure V)) (as printed, with O an arbitrary open set, the annulus cl(O minus B_r(0)) of the proof need not be an annulus and z need not lie in the unbounded component; same kind of repair as lem:2.5); X independent of h
```

### F5 lem:2.5#paper-first-last

```
SOURCE_CONCLUSION: with sigma = first time P_y hits the outer boundary, tau = last time before sigma on the inner boundary, P_y([tau,sigma]) subset A and sigma-tau >= e^{xi y} D_h(inner,outer) (2.11), because on A the D_{h+y phi}-length of P_y|[tau,sigma] is e^{xi y} times its D_h-length and this piece joins the inner to the outer boundary
NOTE: Topological step (K1 in the bounded and K2 in the unbounded component; elementary for round annuli, S1-19). SOURCE_GAP: not recorded in S1. The printed chain "sigma-tau >= D_{h+y phi}(inner,outer) = e^{xi y} D_h(inner,outer)" (paper.txt L676) has a false middle equality for the whole-plane distances: phi <= 1 off A only gives D_{h+y phi} <= e^{xi y} D_h, and the equality holds only for the internal metrics on A. The needed inequality sigma-tau >= e^{xi y} D_h(inner,outer) is true by the length route above (the same chain as in route-nearmin); the source conflates internal and global distance. Orchestrator to confirm.
```

### F6 lem:2.5#nearmin-quotient

```
DEPS: lem:2.5#nearmin-split, lem:2.5#nearmin-weighted-length
EDGE: lem:2.5#nearmin-weighted-length | review/source-audit/S1.md#S1-20@L188-L194 | theta(x) is at most the weighted length L_{x phi}(P) of the chosen curve (infimum characterisation)
```

### F7 lem:2.6#G-bound

```
DEPS: lem:2.3, def:bump-phi, asm:setting
EDGE: def:bump-phi | source/paper.txt#proof-lem-2.6@L730-L733 | phi in [0,1] and X in [0,1] give the Weyl-scaling inclusion by factors e^{-xi} and e^{xi}
NOTE: Uses Lemma 2.3 at shifted parameters alpha +- zeta/xi. SOURCE_GAP: the printed 'Lemma 2.3 (applied with alpha +- zeta/xi in place of alpha)' needs the upper tail at alpha+zeta/xi, which is outside Lemma 2.3's range [0,2] when alpha > 2-zeta/xi, while the lower tail (alpha - zeta/xi < 0) is available only for alpha < zeta/xi. For alpha in (2-zeta/xi, 2] neither tail of Lemma 2.3 is available as stated (the lemma is not stated for alpha>2). The source and S1 do not address this (S1-38 treats a different case). The shift (alpha +- zeta/xi)^2 - alpha^2 is O(zeta) uniformly in alpha in [-2,2] (S1-34). Event G is in sigma(h) (measurable via rational points).
```

### F8 thm:1.1#proof-upper-euclid-markov and thm:1.1#proof-upper-quantum-markov

For `thm:1.1#proof-upper-euclid-markov`:

```
DEPS: thm:1.1#proof-upper-euclid-count, thm:1.1#proof-upper-cover-Z, eq:2.23#prob-one, thm:1.1#proof-upper-subsequence
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.1-upper@L868-L870 | the balls B_eps(z), z in Z^eps, cover V, so the counted balls cover boundary of B_s intersect V
```

For `thm:1.1#proof-upper-quantum-markov`:

```
DEPS: thm:1.1#proof-upper-quantum-sum, thm:1.1#proof-upper-quantum-p-choice, thm:1.1#proof-upper-cover-Z, eq:2.23#prob-one, thm:1.1#proof-upper-subsequence
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.1-upper@L903-L905 | the balls B_eps(z), z in Z^eps, cover V, so the balls in (2.30) cover boundary of B_s intersect V
```

### F9 thm:1.1#proof-upper-quantum-p-choice

```
DEPS: asm:setting, ext:dg-dgamma-gt-two
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#proof-thm-1.1-upper@L906-L907 | sending p to (d_gamma-1)+ inside the admissible range p in [0, 2/xi-1] of (2.25) requires d_gamma-1 >= 0
NOTE: Parameter choice (spec section 6). S1-28 (P): the source says p in (d_gamma-1,Q/xi-1) but (2.25) only holds for p<=2/xi-1; the intersection is nonempty since gamma<2; only p->(d_gamma-1)+ is used. Identity H(d_gamma-1)=0 is gamma Q-gamma^2/2-2=0, independent of d_gamma. The step does use d_gamma >= 1 (so that p >= 0 is admissible in Prop 2.7); this is stronger than the 'Q>2, xi>0, gamma<2' of S1-41 and is supplied by the external d_gamma > 2.
```

### F10 lem:2.8#cover-estimate

Change the DEPS of `lem:2.8#cover-estimate` and add the new node below.

```
DEPS: lem:2.8#X-alpha-delta, lem:2.8#recentre, def:supDistBall
EDGE: lem:2.8#recentre | source/paper.txt#proof-lem-2.8@L934-L937 | the cover by balls B_j centred in X^alpha(delta) with radii r_j <= delta
```

### F10 new lem:2.8#recentre

```
NODE: lem:2.8#recentre
KIND: step
TITLE: Re-centring of Euclidean covers on X^alpha(delta) with radii at most delta
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.8@L933-L937
PROOF_SOURCE: source/paper.txt#proof-lem-2.8@L933-L937
CONTRACT_ID: B.lem.2.8.recentre
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: Delta > dim^0_H(X intersect T-hat^alpha) (hence >= the Euclidean dimension of X^alpha(delta)); eps>0; delta>0
SOURCE_CONCLUSION: there is a countable cover of X^alpha(delta) by Euclidean balls B_j = B_{r_j}(c_j) with c_j in X^alpha(delta), r_j in (0,delta] and sum_j r_j^Delta <= eps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8#X-alpha-delta, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8#X-alpha-delta | source/paper.txt#proof-lem-2.8@L933-L937 | the set whose cover is re-centred
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-lem-2.8@L933-L937 | Euclidean Hausdorff dimension via covers by balls of small radius
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-30 (bookkeeping the audit calls the only non-trivial one). The source says 'We can arrange that each B_j is centered at a point of X^alpha(delta)' without argument. A cover by arbitrary balls of radii <= delta/2 meeting X^alpha(delta) is replaced by balls of twice the radius centred at a point of X^alpha(delta) (cost 2^Delta in the sum); the radii cutoff delta is why delta/2 is used.
```

### F11 thm:1.2#proof-upper-step3-count

Delete the EDGE line to `thm:1.2#interval-in-range`.

```
SOURCE_HYPOTHESES: alpha in [-2,2] (premise of Prop 2.2, discharged at each consumer)
SOURCE_QUANTIFIERS: alpha in [-2,2], delta, zeta, eps
DEPS: thm:1.2#proof-upper-step2, prop:2.2, thm:1.1#proof-upper-cover-Z
NOTE: Union bound over Z^eps. The step holds for every alpha in [-2,2]; the premise alpha in [-2,2] is discharged by thm:1.2#interval-in-range in thm:1.2#proof-upper-euclid (alpha in I-bar) and by the case alpha in [-2,2] outside I-bar in thm:1.2.empty#no-points.
```

### F12 thm:1.2#proof-upper-euclid

```
DEPS: thm:1.2#proof-upper-step3-count, thm:1.2#interval-in-range, thm:1.1#proof-upper-cover-Z, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering
EDGE: thm:1.2#interval-in-range | source/paper.txt#proof-thm-1.2-upper@L951-L954 | alpha in I-bar lies in [-2,2], the premise of the count (2.40) via Prop 2.2
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.2-upper@L1007-L1009 | the balls B_eps(z), z in Z^eps, cover V so the counted balls cover the set
```

### F13 thm:1.2#proof-upper-quantum

```
DEPS: lem:2.8, thm:1.2#proof-upper-euclid-total, thm:1.2#interval-in-range, def:ballBdy
EDGE: thm:1.2#interval-in-range | source/paper.txt#proof-thm-1.2-upper@L949-L950 | Lemma 2.8 requires alpha in [-2,2]; alpha in I-bar subset [-2,2]
EDGE: def:ballBdy | source/paper.txt#proof-thm-1.2-upper@L949-L950 | X = boundary of B_s is a closed, hence Borel, set (premise of Lemma 2.8 as printed)
```

### F14 prop:2.10

Delete the EDGE lines to `prop:2.2#rn-density`, `prop:2.2#rn-holder` and `prop:2.2#jensen`. The new step node follows.

```
DEPS: asm:setting, eq:2.1, prop:2.10#short-range, prop:2.10#F-invariance, prop:2.10#long-range, prop:2.10#rn-transfer
EDGE: prop:2.10#rn-transfer | source/paper.txt#proof-prop-2.10@L1089-L1092 | RN transfer from h+X phi to h for the event E intersect F, as in the proof of Prop 2.2
```

### F14 new prop:2.10#rn-transfer

```
NODE: prop:2.10#rn-transfer
KIND: step
TITLE: Radon-Nikodym transfer from h+X phi to h for the event E intersect F
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1095
PROOF_SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1095
CONTRACT_ID: B.prop.2.10.rn.transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: p,q>1, 1/p+1/q=1, X in [0,1]
SOURCE_CONCLUSION: P[E_alpha^eps(z) intersect F^eps(z)] <= C P[E_alpha^eps(z; h+X phi) intersect F^eps(z; h+X phi)]^{1/q} with C depending on p and phi (Holder with E[M_X^p | X], then Jensen for x -> x^{1/q}); since q is arbitrarily close to 1 and the bound of prop:2.10#long-range holds, (2.45) follows
CONSTANT_SCOPE: C depends on p, phi (as in S1-23), not on eps, z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.2#rn-density, prop:2.10#long-range, prop:2.10#F-invariance, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.2#rn-density | source/paper.txt#proof-prop-2.10@L1089-L1092 | the density M_X between the laws of h and h+X phi given X (event independent)
EDGE: prop:2.10#long-range | source/paper.txt#proof-prop-2.10@L1089-L1092 | the bound for the h+X phi version of E intersect F replaces Lemma 2.6
EDGE: prop:2.10#F-invariance | source/paper.txt#proof-prop-2.10@L1092-L1095 | F^eps(z) occurs for h iff for h+X phi, so the indicator is the same under both fields
EDGE: asm:setting | source/paper.txt#proof-prop-2.10@L1089-L1092 | (h,phi)_nabla is centred Gaussian with variance (phi,phi)_nabla
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Replaces the reuse of prop:2.2#rn-holder and prop:2.2#jensen, which are written for the event E and whose premise (lem:2.6) is F-free. The source says only 'exactly the same argument'; the argument transfers verbatim for any event of the field.
```

### F15 thm:2.9#step2-rational

```
DEPS: thm:1.2#proof-upper-step2, thm:1.1#proof-upper-cover-Z, def:genBdySet, thm:2.9#reductions
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | the sets Y_s^(k) with rational scales
```

### F16 thm:2.9#fixed-alpha-euclid

```
DEPS: prop:2.10, thm:2.9#step2-rational, thm:2.9#reductions, thm:1.1#proof-upper-cover-Z, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | sum of (2.45) over Z^eps with #Z^eps <= O(eps^-2), Z^eps in V intersect Q^2
```

### F17 thm:2.9#sup-grid-euclid

Delete the EDGE lines to `thm:2.9#step2-rational` and `prop:2.7#discretize`.

```
DEPS: prop:2.10, thm:2.9#grid-containment, eq:2.23#prob-one, thm:2.9#reductions, thm:1.1#proof-upper-cover-Z, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering
EDGE: thm:2.9#grid-containment | source/paper.txt#proof-thm-2.9@L1096-L1099 | on H^eps a ball meeting Y_s^(k) gives E_{alpha_j}^eps(z) intersect F^eps(z) for some grid point
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | cover points Z^eps in V intersect Q^2, at most O(eps^-2)
```

### F17 new thm:2.9#grid-containment

```
NODE: thm:2.9#grid-containment
KIND: step
TITLE: Grid containment for Y_s^(k): on H^eps a ball meeting Y_s^(k) gives E_{alpha_j}^eps(z) intersect F^eps(z)
STATEMENT_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.grid.containment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta>0, k, V; eps rational in (0,1/k) small; z in Z^eps subset V intersect Q^2; grid -2=alpha_0<...<alpha_N=2 of mesh <= zeta/xi
SOURCE_CONCLUSION: on H^eps, if B_eps(z) meets Y_s^(k) then for some j in [0,N] both E_{alpha_j}^eps(z) and F^eps(z) occur (E because Y_s^(k) is contained in the boundary of B_s and the grid argument of Prop 2.7; F because for y in B_eps(z) intersect Y_s^(k) we have z in B_eps(y) intersect Q^2 and eps rational in (0,1/k))
CONSTANT_SCOPE: N depends only on zeta, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.7#discretize, thm:2.9#reductions, def:genBdySet, thm:1.1#proof-upper-cover-Z
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.7#discretize | source/paper.txt#proof-thm-2.9@L1096-L1099 | grid of alpha values and the containment of a boundary-hitting ball in some E_{alpha_j}^eps(z) on H^eps
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | the sets Y_s^(k) and rational scales
EDGE: def:genBdySet | source/paper.txt#proof-thm-2.9@L1096-L1099 | F^r(w) holds for rational r<1/k and rational w in B_r(y)
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | centres z in Z^eps subset V intersect Q^2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-34, S1-36(b). The source says only 'follow exactly the same argument as in Section 2.2' for (2.44). The grid version (scale eps, no thickness restriction, with H^eps) is not the Step 2 containment of thm:2.9#step2-rational (fixed alpha, T-hat^alpha(delta), scale 2 eps).
```

### F18 thm:2.9#sup-grid-quantum

Delete the EDGE lines to `thm:2.9#sup-grid-euclid`, `prop:2.10` and `prop:2.7#bound-2.25`.

```
DEPS: thm:2.9#quantum-moment-F, eq:2.23#prob-one, thm:2.9#reductions, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering, asm:setting
EDGE: thm:2.9#quantum-moment-F | source/paper.txt#proof-thm-2.9@L1096-L1099 | the moment sum with F and q over the grid, and the choice of p
EDGE: eq:2.23#prob-one | source/paper.txt#proof-thm-2.9@L1096-L1099 | P[H^eps] -> 1 to drop the indicator of H^eps
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | reduction to Y_s^(k) and V
EDGE: thm:1.1#proof-upper-subsequence | source/paper.txt#proof-thm-2.9@L1096-L1099 | a.s. along a random subsequence of scales
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-2.9@L1096-L1099 | covers with small sum of p-th powers of D_h-diameters bound dim^gamma_H
EDGE: asm:setting | source/paper.txt#proof-thm-2.9@L1096-L1099 | carrier change: D_h-diameters of Euclidean balls, uniform continuity of D_h on compacts
```

### F18 new thm:2.9#quantum-moment-F

```
NODE: thm:2.9#quantum-moment-F
KIND: step
TITLE: Moment sum over the grid with F and q (analogue of (2.27) and (2.30)) and the choice of p
STATEMENT_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.quantum.moment.F
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta>0, k, V, p in [0, 2 d_gamma/gamma - 1], alpha-uniform rate (R7)
SOURCE_CONCLUSION: sum over z in Z^eps of E[S_eps(z)^p 1{B_eps(z) meets Y_s^(k), H^eps}] <= sum_{j=0}^N eps^{xi(Q-alpha_j)(p+1)+alpha_j^2/2+q_{alpha_j}-2+o_zeta(1)+o_eps(1)}; for p larger than max{0, sup_alpha((2-alpha^2/2-q_alpha)/(xi(Q-alpha))-1)} (and in the admissible range) every exponent is positive for small zeta, so the sum tends to 0
CONSTANT_SCOPE: o_zeta rate uniform in alpha (R7)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.10, thm:2.9#grid-containment, prop:2.7#discretize, thm:1.1#proof-upper-cover-Z, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.10 | source/paper.txt#proof-thm-2.9@L1096-L1099 | (2.45) at each grid point alpha_j
EDGE: thm:2.9#grid-containment | source/paper.txt#proof-thm-2.9@L1096-L1099 | containment of the hitting event in E_{alpha_j}^eps(z) intersect F^eps(z)
EDGE: prop:2.7#discretize | source/paper.txt#proof-thm-2.9@L1096-L1099 | the grid and the bound of S_eps(z) on E_{alpha_j}^eps(z)
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | #Z^eps <= O(eps^-2)
EDGE: asm:setting | source/paper.txt#proof-thm-2.9@L1096-L1099 | xi, Q, d_gamma of the standing setting
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-34. The source writes no argument for the quantum part of (2.44) beyond 'exactly the same argument as in Section 2.2'. The F-and-q version of (2.27)/(2.30) is not a consequence of prop:2.7#bound-2.25 (which carries neither F nor q and optimises at alpha=(p+1)xi); it is a re-run of that computation with (2.45).
```

### F19 thm:2.9#proof

Delete the EDGE lines to `thm:2.9#step2-rational` and `lem:2.8`.

```
DEPS: asm:setting, def:genBdySet, prop:2.10, thm:2.9#reductions, thm:1.1#proof-upper-cover-Z
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | cover points Z^eps in V intersect Q^2
NOTE: Assembly consumed by both thm:2.9.alpha and thm:2.9.full; it carries only the structure shared by (2.43) and (2.44): Prop 2.10, the reductions and the cover points. The T-hat^alpha-specific containment (thm:2.9#step2-rational) and Lemma 2.8 are used only by (2.43) and enter through thm:2.9#fixed-alpha-euclid and -quantum; (2.44) enters through thm:2.9#sup-grid-euclid and -quantum (R6/R7 split).
```

### F20 aux:thm2.9-nonvacuity#h1-from-lem2.3

```
NOTE: SOURCE_GAP: S1-38 (P): not a source statement; Thm 2.9's package must be non-vacuous (CLAUDE.md rule 3). Argument per the audit: apply Lemma 2.3 at alpha -+ zeta/xi; (alpha +- zeta/xi)^2-alpha^2 is O(zeta) uniformly in alpha, hence an alpha-uniform r_zeta. Gap inherited from lem:2.6#G-bound (see its NOTE): Lemma 2.3 is stated for alpha in [0,2] (upper tail) and alpha<0 (lower tail), so for alpha in (2-zeta/xi, 2] neither tail applies as stated; the audit's 'trivial bound' case is a different one. For eps beyond the small range the rate r_eps is free (it only has to tend to 0 at 0). Prop 2.2 itself is not the right input (it carries the long-range factor); the short-range estimate (2.16) of Lemma 2.6 is.
```

### F21 inv:proof:L918

```
ITEM: inv:proof:L918
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-2.8@L918-L946
DISPOSITION: NODE lem:2.8#X-alpha-delta, lem:2.8#recentre, lem:2.8#cover-estimate, lem:2.8#limit
REASON: proof of Lemma 2.8 (S1-30 repair); the re-centring of covers is its own step
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F22 inv:proof:L1089

```
ITEM: inv:proof:L1089
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1095
DISPOSITION: NODE prop:2.10#short-range, prop:2.10#F-invariance, prop:2.10#long-range, prop:2.10#rn-transfer
REASON: proof of Prop 2.10 ('exactly the same argument'); the transfer of the h+X phi bound to h is its own step
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F23 inv:L541:lem2.3-usage

```
ITEM: inv:L614:lem2.3-usage
KIND: proof-region
SOURCE: source/paper.txt#lem-2.3-use@L614-L616
DISPOSITION: NODE lem:2.3, aux:thm2.9-nonvacuity#h1-from-lem2.3, lem:2.6#G-bound
REASON: consequence of Lemma 2.3 for the short-range event, used for non-vacuity
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F24 inv:L1096:thm2.9-conclusion

```
ITEM: inv:L1096:thm2.9-conclusion
KIND: proof-region
SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
DISPOSITION: NODE thm:2.9#proof, thm:2.9#reductions, thm:2.9#step2-rational, thm:2.9#fixed-alpha-euclid, thm:2.9#fixed-alpha-quantum, thm:2.9#alpha-large, thm:2.9#grid-containment, thm:2.9#sup-grid-euclid, thm:2.9#quantum-moment-F, thm:2.9#sup-grid-quantum
REASON: 'follow exactly the same argument as in Section 2.2': expanded per S1-31, S1-34, S1-36, S1-37
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```
