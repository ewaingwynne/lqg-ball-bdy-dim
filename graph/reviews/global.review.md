# Global root-closure review (reviewer-global/sonnet)

Scope: merged `DEPGRAPH.md` (428 nodes) and `DEPGRAPH_COVERAGE.md` (498 items), all five slice reviews applied. I traced the 26 theorem roots
through the full graph, checked the 5 definition anchors, the orchestrator changes of `graph/GLOBAL_REVIEW_NOTES.md`, the 7 `PROPOSED` nodes and the 25 `PROPOSED`
coverage items, the two adopted re-routes (AUTO-5, AUTO-7), and the root-closure shapes the orchestrator asked about.
Mechanical checks, run over the parsed graph:
- every DEPS/ROUTES entry resolves and has exactly one EDGE;
- no stray EDGE;
- externals are leaves;
- the graph is acyclic and ROUTE_FOR/ROUTES are mutually consistent;
- the 31 anchor identity fields (`FROZEN_ANCHOR_ID`, `FROZEN_FILE`, `FROZEN_DECL`, `FROZEN_ABI_SHA256`, contract) equal `graph/anchor-table.md`;
- every non-anchor has `FROZEN_*: -`;
- all 391 inventory IDs are present with an allowed KIND, every node appears in some coverage disposition, and every NODE disposition resolves;
- the union of the root closures is all 428 nodes (none unreachable).

Source re-read: Thm 1.1/1.2 (L199-L356), Lemma 2.1-2.8, Prop 2.2/2.7/2.10, Thm 2.9 (L477-L1099), Prop 5.19/5.20, Lemma 5.14-5.18 (parts), Lemma 6.1 (L3122-L3175), Appendix A, and the frozen statements of the anchors named below.

Tally: roots 19 PASS / 7 FAIL; task-5 records: 7 PROPOSED nodes 7 PASS, 25 PROPOSED coverage items 25 PASS; orchestrator-changed records 1 FAIL (prop:5.19), rest PASS; 11 fixes (F1-F11 below, one target record each).
The failures are all topology/closure defects (one quantum-only step in the Euclidean Thm 1.1 closure; one undischarged premise alpha < Q in the Euclidean lower chain) plus misleading notes; no root-identity failure.

## 1. Root verdicts

FAIL thm:1.1.euclid: its closure contains the quantum-only moment step `prop:2.7#bound-2.25` (via `thm:1.1#proof-upper-euclid-count` -> container `prop:2.7`), and the Euclidean lower chain does not discharge alpha < Q (see F1, F2, F3)
PASS thm:1.1.quantum
PASS thm:1.1.sqrt83
FAIL thm:1.1.euclid.ae-le: closure contains `prop:2.7#bound-2.25` (quantum-only moment bound) through the container `prop:2.7` (Fix F1)
PASS thm:1.1.quantum.ae-le
FAIL thm:1.1.euclid.lower: the Euclidean lower chain applies Lemma 5.18 / Prop 5.19 (premise xi(Q-alpha) > 0) without a node establishing alpha in I implies alpha < 2 < Q; `thm:1.2#proof-lower-alpha-range` is only a DEP of the quantum step (Fix F2, F3)
PASS thm:1.1.quantum.lower
FAIL thm:1.2.euclid.metric: its lower companion has the same undischarged premise (Fix F2, F3)
PASS thm:1.2.euclid.metric.ae-le
FAIL thm:1.2.euclid.metric.lower: same premise as thm:1.1.euclid.lower (Fix F2, F3)
FAIL thm:1.2.euclid.both: its lower companion has the same undischarged premise (Fix F2, F3)
PASS thm:1.2.euclid.both.ae-le
FAIL thm:1.2.euclid.both.lower: same premise (Fix F2, F3)
PASS thm:1.2.quantum.metric
PASS thm:1.2.quantum.metric.ae-le
PASS thm:1.2.quantum.metric.lower
PASS thm:1.2.quantum.both
PASS thm:1.2.quantum.both.ae-le
PASS thm:1.2.quantum.both.lower
PASS thm:1.2.empty
PASS thm:1.5
PASS aux:nonvacuity
PASS aux:xi-mem-interval
PASS thm:2.9.alpha
PASS thm:2.9.full
PASS aux:thm2.9-nonvacuity

Notes on the PASS verdicts (what was checked):
- Identity: all four FROZEN_* fields plus CONTRACT_ID/VERSION match the manifest-derived table, for all 26 roots and the 5 definition anchors. Source-statement fields were rebuilt from the paper and the frozen Lean statements and agree (quantifier order s > 0 then alpha, closed interval for `.ae-le`, open interval for the equality/`.lower`, `emptiness` for alpha outside the closed interval, the `esssupP` outer-measure form, hypothesis d_gamma = 4 for sqrt83, the rate quantifier order in Thm 2.9: `rzeta` after alpha for `.alpha`, before alpha for `.full`, `reps` after V, zeta).
- Euclid vs quantum: after F1, `thm:1.1.euclid.ae-le` has no quantum-only node (61 nodes; the difference to the quantum closure is the quantum assembly, `prop:2.7#bound-2.25`, `prop:2.7` and `ext:dg-dgamma-gt-two`). The Thm 1.2 Euclidean roots contain neither `lem:2.8` nor `ext:gp19b-prop2.5` already.
- `.lower` roots: every `.lower` closure contains the measurable event `thm:1.2#proof-lower-event`; the Thm 1.1 lower roots reach Thm 1.2 at alpha = xi (resp. gamma) with `aux:xi-mem-interval` (d_gamma > 1 from `ext:dg-dgamma-gt-two`) and the value arithmetic (xi(Q-gamma) = (4-gamma^2)/(2 d_gamma) gives d_gamma - 1; xi gives 2 - xi Q + xi^2/2); the quantum lower additionally needs `ext:gp19b-prop2.5` and `thm:1.2#proof-lower-alpha-range`.
- metric vs both: `aux:thick-mono` is a DEP exactly where needed (both.ae-le from metric upper; metric.lower from both lower); `aux:thickpts-version` enters only through the lower event (and `prop:5.20#weyl-reduction`/`#abs-cont`), not the upper bounds. Correct.
- Thm 2.9: the closure of `thm:2.9.alpha` contains `prop:2.10`, `thm:2.9#reductions`, `#fixed-alpha-euclid/-quantum`, `#alpha-large` and none of `#grid-containment`, `#quantum-moment-F`, `#sup-grid-*`, `eq:2.23`, `prop:2.7`; the closure of `thm:2.9.full` contains `#sup-grid-*`, `#grid-containment`, `#quantum-moment-F`, `eq:2.23#prob-one` and none of the fixed-alpha nodes. Correct split of R6/R7 (see F10 for one missing SOURCE_GAP note).
- `aux:nonvacuity` closure = {thm:1.5, ext:kpz-thm1.3, ext:base-normalized-wpgff, ext:base-circleavg-version}; `aux:thm2.9-nonvacuity` closure goes through Lemma 2.3 and the Lemma 2.6 short-range step, with the alpha-uniform rate as in the frozen statement.
- Adopted re-routes: AUTO-5 (`lem:2.5#route-nearmin`) proves Lemma 2.5 as printed (round annulus; the eta-slack quotient bound, then `lem:2.5#limit-derivative`); AUTO-7 (`lem:6.1#route-bump`) proves Lemma 6.1 with phi vanishing near the unit circle (zero mean, so Lemma A.2 applies) and phi = 0 on closed A_{a,b}; the literal routes remain as non-adopted alternatives (`SOURCE_GAP: S4-01`). Every premise of the conditional results used inside the routes (Lemma A.2, Weyl scaling, E_C) is a DEP. Lemma 6.1's only consumer is Lemma 6.8. No dependency cycle, and Prop 4.8's closure contains none of Lemmas 4.9-4.15 or Section 5.

## 2. Reviewer-added records

### 2a. Records still PROPOSED (task 5)

Nodes:
PASS lem:2.8#recentre
PASS prop:2.10#rn-transfer
PASS thm:2.9#grid-containment
PASS thm:2.9#quantum-moment-F
PASS prop:5.19#dim-conclusion
PASS lem:5.14#hyp-monotone
PASS app:A#gff-def

Coverage items:
PASS inv:L321:thick-heuristic
PASS inv:L614:lem2.3-usage
PASS inv:proof:L1447
PASS inv:proof:L1462
PASS inv:proof:L1514
PASS inv:proof:L1557
PASS inv:proof:L1722
PASS inv:proof:L1830
PASS inv:proof:L1847
PASS inv:proof:L1890
PASS inv:proof:L1997
PASS inv:proof:L2053
PASS inv:proof:L2116
PASS inv:orch:aux:nonvacuity
PASS inv:orch:ext:dg-dgamma-gt-two
PASS inv:orch:ext:base-normalized-wpgff
PASS inv:orch:ext:base-circleavg-version
PASS inv:orch:aux:thm2.9-nonvacuity#h2-trivial
PASS inv:orch:ext:dfg19-prop3.9
PASS inv:orch:ext:dfg19-prop3.1
PASS inv:orch:ext:dfg19-thm1.7
PASS inv:orch:ext:standard-hausdorff-covering
PASS inv:orch:ext:standard-lebesgue-differentiation
PASS inv:orch:prop:5.19#dim-conclusion
PASS inv:orch:lem:5.14#hyp-monotone

Remarks:
- `lem:2.8#recentre`: with X^alpha(delta) a subset of X intersect T-hat^alpha (S1-30 repair), a cover by arbitrary sets of diameter at most delta/2 meeting X^alpha(delta) becomes a cover by balls centred in X^alpha(delta) of twice the radius at cost 2^Delta; its two DEPS are used where stated and its consumer `#cover-estimate` lists it.
- `prop:2.10#rn-transfer`: P[E cap F] <= C P[E cap F for h+X phi]^{1/q} is the printed Prop 2.2 argument with the event E replaced by E cap F, all four DEPS are used.
- `thm:2.9#grid-containment`: both conclusions are supplied (E at some grid point from `prop:2.7#discretize` on H^eps; F^eps(z) because z in B_eps(y) cap Q^2 with eps rational < 1/k, from `def:genBdySet`). It is correctly kept apart from `thm:2.9#step2-rational`.
- `thm:2.9#quantum-moment-F`: the omitted upper limit on p of (2.25) is harmless, since the F-version needs no minimisation (the supremum is at most d_gamma - 1 <= 2/xi - 1).
- `prop:5.19#dim-conclusion`: discharges the premises of `#energy-method` (nontrivial finite measure, finite energy, support in P, P closed).
- `lem:5.14#hyp-monotone`: Ebar^{n,m} to Ebar^{m',m'} drops the support clause, which is immaterial (S3-08(b)); consumers `lem:5.13#first-factor`, `lem:5.16#one-point-upper` list it.
- `inv:proof:L*` items (Section 4): every node of each lemma proof appears in the disposition; ranges equal the inventory proof ranges.
- `inv:L321:thick-heuristic`: exposition, listed in spec section 7.

### 2b. Orchestrator changes (GLOBAL_REVIEW_NOTES.md)

PASS lem:2.5#route-paper (STATEMENT_SOURCE = L655-L663)
PASS lem:2.5#route-nearmin
PASS lem:2.5#nearmin-weighted-length
PASS lem:2.5#nearmin-split
PASS lem:2.5#nearmin-quotient
PASS aux:thm2.9-nonvacuity (PROOF_SOURCE L1027-L1050)
PASS inv:figure:2 (KIND display)
PASS def:E-bar-nm#measurable-superset (PROOF_SOURCE = S3-09 locator, verified at S3.md L85-L88)
PASS def:K-choice
PASS rem:5.17
PASS app:A#circleavg-def
PASS app:A#invariance
PASS app:A#circleavg-bm
PASS app:A#circleavg-variance
PASS lem:A.1
PASS lem:A.2
PASS thm:1.1#proof-upper-euclid-markov (DEPS euclid-count, cover-Z, eq:2.23#prob-one, subsequence, each with its EDGE)
PASS thm:1.1#proof-upper-quantum-markov
FAIL prop:5.19: the DEPS (without `#exponent-ineq`, which stays reachable through `#second-moment`/`#energy-moment`) is correct, but the statement hypothesis alpha in I is not tied to alpha < Q, needed by `prop:5.1` and Lemma 5.18 inside the closure (Fix F3)
PASS ext:base-normalized-wpgff (leaf; `ext:base-gff-existence` deleted and no dangling reference)
PASS aux:nonvacuity
PASS deleted combined assemblies `thm:1.1#proof-upper`, `thm:1.2#proof-upper`, `thm:1.1#proof-lower`, `thm:1.2#proof-lower`: every root now points to its sub-assembly (`.ae-le` Euclid to `thm:1.1#proof-upper-euclid` / `thm:1.2#proof-upper-euclid-total`, quantum to `thm:1.1#proof-upper-quantum` / `thm:1.2#proof-upper-quantum`; `.lower` to `thm:1.1#proof-lower-*` / `thm:1.2#proof-lower-*`); coverage dispositions list the sub-assemblies. Only stale NOTE texts remain (Fix F7-F9).

## 3. Other findings

1. Unreachable nodes: none (428 of 428 nodes lie in some root closure). After F1 the container `prop:2.7` stays reachable through `thm:1.1#proof-upper-quantum-sum`.
2. [F1] The Euclidean Thm 1.1 closure contains the quantum-only moment step `prop:2.7#bound-2.25` because `thm:1.1#proof-upper-euclid-count` depends on the container `prop:2.7` (statement (2.24) and (2.25)); its EDGE text says only (2.24) is used.
3. [F2, F3] The premise alpha < Q (xi(Q-alpha) > 0) of Lemma 5.18 (`SOURCE_HYPOTHESES: alpha with xi(Q-alpha) > 0`) and of `prop:5.1` (S3-02(a) "requires alpha < Q") is not discharged in the Euclidean lower chain: `thm:1.2#proof-lower-alpha-range` (I subset (-2,2), Q > 2) is a DEP only of `thm:1.2#proof-lower-quantum`. The source takes alpha in I silently. The node's content (alpha < 2 < Q) is what is needed.
4. [F5, F6] `lem:2.6#G-bound` and `aux:thm2.9-nonvacuity#h1-from-lem2.3` record a spurious SOURCE_GAP ("neither tail of Lemma 2.3 applies for alpha in (2 - zeta/xi, 2]"). The event G is contained in the upper-tail event at alpha - zeta/xi <= 2 (when alpha >= zeta/xi), in the lower-tail event at alpha + zeta/xi (when alpha <= -zeta/xi); only the middle case abs(alpha) < zeta/xi needs the trivial bound (S1-38 did cover this). A wrong gap would lead Lean work to add an unnecessary hypothesis.
5. [F4] `thm:2.9#proof` claims in SOURCE_CONCLUSION to include "Step-2 containment, and Lemma 2.8", which are not in its DEPS (they enter through `thm:2.9#fixed-alpha-*`, deliberately, per its NOTE).
6. [F10] Under R7 the uniform-in-alpha rate also has to be carried by (2.45) at the alpha-dependent grid points: `thm:2.9#sup-grid-euclid` and `#quantum-moment-F` use `prop:2.10`, whose node states a rate depending on (alpha, gamma). The uniform version (hypothesis (1) uniform; the other o_zeta(1) of Lemmas 2.4/2.6 depend only on gamma) is an unrecorded re-run; the SOURCE_GAP note should say so.
7. [F11] `thm:1.2#proof-lower-quantum` states its conclusion only for dim^gamma(partial B_s cap T-hat^alpha), although `thm:1.2.quantum.both.lower` consumes the both-set bound (which is the direct output of [GP19b, Prop 2.5] with X = partial B_s cap T-hat^alpha).
8. [F7-F9] Stale NOTE texts mention the removed assembly `thm:1.1#proof-lower` (records `thm:1.1.euclid.lower`, `thm:1.1.quantum.lower`, `aux:xi-mem-interval`). Coverage reasons at `inv:L-...` (L1201, L1210) still mention `thm:1.2#proof-lower`; harmless, not fixed.
9. Nit (no fix): `lem:6.1` has `DEPS: asm:setting` together with ROUTES although its NOTE says "ROUTES only, no DEPS". Semantics is AND-of-DEPS and one-of-ROUTES, which is correct; only the NOTE is inexact.
10. I confirm the point left open by `lem:2.5#paper-first-last` ("Orchestrator to confirm"): D_{h+y phi}(inner, outer) = e^{xi y} D_h(inner, outer) fails for whole-plane distances, but sigma - tau >= e^{xi y} D_h(inner, outer) holds, because on A the internal distance is at least the whole-plane D_h. The route is not adopted, so no change.
11. Edge-locator audit (mechanical, then by hand): 33 EDGE locators lie outside the consumer's own STATEMENT/PROOF ranges. The root edges to `.lower` companions and `aux:esssup-of-bounds` point to the root's own proof of the other half (correct), and the rest are near misses within the same sentence; none is a wrong use site.

## 4. Fixes

### F1 thm:1.1#proof-upper-euclid-count
Delete the EDGE line(s) to `prop:2.7`. The Euclidean count uses only the hitting probability (2.24), not the moment bound (2.25); the container `prop:2.7` stays reachable through `thm:1.1#proof-upper-quantum-sum`.

```
DEPS: prop:2.7#bound-2.24, thm:1.1#proof-upper-cover-Z
EDGE: prop:2.7#bound-2.24 | source/paper.txt#proof-thm-1.1-upper@L862-L867 | (2.24) summed over the O(eps^{-2}) points of Z^eps (only the hitting-probability half of Prop 2.7; the moment bound (2.25) is quantum-only)
```

### F2 prop:5.20#large-s
Add one dependency (premise alpha < Q of Lemma 5.18 and Prop 5.19 as applied); the other DEPS and their EDGE lines are unchanged.

```
DEPS: prop:5.19, lem:5.18, def:F-C, asm:setting, thm:1.2#proof-lower-alpha-range
EDGE: thm:1.2#proof-lower-alpha-range | source/paper.txt#proof-prop-5.20@L3080-L3084 | alpha in I implies alpha < 2 < Q, i.e. xi(Q-alpha) > 0, the premise of Lemma 5.18 and Prop 5.19 (taken tacitly in the source)
```

### F3 prop:5.19
Add one dependency (same premise, for `prop:5.1`, `lem:5.7`-type uses of xi(Q-alpha) > 0 inside Prop 5.19); the other DEPS and their EDGE lines are unchanged.

```
DEPS: asm:setting, def:S-threshold, def:K-choice, def:perfect-pts, def:Gamma-n, prop:5.19#energy-method, prop:5.19#first-moment, prop:5.19#second-moment, prop:5.19#energy-moment, prop:5.19#paley-zygmund, prop:5.19#gamma-n, prop:5.19#limsup-event, prop:5.19#weak-limit, prop:5.19#finite-energy, prop:5.19#support, prop:5.19#dim-conclusion, thm:1.2#proof-lower-alpha-range
EDGE: thm:1.2#proof-lower-alpha-range | source/paper.txt#prop-5.19@L2926-L2934 | hypothesis alpha in I implies alpha in (-2,2) and alpha < Q, i.e. xi(Q-alpha) > 0, which Prop 5.1 and Lemma 5.18 require
```

### F4 thm:2.9#proof
```
SOURCE_CONCLUSION: common part of (2.43) and (2.44): the one-point bound (2.45) of Prop 2.10, the reductions to Y_s^{(k)} and V, and the cover points Z^eps in V intersect Q^2; the T-hat^alpha-specific containment (thm:2.9#step2-rational), Lemma 2.8 and the grid steps enter through thm:2.9#fixed-alpha-euclid/-quantum (2.43) and thm:2.9#sup-grid-euclid/-quantum (2.44)
```

### F5 lem:2.6#G-bound
```
NOTE: Uses Lemma 2.3 at shifted parameters alpha -+ zeta/xi, by cases on the sign of alpha. If alpha >= zeta/xi, G is contained in the upper-tail event {S_eps >= e^{-xi} eps^{xi(Q-alpha')}} with alpha' = alpha - zeta/xi in [0,2] ((2.3); e^{-xi} is absorbed in o_eps(1)). If alpha <= -zeta/xi, G is contained in the lower-tail event of (2.4) with alpha'' = alpha + zeta/xi < 0. If abs(alpha) < zeta/xi, the trivial bound P <= 1 is used and alpha^2/2 < zeta^2/(2 xi^2) is absorbed into o_zeta(1) (which may be negative). In every case the exponent is at least alpha^2/2 - 2 zeta/xi - zeta^2/(2 xi^2), so one rate r_zeta(zeta) = -(2 zeta/xi + zeta^2/(2 xi^2)) serves all alpha in [-2,2]. SOURCE_GAP: S1-31/S1-38 (the case split is not written in the source). The earlier remark that Lemma 2.3 is needed above alpha = 2 was mistaken: only the upper tail at alpha - zeta/xi <= 2 is used. Event G is in sigma(h) (measurable via rational points).
```

### F6 aux:thm2.9-nonvacuity#h1-from-lem2.3
```
NOTE: SOURCE_GAP: S1-38 (P): not a source statement; Thm 2.9's package must be non-vacuous (CLAUDE.md rule 3). Argument per the audit: apply Lemma 2.3 at alpha -+ zeta/xi by the three cases of lem:2.6#G-bound (upper tail at alpha - zeta/xi in [0,2] if alpha >= zeta/xi, lower tail at alpha + zeta/xi < 0 if alpha <= -zeta/xi, trivial bound if abs(alpha) < zeta/xi); the exponent shift is O(zeta) uniformly in alpha, giving one alpha-uniform r_zeta (negative values allowed). There is no range problem near alpha = 2 (only the upper tail at alpha - zeta/xi <= 2 is used). For eps beyond the small range the rate r_eps is free (it only has to tend to 0 at 0). Prop 2.2 itself is not the right input (it carries the long-range factor); the short-range estimate (2.16) of Lemma 2.6 is.
```

### F7 thm:1.1.euclid.lower
```
NOTE: Frozen anchor, R2 companion: lower half of the ess sup equality, with a measurable event of positive probability. The deduction from Thm 1.2 needs xi in the open interval of Thm 1.2 (aux:xi-mem-interval) and the value arithmetic; both are inside slice D's step thm:1.1#proof-lower-euclid (the combined assembly thm:1.1#proof-lower was removed by the orchestrator). Source proves 'ess sup >=', here a measurable event is required (R2).
```

### F8 thm:1.1.quantum.lower
```
NOTE: Frozen anchor, R2 companion: lower half of the ess sup equality, with a measurable event of positive probability. The deduction from Thm 1.2 needs gamma in the open interval of Thm 1.2 (aux:xi-mem-interval) and, for the quantum value, the identity q(gamma) = d_gamma - 1 (S1-10b); both are inside slice D's step thm:1.1#proof-lower-quantum (the combined assembly thm:1.1#proof-lower was removed by the orchestrator). Source proves 'ess sup >=', here a measurable event is required (R2).
```

### F9 aux:xi-mem-interval
```
NOTE: Frozen anchor (not a source result): the source asserts only that the Thm 1.2 formula is maximised at α = ξ (Euclidean) and α = γ (quantum) and that these maxima are the Thm 1.1 values (L347-L354), implicitly using ξ, γ ∈ I (S1-10, S1-10b). No asm:setting (γ-only). d_γ > 1 is available in the base only conditionally (S1-41); the project external ext:dg-dgamma-gt-two is the intended input. Consumed by slice D's steps thm:1.1#proof-lower-euclid and thm:1.1#proof-lower-quantum (not listed as DEPS of the Thm 1.1 roots to avoid a transitive shortcut).
```

### F10 thm:2.9#sup-grid-euclid
```
NOTE: SOURCE_GAP: S1-34 (Q): the source's hypothesis lets the rate of o_zeta(1) depend on alpha, but the grid points alpha_j(zeta) move with zeta, so r_{alpha_j(zeta)}(zeta) need not tend to 0. R7: (2.44) is anchored with the o_zeta rate uniform in alpha (stronger hypothesis). The same uniformity is needed for (2.45) at the grid points: Prop 2.10 is re-run with the uniform hypothesis (1), all other o_zeta(1) in Lemmas 2.4/2.6 depending only on gamma (not recorded in prop:2.10, whose node states the alpha-dependent rate of (2.45)); the same holds in thm:2.9#quantum-moment-F. The source writes no argument for (2.44) beyond 'follow exactly the same argument as in Section 2.2' (Prop 2.7 grid).
```

### F11 thm:1.2#proof-lower-quantum
```
SOURCE_CONCLUSION: on the measurable event E of positive probability of thm:1.2#proof-lower-event, apply [GP19b, Prop 2.5] pathwise with X = partial B_s cap T-hat^alpha (X cap T^alpha = partial B_s cap T^alpha cap T-hat^alpha): (i) dim^gamma_H(partial B_s cap T^alpha cap T-hat^alpha) >= dim^0_H(partial B_s cap T^alpha cap T-hat^alpha)/(xi(Q-alpha)) >= Delta/(xi(Q-alpha)) for each Delta < 2 - xi(Q-alpha) - alpha^2/2, the both-set bound; (ii) dim^gamma_H(partial B_s cap T-hat^alpha) >= the same quantity by inclusion (the metric-set bound, aux:thick-mono). Value: ess sup dim^gamma_H >= (2 - alpha^2/2)/(xi(Q-alpha)) - 1; in the R2 form, a measurable event of positive probability on which dim^gamma_H >= Delta'
```

## 5. Unresolved questions

1. `ext:dg-dgamma-gt-two` (d_gamma > 2, [DG18]) carries the weight of three things: d_gamma > 1 (hence gamma, xi in I, `aux:xi-mem-interval`), xi in (0,2) for I inside (-2,2), and the quantum upper bound's p-range (`thm:1.1#proof-upper-quantum-p-choice`). The base gives d_gamma > 1 only conditionally (S1-41), and none of the frozen Thm 1.1/1.2 anchors carries it as a hypothesis. Does the author accept it as a project external to be proved (or imported) before sealing, or should a hypothesis be added to the surface?
2. R2 asks for a measurable event E of positive probability; the source proves only "with positive probability" (Prop 5.19/5.20, S3-23/S3-25). The graph supplies the event Gamma intersect Omega_0 (and the pull-back A_s for s <= S) as a SOURCE_GAP repair; the author should confirm that this reading of R2 is what is meant.
3. The alpha-uniform hypothesis of R7 changes Thm 2.9 (2.44) as printed; with F10 the uniform Prop 2.10 is a re-run, not a source argument. The author may wish to confirm the strengthened hypothesis (already approved as R7) covers (2.45) as well, as assumed.
4. Thm 1.2's closed-interval `.ae-le` companions (endpoint value 0) and the `emptiness` anchor (alpha outside the closed interval) leave no statement at the two endpoints for the equality; the equality is only asserted on the open interval (as printed). No action; recorded for completeness.
5. AUTO-5 keeps the literal geodesic route `lem:2.5#route-paper` next to the adopted one; its steps `#paper-geodesic` and `#paper-length-comparison` are source gaps that no Lean work needs if the adopted route is used. The author may prefer to delete the literal route from the closure to shrink the Lean obligation (a removal would be a topology decision for the orchestrator).
