# Slice E topology review (reviewer-E/sonnet)

REVIEWER: reviewer-E/sonnet

Scope: slice E, nodes and coverage records with `EXTRACTOR: extractor-E/sonnet` in `graph/packets/slice-E.md` (paper.txt L3122-L3896: Section 6 and Appendix A). Context only: slice-A/B/C/D packets, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md`, `review/source-audit/S4.md`, `review/source-audit/S2.md`, `ERRATA.md` is summarised by the spec's AUTO list.

Spans re-read: source/paper.txt L3122-L3896 in full (every lemma, proof and display); the pinned secondary statements for ext:ms17-prop2.9 (MS17 L1132-L1140), ext:gms19-lem2.2 (GMS19 L603-L610), ext:dms14-lem4.9 (DMS14 L2187-L2190) and ext:dfg19-lem3.20 (DFG+ L2317-L2332); S4 sections 0-6, 8, 10 and S2 findings F2, P1, P3, P6, G10-G13; slice-C `prop:4.8`, `prop:4.8#param-AKL`, `def:E-zj` and `#cond1`-`#cond10`, `def:E-z0`, `def:H-zj`, `def:h-in-out`, `def:eps-j`, `lem:4.4#markov-strip`; slice-A/B/D consumers of `lem:A.1`, `lem:A.2`. Cross-slice resolution script: every DEPS/ROUTES ID of slice E resolves to a node in A-E; the only slice-E IDs used outside E are `lem:A.1` (C, D), `lem:A.2` (B, D) and `prop:4.8#proof` (C); no consumer in A-D cites a `lem:6.x`.

Tally: nodes 104 reviewed: 79 PASS, 25 FAIL (F1-F25); one new node proposed (F26, `app:A#gff-def`). Coverage items 121 reviewed: 116 PASS, 5 FAIL (F27-F31). Every inventory ID of slice E (83) is present with its exact ID; the 38 extra items are added claims with unique IDs.

## 0. Cross-cutting findings

1. Lemma 6.1 (AUTO-7). The literal route (`lem:6.1#route-paper`: EC-positive, paper-shift, paper-abscont) and the adopted bump route (EC-positive, bump-choice, bump-length, bump-distance, bump-abscont) each reach the printed conclusion of `lem:6.1`; the literal route is honestly marked `SOURCE_GAP: S4-01` (false as printed, singular laws) on route-paper, paper-shift and paper-abscont. Defects are only edge omissions: the bump route lacks `bump-choice` in `bump-abscont` (Lemma A.2's premises) and `EC-positive` in `bump-distance`; the literal route lacks `EC-positive` in `paper-shift` (F2-F4). `lem:6.1` itself has no `asm:setting` (F1).
2. Uniform RN bounds (Lemmas 6.4-6.6). The decomposition is faithful to S4: `eq:6.15`/`eq:6.20`/`eq:6.21` carry S4-05 (simultaneous version) and S4-G5(i) (conditional expectations depend on s); `lem:6.4#transfer` carries S4-G5(ii) (nu -> mu transfer needs uniform integrability); `eq:6.16`/`lem:6.6#induction` carry S4-04 (f(0)=0 and sup over supp psi); `eq:6.19`/`lem:6.5#borell-tis` carry S4-G6 (non-compactness of F; Borell-TIS premises). `lem:6.6` correctly has no `asm:setting`. Defects are only transitive edges (F11, F12) and the GFF-definition omission (F26).
3. Lemma 6.7. `lem:6.7#orthogonal-independence` (ext:dms14-lem4.9, S4-G9a-c), `#bm-increments` (S4-G9d; b < 1 essential, S4-09), `#determination` (S4-G9e; closed-set vs open-set form, S4-09) are the right three steps; the statement field is the printed closed-set form with the S4-09 repair in NOTE. Pass. The only open coverage defect is that the sigma-algebra convention sigma(h|_K) (L3859-L3864) is excluded instead of mapped (F27).
4. Assembly `prop:4.8#proof` vs `prop:4.8`. Conditions 1-10 of E_{z,j} are each established: 1 (`incl-cond1`), 2 (`incl-cond2`), 3 (`incl-direct` via E^3, lem:6.8), 4, 5, 8 (`incl-direct` via E^in item a), 6 (`incl-cond6`, AUTO-4 weakened, but only for j >= 2, F24), 7 (`incl-cond7`, S2-P1: family F(A'), L = L(A')), 9, 10 (`incl-direct`); H^out/H^in at j-1 by E^out item e (`incl-direct`); probability by lem:6.8-6.13 through eq:6.34, `prop:4.8#independence` (Lemma 6.7, (6.22)-(6.33)), eq:6.35. The j = 0 event E_{z,0} (conditions 1, 7, 9, 10) is not fully covered (F25). `prop:4.8#proof` proves `prop:4.8` as printed modulo AUTO-3/4 and S2-P5/P6; the statement node (slice C) records |alpha| < 2 < Q and the B_{1/3}(0) restriction in NOTE while the proof node's SOURCE_HYPOTHESES already contains |alpha| < 2 < Q: a harmless asymmetry, but a Lean consumer must read both NOTEs. The parameter order A -> A~ -> A' -> L is correct in the NOTE and wrong in the fields of `prop:4.8#param-order` (F23). `eq:6.37` keeps the printed (false) step and records the R-a repair in NOTE, consistent with the AUTO-3/4 convention (printed text in SOURCE_*, repair in NOTE).
5. Event-definition nodes. E^in, E^out, E^dagger, E^circ carry edges to the conditions of E_{z,j} that they are only 'related to' (the edge text says 'related to condition 1'); these point from the definition to what it later establishes and are not uses (F15, F16, F18, F19). The consumers `incl-cond*`/`incl-direct` already carry the correct edges to both the event and the condition.
6. Appendix A. `lem:A.1` vs `ext:gms19-lem2.2`: verbatim (GMS19 L603-L610), S4-07 (average over dD cap V) correctly in NOTE; pass apart from F5. `lem:A.2` vs `ext:ms17-prop2.9`: S4-G10 correctly isolated in `lem:A.2#normalised` (mean zero is essential; f: C -> R typo S4-T2); the pure-GFF lemmas A.1, A.2, 6.4, 6.5, 6.6, 6.7 carry their own hypotheses in SOURCE_HYPOTHESES, so omitting `asm:setting` is acceptable, but they speak of 'zero-boundary GFF' and H(U) for which no node exists: add one (F26) and let A.1, A.2, A.2#zero-boundary, 6.5 depend on it (F5, F6, F7, F11).
7. No cycles found among slice-E nodes (checked via the DEPS/ROUTES graph; E nodes reach only A/C IDs and `lem:4.4`, `lem:4.6`, none of which reaches `prop:4.8#proof`).
8. SOURCE_* fields. Reconstructed independently for all 15 lemma/proposition statements and the displays (6.3)-(6.37), (A.3): no added hypotheses, no dropped premises, no quantifier reordering. Notable checks: Lemma 6.4/6.5 quantifier order (A, r; then s0, p; then L; then all s in (0,s0]) matches; Lemma 6.9's four clauses match; Lemma 6.12's pdftotext-split label is noted; Lemma 6.2 `eta` is `a`-independent as stated; (6.28), (6.32) match.

## 1. Node verdicts

PASS ext:dfg19-lem3.20
PASS ext:at07-borell-tis
PASS ext:dms14-lem4.9
PASS ext:ms17-prop2.9
PASS ext:gms19-lem2.2
PASS ext:standard-harmonic-gradient
PASS app:A#circleavg-def
PASS app:A#invariance
PASS app:A#circleavg-bm
PASS app:A#circleavg-variance
FAIL lem:A.1: pure-GFF lemma whose hypotheses name 'zero-boundary GFF on V' and 'whole-plane GFF' but no node defines the zero-boundary GFF / H(U) (L3797-L3833 was mapped to asm:setting, which covers only the normalised whole-plane field) (Fix F5)
PASS lem:A.2#normalised
FAIL lem:A.2: uses (f,f)_nabla and (h,f)_nabla, defined only in the GFF definition (A.1)/(A.2); no node carries that definition (see F26) (Fix F6)
FAIL lem:A.2#zero-boundary: unnecessary dep on ext:ms17-prop2.9: the NOTE says it records 'the analogy only' (MS17 Prop 2.9 is whole-plane, the analogue is in no pinned source, S4-G11); the step is a SOURCE_GAP leaf and its hypotheses 'zero-boundary GFF on D' need the GFF definition node (Fix F7)
FAIL lem:6.1: the statement uses D_h but DEPS is empty; lem:6.2 and lem:6.3 list asm:setting, and asm:setting is consumed by both routes (spec section 4 lists asm:setting for every non-deterministic consumer) (Fix F1)
PASS lem:6.1#route-paper
PASS lem:6.1#route-bump
PASS lem:6.1#EC-positive
FAIL lem:6.1#paper-shift: hypothesis 'E_C occurs' is not backed by a dep: the step claims the event on E_C but has no edge to lem:6.1#EC-positive, so the literal route's only link between the shifted-field claim and P[E_C]>0 is the route-level edge (Fix F2)
PASS lem:6.1#paper-abscont
PASS lem:6.1#bump-choice
PASS lem:6.1#bump-length
FAIL lem:6.1#bump-distance: conclusion 'D_{h~}(dB_a,dB_b)=D_h(dB_a,dB_b) >= C^{-1}' on E_C uses the clause D_h(dB_a,dB_b)>=C^{-1} of E_C but there is no dep on lem:6.1#EC-positive (bump-length has it) (Fix F3)
FAIL lem:6.1#bump-abscont: missing direct dep lem:6.1#bump-choice: the Lemma A.2 premises (continuous, finite Dirichlet energy, zero mean over dD) are established only in bump-choice (edge text already says so) (Fix F4)
PASS lem:6.2
PASS eq:6.3
PASS lem:6.2#squares
PASS lem:6.2#chain-triangle
PASS eq:6.4
PASS eq:6.5
PASS lem:6.2#chain
PASS eq:6.6
PASS lem:6.2#moment
PASS lem:6.2#measurable
PASS lem:6.3
PASS lem:6.3#invariance
FAIL eq:6.9: Weyl scaling with f = -h_{abs(.)}(0) needs f continuous on A_{a,1}: that is the continuous version of the circle average (app:A#circleavg-def), not listed (Fix F9)
FAIL lem:6.3#bm-moment: transitive edge to ext:ds11-circleavg: app:A#circleavg-bm already depends on it and carries the statement 't -> h_{e^{-t}}(0) is standard BM' that the step uses (Fix F8)
PASS lem:6.3#holder
PASS lem:6.6
PASS lem:6.6#cauchy-estimate
PASS lem:6.6#induction
PASS eq:6.14
PASS eq:6.15
PASS eq:6.16
PASS eq:6.19
PASS eq:6.20
PASS lem:6.5#borell-tis
PASS eq:6.21
PASS lem:6.5#prob-from-as
FAIL lem:6.5: DEPS lists eq:6.20 and eq:6.21 that lem:6.5#prob-from-as (also listed) already consumes: transitive edges; and 'zero-boundary GFF on D' needs the GFF definition node (Fix F11)
PASS lem:6.4#plane-ac
PASS lem:6.4#rn-product
PASS lem:6.4#transfer
FAIL lem:6.4: DEPS lists lem:6.4#rn-product, lem:6.4#plane-ac and lem:6.5 that lem:6.4#transfer (also listed, and whose SOURCE_CONCLUSION is the lemma's own conclusion) already consumes: transitive edges (Fix F12)
PASS lem:6.7#orthogonal-independence
PASS lem:6.7#bm-increments
PASS lem:6.7#determination
PASS lem:6.7
FAIL prop:4.8#invariance-reduction: SOURCE_CONCLUSION extends the claim to E^dagger, which the cited proof text (L3436-L3439 and Lemmas 6.9-6.11) does not assert: Lemma 6.12 bounds E^dagger through Lemma 6.3 for every z, r directly (Fix F13)
PASS prop:4.8#zeta-choice
FAIL prop:4.8#apply-6.7: SOURCE_CONCLUSION asserts the sigma-algebra memberships of E^in, E^out, E^dagger, E^circ (these are (6.23), (6.25), (6.29), (6.33), not deps of this node) and omits E^3 (6.22); the node should only record the application: a = 6 eps_j/eps_{j-1} < b = 1/3 and Lemma 6.7 for the rescaled field (Fix F14)
PASS prop:4.8#E-3
PASS eq:6.22
PASS lem:6.8
FAIL prop:4.8#E-in: unnecessary edges to def:E-zj#cond1, #cond9, #cond10: items b, c, d are only 'related to'/'part of' those conditions (the edge texts say so); the definition does not use them (incl-cond1 and incl-direct consume them); missing direct dep def:eps-j (radii eps_j, 6 eps_j, eps_{j-1}/3) (Fix F15)
PASS eq:6.23
PASS lem:6.9#choose-A
PASS lem:6.9#markov-conditional
PASS lem:6.9
PASS lem:6.10#abc
PASS lem:6.10#markov-cond
PASS lem:6.10
FAIL prop:4.8#E-out: unnecessary edges to def:E-zj#cond1, #cond9, #cond10 (items b, c, d are only 'relevant to'/'part of' those conditions); missing direct dep def:eps-j; item a (condition 7) edge is correct (Fix F16)
PASS eq:6.25
PASS lem:6.11#cond-a
FAIL lem:6.11#cond-bcde: proves conditions b, c, d, e of E^out but has no dep on prop:4.8#E-out where they are defined (cond-a gets its definition through def:E-zj#cond7) (Fix F17)
PASS lem:6.11
PASS eq:6.26
FAIL prop:4.8#E-dagger: unnecessary edge to def:E-zj#cond6: (6.28) does not use condition 6; the passage to condition 6 is eq:6.36/eq:6.37/incl-cond6, which depend on E^dagger, not conversely (Fix F18)
PASS eq:6.29
PASS eq:6.30
PASS eq:6.31
PASS lem:6.12
FAIL prop:4.8#E-circ: unnecessary edges to def:E-zj#cond1 and #cond2 (the definition (6.32) does not use them; incl-cond1/incl-cond2 consume both); h_r(z) in (6.32) needs the continuous circle-average version (app:A#circleavg-def) (Fix F19)
PASS eq:6.33
FAIL lem:6.13#gaussian-window: missing dep def:eps-j: the estimate is (eps_j/eps_{j-1})^{alpha^2/2+o_j(1)} as j -> infinity and t_f = log(eps_{j-1}/(18 eps_j)) with eps_{j-1}/eps_j = j+18 (AUTO-3) (Fix F20)
FAIL lem:6.13#bridge: missing dep def:eps-j: the bridge bound uses T_j = log(eps_{j-1}/eps_j) with A T_j^{3/4} >= sqrt(t_f) and the offset abs(alpha) log 3 <= A T_j^{3/4}, valid by AUTO-3 (T_j >= log 19) (Fix F21)
PASS lem:6.13
PASS prop:4.8#reduce-K
PASS eq:6.34
PASS prop:4.8#independence
FAIL prop:4.8#param-order: SOURCE_QUANTIFIERS/CONCLUSION record the order p_0 -> A -> L(A) although the NOTE (and S2-P1) require p_0 -> A -> A~ -> A' = A'(A~,alpha,gamma) -> L := L(A'), with E^out item a run at A'; fields and note disagree, so a Lean consumer reading the fields gets the false order (Fix F23)
FAIL eq:6.35: missing dep def:eps-j: absorbing the constant p_0/2 into (eps_j/eps_{j-1})^{o_j(1)} uses eps_{j-1}/eps_j -> infinity (the NOTE says so); only reached through lem:6.13 -> E-circ (Fix F22)
PASS prop:4.8#incl-cond1
PASS prop:4.8#incl-direct
PASS prop:4.8#incl-cond7
PASS prop:4.8#incl-cond2
FAIL eq:6.36: same defect as eq:6.9: Weyl scaling with f = h_{abs(.-z)}(z) requires the continuous circle-average version (app:A#circleavg-def), not listed (Fix F10)
PASS eq:6.37
FAIL prop:4.8#incl-cond6: SOURCE_HYPOTHESES excludes j = 1 ('j >= 2') and the NOTE says 'at j=1 the printed condition is unchanged', but no node establishes condition 6 for j = 1 (K): the same sum gives the bound A'' exp(xi A~ T_1^{3/4}) there, which is not shown to be <= K; condition 6 at j = 1 is established by nobody (Fix F24)
PASS prop:4.8#inclusion
FAIL prop:4.8#E-z0: E_{z,0} has conditions 1, 7, 9, 10 (def:E-z0); only conditions 1 (variance) and, loosely, 10 (lem:6.9) have a dep; conditions 7 and 9 (a.s. finiteness of sup of frak h_{z,0}, frak h^out_{z,0}, with a bound uniform in z in D) have none and no SOURCE_GAP; the NOTE itself says the Markov property lem:A.1 is used but there is no edge (Fix F25)
PASS prop:4.8#proof

Note: new node app:A#gff-def is proposed (Fix F26); it is not a verdict on an existing record.

## 2. Coverage verdicts

PASS inv:heading:L3122
PASS inv:heading:L3127
PASS inv:lemma:6.1
PASS inv:proof:L3136
PASS inv:eq:6.1
PASS inv:heading:L3153
PASS inv:lemma:6.2
PASS inv:eq:6.2
PASS inv:proof:L3174
PASS inv:eq:6.3
PASS inv:eq:6.4
PASS inv:eq:6.5
PASS inv:eq:6.6
PASS inv:lemma:6.3
PASS inv:eq:6.7
PASS inv:proof:L3226
PASS inv:eq:6.8
PASS inv:eq:6.9
PASS inv:heading:L3244
PASS inv:lemma:6.4
PASS inv:eq:6.10
PASS inv:lemma:6.5
PASS inv:eq:6.11
PASS inv:lemma:6.6
PASS inv:eq:6.12
PASS inv:proof:L3283
PASS inv:eq:6.13
PASS inv:proof:L3295
PASS inv:eq:6.14
PASS inv:eq:6.15
PASS inv:eq:6.16
PASS inv:eq:6.17
PASS inv:eq:6.18
PASS inv:eq:6.19
PASS inv:eq:6.20
PASS inv:cite:L3355:Bor75
PASS inv:cite:L3356:AT07
PASS inv:eq:6.21
PASS inv:proof:L3372
PASS inv:heading:L3379
PASS inv:lemma:6.7
PASS inv:proof:L3391
PASS inv:cite:L3393:DMS14
PASS inv:eq:6.22
PASS inv:lemma:6.8
PASS inv:proof:L3436
PASS inv:eq:6.23
PASS inv:lemma:6.9
PASS inv:eq:6.24
PASS inv:proof:L3482
PASS inv:lemma:6.10
PASS inv:proof:L3518
PASS inv:eq:6.25
PASS inv:lemma:6.11
PASS inv:proof:L3576
PASS inv:eq:6.26
PASS inv:eq:6.27
PASS inv:eq:6.28
PASS inv:eq:6.29
PASS inv:lemma:6.12
PASS inv:proof:L3634
PASS inv:eq:6.30
PASS inv:eq:6.31
PASS inv:eq:6.32
PASS inv:eq:6.33
PASS inv:lemma:6.13
PASS inv:proof:L3675
PASS inv:eq:6.34
PASS inv:eq:6.36
PASS inv:eq:6.37
PASS inv:cite:L3793:She07
FAIL inv:eq:A.1: same defect: the Dirichlet inner product (A.1) is not part of asm:setting (Fix F29)
FAIL inv:eq:A.2: same defect: the formal sum (A.2) defines the zero-boundary GFF used by Lemmas 6.4, 6.5, A.2#zero-boundary; asm:setting does not (Fix F30)
FAIL inv:cite:L3834:MS17: [MS17, Section 2.2] is the definition of the whole-plane GFF modulo constants cited for the GFF definition; map with the same node (F26) (Fix F31)
PASS inv:cite:L3838:DS11
PASS inv:cite:L3842:DS11
PASS inv:cite:L3844:DS11
PASS inv:cite:L3869:She07
PASS inv:cite:L3875:GMS19
PASS inv:lemma:A.1
PASS inv:cite:L3886:MS17
PASS inv:lemma:A.2
PASS inv:eq:A.3
PASS inv:L3170:eta-remark
PASS inv:L3123:section-intro
PASS inv:L3128:sec6.1-intro
PASS inv:L3183:maximal-squares
PASS inv:L3270:lemma-6.5-idea
PASS inv:L3341:inf-positive
PASS inv:L3354:borell-tis-use
PASS inv:L3381:reduce-K
PASS inv:L3400:apply-6.7
PASS inv:L3421:E3-def
PASS inv:L3441:E-in-def
PASS inv:L3456:E-in-msrble
PASS inv:L3541:E-out-def
PASS inv:L3560:E-out-msrble
PASS inv:L3591:annuli-def
PASS inv:L3612:E-dagger-def
PASS inv:L3657:E-circ-def
PASS inv:L3686:reduce-K-2
PASS inv:L3696:independence
PASS inv:L3700:eq-6.35
PASS inv:L3707:inclusion
PASS inv:L3724:cond2
PASS inv:L3734:cond6
PASS inv:L3786:E-z0
PASS inv:L3379:prop-4.8-proof
PASS inv:L3791:appendix-intro
FAIL inv:L3797:gff-definition: mapped to asm:setting, which covers only the normalised whole-plane GFF (spec section 4); the zero-boundary GFF, H(U), H(C) and the Dirichlet product (A.1) used by Lemmas A.1, A.2, 6.4, 6.5 have no node (see F26) (Fix F28)
PASS inv:L3836:circleavg-def
PASS inv:L3848:app-invariance
PASS inv:L3853:app-bm
PASS inv:L3856:app-variance
FAIL inv:L3859:restrictions: a definition used by statements (the sigma-algebra sigma(h|_K) in Lemma A.1 'determined by h|_{C minus V}', Lemma 6.7, (6.22)-(6.25)) and whose closed-set form is the content of S4-09; 'exposition' exclusion is wrong, map it to the nodes whose statements read it (Fix F27)
PASS inv:L3865:markov-zero-boundary
PASS inv:L3883:abs-cont-intro
PASS inv:L3153:sec6.2-intro
PASS inv:L3244:sec6.3-intro
PASS inv:cite:L3176:DFG19
PASS inv:L3297:zero-boundary-A2

## 3. Fixes

### F1 lem:6.1
```
DEPS: asm:setting
ROUTES: lem:6.1#route-paper, lem:6.1#route-bump
EDGE: asm:setting | source/paper.txt#lem-6.1@L3132-L3134 | the metric D_h and its length structure (Axioms I-III) in the statement, consumed inside both routes
EDGE: lem:6.1#route-paper | source/paper.txt#lem-6.1-proof@L3136-L3151 | the literal proof of the source (constant shift)
EDGE: lem:6.1#route-bump | source/paper.txt#lem-6.1-proof@L3139-L3151 | the adopted proof: shift by xi^{-1} log(delta/C^2) times the bump phi (AUTO-7)
```

### F2 lem:6.1#paper-shift
```
DEPS: lem:6.1#EC-positive, asm:setting
EDGE: lem:6.1#EC-positive | source/paper.txt#lem-6.1-proof@L3145-L3146 | 'if E_C occurs then there is a path ...': the event on which the shifted-field claims are made
EDGE: asm:setting | source/paper.txt#lem-6.1-proof@L3145-L3147 | Weyl scaling (Axiom III) for the shifted metric
```

### F3 lem:6.1#bump-distance
```
DEPS: lem:6.1#bump-choice, lem:6.1#EC-positive, asm:setting
EDGE: lem:6.1#bump-choice | source/paper.txt#lem-6.1-proof@L3147-L3148 | phi = 0 on the closure of A_{a,b}
EDGE: lem:6.1#EC-positive | source/paper.txt#lem-6.1-proof@L3147-L3148 | the bound D_h(dB_a,dB_b) >= C^{-1} is part of the definition of E_C
EDGE: asm:setting | source/paper.txt#lem-6.1-proof@L3147-L3148 | Weyl scaling with f = 0 on the closed annulus; locality
```

### F4 lem:6.1#bump-abscont
```
DEPS: lem:A.2, lem:6.1#bump-choice, lem:6.1#bump-length, lem:6.1#bump-distance
EDGE: lem:A.2 | source/paper.txt#lem-6.1-proof@L3149-L3150 | mutual absolute continuity of the laws of h and h + c phi (Lemma A.2)
EDGE: lem:6.1#bump-choice | source/paper.txt#lem-6.1-proof@L3148-L3150 | phi is continuous with finite Dirichlet energy and zero mean over dD: the hypotheses of Lemma A.2 for f = c phi
EDGE: lem:6.1#bump-length | source/paper.txt#lem-6.1-proof@L3148-L3149 | path length bound for h~
EDGE: lem:6.1#bump-distance | source/paper.txt#lem-6.1-proof@L3148-L3149 | distance lower bound for h~
```

### F5 lem:A.1
```
DEPS: ext:gms19-lem2.2, app:A#gff-def
EDGE: ext:gms19-lem2.2 | source/paper.txt#lem-A.1@L3875-L3876 | Lemma A.1 is [GMS19, Lemma 2.2] verbatim (the paper says it is proven there)
EDGE: app:A#gff-def | source/paper.txt#lem-A.1@L3876-L3881 | the whole-plane and zero-boundary GFF named in the statement
```

### F6 lem:A.2
```
DEPS: ext:ms17-prop2.9, lem:A.2#normalised, app:A#gff-def
EDGE: ext:ms17-prop2.9 | source/paper.txt#lem-A.2@L3886-L3887 | the lemma follows from [MS17, Proposition 2.9]
EDGE: lem:A.2#normalised | source/paper.txt#lem-A.2@L3887-L3893 | passage to the normalised field and to the second density
EDGE: app:A#gff-def | source/paper.txt#lem-A.2@L3887-L3894 | the Dirichlet product (.,.)_nabla and the pairing (h,f)_nabla in (A.3)
```

### F7 lem:A.2#zero-boundary
delete the EDGE line(s) to `ext:ms17-prop2.9`
```
DEPS: app:A#gff-def
EDGE: app:A#gff-def | source/paper.txt#lem-6.5-proof@L3297-L3302 | the zero-boundary GFF on D and the pairing (h,F)_nabla in the RN derivative
NOTE: SOURCE_GAP: S4-G11: the paper invokes 'the zero-boundary GFF analog of Lemma A.2' (L3297, L3372) without stating or citing it; it is in no pinned source (MS17 Prop 2.9 is whole-plane only), so this is a leaf step with no source dependency. Standard Cameron-Martin for the zero-boundary GFF with F in C_c^infty(D) (base: MQ.map_tiltMeasure_cmSigma and restriction MQ.mqLem4_1Gen, S4-G11).
```

### F8 lem:6.3#bm-moment
delete the EDGE line(s) to `ext:ds11-circleavg`
```
DEPS: app:A#circleavg-bm
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.3-proof@L3240-L3241 | t -> h_{e^{-t}}(0) is standard Brownian motion
```

### F9 eq:6.9
```
DEPS: asm:setting, lem:6.3#invariance, app:A#circleavg-def
EDGE: asm:setting | source/paper.txt#lem-6.3-proof@L3233-L3239 | Weyl scaling (Axiom III): D_{h+f} <= e^{xi sup f} D_h with f = -h_{abs(.)}(0)
EDGE: lem:6.3#invariance | source/paper.txt#lem-6.3-proof@L3232-L3233 | reduction to z = 0, r = 1
EDGE: app:A#circleavg-def | source/paper.txt#lem-6.3-proof@L3233-L3239 | f = -h_{abs(.)}(0) is continuous on A_{a,1}(0) (continuous version of the circle average), as Weyl scaling requires
```

### F10 eq:6.36
```
DEPS: asm:setting, eq:6.26, app:A#circleavg-def
EDGE: asm:setting | source/paper.txt#eq-6.36@L3734-L3756 | Weyl scaling (Axiom III): D_h = D_{(h - h_{abs(.-z)}(z)) + h_{abs(.-z)}(z)} <= e^{xi sup f} D_{h - ...} with f = h_{abs(.-z)}(z)
EDGE: eq:6.26 | source/paper.txt#eq-6.36@L3734-L3745 | the annuli A^m_{z,j} and their radii a^m, b^m
EDGE: app:A#circleavg-def | source/paper.txt#eq-6.36@L3745-L3756 | f = h_{abs(.-z)}(z) is continuous on the annulus (continuous version), and sup over r in [a^m,b^m] of e^{xi h_r(z)}
```

### F11 lem:6.5
delete the EDGE line(s) to `eq:6.20` and `eq:6.21`
```
DEPS: lem:6.5#prob-from-as, app:A#gff-def
EDGE: lem:6.5#prob-from-as | source/paper.txt#lem-6.5-proof@L3352-L3371 | from the a.s. bounds (6.20), (6.21) to the probability statement (6.11)
EDGE: app:A#gff-def | source/paper.txt#lem-6.5@L3260-L3262 | the zero-boundary GFF on D in the statement
```

### F12 lem:6.4
delete the EDGE line(s) to `lem:6.4#rn-product`, `lem:6.4#plane-ac` and `lem:6.5`
```
DEPS: lem:6.4#transfer
EDGE: lem:6.4#transfer | source/paper.txt#lem-6.4-proof@L3372-L3378 | the proof of Lemma 6.4: absolute continuity, the product formula and Lemma 6.5 combined, with the transfer repair
```

### F13 prop:4.8#invariance-reduction
```
SOURCE_CONCLUSION: P[E^*_{z,j}] does not depend on z or j for each of the events E^3, E^in, E^out (and for H^out_{z,j}, H^in_{z,j}), because h(eps . + z) - h_eps(z) has the law of h and D_h(eps u + z, eps v + z) = eps^{xi Q} e^{xi h_eps(z)} D_{h~}(u,v)
NOTE: Shared reduction used in the proofs of Lemmas 6.8 (L3436-L3439), 6.9 (L3482-L3485), 6.10 (L3518-L3521) and 6.11 (L3576). Not used for E^dagger: Lemma 6.12 bounds it through Lemma 6.3, whose own scaling is lem:6.3#invariance. S2-G13: mechanical; the D_h transformation law is D_h(eps . + z) = eps^{xi Q} e^{xi h_eps(z)} D_{h~}. Reused intermediate claim (step threshold).
```

### F14 prop:4.8#apply-6.7
```
SOURCE_CONCLUSION: Lemma 6.7 applies to h~ := h(eps_{j-1} . + z) - h_{eps_{j-1}}(z) =_d h with a = 6 eps_j/eps_{j-1} < b = 1/3: {h~_r(0) - h~_{1/3}(0)}_{r in [a,1/3]} is independent of the triple ((h~ - h~_a(0)) restricted to B_a(0), h~ restricted to C minus B_{1/3}(0), h~ - h~_{abs(.)}(0)); the four parts of the field are those of E^3 and E^in (inner), E^out (outer), E^dagger (lateral) and E^circ (middle radial increments), whose measurability statements are (6.22), (6.23), (6.25), (6.29), (6.33)
```

### F15 prop:4.8#E-in
delete the EDGE line(s) to `def:E-zj#cond1`, `def:E-zj#cond9` and `def:E-zj#cond10`
```
DEPS: def:E-zj#cond4, def:E-zj#cond5, def:E-zj#cond8, def:H-zj, def:h-in-out, def:eps-j
EDGE: def:E-zj#cond4 | source/paper.txt#E-in@L3444-L3445 | item a
EDGE: def:E-zj#cond5 | source/paper.txt#E-in@L3444-L3445 | item a, with K = A
EDGE: def:E-zj#cond8 | source/paper.txt#E-in@L3444-L3445 | item a
EDGE: def:H-zj | source/paper.txt#E-in@L3452-L3455 | H^in_{z,j} in item d
EDGE: def:h-in-out | source/paper.txt#E-in@L3448-L3450 | frak h^out_{z,j} in item c
EDGE: def:eps-j | source/paper.txt#E-in@L3446-L3447 | radii eps_j, 6 eps_j and the annulus A_{eps_j,6 eps_j}(z)
```

### F16 prop:4.8#E-out
delete the EDGE line(s) to `def:E-zj#cond1`, `def:E-zj#cond9` and `def:E-zj#cond10`
```
DEPS: def:E-zj#cond7, def:H-zj, def:h-in-out, def:eps-j
EDGE: def:E-zj#cond7 | source/paper.txt#E-out@L3545-L3545 | item a is condition 7
EDGE: def:H-zj | source/paper.txt#E-out@L3552-L3558 | items d, e: H^out_{z,j-1}, H^in_{z,j-1}
EDGE: def:h-in-out | source/paper.txt#E-out@L3549-L3550 | frak h^in_{z,j-1} in item c
EDGE: def:eps-j | source/paper.txt#E-out@L3547-L3554 | radii eps_{j-1}/3, eps_{j-1}/2, eps_{j-1}
```

### F17 lem:6.11#cond-bcde
```
DEPS: prop:4.8#E-out, lem:6.9, lem:A.1, lem:6.8
EDGE: prop:4.8#E-out | source/paper.txt#lem-6.11-proof@L3583-L3589 | the items b, c, d, e whose probabilities are bounded
EDGE: lem:6.9 | source/paper.txt#lem-6.11-proof@L3585-L3589 | H^out_{z,j-1} and H^in_{z,j-1} with high probability; conditional version
EDGE: lem:A.1 | source/paper.txt#lem-6.11-proof@L3585-L3587 | Markov property of the GFF 'applied as in the proof of Lemma 6.10'
EDGE: lem:6.8 | source/paper.txt#lem-6.11-proof@L3583-L3585 | p_0 = p_0(gamma)
```

### F18 prop:4.8#E-dagger
delete the EDGE line(s) to `def:E-zj#cond6`
```
DEPS: eq:6.26, prop:4.8#zeta-choice, asm:setting
EDGE: eq:6.26 | source/paper.txt#E-dagger@L3612-L3626 | the annuli A^m_{z,j} and the index range
EDGE: prop:4.8#zeta-choice | source/paper.txt#E-dagger@L3612-L3614 | zeta in (0, xi(Q - alpha))
EDGE: asm:setting | source/paper.txt#E-dagger@L3620-L3626 | metric of the field h - h_{abs(.-z)}(z) defined through Weyl scaling
```

### F19 prop:4.8#E-circ
delete the EDGE line(s) to `def:E-zj#cond1` and `def:E-zj#cond2`
```
DEPS: def:eps-j, app:A#circleavg-def
EDGE: def:eps-j | source/paper.txt#E-circ@L3657-L3664 | scales eps_j, eps_{j-1}
EDGE: app:A#circleavg-def | source/paper.txt#E-circ@L3657-L3661 | h_r(z) for r in [6 eps_j, eps_{j-1}/3] is the continuous version of the circle average
```

### F20 lem:6.13#gaussian-window
```
DEPS: app:A#circleavg-bm, ext:ds11-circleavg, ext:standard-gaussian-tail, def:eps-j
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.13-proof@L3675-L3678 | standard Brownian motion in log-radius
EDGE: ext:ds11-circleavg | source/paper.txt#lem-6.13-proof@L3675-L3677 | [DS11, Section 3.1]
EDGE: ext:standard-gaussian-tail | source/paper.txt#lem-6.13-proof@L3678-L3680 | explicit Gaussian density estimate
EDGE: def:eps-j | source/paper.txt#lem-6.13-proof@L3678-L3680 | eps_{j-1}/eps_j = j+18 (AUTO-3); the o_j(1) is as j -> infinity
```

### F21 lem:6.13#bridge
```
DEPS: lem:6.13#gaussian-window, app:A#circleavg-bm, def:eps-j
EDGE: lem:6.13#gaussian-window | source/paper.txt#lem-6.13-proof@L3680-L3682 | conditioning on the endpoint event
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.13-proof@L3680-L3684 | Markov property / Brownian bridge decomposition
EDGE: def:eps-j | source/paper.txt#lem-6.13-proof@L3681-L3684 | T_j = log(eps_{j-1}/eps_j) >= log 19: A T_j^{3/4} dominates the bridge fluctuation and the offset abs(alpha) log 3
```

### F22 eq:6.35
```
DEPS: prop:4.8#independence, eq:6.34, lem:6.13, prop:4.8#param-order, def:eps-j
EDGE: prop:4.8#independence | source/paper.txt#eq-6.35@L3696-L3702 | multiplicativity of the probabilities
EDGE: eq:6.34 | source/paper.txt#eq-6.35@L3700-L3702 | constant-order factor
EDGE: lem:6.13 | source/paper.txt#eq-6.35@L3700-L3702 | P[E^circ] lower bound
EDGE: prop:4.8#param-order | source/paper.txt#eq-6.35@L3700-L3702 | choice of A and L
EDGE: def:eps-j | source/paper.txt#eq-6.35@L3703-L3705 | absorbing the constant p_0/2 into (eps_j/eps_{j-1})^{o_j(1)} uses eps_{j-1}/eps_j -> infinity
```

### F23 prop:4.8#param-order
```
SOURCE_QUANTIFIERS: p_0 = p_0(gamma) (Lemma 6.8); then A (large for Lemmas 6.9, 6.10, 6.12, 6.13), as printed; then A~ (condition 2) and A' = A'(A~,alpha,gamma) >= A (S2-P1 repair); then L := L(A') (Lemma 6.11 run with the family F(A'))
SOURCE_CONCLUSION: there are A, L depending only on alpha, gamma such that Lemmas 6.8-6.13 hold simultaneously, with item a of E^out (condition 7) taken for the family F(A') and L = L(A') (printed: L = L(A) chosen after A)
NOTE: Parameter choice (step threshold). SOURCE_GAP: S2-P1, S2-G11: the source says 'for an appropriate choice of A and L (depending only on alpha, gamma)'; the consistent order is p_0(gamma) -> A (Lemmas 6.9, 6.10, 6.12, 6.13) -> A~ -> A'(A~,alpha,gamma) -> L := L(A') (Lemma 6.11), and conditions 7 (scale j) and 8 (scale j-1) use the same A'. The printed order 'A then L(A)' makes the inclusion into E_{z,j}(A',L) false for condition 7. This node feeds prop:4.8#param-AKL (slice C).
```

### F24 prop:4.8#incl-cond6
```
SOURCE_HYPOTHESES: E~_{z,j}(A,L) occurs; j in N (j >= 2 with the AUTO-4 factor; for j = 1 the constant is K)
SOURCE_CONCLUSION: sup_{u,v in A_{eps_j,eps_{j-1}/3}(z)} D_h(u,v;A_{eps_j,eps_{j-1}/3}(z)) <= A' exp(xi A' (log(eps_{j-1}/eps_j))^{3/4}) eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)} for j >= 2; for j = 1 the same sum gives the bound with the constant A'' exp(xi A~ (log(eps_0/eps_1))^{3/4}) (log(eps_0/eps_1) = log 19), to be compared with K
NOTE: SOURCE_GAP: S2-F2 / AUTO-4: as printed the source concludes condition 6 with a j-independent constant A' (L3781-L3784), which does not follow from E~; the conclusion yields only the weakened condition 6 with the factor exp(xi A' T_j^{3/4}) (repair R-a, S2-Q3). SOURCE_GAP: S2-P9: condition 6 at j = 1 (constant K) is not established by the printed text or by R-a as recorded: the sum (6.37) gives a constant A'' exp(xi A~ T_1^{3/4}) there; the statement of Prop 4.8 needs it to be <= K = A (reduce-K takes K = A), so the final A' must be chosen with A' >= A'' exp(xi A~ (log 19)^{3/4}) (A'' depends only on A~, alpha, gamma, not on A'), which the audit does not spell out; record this as the j = 1 clause of the A' choice. Downstream: Lemma 4.15 and Section 5 absorb exp(xi A T_j^{3/4}) = eps_j^{o_j(1)}.
```

### F25 prop:4.8#E-z0
```
DEPS: def:E-z0, app:A#circleavg-variance, lem:6.9, lem:A.1
EDGE: def:E-z0 | source/paper.txt#E-z0@L3786-L3790 | the scale-0 event
EDGE: app:A#circleavg-variance | source/paper.txt#E-z0@L3786-L3788 | condition 1: h_{eps_0}(z), z in D, has variance bounded by a universal constant
EDGE: lem:6.9 | source/paper.txt#E-z0@L3788-L3790 | condition 10 (H^in_{z,0}) with high probability: 'by Lemma 6.9 we trivially obtain'
EDGE: lem:A.1 | source/paper.txt#E-z0@L3788-L3790 | Markov property of the normalised field for the conditional statements in conditions 7, 9, 10 (V = B_{eps_0}(z) disjoint from dD, S2-P6)
NOTE: SOURCE_GAP: S2-P6: conditions 7, 9, 10 of E_{z,0} involve h - h_{eps_0}(z) and condition 10 conditions on h restricted to dB_{eps_0}(z) (not modulo constants); the Markov property of the normalised field (Lemma A.1) is the 'independent zero-boundary part' version only for V disjoint from the unit circle, i.e. B_{eps_0}(z) disjoint from dD, abs(z) < 2/3; the printed argument also uses a union bound (no independence between h_{eps_0}(z) and the rest). Repair: restrict the last sentence of Prop 4.8 to z in B_{1/3}(0). SOURCE_GAP: the source gives no argument for conditions 7 and 9 of E_{z,0} (sup of the harmonic function frak h_{z,0} on B_{eps_0/2}(z) and of frak h^out_{z,0} on A_{eps_0/3,eps_0/2}(z), each bounded by A with probability bounded below uniformly in z); Lemma 6.9 treats only H events, and 'trivially' is all that is said; the bound is a.s.-finiteness of these random variables plus uniformity in z in B_{1/3}(0).
```

### F26 new app:A#gff-def
```
NODE: app:A#gff-def
KIND: definition
TITLE: The zero-boundary and whole-plane Gaussian free field: Hilbert space H(U), Dirichlet product (A.1), formal sum (A.2)
STATEMENT_SOURCE: source/paper.txt#app-A-gff@L3797-L3833
PROOF_SOURCE: -
CONTRACT_ID: S4.app.A#gff-def
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U subset C open with harmonically non-trivial boundary (or U = C)
SOURCE_QUANTIFIERS: U
SOURCE_CONCLUSION: H(U) is the Hilbert space completion of C_c^infty(U) (for U = C: of the functions in C_c^infty(C) with zero Lebesgue integral) for the Dirichlet inner product (phi,psi)_nabla = (2 pi)^{-1} int_U grad phi . grad psi (A.1); the zero-boundary GFF on U is h = sum_j X_j phi_j (A.2) with X_j i.i.d. standard Gaussians and (phi_j) an orthonormal basis of H(U), so (h,phi)_nabla is centred Gaussian with covariance (phi,psi)_nabla; the whole-plane GFF is defined modulo an additive constant and is normalised by h_1(0) = 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node for the Appendix A objects used by lem:A.1, lem:A.2, lem:A.2#zero-boundary and lem:6.5 (the zero-boundary GFF on D, the pairing (h,F)_nabla, the Dirichlet norm). The normalised whole-plane field is also covered by asm:setting (base IsNormalizedWPGFF); the zero-boundary field is not (base: IsZeroBoundaryGFF per S4 section 8). S4-06: the circle averages of the whole-plane field are not (h, f_{z,r})_nabla as printed (see app:A#circleavg-def). The definition of the pairing (h,phi) := -2 pi (h, Delta^{-1} phi)_nabla (L3822-L3830) is part of this node.
```

### F27 inv:L3859:restrictions
```
DISPOSITION: NODE lem:A.1, lem:6.7#determination
REASON: definition of the restriction h|_V and the closed-set sigma-algebra convention sigma(h|_K) = intersection over eps of sigma(h|_{B_eps(K)}); used by the statements of Lemma A.1 ('determined by h|_{C minus V}') and Lemma 6.7 and in (6.22)-(6.25); the closed-set form is the content of S4-09 (recorded in the nodes' NOTEs)
```

### F28 inv:L3797:gff-definition
```
DISPOSITION: NODE app:A#gff-def, asm:setting
REASON: definition of the zero-boundary and whole-plane GFF, Hilbert spaces H(U), H(C): app:A#gff-def carries the definition; asm:setting covers only the normalised whole-plane field (base IsNormalizedWPGFF)
```

### F29 inv:eq:A.1
```
DISPOSITION: NODE app:A#gff-def
REASON: Dirichlet inner product (A.1), part of the definition of H(U) and of the GFF
```

### F30 inv:eq:A.2
```
DISPOSITION: NODE app:A#gff-def
REASON: formal sum (A.2) defining the zero-boundary GFF
```

### F31 inv:cite:L3834:MS17
```
DISPOSITION: NODE app:A#gff-def, asm:setting
REASON: [MS17, Section 2.2] definition of the whole-plane GFF modulo constants: part of the GFF definition node; the normalised field is the field of asm:setting
```
