# Proof-source coverage manifest — The dimension of the boundary of a Liouville quantum gravity metric ball

CORPUS: source/paper.txt sha256:9c4c30d2dedd2f849ee449e7d19159265b8c940ace2ed89ff45921d5effd3490; formulas source/arxiv-src/lqg-ball-bdy-final.tex sha256:9607871ee7434f60325ea75d43e90c829138c53310d1df4ab3a41e0a1ba39f75; cited inputs in source/secondary (hashes in source/SHA256SUMS); repair records for SOURCE_GAP and adopted re-route steps review/source-audit/S1.md, S2.md, S3.md, S4.md (hashes in graph/EXTRACTION_SPEC.md §2)

Every theorem-like source unit, definition, reused display, citation, and candidate substantive proof paragraph receives exactly one disposition.

## Inventory

ITEM: inv:heading:L169
KIND: heading
SOURCE: source/paper.txt#heading-L169@L169-L169
DISPOSITION: EXCLUDED
REASON: section heading (1.2); no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.3
KIND: display
SOURCE: source/paper.txt#eq-1.3@L172-L172
DISPOSITION: NODE asm:setting
REASON: definition of ξ = γ/d_γ and Q = 2/γ + γ/2; parameters of the standing setting (spec §4), with d_γ the base dGamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.4
KIND: display
SOURCE: source/paper.txt#eq-1.4@L180-L180
DISPOSITION: EXCLUDED
REASON: standard definition of Hausdorff content and dimension; realised by Mathlib dimH and the KPZ dimQ (S1-02), no independent obligation and no graph node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L186:MP10
KIND: citation
SOURCE: source/paper.txt#cite-L186-MP10@L186-L186
DISPOSITION: EXCLUDED
REASON: citation used only for attribution (background on Hausdorff dimension)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.5
KIND: display
SOURCE: source/paper.txt#eq-1.5@L199-L199
DISPOSITION: NODE def:esssupP, aux:esssup-of-bounds
REASON: the ess sup definition is the frozen definition anchor; the step aux:esssup-of-bounds extracts the equality from the two bounds
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.1
KIND: theorem
SOURCE: source/paper.txt#theorem-1.1@L203-L203
DISPOSITION: NODE thm:1.1.euclid, thm:1.1.euclid.ae-le, thm:1.1.euclid.lower, thm:1.1.quantum, thm:1.1.quantum.ae-le, thm:1.1.quantum.lower, thm:1.1.sqrt83, aux:esssup-of-bounds
REASON: Thm 1.1 splits into the ess sup roots and their ae-le and lower companions (R2); the sqrt(8/3) values are an R3 root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.6
KIND: display
SOURCE: source/paper.txt#eq-1.6@L205-L205
DISPOSITION: NODE thm:1.1.euclid, thm:1.1.euclid.ae-le, thm:1.1.euclid.lower, thm:1.1.quantum, thm:1.1.quantum.ae-le, thm:1.1.quantum.lower
REASON: the displayed ess sup equalities of Thm 1.1 are the Euclidean and quantum roots and their companions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:1
KIND: heading
SOURCE: source/paper.txt#figure-1@L268-L268
DISPOSITION: EXCLUDED
REASON: Figure 1 and caption (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L271:DG18
KIND: citation
SOURCE: source/paper.txt#cite-L271-DG18@L271-L271
DISPOSITION: EXCLUDED
REASON: Figure 1 caption citation (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L286:DG18
KIND: citation
SOURCE: source/paper.txt#cite-L286-DG18@L286-L286
DISPOSITION: EXCLUDED
REASON: numerical bounds (1.7)/(1.8) from known d_gamma estimates (exposition; not a root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.7
KIND: display
SOURCE: source/paper.txt#eq-1.7@L288-L288
DISPOSITION: EXCLUDED
REASON: numerical bound from known d_gamma estimates (exposition; not a root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.8
KIND: display
SOURCE: source/paper.txt#eq-1.8@L292-L292
DISPOSITION: EXCLUDED
REASON: numerical bound from known d_gamma estimates (exposition; not a root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L295:GP19b
KIND: citation
SOURCE: source/paper.txt#cite-L295-GP19b@L295-L295
DISPOSITION: EXCLUDED
REASON: attribution in the remark that Euclidean and quantum dimensions of ∂B_s are not KPZ-related (exposition; feeds no root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L297
KIND: heading
SOURCE: source/paper.txt#heading-L297@L297-L297
DISPOSITION: EXCLUDED
REASON: section heading (1.3); no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L299:HMP10
KIND: citation
SOURCE: source/paper.txt#cite-L299-HMP10@L299-L299
DISPOSITION: EXCLUDED
REASON: citation used only for attribution (origin of the definition of thick points)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.9
KIND: display
SOURCE: source/paper.txt#eq-1.9@L305-L305
DISPOSITION: NODE aux:thickpts-version
REASON: definition of T^α needs a version of the circle average (S1-05, AUTO-2); the thick point set itself is the reused KPZ thickPts, the step records version independence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.10
KIND: display
SOURCE: source/paper.txt#eq-1.10@L318-L318
DISPOSITION: NODE def:metricThickPts, def:supDistBall
REASON: the metric thick points and the ball diameter in (1.10) are the two frozen definition anchors
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.2
KIND: theorem
SOURCE: source/paper.txt#theorem-1.2@L327-L327
DISPOSITION: NODE thm:1.2.euclid.metric, thm:1.2.euclid.metric.ae-le, thm:1.2.euclid.metric.lower, thm:1.2.euclid.both, thm:1.2.euclid.both.ae-le, thm:1.2.euclid.both.lower, thm:1.2.quantum.metric, thm:1.2.quantum.metric.ae-le, thm:1.2.quantum.metric.lower, thm:1.2.quantum.both, thm:1.2.quantum.both.ae-le, thm:1.2.quantum.both.lower, thm:1.2.empty, aux:thick-mono, aux:thickpts-version, aux:esssup-of-bounds
REASON: Thm 1.2 splits into esssup roots, ae-le and lower companions for the four (dimension, variant) combinations, plus the emptiness root; variants related by aux:thick-mono, T^α version by aux:thickpts-version
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.11
KIND: display
SOURCE: source/paper.txt#eq-1.11@L335-L335
DISPOSITION: NODE thm:1.2.euclid.metric, thm:1.2.euclid.metric.ae-le, thm:1.2.euclid.metric.lower, thm:1.2.euclid.both, thm:1.2.euclid.both.ae-le, thm:1.2.euclid.both.lower, thm:1.2.quantum.metric, thm:1.2.quantum.metric.ae-le, thm:1.2.quantum.metric.lower, thm:1.2.quantum.both, thm:1.2.quantum.both.ae-le, thm:1.2.quantum.both.lower
REASON: the displayed equalities (1.11) are the eight ess sup roots and their companions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L356:GP19b
KIND: citation
SOURCE: source/paper.txt#cite-L356-GP19b@L356-L356
DISPOSITION: EXCLUDED
REASON: remark (1.12) on dim^gamma of metric thick points and expectations (exposition; not proved here)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.12
KIND: display
SOURCE: source/paper.txt#eq-1.12@L359-L359
DISPOSITION: EXCLUDED
REASON: remark (1.12) on dim^gamma of metric thick points and expectations (exposition; not proved here)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L369
KIND: heading
SOURCE: source/paper.txt#heading-L369@L369-L369
DISPOSITION: EXCLUDED
REASON: section heading (1.4); no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.3
KIND: definition
SOURCE: source/paper.txt#definition-1.3@L374-L374
DISPOSITION: NODE asm:setting
REASON: definition of length, length space, internal metric and continuous metric; covered by the standing setting (spec §4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.13
KIND: display
SOURCE: source/paper.txt#eq-1.13@L386-L386
DISPOSITION: NODE asm:setting
REASON: internal metric; covered by the standing setting (spec §4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.4
KIND: definition
SOURCE: source/paper.txt#definition-1.4@L395-L395
DISPOSITION: NODE asm:setting
REASON: definition of the γ-LQG metric (Axioms I-IV); covered by the standing setting (spec §4), base IsStrongLQGMetric
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.14
KIND: display
SOURCE: source/paper.txt#eq-1.14@L410-L410
DISPOSITION: NODE asm:setting
REASON: Weyl scaling formula of Axiom III; part of the LQG metric definition (standing setting)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.15
KIND: display
SOURCE: source/paper.txt#eq-1.15@L420-L420
DISPOSITION: NODE asm:setting
REASON: conformal coordinate change of Axiom IV; part of the LQG metric definition (standing setting)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L422:DDDF19
KIND: citation
SOURCE: source/paper.txt#cite-L422-DDDF19@L422-L422
DISPOSITION: NODE ext:kpz-thm1.3
REASON: list of the papers proving Thm 1.5; the combined result is the single external leaf (sealed KPZ anchor)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.5
KIND: theorem
SOURCE: source/paper.txt#theorem-1.5@L423-L423
DISPOSITION: NODE thm:1.5, ext:kpz-thm1.3
REASON: re-export of the existence and uniqueness result; its proof is the cited external result
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L427:DDDF19
KIND: citation
SOURCE: source/paper.txt#cite-L427-DDDF19@L427-L427
DISPOSITION: NODE ext:kpz-thm1.3
REASON: tightness input of the cited proof of Thm 1.5; subsumed by the external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L427:GM19c
KIND: citation
SOURCE: source/paper.txt#cite-L427-GM19c@L427-L427
DISPOSITION: NODE ext:kpz-thm1.3
REASON: [GM19c, Thm 1.2] is the whole-plane existence and uniqueness result that is the content of the external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L428:GM19d
KIND: citation
SOURCE: source/paper.txt#cite-L428-GM19d@L428-L428
DISPOSITION: NODE ext:kpz-thm1.3
REASON: supporting inputs of [GM19c, Thm 1.2]; subsumed by the external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L431:GM19c
KIND: citation
SOURCE: source/paper.txt#cite-L431-GM19c@L431-L431
DISPOSITION: EXCLUDED
REASON: [GM19c, Remark 1.5] extends D_h to other domains U; every root is stated for U = C (S1-13), so it feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L433:GM19b
KIND: citation
SOURCE: source/paper.txt#cite-L433-GM19b@L433-L433
DISPOSITION: EXCLUDED
REASON: [GM19b, Thm 1.1] gives Axiom IV for non-affine conformal maps; roots only use U = C where φ is affine (S1-13), so it feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L441
KIND: heading
SOURCE: source/paper.txt#heading-L441@L441-L441
DISPOSITION: EXCLUDED
REASON: Section 1.5 outline (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L454
KIND: heading
SOURCE: source/paper.txt#heading-L454@L454-L454
DISPOSITION: EXCLUDED
REASON: Section 1.6 basic notation (notation is tracked in CONVENTIONS)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.16
KIND: display
SOURCE: source/paper.txt#eq-1.16@L470-L470
DISPOSITION: EXCLUDED
REASON: Section 1.6 basic notation (notation is tracked in CONVENTIONS)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L187:setting-normalization
KIND: proof-region
SOURCE: source/paper.txt#setting-normalization@L187-L190
DISPOSITION: NODE asm:setting
REASON: restriction to U = C and the whole-plane GFF h with unit-circle average 0; the remark that other cases follow by absolute continuity is exposition and unused
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L190:dimension-definitions
KIND: definition
SOURCE: source/paper.txt#dimension-definitions@L190-L194
DISPOSITION: EXCLUDED
REASON: definitions of dim⁰_H and dim^γ_H (Euclidean and quantum Hausdorff dimension), realised by Mathlib dimH and KPZ dimQ (S1-02); no independent obligation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L195:ball
KIND: definition
SOURCE: source/paper.txt#ball-bdy@L195-L196
DISPOSITION: NODE def:ballBdy
REASON: definition of B_s and its boundary ∂B_s (the remark that ∂B_s is typically disconnected is exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L207:esssup-remark
KIND: proof-region
SOURCE: source/paper.txt#thm1.1-esssup-remark@L207-L217
DISPOSITION: EXCLUDED
REASON: exposition on why only ess sup is computed (Frostman lower bound, missing zero-one law); consumed as the justification of aux:esssup-of-bounds but states no claim used by a proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L282:sqrt83
KIND: claim
SOURCE: source/paper.txt#sqrt83@L282-L283
DISPOSITION: NODE thm:1.1.sqrt83, thm:1.1.sqrt83#arith
REASON: special case γ = √(8/3): ξ = 1/√6, Q = 5/√6 and the ess sups are 5/4 and 3; modelled as the R3 root and its arithmetic step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L294:kpz-remark
KIND: proof-region
SOURCE: source/paper.txt#kpz-remark@L294-L295
DISPOSITION: EXCLUDED
REASON: remark that Thm 1.1 dimensions are not related by the KPZ formula (exposition; feeds no root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L338:thm1.2-empty-clause
KIND: theorem
SOURCE: source/paper.txt#thm1.2-empty@L338-L340
DISPOSITION: NODE thm:1.2.empty
REASON: the last sentence of Thm 1.2 (emptiness for α outside the closed interval) is the emptiness root; its proof assembly is owned by slice B
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L342:interval-remark
KIND: proof-region
SOURCE: source/paper.txt#interval-remark@L342-L346
DISPOSITION: EXCLUDED
REASON: remark that the open interval is exactly where the right sides of (1.11) are positive; not used by any proof and not a root (S1-08 advises not formalising it)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L347:maximizers
KIND: claim
SOURCE: source/paper.txt#maximizers@L347-L354
DISPOSITION: NODE aux:xi-mem-interval
REASON: the formula is maximised at α = ξ (Euclidean) and α = γ (quantum), recovering Thm 1.1; the membership of ξ and γ in the open interval is the root aux:xi-mem-interval (S1-10b); the value identity at α = γ belongs to slice D's lower-bound assembly
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L361:expect-T-version
KIND: proof-region
SOURCE: source/paper.txt#expect-T-version@L361-L363
DISPOSITION: EXCLUDED
REASON: analogous statements with T^α ∩ T̂^α and the expectation that Thm 1.2 holds for T^α alone (exposition; not proved here)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L435:multiplicative-constant
KIND: proof-region
SOURCE: source/paper.txt#multiplicative-constant@L435-L439
DISPOSITION: EXCLUDED
REASON: normalization convention for the multiplicative constant of D_h (exposition; every root quantifies over all strong LQG metrics D)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L321:thick-heuristic
KIND: proof-region
SOURCE: source/paper.txt#thick-heuristic@L321-L324
DISPOSITION: EXCLUDED
REASON: heuristic comparison of T^α and T̂^α (heavy tail, sets differ, similar properties expected); exposition feeding no root (spec section 7 lists L321-L324)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-A/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:heading:L477
KIND: heading
SOURCE: source/paper.txt#sec-2@L477-L481
DISPOSITION: EXCLUDED
REASON: section heading and one-paragraph introduction (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L482
KIND: heading
SOURCE: source/paper.txt#sec-2.1@L482-L485
DISPOSITION: EXCLUDED
REASON: subsection heading and introductory sentences (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.1
KIND: display
SOURCE: source/paper.txt#eq-2.1@L486-L494
DISPOSITION: NODE eq:2.1
REASON: definition of the one-point event
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.1
KIND: lemma
SOURCE: source/paper.txt#lem-2.1@L496-L498
DISPOSITION: NODE lem:2.1
REASON: statement; S1-12 repair recorded
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L500
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-2.1@L500-L508
DISPOSITION: NODE lem:2.1, lem:2.1#bdy-point, lem:2.1#triangle
REASON: proof split into the boundary-distance fact and the triangle estimate
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:2.2
KIND: proposition
SOURCE: source/paper.txt#prop-2.2@L510-L517
DISPOSITION: NODE prop:2.2
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.2
KIND: display
SOURCE: source/paper.txt#eq-2.2@L513-L513
DISPOSITION: NODE prop:2.2
REASON: conclusion display of Prop 2.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.3
KIND: lemma
SOURCE: source/paper.txt#lem-2.3@L544-L556
DISPOSITION: NODE lem:2.3
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.3
KIND: display
SOURCE: source/paper.txt#eq-2.3@L548-L548
DISPOSITION: NODE lem:2.3, lem:2.3#chebyshev
REASON: upper-tail conclusion; proved by the Chebyshev step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.4
KIND: display
SOURCE: source/paper.txt#eq-2.4@L555-L555
DISPOSITION: NODE lem:2.3, lem:2.3#lower-tail
REASON: lower-tail conclusion; proved by the negative-moment step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L558
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-2.3@L558-L612
DISPOSITION: NODE lem:2.3#diam-moment, lem:2.3#independence, lem:2.3#moment-2.6, lem:2.3#moment-holder, lem:2.3#chebyshev, lem:2.3#lower-tail
REASON: proof split by independent obligations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.5
KIND: display
SOURCE: source/paper.txt#eq-2.5@L562-L563
DISPOSITION: NODE lem:2.3#diam-moment
REASON: application of [DFG+19, Prop 3.9]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.7
KIND: display
SOURCE: source/paper.txt#eq-2.7@L595-L595
DISPOSITION: NODE lem:2.3#moment-holder
REASON: Holder step output
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.8
KIND: display
SOURCE: source/paper.txt#eq-2.8@L603-L603
DISPOSITION: NODE lem:2.3#chebyshev
REASON: Chebyshev output
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.4
KIND: lemma
SOURCE: source/paper.txt#lem-2.4@L628-L636
DISPOSITION: NODE lem:2.4
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.9
KIND: display
SOURCE: source/paper.txt#eq-2.9@L632-L632
DISPOSITION: NODE lem:2.4
REASON: conclusion display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:figure:2
KIND: display
SOURCE: source/paper.txt#fig-2@L647-L650
DISPOSITION: EXCLUDED
REASON: Figure 2 illustrates the proof of Lemma 2.5; the argument is in the text and is fully modelled by the route nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.5
KIND: lemma
SOURCE: source/paper.txt#lem-2.5@L655-L663
DISPOSITION: NODE lem:2.5, lem:2.5#route-nearmin, lem:2.5#route-paper
REASON: statement and both routes (AUTO-5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.10
KIND: display
SOURCE: source/paper.txt#eq-2.10@L661-L661
DISPOSITION: NODE lem:2.5, lem:2.5#limit-derivative
REASON: conclusion display; derived in the limit step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L665
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-2.5@L665-L693
DISPOSITION: NODE lem:2.5#route-paper, lem:2.5#weyl-monotone, lem:2.5#paper-geodesic, lem:2.5#paper-first-last, lem:2.5#paper-length-comparison, lem:2.5#paper-quotient, lem:2.5#limit-derivative, lem:2.5#route-nearmin, lem:2.5#nearmin-weighted-length, lem:2.5#nearmin-split, lem:2.5#nearmin-quotient
REASON: the source's geodesic proof (route-paper) and the adopted weighted-length route (route-nearmin) with common steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.11
KIND: display
SOURCE: source/paper.txt#eq-2.11@L676-L676
DISPOSITION: NODE lem:2.5#paper-first-last, lem:2.5#nearmin-split
REASON: lower bound for sigma-tau (geodesic) / for the weighted length of the annulus piece (nearmin)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.12
KIND: display
SOURCE: source/paper.txt#eq-2.12@L685-L685
DISPOSITION: NODE lem:2.5#paper-quotient, lem:2.5#nearmin-quotient
REASON: chain of inequalities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.13
KIND: display
SOURCE: source/paper.txt#eq-2.13@L691-L691
DISPOSITION: NODE lem:2.5#paper-quotient, lem:2.5#nearmin-quotient, lem:2.5#limit-derivative
REASON: difference-quotient bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L695
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-2.4@L695-L711
DISPOSITION: NODE lem:2.4#derivative-bound, lem:2.4#inverse-bound, lem:2.4#conditional-prob
REASON: proof of Lemma 2.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.14
KIND: display
SOURCE: source/paper.txt#eq-2.14@L708-L708
DISPOSITION: NODE lem:2.4#conditional-prob
REASON: conditional-probability identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.6
KIND: lemma
SOURCE: source/paper.txt#lem-2.6@L715-L721
DISPOSITION: NODE lem:2.6
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.15
KIND: display
SOURCE: source/paper.txt#eq-2.15@L720-L720
DISPOSITION: NODE lem:2.6
REASON: conclusion display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L722
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-2.6@L722-L762
DISPOSITION: NODE lem:2.6#G-bound, lem:2.6#conditional-density, lem:2.6#holder-q
REASON: proof of Lemma 2.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.16
KIND: display
SOURCE: source/paper.txt#eq-2.16@L737-L737
DISPOSITION: NODE lem:2.6#G-bound
REASON: bound on P[G]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.17
KIND: display
SOURCE: source/paper.txt#eq-2.17@L741-L741
DISPOSITION: NODE lem:2.6#conditional-density
REASON: conditional bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.18
KIND: display
SOURCE: source/paper.txt#eq-2.18@L750-L750
DISPOSITION: NODE lem:2.6#conditional-density
REASON: unconditional bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.19
KIND: display
SOURCE: source/paper.txt#eq-2.19@L760-L760
DISPOSITION: NODE lem:2.6#holder-q
REASON: Holder bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L764
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-2.2@L764-L795
DISPOSITION: NODE prop:2.2, prop:2.2#rn-density, prop:2.2#rn-holder, prop:2.2#jensen
REASON: proof of Prop 2.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.20
KIND: display
SOURCE: source/paper.txt#eq-2.20@L769-L769
DISPOSITION: NODE prop:2.2#rn-density
REASON: RN derivative
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.21
KIND: display
SOURCE: source/paper.txt#eq-2.21@L786-L786
DISPOSITION: NODE prop:2.2#rn-holder
REASON: Holder with exact moment
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.22
KIND: display
SOURCE: source/paper.txt#eq-2.22@L792-L792
DISPOSITION: NODE prop:2.2#jensen
REASON: Jensen bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L796
KIND: heading
SOURCE: source/paper.txt#sec-2.2@L796-L796
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.23
KIND: display
SOURCE: source/paper.txt#eq-2.23@L797-L800
DISPOSITION: NODE eq:2.23
REASON: Holder event, AUTO-6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:2.7
KIND: proposition
SOURCE: source/paper.txt#prop-2.7@L804-L816
DISPOSITION: NODE prop:2.7
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.24
KIND: display
SOURCE: source/paper.txt#eq-2.24@L808-L808
DISPOSITION: NODE prop:2.7, prop:2.7#bound-2.24
REASON: first conclusion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.25
KIND: display
SOURCE: source/paper.txt#eq-2.25@L814-L814
DISPOSITION: NODE prop:2.7, prop:2.7#bound-2.25
REASON: second conclusion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L819
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-2.7@L819-L851
DISPOSITION: NODE prop:2.7#discretize, prop:2.7#exponent-min, prop:2.7#bound-2.24, prop:2.7#bound-2.25
REASON: proof of Prop 2.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.26
KIND: display
SOURCE: source/paper.txt#eq-2.26@L831-L831
DISPOSITION: NODE prop:2.7#bound-2.24
REASON: union bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.27
KIND: display
SOURCE: source/paper.txt#eq-2.27@L846-L846
DISPOSITION: NODE prop:2.7#bound-2.25
REASON: moment union bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L853
KIND: proof-region
SOURCE: source/paper.txt#proof-thm-1.1-upper@L853-L860
DISPOSITION: NODE thm:1.1#proof-upper-reduce
REASON: opening of the proof of Thm 1.1 upper bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.28
KIND: display
SOURCE: source/paper.txt#eq-2.28@L857-L857
DISPOSITION: NODE thm:1.1#proof-upper-reduce, thm:1.1#proof-upper-euclid, thm:1.1#proof-upper-quantum
REASON: reduced statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L861
KIND: proof-region
SOURCE: source/paper.txt#proof-thm-1.1-upper@L861-L880
DISPOSITION: NODE thm:1.1#proof-upper-euclid, thm:1.1#proof-upper-cover-Z, thm:1.1#proof-upper-subsequence, thm:1.1#proof-upper-euclid-count, thm:1.1#proof-upper-euclid-markov, thm:1.1#proof-upper-euclid-dim
REASON: Euclidean part
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.29
KIND: display
SOURCE: source/paper.txt#eq-2.29@L866-L866
DISPOSITION: NODE thm:1.1#proof-upper-euclid-count
REASON: expected count
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L885
KIND: proof-region
SOURCE: source/paper.txt#proof-thm-1.1-upper@L885-L908
DISPOSITION: NODE thm:1.1#proof-upper-quantum, thm:1.1#proof-upper-quantum-sum, thm:1.1#proof-upper-quantum-p-choice, thm:1.1#proof-upper-quantum-markov, thm:1.1#proof-upper-quantum-dim
REASON: quantum part
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:lemma:2.8
KIND: lemma
SOURCE: source/paper.txt#lem-2.8@L912-L917
DISPOSITION: NODE lem:2.8
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.31
KIND: display
SOURCE: source/paper.txt#eq-2.31@L916-L916
DISPOSITION: NODE lem:2.8
REASON: conclusion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L918
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-2.8@L918-L946
DISPOSITION: NODE lem:2.8#X-alpha-delta, lem:2.8#recentre, lem:2.8#cover-estimate, lem:2.8#limit
REASON: proof of Lemma 2.8 (S1-30 repair); the re-centring of covers is its own step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.32
KIND: display
SOURCE: source/paper.txt#eq-2.32@L922-L922
DISPOSITION: NODE lem:2.8#X-alpha-delta
REASON: definition of X^alpha(delta)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.33
KIND: display
SOURCE: source/paper.txt#eq-2.33@L930-L930
DISPOSITION: NODE lem:2.8#limit
REASON: reduced statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.34
KIND: display
SOURCE: source/paper.txt#eq-2.34@L942-L942
DISPOSITION: NODE lem:2.8#cover-estimate
REASON: covering estimate
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L949
KIND: proof-region
SOURCE: source/paper.txt#proof-thm-1.2-upper@L949-L1017
DISPOSITION: NODE thm:1.2#proof-upper-reduce, thm:1.2#proof-upper-step2, thm:1.2#proof-upper-step3-count, thm:1.2#proof-upper-euclid, thm:1.2#proof-upper-euclid-total, thm:1.2#proof-upper-quantum, thm:1.2#interval-in-range, thm:1.2.empty#proof, thm:1.2.empty#positive-exponent, thm:1.2.empty#no-points, thm:1.2.empty#large-alpha
REASON: Thm 1.2 upper-bound proof including the emptiness clause
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.35
KIND: display
SOURCE: source/paper.txt#eq-2.35@L955-L955
DISPOSITION: NODE thm:1.2#proof-upper-euclid-total
REASON: target bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.36
KIND: display
SOURCE: source/paper.txt#eq-2.36@L964-L964
DISPOSITION: NODE thm:1.2#proof-upper-reduce
REASON: definition of T-hat^alpha(delta)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.37
KIND: display
SOURCE: source/paper.txt#eq-2.37@L972-L972
DISPOSITION: NODE thm:1.2#proof-upper-reduce, thm:1.2#proof-upper-euclid
REASON: reduced bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.38
KIND: display
SOURCE: source/paper.txt#eq-2.38@L982-L982
DISPOSITION: NODE thm:1.2#proof-upper-step2
REASON: sup bounds at w
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.39
KIND: display
SOURCE: source/paper.txt#eq-2.39@L987-L987
DISPOSITION: NODE thm:1.2#proof-upper-step2
REASON: sup band at 2eps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.40
KIND: display
SOURCE: source/paper.txt#eq-2.40@L1005-L1005
DISPOSITION: NODE thm:1.2#proof-upper-step3-count
REASON: expected count
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:heading:L1018
KIND: heading
SOURCE: source/paper.txt#sec-2.3@L1018-L1026
DISPOSITION: EXCLUDED
REASON: subsection heading and introductory paragraph (the theorem is not used elsewhere; exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:theorem:2.9
KIND: theorem
SOURCE: source/paper.txt#thm-2.9@L1027-L1070
DISPOSITION: NODE thm:2.9.alpha, thm:2.9.full, def:genBdySet, aux:thm2.9-nonvacuity
REASON: statement split by R6/R7 into two roots plus the definition anchor and the non-vacuity root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.41
KIND: display
SOURCE: source/paper.txt#eq-2.41@L1036-L1036
DISPOSITION: NODE thm:2.9.alpha, thm:2.9.full, aux:thm2.9-nonvacuity#h1-from-lem2.3
REASON: hypothesis (1) (carried in SOURCE_HYPOTHESES; non-vacuity step)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.42
KIND: display
SOURCE: source/paper.txt#eq-2.42@L1048-L1048
DISPOSITION: NODE def:genBdySet
REASON: definition of Y_s
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.43
KIND: display
SOURCE: source/paper.txt#eq-2.43@L1058-L1058
DISPOSITION: NODE thm:2.9.alpha
REASON: first conclusion (R6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.44
KIND: display
SOURCE: source/paper.txt#eq-2.44@L1070-L1070
DISPOSITION: NODE thm:2.9.full
REASON: second conclusion (R7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proposition:2.10
KIND: proposition
SOURCE: source/paper.txt#prop-2.10@L1080-L1088
DISPOSITION: NODE prop:2.10
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:eq:2.45
KIND: display
SOURCE: source/paper.txt#eq-2.45@L1084-L1084
DISPOSITION: NODE prop:2.10
REASON: conclusion display
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:proof:L1089
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1095
DISPOSITION: NODE prop:2.10#short-range, prop:2.10#F-invariance, prop:2.10#long-range, prop:2.10#rn-transfer
REASON: proof of Prop 2.10 ('exactly the same argument'); the transfer of the h+X phi bound to h is its own step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L522:proof-idea
KIND: proof-region
SOURCE: source/paper.txt#idea-prop-2.2@L522-L540
DISPOSITION: EXCLUDED
REASON: heuristic explanation of the proof of Prop 2.2 (exposition); content proved in Lemmas 2.3-2.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L583:eq-2.6
KIND: display
SOURCE: source/paper.txt#eq-2.6@L583-L583
DISPOSITION: NODE lem:2.3#moment-2.6
REASON: display (2.6) has no inventory entry of its own
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L620:bump-choice
KIND: proof-region
SOURCE: source/paper.txt#def-bump-phi@L619-L627
DISPOSITION: NODE def:bump-phi
REASON: choice of O, phi, X (S1-19 repair)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L801:holder-prob-one
KIND: claim
SOURCE: source/paper.txt#eq-2.23-prob@L801-L801
DISPOSITION: NODE eq:2.23#prob-one
REASON: P[H^eps] -> 1 by [DFG+19, Thm 1.7]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L888:eq-2.30
KIND: display
SOURCE: source/paper.txt#eq-2.30@L888-L888
DISPOSITION: NODE thm:1.1#proof-upper-quantum-sum
REASON: display (2.30) has no inventory entry
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L893:quantum-p-choice
KIND: claim
SOURCE: source/paper.txt#proof-thm-1.1-upper@L893-L902
DISPOSITION: NODE thm:1.1#proof-upper-quantum-p-choice
REASON: choice of p and positivity of the exponent
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L952:interval-range
KIND: claim
SOURCE: source/paper.txt#proof-thm-1.2-upper@L951-L954
DISPOSITION: NODE thm:1.2#interval-in-range
REASON: containment of the closed interval in [-2,2] (implicit)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1011:emptiness
KIND: claim
SOURCE: source/paper.txt#proof-thm-1.2-empty@L1011-L1015
DISPOSITION: NODE thm:1.2.empty#proof, thm:1.2.empty#positive-exponent, thm:1.2.empty#no-points, thm:1.2.empty#large-alpha
REASON: emptiness for alpha outside the interval
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1073:thm2.9-adaptation
KIND: proof-region
SOURCE: source/paper.txt#thm-2.9-adapt@L1073-L1079
DISPOSITION: NODE thm:2.9#proof, prop:2.10
REASON: explanation of how to adapt Section 2.1-2.2 (setup of E and the proposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L1096:thm2.9-conclusion
KIND: proof-region
SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
DISPOSITION: NODE thm:2.9#proof, thm:2.9#reductions, thm:2.9#step2-rational, thm:2.9#fixed-alpha-euclid, thm:2.9#fixed-alpha-quantum, thm:2.9#alpha-large, thm:2.9#grid-containment, thm:2.9#sup-grid-euclid, thm:2.9#quantum-moment-F, thm:2.9#sup-grid-quantum
REASON: 'follow exactly the same argument as in Section 2.2': expanded per S1-31, S1-34, S1-36, S1-37
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet

ITEM: inv:L614:lem2.3-usage
KIND: proof-region
SOURCE: source/paper.txt#lem-2.3-use@L614-L616
DISPOSITION: NODE lem:2.3, aux:thm2.9-nonvacuity#h1-from-lem2.3, lem:2.6#G-bound
REASON: consequence of Lemma 2.3 for the short-range event, used for non-vacuity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:heading:L1100
KIND: heading
SOURCE: source/paper.txt#heading:L1100@L1100-L1100
DISPOSITION: EXCLUDED
REASON: section heading (§3 outline)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.1
KIND: display
SOURCE: source/paper.txt#eq:3.1@L1105-L1105
DISPOSITION: EXCLUDED
REASON: §3 outline of the lower bound; its content is proved in §4-§6 and the lower-bound assembly: (3.1) is the Euclidean lower bound of Thm 1.2, proved via thm:1.2#proof-lower (slice D) from Props 4.8, 5.1-5.3 and 5.20
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1109:GP19b
KIND: citation
SOURCE: source/paper.txt#cite:L1109:GP19b@L1109-L1109
DISPOSITION: EXCLUDED
REASON: outline citation of [GP19b, Prop 2.5]; the proof-level use is ext:gp19b-prop2.5 in slice D's thm:1.2#proof-lower
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1145:MP10
KIND: citation
SOURCE: source/paper.txt#cite:L1145:MP10@L1145-L1145
DISPOSITION: EXCLUDED
REASON: outline citation of Frostman's lemma [MP10, Thm 4.27]; the proof-level use is ext:mp10-thm4.27 in slice D
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.3
KIND: display
SOURCE: source/paper.txt#eq:3.3@L1213-L1213
DISPOSITION: EXCLUDED
REASON: outline of the one-point estimate for G^n(z) (§5.1, Prop 5.1; slice D); exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.4
KIND: display
SOURCE: source/paper.txt#eq:3.4@L1217-L1217
DISPOSITION: EXCLUDED
REASON: outline of the one-point estimate for G^n(z) (§5.1, Prop 5.1; slice D); exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1238
KIND: heading
SOURCE: source/paper.txt#heading:L1238@L1238-L1238
DISPOSITION: EXCLUDED
REASON: section heading (§4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1239
KIND: heading
SOURCE: source/paper.txt#heading:L1239@L1239-L1239
DISPOSITION: EXCLUDED
REASON: subsection heading (§4.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.1
KIND: display
SOURCE: source/paper.txt#eq:4.1@L1242-L1242
DISPOSITION: NODE def:eps-j
REASON: definition of the scales ε_0, ε_j (AUTO-3 shift recorded)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:remark:4.1
KIND: claim
SOURCE: source/paper.txt#remark:4.1@L1261-L1261
DISPOSITION: EXCLUDED
REASON: Remark 4.1: comment on the fixed numerical constants; no claim used in a proof (spec §7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.2
KIND: display
SOURCE: source/paper.txt#eq:4.2@L1285-L1285
DISPOSITION: NODE def:frakh-zj
REASON: choice of the bump φ (4.2), part of the harmonic-parts/bump definition node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1324
KIND: heading
SOURCE: source/paper.txt#heading:L1324@L1324-L1324
DISPOSITION: EXCLUDED
REASON: garbled figure-text fragment of Figure 3 (pdftotext); no mathematical content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:figure:3
KIND: heading
SOURCE: source/paper.txt#figure:3@L1339-L1339
DISPOSITION: EXCLUDED
REASON: Figure 3: schematic illustration of E_{z,j}; the conditions are modelled in def:E-zj#cond1-10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.3
KIND: display
SOURCE: source/paper.txt#eq:4.3@L1375-L1375
DISPOSITION: NODE def:E-zj#cond8
REASON: display (4.3) is the statement of condition 8 (𝔥_{z,j} ∈ 𝔉_{z,j})
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.4
KIND: display
SOURCE: source/paper.txt#eq:4.4@L1386-L1386
DISPOSITION: NODE def:E-zj#cond9
REASON: display (4.4) is the statement of condition 9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:remark:4.2
KIND: claim
SOURCE: source/paper.txt#remark:4.2@L1399-L1399
DISPOSITION: EXCLUDED
REASON: Remark 4.2: explains the purpose of each condition; no claim used in a proof (spec §7); the uses are recorded as EDGEs of the consumers
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.3
KIND: lemma
SOURCE: source/paper.txt#lemma:4.3@L1441-L1441
DISPOSITION: NODE lem:4.3, lem:4.3#inspection, lem:4.3#cond7, lem:4.3#circle-in-annulus
REASON: Lemma 4.3 and the steps of its proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.4
KIND: lemma
SOURCE: source/paper.txt#lemma:4.4@L1458-L1458
DISPOSITION: NODE lem:4.4, lem:4.4#markov-strip, lem:4.4#rn-strip, lem:4.4#limit-eps
REASON: Lemma 4.4 (S2-F3: needs closure of U in the unit disk) and the three steps of its proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.5
KIND: display
SOURCE: source/paper.txt#eq:4.5@L1479-L1479
DISPOSITION: NODE def:h-in-out
REASON: definition (4.5) of h^out_{z,j}, h^in_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.5
KIND: lemma
SOURCE: source/paper.txt#lemma:4.5@L1506-L1506
DISPOSITION: NODE lem:4.5, lem:4.5#decomp
REASON: Lemma 4.5 and its proof step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.6
KIND: display
SOURCE: source/paper.txt#eq:4.6@L1546-L1546
DISPOSITION: NODE def:H-zj
REASON: definition (4.6) of H^out_{z,j}, H^in_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.6
KIND: lemma
SOURCE: source/paper.txt#lemma:4.6@L1554-L1554
DISPOSITION: NODE lem:4.6, lem:4.6#diam-locality
REASON: Lemma 4.6 and its proof step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:remark:4.7
KIND: claim
SOURCE: source/paper.txt#remark:4.7@L1573-L1573
DISPOSITION: EXCLUDED
REASON: Remark 4.7: explains the purpose of H^in, H^out; no claim used in a proof (spec §7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.7
KIND: display
SOURCE: source/paper.txt#eq:4.7@L1601-L1601
DISPOSITION: NODE def:E-z0
REASON: condition 7 of E_{z,0}, part of the scale-0 definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.8
KIND: display
SOURCE: source/paper.txt#eq:4.8@L1616-L1616
DISPOSITION: NODE eq:4.8
REASON: display (4.8): E_{z,0} ∈ σ(h|_{∂B_{ε_0}(z)})
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.9
KIND: display
SOURCE: source/paper.txt#eq:4.9@L1623-L1623
DISPOSITION: NODE def:E-n
REASON: definition (4.9) of 𝓔_m^n(z), 𝓔^n(z)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.10
KIND: display
SOURCE: source/paper.txt#eq:4.10@L1633-L1633
DISPOSITION: NODE eq:4.10
REASON: display (4.10): measurability of 𝓔_m^n, 𝓔^n; cited by Lemmas 4.11-4.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:4.8
KIND: proposition
SOURCE: source/paper.txt#proposition:4.8@L1638-L1638
DISPOSITION: NODE prop:4.8, prop:4.8#param-AKL
REASON: statement node of Prop 4.8 (proof is prop:4.8#proof, slice E) and the A, L, K parameter convention
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.11
KIND: display
SOURCE: source/paper.txt#eq:4.11@L1644-L1644
DISPOSITION: NODE prop:4.8
REASON: display (4.11) is the conclusion of Prop 4.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1664
KIND: heading
SOURCE: source/paper.txt#heading:L1664@L1664-L1664
DISPOSITION: EXCLUDED
REASON: subsection heading (§4.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.9
KIND: lemma
SOURCE: source/paper.txt#lemma:4.9@L1668-L1668
DISPOSITION: NODE lem:4.9, lem:4.9#cond1-prob, lem:4.9#cond1-indep, lem:4.9#upper, lem:4.9#iterate-split, lem:4.9#zeta-bound, lem:4.9#lower-zeta, lem:4.9#zeta-limit
REASON: Lemma 4.9 and the steps of its proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.12
KIND: display
SOURCE: source/paper.txt#eq:4.12@L1672-L1672
DISPOSITION: NODE lem:4.9
REASON: display (4.12) is the conclusion of Lemma 4.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.10
KIND: lemma
SOURCE: source/paper.txt#lemma:4.10@L1676-L1676
DISPOSITION: NODE lem:4.10, lem:4.10#inclusion, lem:4.10#small-n, lem:4.10#chain, lem:4.10#ratios, lem:4.10#exponent
REASON: Lemma 4.10 and the steps of its proof (S2-P4, S2-T5 recorded)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.13
KIND: display
SOURCE: source/paper.txt#eq:4.13@L1688-L1688
DISPOSITION: NODE lem:4.10
REASON: display (4.13) is the conclusion of Lemma 4.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.11
KIND: lemma
SOURCE: source/paper.txt#lemma:4.11@L1705-L1705
DISPOSITION: NODE lem:4.11, lem:4.11#sigma-eq, lem:4.11#markov-harmonic, lem:4.11#rn-bound, lem:4.11#cond-comparison, lem:4.11#upper, lem:4.11#H-cond, lem:4.11#H-union, lem:4.11#lower
REASON: Lemma 4.11 and the steps of its proof (S2-T4 recorded)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.14
KIND: display
SOURCE: source/paper.txt#eq:4.14@L1709-L1709
DISPOSITION: NODE lem:4.11#upper
REASON: display (4.14): upper bound of Lemma 4.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.15
KIND: display
SOURCE: source/paper.txt#eq:4.15@L1718-L1718
DISPOSITION: NODE lem:4.11#lower
REASON: display (4.15): lower bound of Lemma 4.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.16
KIND: display
SOURCE: source/paper.txt#eq:4.16@L1727-L1727
DISPOSITION: NODE lem:4.11#sigma-eq
REASON: display (4.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.17
KIND: display
SOURCE: source/paper.txt#eq:4.17@L1745-L1745
DISPOSITION: NODE lem:4.11#cond-comparison
REASON: display (4.17)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.18
KIND: display
SOURCE: source/paper.txt#eq:4.18@L1766-L1766
DISPOSITION: NODE lem:4.11#H-cond
REASON: display (4.18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.19
KIND: display
SOURCE: source/paper.txt#eq:4.19@L1776-L1776
DISPOSITION: NODE lem:4.11#H-cond
REASON: display (4.19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.20
KIND: display
SOURCE: source/paper.txt#eq:4.20@L1784-L1784
DISPOSITION: NODE lem:4.11#H-cond
REASON: display (4.20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.21
KIND: display
SOURCE: source/paper.txt#eq:4.21@L1793-L1793
DISPOSITION: NODE lem:4.11#H-union
REASON: display (4.21)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.22
KIND: display
SOURCE: source/paper.txt#eq:4.22@L1805-L1805
DISPOSITION: NODE lem:4.11#lower
REASON: display (4.22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.23
KIND: display
SOURCE: source/paper.txt#eq:4.23@L1814-L1814
DISPOSITION: NODE lem:4.11#lower
REASON: display (4.23)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.12
KIND: lemma
SOURCE: source/paper.txt#lemma:4.12@L1817-L1817
DISPOSITION: NODE lem:4.12, lem:4.12#inclusions, lem:4.12#ratio
REASON: Lemma 4.12 and its proof steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.24
KIND: display
SOURCE: source/paper.txt#eq:4.24@L1820-L1820
DISPOSITION: NODE lem:4.12
REASON: display (4.24): upper bound of Lemma 4.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.25
KIND: display
SOURCE: source/paper.txt#eq:4.25@L1826-L1826
DISPOSITION: NODE lem:4.12
REASON: display (4.25): lower bound of Lemma 4.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.26
KIND: display
SOURCE: source/paper.txt#eq:4.26@L1837-L1837
DISPOSITION: NODE lem:4.12#ratio
REASON: display (4.26)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.27
KIND: display
SOURCE: source/paper.txt#eq:4.27@L1864-L1864
DISPOSITION: NODE lem:4.9#iterate-split
REASON: display (4.27)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.13
KIND: lemma
SOURCE: source/paper.txt#lemma:4.13@L1879-L1879
DISPOSITION: NODE lem:4.13, lem:4.13#geometry, lem:4.13#msrble, lem:4.13#cond-indep, lem:4.13#apply-4.11, lem:4.13#combine
REASON: Lemma 4.13 and the steps of its proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.28
KIND: display
SOURCE: source/paper.txt#eq:4.28@L1888-L1888
DISPOSITION: NODE lem:4.13
REASON: display (4.28) is the conclusion of Lemma 4.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.29
KIND: display
SOURCE: source/paper.txt#eq:4.29@L1899-L1899
DISPOSITION: NODE lem:4.13#msrble
REASON: display (4.29)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.30
KIND: display
SOURCE: source/paper.txt#eq:4.30@L1918-L1918
DISPOSITION: NODE lem:4.13#cond-indep
REASON: display (4.30)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:figure:4
KIND: heading
SOURCE: source/paper.txt#figure:4@L1941-L1941
DISPOSITION: EXCLUDED
REASON: Figure 4: illustration of the proof of Lemma 4.13; no content beyond the proof steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.31
KIND: display
SOURCE: source/paper.txt#eq:4.31@L1960-L1960
DISPOSITION: NODE lem:4.13#cond-indep
REASON: display (4.31)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.32
KIND: display
SOURCE: source/paper.txt#eq:4.32@L1969-L1969
DISPOSITION: NODE lem:4.13#apply-4.11
REASON: display (4.32)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.33
KIND: display
SOURCE: source/paper.txt#eq:4.33@L1983-L1983
DISPOSITION: NODE lem:4.13#combine
REASON: display (4.33)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.34
KIND: display
SOURCE: source/paper.txt#eq:4.34@L1992-L1992
DISPOSITION: NODE lem:4.13#combine
REASON: display (4.34)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.35
KIND: display
SOURCE: source/paper.txt#eq:4.35@L2010-L2010
DISPOSITION: NODE lem:4.10#chain
REASON: display (4.35)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.36
KIND: display
SOURCE: source/paper.txt#eq:4.36@L2020-L2020
DISPOSITION: NODE lem:4.10#ratios
REASON: display (4.36)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.37
KIND: display
SOURCE: source/paper.txt#eq:4.37@L2030-L2030
DISPOSITION: NODE lem:4.10#exponent
REASON: display (4.37)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L2035
KIND: heading
SOURCE: source/paper.txt#heading:L2035@L2035-L2035
DISPOSITION: EXCLUDED
REASON: subsection heading (§4.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.14
KIND: lemma
SOURCE: source/paper.txt#lemma:4.14@L2041-L2041
DISPOSITION: NODE lem:4.14, lem:4.14#chi-sum, lem:4.14#cond2-range, lem:4.14#intermediate-annuli, lem:4.14#combine-sup
REASON: Lemma 4.14 and the steps of its proof (S2-P2 recorded)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.38
KIND: display
SOURCE: source/paper.txt#eq:4.38@L2048-L2048
DISPOSITION: NODE lem:4.14
REASON: display (4.38): first conclusion of Lemma 4.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.39
KIND: display
SOURCE: source/paper.txt#eq:4.39@L2052-L2052
DISPOSITION: NODE lem:4.14#combine-sup
REASON: display (4.39)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.40
KIND: display
SOURCE: source/paper.txt#eq:4.40@L2055-L2055
DISPOSITION: NODE lem:4.14#chi-sum
REASON: display (4.40)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L2061
KIND: heading
SOURCE: source/paper.txt#heading:L2061@L2061-L2061
DISPOSITION: EXCLUDED
REASON: garbled formula fragment (summation limits of (4.41)); no content
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.41
KIND: display
SOURCE: source/paper.txt#eq:4.41@L2063-L2063
DISPOSITION: NODE lem:4.14#chi-sum
REASON: display (4.41): χ(j) (S2-P2 correction recorded)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.43
KIND: display
SOURCE: source/paper.txt#eq:4.43@L2077-L2077
DISPOSITION: NODE lem:4.14#intermediate-annuli
REASON: display (4.43)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.44
KIND: display
SOURCE: source/paper.txt#eq:4.44@L2083-L2083
DISPOSITION: NODE lem:4.14#intermediate-annuli
REASON: display (4.44)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.45
KIND: display
SOURCE: source/paper.txt#eq:4.45@L2092-L2092
DISPOSITION: NODE lem:4.14#intermediate-annuli
REASON: display (4.45)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:4.15
KIND: lemma
SOURCE: source/paper.txt#lemma:4.15@L2103-L2103
DISPOSITION: NODE lem:4.15, lem:4.15#lower, lem:4.15#decomp, lem:4.15#sum-main, lem:4.15#sum-in, lem:4.15#sum-out, lem:4.15#S_K
REASON: Lemma 4.15 and the steps of its proof (AUTO-4 recorded)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.46
KIND: display
SOURCE: source/paper.txt#eq:4.46@L2106-L2106
DISPOSITION: NODE lem:4.15
REASON: display (4.46): first conclusion of Lemma 4.15
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.47
KIND: display
SOURCE: source/paper.txt#eq:4.47@L2114-L2114
DISPOSITION: NODE lem:4.15#S_K
REASON: display (4.47)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.48
KIND: display
SOURCE: source/paper.txt#eq:4.48@L2121-L2121
DISPOSITION: NODE lem:4.15#lower
REASON: display (4.48)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.49
KIND: display
SOURCE: source/paper.txt#eq:4.49@L2146-L2146
DISPOSITION: NODE lem:4.15#decomp
REASON: display (4.49)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.51
KIND: display
SOURCE: source/paper.txt#eq:4.51@L2169-L2169
DISPOSITION: NODE lem:4.15#sum-in
REASON: display (4.51)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:4.52
KIND: display
SOURCE: source/paper.txt#eq:4.52@L2180-L2180
DISPOSITION: NODE lem:4.15#sum-in
REASON: display (4.52)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1118:outline-G-properties
KIND: claim
SOURCE: source/paper.txt#outline-G-properties@L1114-L1133
DISPOSITION: EXCLUDED
REASON: §3 outline of the properties A-C of the events G^n(z); proved in §5 (Props 5.1-5.3, Lemma 5.18; slice D); exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1142:eq-3.2
KIND: display
SOURCE: source/paper.txt#eq-3.2@L1142-L1144
DISPOSITION: EXCLUDED
REASON: (3.2) Frostman measure condition in the §3 outline; the Frostman construction and the energy-to-dimension step are proved in §5.3 (slice D, with ext:mp10-thm4.27)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1155:outline-short-range
KIND: claim
SOURCE: source/paper.txt#outline-short-range@L1155-L1199
DISPOSITION: EXCLUDED
REASON: §3 outline of the short-range event; the properties A, B, C are proved as Lemmas 4.14-4.15 (lem:4.14, lem:4.15), 4.9 (lem:4.9) and 4.10 (lem:4.10), and the one-scale estimate as prop:4.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1201:outline-long-range
KIND: claim
SOURCE: source/paper.txt#outline-long-range@L1201-L1237
DISPOSITION: EXCLUDED
REASON: §3 outline of the long-range event and of the one-point and two-point estimates for G^n(z); proved in §5 (slice D); exposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1243:eps-discussion
KIND: claim
SOURCE: source/paper.txt#eps-discussion@L1243-L1255
DISPOSITION: NODE def:eps-j
REASON: discussion of the two factorial properties of ε_j (ratios → ∞, ε_j/ε_{j−1} = ε_j^{o_j(1)}) recorded in def:eps-j and used by Lemmas 4.9, 4.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1256:parameters
KIND: claim
SOURCE: source/paper.txt#parameters@L1256-L1260
DISPOSITION: NODE prop:4.8#param-AKL
REASON: the parameter convention A, K, L (K, L ≥ A; K only at j = 1) is the step prop:4.8#param-AKL and the K/A split in cond 2, 5, 6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1266:harmonic-parts-def
KIND: definition
SOURCE: source/paper.txt#harmonic-parts-def@L1266-L1286
DISPOSITION: NODE def:frakh-zj
REASON: preliminary definitions of 𝔥_{z,j}, 𝔥^out_{z,j}, 𝔥^in_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1286:def-E-zj
KIND: definition
SOURCE: source/paper.txt#def-E-zj@L1286-L1397
DISPOSITION: NODE def:E-zj, def:E-zj#cond1, def:E-zj#cond2, def:E-zj#cond3, def:E-zj#cond4, def:E-zj#cond5, def:E-zj#cond6, def:E-zj#cond7, def:E-zj#cond8, def:E-zj#cond9, def:E-zj#cond10
REASON: definition of E_{z,j} with one node per condition (AUTO-4 on condition 6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1486:in-out-motivation
KIND: claim
SOURCE: source/paper.txt#in-out-motivation@L1486-L1504
DISPOSITION: EXCLUDED
REASON: prose explaining why two decompositions of h−h_{ε_j} are useful; the claim it announces is Lemma 4.5 (lem:4.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1590:def-E-z0
KIND: definition
SOURCE: source/paper.txt#def-E-z0@L1590-L1614
DISPOSITION: NODE def:E-z0
REASON: definition of the scale-0 event E_{z,0} (conditions 1, 7, 9, 10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1647:prop-4.8-discussion
KIND: claim
SOURCE: source/paper.txt#prop-4.8-discussion@L1647-L1662
DISPOSITION: EXCLUDED
REASON: heuristic discussion of the proof of Prop 4.8 and of why conditions 3, 6, 7 have positive probability; the proof is prop:4.8#proof (slice E); the A, L, K convention is mapped to prop:4.8#param-AKL
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1692:lem4.10-degenerate
KIND: claim
SOURCE: source/paper.txt#lem4.10-degenerate@L1692-L1695
DISPOSITION: NODE lem:4.10#small-n
REASON: the degenerate cases of (4.13) (𝓔_3^{m−1} and 𝓔_{m+3}^n are the whole space)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1696:lem4.10-second-only
KIND: claim
SOURCE: source/paper.txt#lem4.10-second-only@L1696-L1703
DISPOSITION: EXCLUDED
REASON: remark that only the second inequality of (4.13) is used, to skip scales in Lemma 5.x; a purpose remark (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2068:eq-4.42
KIND: display
SOURCE: source/paper.txt#eq-4.42@L2068-L2068
DISPOSITION: NODE lem:4.14#cond2-range
REASON: display (4.42), missing from the mechanical inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1847:cite-brownian
KIND: citation
SOURCE: source/paper.txt#cite-brownian@L1847-L1847
DISPOSITION: NODE ext:ds11-circleavg
REASON: the proof invokes that t ↦ h_{e^{−t}}(z) − h_1(z) is a standard Brownian motion ([DS11])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1848:cite-gaussian-tail
KIND: citation
SOURCE: source/paper.txt#cite-gaussian-tail@L1848-L1848
DISPOSITION: NODE ext:standard-gaussian-tail
REASON: the proof invokes 'the Gaussian tail bound'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2151:eq-4.50
KIND: display
SOURCE: source/paper.txt#eq-4.50@L2151-L2151
DISPOSITION: NODE lem:4.15#sum-main
REASON: display (4.50), missing from the mechanical inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L1447
KIND: proof-region
SOURCE: source/paper.txt#proof-4.3@L1447-L1456
DISPOSITION: NODE lem:4.3#inspection, lem:4.3#cond7, lem:4.3#circle-in-annulus
REASON: proof paragraph of Lemma 4.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1462
KIND: proof-region
SOURCE: source/paper.txt#proof-4.4@L1462-L1470
DISPOSITION: NODE lem:4.4#markov-strip, lem:4.4#rn-strip, lem:4.4#limit-eps
REASON: proof paragraph of Lemma 4.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1514
KIND: proof-region
SOURCE: source/paper.txt#proof-4.5@L1514-L1520
DISPOSITION: NODE lem:4.5#decomp
REASON: proof paragraph of Lemma 4.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1557
KIND: proof-region
SOURCE: source/paper.txt#proof-4.6@L1557-L1572
DISPOSITION: NODE lem:4.6#diam-locality
REASON: proof paragraph of Lemma 4.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1722
KIND: proof-region
SOURCE: source/paper.txt#proof-4.11@L1722-L1816
DISPOSITION: NODE lem:4.11#sigma-eq, lem:4.11#markov-harmonic, lem:4.11#rn-bound, lem:4.11#cond-comparison, lem:4.11#upper, lem:4.11#H-cond, lem:4.11#H-union, lem:4.11#lower
REASON: proof of Lemma 4.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1830
KIND: proof-region
SOURCE: source/paper.txt#proof-4.12@L1830-L1846
DISPOSITION: NODE lem:4.12#inclusions, lem:4.12#ratio
REASON: proof of Lemma 4.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1847
KIND: proof-region
SOURCE: source/paper.txt#proof-4.9@L1847-L1877
DISPOSITION: NODE lem:4.9#cond1-prob, lem:4.9#cond1-indep, lem:4.9#upper, lem:4.9#iterate-split, lem:4.9#zeta-bound, lem:4.9#lower-zeta, lem:4.9#zeta-limit
REASON: proof of Lemma 4.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1890
KIND: proof-region
SOURCE: source/paper.txt#proof-4.13@L1890-L1996
DISPOSITION: NODE lem:4.13#geometry, lem:4.13#msrble, lem:4.13#cond-indep, lem:4.13#apply-4.11, lem:4.13#combine
REASON: proof of Lemma 4.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L1997
KIND: proof-region
SOURCE: source/paper.txt#proof-4.10@L1997-L2034
DISPOSITION: NODE lem:4.10#small-n, lem:4.10#chain, lem:4.10#ratios, lem:4.10#exponent
REASON: proof of Lemma 4.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L2053
KIND: proof-region
SOURCE: source/paper.txt#proof-4.14@L2053-L2100
DISPOSITION: NODE lem:4.14#chi-sum, lem:4.14#cond2-range, lem:4.14#intermediate-annuli, lem:4.14#combine-sup
REASON: proof of Lemma 4.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:proof:L2116
KIND: proof-region
SOURCE: source/paper.txt#proof-4.15@L2116-L2192
DISPOSITION: NODE lem:4.15#lower, lem:4.15#decomp, lem:4.15#sum-main, lem:4.15#sum-in, lem:4.15#sum-out, lem:4.15#S_K
REASON: proof of Lemma 4.15
COVERAGE_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet

ITEM: inv:heading:L2193
KIND: heading
SOURCE: source/paper.txt#heading@L2193-L2193
DISPOSITION: EXCLUDED
REASON: section heading (5 Long-range events); content mapped item by item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2307
KIND: heading
SOURCE: source/paper.txt#heading@L2307-L2307
DISPOSITION: EXCLUDED
REASON: section heading (5.1 One-point estimate); content mapped item by item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2518
KIND: heading
SOURCE: source/paper.txt#heading@L2518-L2518
DISPOSITION: EXCLUDED
REASON: section heading (5.2 Two-point estimate); content mapped item by item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2827
KIND: heading
SOURCE: source/paper.txt#heading@L2827-L2827
DISPOSITION: EXCLUDED
REASON: section heading (5.3 Lower bounds for Hausdorff dimension); content mapped item by item
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.1
KIND: display
SOURCE: source/paper.txt#eq-5.1@L2198-L2198
DISPOSITION: NODE eq:5.1
REASON: event G_{z,n} of (5.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.2
KIND: display
SOURCE: source/paper.txt#eq-5.2@L2200-L2200
DISPOSITION: NODE def:G-n
REASON: definition of G^n(z) (5.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:5.1
KIND: proposition
SOURCE: source/paper.txt#prop-5.1@L2211-L2219
DISPOSITION: NODE prop:5.1, def:S-threshold, def:K-choice
REASON: statement, with the threshold S and the choice of K as separate parameter nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.3
KIND: display
SOURCE: source/paper.txt#eq-5.3@L2217-L2218
DISPOSITION: NODE prop:5.1
REASON: conclusion (5.3) of Prop 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:5.2
KIND: proposition
SOURCE: source/paper.txt#prop-5.2@L2222-L2230
DISPOSITION: NODE prop:5.2
REASON: statement (m >= 5 by AUTO-8 / S3-13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.4
KIND: display
SOURCE: source/paper.txt#eq-5.4@L2228-L2229
DISPOSITION: NODE prop:5.2
REASON: conclusion (5.4) of Prop 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:5.3
KIND: proposition
SOURCE: source/paper.txt#prop-5.3@L2236-L2242
DISPOSITION: NODE prop:5.3, prop:5.3#C-monotone
REASON: statement; C > 0 versus C > 1 bridge
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.5
KIND: display
SOURCE: source/paper.txt#eq-5.5@L2241-L2241
DISPOSITION: NODE prop:5.3
REASON: conclusion (5.5) of Prop 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:notation:5.4
KIND: definition
SOURCE: source/paper.txt#notn-5.4@L2253-L2257
DISPOSITION: NODE notn:5.4
REASON: Notation 5.4 (h~ and E(h~))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.6
KIND: display
SOURCE: source/paper.txt#eq-5.6@L2310-L2311
DISPOSITION: NODE def:F-C
REASON: event F_C (5.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.5
KIND: lemma
SOURCE: source/paper.txt#lem-5.5@L2314-L2319
DISPOSITION: NODE lem:5.5
REASON: Lemma 5.5 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.7
KIND: display
SOURCE: source/paper.txt#eq-5.7@L2317-L2317
DISPOSITION: NODE lem:5.5
REASON: conclusion (5.7) of Lemma 5.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.8
KIND: display
SOURCE: source/paper.txt#eq-5.8@L2325-L2327
DISPOSITION: NODE def:E-lower
REASON: definition of E_low and the inclusions (5.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.6
KIND: lemma
SOURCE: source/paper.txt#lem-5.6@L2329-L2335
DISPOSITION: NODE lem:5.6
REASON: Lemma 5.6 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2337
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.6@L2337-L2358
DISPOSITION: NODE lem:5.6#unaffected, lem:5.6#weyl-comparison, lem:5.6#cond4, lem:5.6#cond6, lem:5.6#cond2-5
REASON: proof of Lemma 5.6: unaffected conditions (S3-04 gap), Weyl comparison, conditions 4, 6, 2 and 5 (AUTO-4 for 6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.9
KIND: display
SOURCE: source/paper.txt#eq-5.9@L2348-L2348
DISPOSITION: NODE lem:5.6#weyl-comparison
REASON: Weyl comparison (5.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.7
KIND: lemma
SOURCE: source/paper.txt#lem-5.7@L2360-L2364
DISPOSITION: NODE lem:5.7
REASON: Lemma 5.7 statement (with the K-independence remark L2365-L2368)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.10
KIND: display
SOURCE: source/paper.txt#eq-5.10@L2363-L2363
DISPOSITION: NODE lem:5.7
REASON: conclusion (5.10) of Lemma 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.8
KIND: lemma
SOURCE: source/paper.txt#lem-5.8@L2370-L2379
DISPOSITION: NODE lem:5.8
REASON: Lemma 5.8 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.11
KIND: display
SOURCE: source/paper.txt#eq-5.11@L2373-L2373
DISPOSITION: NODE lem:5.8
REASON: definition of theta (5.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.12
KIND: display
SOURCE: source/paper.txt#eq-5.12@L2378-L2378
DISPOSITION: NODE lem:5.8, lem:5.8#cond4
REASON: derivative bound (5.12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2380
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.8@L2380-L2389
DISPOSITION: NODE lem:5.8#apply-2.5, lem:5.8#cond4
REASON: proof of Lemma 5.8: Lemma 2.5 application and condition 4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.13
KIND: display
SOURCE: source/paper.txt#eq-5.13@L2382-L2382
DISPOSITION: NODE lem:5.8#apply-2.5
REASON: (5.13) from Lemma 2.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2391
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.7@L2391-L2429
DISPOSITION: NODE lem:5.7#theta0-bound, lem:5.7#theta-upper, lem:5.7#measure-lower, lem:5.7#R-choice
REASON: proof of Lemma 5.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.14
KIND: display
SOURCE: source/paper.txt#eq-5.14@L2394-L2394
DISPOSITION: NODE lem:5.7#theta0-bound
REASON: (5.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.15
KIND: display
SOURCE: source/paper.txt#eq-5.15@L2400-L2400
DISPOSITION: NODE lem:5.7#theta-upper
REASON: (5.15)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.16
KIND: display
SOURCE: source/paper.txt#eq-5.16@L2407-L2407
DISPOSITION: NODE lem:5.7#measure-lower
REASON: (5.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.17
KIND: display
SOURCE: source/paper.txt#eq-5.17@L2420-L2420
DISPOSITION: NODE lem:5.7#R-choice
REASON: (5.17)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.9
KIND: lemma
SOURCE: source/paper.txt#lem-5.9@L2435-L2441
DISPOSITION: NODE lem:5.9
REASON: Lemma 5.9 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.18
KIND: display
SOURCE: source/paper.txt#eq-5.18@L2437-L2437
DISPOSITION: NODE lem:5.9
REASON: conclusion (5.18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.10
KIND: lemma
SOURCE: source/paper.txt#lem-5.10@L2442-L2447
DISPOSITION: NODE lem:5.10
REASON: Lemma 5.10 statement (S3-07 gap)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.19
KIND: display
SOURCE: source/paper.txt#eq-5.19@L2446-L2446
DISPOSITION: NODE lem:5.10
REASON: conclusion (5.19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2453
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.10@L2453-L2462
DISPOSITION: NODE lem:5.10#one-point, lem:5.10#FC-positive, lem:5.10#markov-ac
REASON: proof of Lemma 5.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2463
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.9@L2463-L2471
DISPOSITION: NODE lem:5.9#determined, lem:5.9#conditional
REASON: proof of Lemma 5.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2472
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.5@L2472-L2514
DISPOSITION: NODE lem:5.5#FC-invariance, lem:5.5#shifted-lower, lem:5.5#rn-density, lem:5.5#transfer
REASON: proof of Lemma 5.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.20
KIND: display
SOURCE: source/paper.txt#eq-5.20@L2477-L2477
DISPOSITION: NODE lem:5.5#shifted-lower
REASON: conditional bound (5.20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.21
KIND: display
SOURCE: source/paper.txt#eq-5.21@L2483-L2483
DISPOSITION: NODE lem:5.5#shifted-lower
REASON: averaged bound (5.21)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.22
KIND: display
SOURCE: source/paper.txt#eq-5.22@L2491-L2491
DISPOSITION: NODE lem:5.5#rn-density
REASON: RN derivative (5.22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2515
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.1@L2515-L2517
DISPOSITION: NODE prop:5.1
REASON: proof of Prop 5.1 (immediate from Lemmas 4.9 and 5.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.11
KIND: lemma
SOURCE: source/paper.txt#lem-5.11@L2522-L2530
DISPOSITION: NODE lem:5.11
REASON: Lemma 5.11 statement (m >= 5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.23
KIND: display
SOURCE: source/paper.txt#eq-5.23@L2527-L2527
DISPOSITION: NODE lem:5.11
REASON: conclusion (5.23)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.24
KIND: display
SOURCE: source/paper.txt#eq-5.24@L2534-L2537
DISPOSITION: NODE def:E-bar-nm, def:E-bar-nm#measurable-superset
REASON: event Ebar^{n,m} (5.24); S3-09 measurability gap
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.12
KIND: lemma
SOURCE: source/paper.txt#lem-5.12@L2539-L2546
DISPOSITION: NODE lem:5.12
REASON: Lemma 5.12 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.25
KIND: display
SOURCE: source/paper.txt#eq-5.25@L2544-L2544
DISPOSITION: NODE lem:5.12
REASON: conclusion (5.25)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2547
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.12@L2547-L2556
DISPOSITION: NODE lem:5.12#inclusion
REASON: proof of Lemma 5.12 (inclusion plus Lemma 4.10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.26
KIND: display
SOURCE: source/paper.txt#eq-5.26@L2554-L2554
DISPOSITION: NODE lem:5.12#inclusion
REASON: inclusion (5.26)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.13
KIND: lemma
SOURCE: source/paper.txt#lem-5.13@L2558-L2570
DISPOSITION: NODE lem:5.13
REASON: Lemma 5.13 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.27
KIND: display
SOURCE: source/paper.txt#eq-5.27@L2568-L2568
DISPOSITION: NODE lem:5.13, lem:5.13#product
REASON: conclusion (5.27)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.14
KIND: lemma
SOURCE: source/paper.txt#lem-5.14@L2576-L2583
DISPOSITION: NODE lem:5.14
REASON: Lemma 5.14 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.28
KIND: display
SOURCE: source/paper.txt#eq-5.28@L2581-L2581
DISPOSITION: NODE lem:5.14
REASON: conclusion (5.28)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2584
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.14@L2584-L2622
DISPOSITION: NODE lem:5.14#deriv-bound, lem:5.14#measure-upper, lem:5.14#circle-average
REASON: proof of Lemma 5.14
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.29
KIND: display
SOURCE: source/paper.txt#eq-5.29@L2598-L2598
DISPOSITION: NODE lem:5.14#deriv-bound
REASON: (5.29)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.30
KIND: display
SOURCE: source/paper.txt#eq-5.30@L2611-L2611
DISPOSITION: NODE lem:5.14#measure-upper
REASON: (5.30)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.15
KIND: lemma
SOURCE: source/paper.txt#lem-5.15@L2623-L2628
DISPOSITION: NODE lem:5.15
REASON: Lemma 5.15 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2629
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.15@L2629-L2682
DISPOSITION: NODE lem:5.15#circle-path, lem:5.15#concatenation, lem:5.15#delta
REASON: proof of Lemma 5.15 (S3-14 notes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.31
KIND: display
SOURCE: source/paper.txt#eq-5.31@L2642-L2642
DISPOSITION: NODE lem:5.15#concatenation
REASON: (5.31)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:5
KIND: display
SOURCE: source/paper.txt#fig-5@L2654-L2654
DISPOSITION: EXCLUDED
REASON: Figure 5 illustrates the proof of Lemma 5.15; the argument is in the text and fully modelled by the three step nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2683
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.13@L2683-L2715
DISPOSITION: NODE lem:5.13#geometry, lem:5.13#remove-Xw, lem:5.13#first-factor, lem:5.13#second-factor, lem:5.13#product
REASON: proof of Lemma 5.13 (S3-11/12/13 notes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.32
KIND: display
SOURCE: source/paper.txt#eq-5.32@L2694-L2694
DISPOSITION: NODE lem:5.13#remove-Xw
REASON: (5.32)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.33
KIND: display
SOURCE: source/paper.txt#eq-5.33@L2700-L2700
DISPOSITION: NODE lem:5.13#first-factor
REASON: (5.33)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.34
KIND: display
SOURCE: source/paper.txt#eq-5.34@L2710-L2710
DISPOSITION: NODE lem:5.13#second-factor
REASON: (5.34)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2719
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.11@L2719-L2796
DISPOSITION: NODE lem:5.11#product-bound, lem:5.11#support-inclusion, lem:5.11#rn-two, lem:5.11#transfer
REASON: proof of Lemma 5.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.35
KIND: display
SOURCE: source/paper.txt#eq-5.35@L2726-L2726
DISPOSITION: NODE lem:5.11#product-bound
REASON: (5.35)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.36
KIND: display
SOURCE: source/paper.txt#eq-5.36@L2733-L2733
DISPOSITION: NODE lem:5.11#product-bound
REASON: (5.36)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.37
KIND: display
SOURCE: source/paper.txt#eq-5.37@L2740-L2740
DISPOSITION: NODE lem:5.11#product-bound
REASON: (5.37)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.38
KIND: display
SOURCE: source/paper.txt#eq-5.38@L2759-L2759
DISPOSITION: NODE lem:5.11#support-inclusion
REASON: (5.38)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.39
KIND: display
SOURCE: source/paper.txt#eq-5.39@L2770-L2770
DISPOSITION: NODE lem:5.11#rn-two
REASON: (5.39)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2797
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.2@L2797-L2799
DISPOSITION: NODE prop:5.2
REASON: proof of Prop 5.2 (Lemma 5.11 plus Lemma 5.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.16
KIND: lemma
SOURCE: source/paper.txt#lem-5.16@L2806-L2809
DISPOSITION: NODE lem:5.16
REASON: Lemma 5.16 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.40
KIND: display
SOURCE: source/paper.txt#eq-5.40@L2807-L2807
DISPOSITION: NODE lem:5.16
REASON: conclusion (5.40)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2810
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.16@L2810-L2824
DISPOSITION: NODE lem:5.16#one-point-upper, lem:5.16#rn-upper
REASON: proof of Lemma 5.16 (S3-10(b) gap)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.41
KIND: display
SOURCE: source/paper.txt#eq-5.41@L2812-L2812
DISPOSITION: NODE lem:5.16#one-point-upper
REASON: (5.41)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.42
KIND: display
SOURCE: source/paper.txt#eq-5.42@L2817-L2817
DISPOSITION: NODE lem:5.16#one-point-upper
REASON: (5.42)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2825
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.3@L2825-L2826
DISPOSITION: NODE prop:5.3, prop:5.3#C-monotone
REASON: proof of Prop 5.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.43
KIND: display
SOURCE: source/paper.txt#eq-5.43@L2830-L2832
DISPOSITION: NODE def:Z-n
REASON: lattice sets Z_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.44
KIND: display
SOURCE: source/paper.txt#eq-5.44@L2833-L2836
DISPOSITION: NODE def:perfect-pts
REASON: perfect points P
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:remark:5.17
KIND: claim
SOURCE: source/paper.txt#rem-5.17@L2843-L2856
DISPOSITION: NODE rem:5.17
REASON: pair geometry and (5.45) are used by Prop 5.19 (spec exclusion of remark 5.17 overridden: a proof uses a claim proved only there)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.45
KIND: display
SOURCE: source/paper.txt#eq-5.45@L2857-L2857
DISPOSITION: NODE eq:5.45
REASON: two-point kernel for distinct lattice pairs
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:5.18
KIND: lemma
SOURCE: source/paper.txt#lem-5.18@L2865-L2866
DISPOSITION: NODE lem:5.18
REASON: Lemma 5.18 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.46
KIND: display
SOURCE: source/paper.txt#eq-5.46@L2866-L2866
DISPOSITION: NODE lem:5.18
REASON: conclusion (5.46)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2868
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.18@L2868-L2925
DISPOSITION: NODE lem:5.18#in-sphere, lem:5.18#circle-avg-modulus, lem:5.18#circle-avg-transfer, lem:5.18#thick, lem:5.18#N-choice, lem:5.18#metric-lower, lem:5.18#metric-upper, lem:5.18#metric-thick
REASON: proof of Lemma 5.18, three parts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2871:HMP10
KIND: citation
SOURCE: source/paper.txt#cite-hmp10@L2871-L2871
DISPOSITION: NODE ext:hmp10-prop2.1
REASON: cited result applied in the proof of Lemma 5.18
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.47
KIND: display
SOURCE: source/paper.txt#eq-5.47@L2877-L2877
DISPOSITION: NODE lem:5.18#circle-avg-modulus
REASON: (5.47)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.48
KIND: display
SOURCE: source/paper.txt#eq-5.48@L2882-L2882
DISPOSITION: NODE lem:5.18#circle-avg-transfer
REASON: (5.48), S3-19 (F)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.49
KIND: display
SOURCE: source/paper.txt#eq-5.49@L2887-L2887
DISPOSITION: NODE lem:5.18#thick
REASON: (5.49)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.50
KIND: display
SOURCE: source/paper.txt#eq-5.50@L2894-L2894
DISPOSITION: NODE lem:5.18#N-choice
REASON: (5.50)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.51
KIND: display
SOURCE: source/paper.txt#eq-5.51@L2908-L2908
DISPOSITION: NODE lem:5.18#metric-lower
REASON: (5.51)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.52
KIND: display
SOURCE: source/paper.txt#eq-5.52@L2924-L2924
DISPOSITION: NODE lem:5.18#metric-upper
REASON: (5.52)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:5.19
KIND: proposition
SOURCE: source/paper.txt#prop-5.19@L2926-L2934
DISPOSITION: NODE prop:5.19
REASON: Prop 5.19 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.53
KIND: display
SOURCE: source/paper.txt#eq-5.53@L2933-L2933
DISPOSITION: NODE prop:5.19
REASON: conclusion (5.53)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2935
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.19@L2935-L3075
DISPOSITION: NODE prop:5.19#energy-method, prop:5.19#first-moment, prop:5.19#second-moment, prop:5.19#energy-moment, prop:5.19#paley-zygmund, prop:5.19#gamma-n, prop:5.19#limsup-event, prop:5.19#weak-limit, prop:5.19#finite-energy, prop:5.19#support, prop:5.19#exponent-ineq, def:nu-n, def:Gamma-n
REASON: proof of Prop 5.19: Frostman measure construction and weak limit
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.54
KIND: display
SOURCE: source/paper.txt#eq-5.54@L2938-L2938
DISPOSITION: NODE eq:5.54
REASON: Delta-energy (5.54)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2940:MP10
KIND: citation
SOURCE: source/paper.txt#cite-mp10@L2940-L2942
DISPOSITION: NODE ext:mp10-thm4.27
REASON: cited energy method
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2944:Bef08
KIND: citation
SOURCE: source/paper.txt#cite-bef08@L2944-L2945
DISPOSITION: EXCLUDED
REASON: citation used only for attribution of the construction ('as is done, e.g., in [Bef08, HMP10, MWW16]'); the construction itself is modelled in prop:5.19 steps, with ext:mww16-prop4.8 the single cited reference used
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.55
KIND: display
SOURCE: source/paper.txt#eq-5.55@L2951-L2951
DISPOSITION: NODE def:nu-n
REASON: measures nu_n (5.55)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.56
KIND: display
SOURCE: source/paper.txt#eq-5.56@L2959-L2959
DISPOSITION: NODE prop:5.19#first-moment
REASON: (5.56)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.58
KIND: display
SOURCE: source/paper.txt#eq-5.58@L3042-L3042
DISPOSITION: NODE prop:5.19#energy-moment
REASON: (5.58) expected energy
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L3047:MWW16
KIND: citation
SOURCE: source/paper.txt#cite-mww16@L3047-L3047
DISPOSITION: NODE ext:mww16-prop4.8
REASON: cited proof of the Frostman construction (SOURCE_GAP S3-22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.59
KIND: display
SOURCE: source/paper.txt#eq-5.59@L3062-L3062
DISPOSITION: NODE def:Gamma-n, prop:5.19#gamma-n
REASON: events Gamma_n (5.59)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:5.20
KIND: proposition
SOURCE: source/paper.txt#prop-5.20@L3076-L3079
DISPOSITION: NODE prop:5.20
REASON: Prop 5.20 statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.60
KIND: display
SOURCE: source/paper.txt#eq-5.60@L3078-L3078
DISPOSITION: NODE prop:5.20
REASON: conclusion (5.60)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3080
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.20@L3080-L3104
DISPOSITION: NODE prop:5.20#large-s, prop:5.20#weyl-reduction, prop:5.20#abs-cont
REASON: proof of Prop 5.20 (AUTO-8, S3-24, S3-25)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:5.61
KIND: display
SOURCE: source/paper.txt#eq-5.61@L3094-L3094
DISPOSITION: NODE prop:5.20#weyl-reduction
REASON: (5.61)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3105
KIND: proof-region
SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3117
DISPOSITION: NODE thm:1.2#proof-lower-euclid, thm:1.2#proof-lower-quantum, thm:1.2#proof-lower-event, thm:1.2#proof-lower-alpha-range
REASON: proof of Thm 1.2, lower bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L3112:GP19b
KIND: citation
SOURCE: source/paper.txt#cite-gp19b@L3112-L3113
DISPOSITION: NODE ext:gp19b-prop2.5
REASON: cited comparison of dimensions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3118
KIND: proof-region
SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
DISPOSITION: NODE thm:1.1#proof-lower-euclid, thm:1.1#proof-lower-quantum, thm:1.1#proof-lower-monotone
REASON: proof of Thm 1.1, lower bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2201:parameter-recall
KIND: proof-region
SOURCE: source/paper.txt#S-threshold@L2201-L2210
DISPOSITION: NODE def:S-threshold
REASON: recall of A, L, K and of S = S_A (Lemma 4.15); parameter-choice node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2232:frostman-remark
KIND: proof-region
SOURCE: source/paper.txt#remark-frostman@L2231-L2234
DISPOSITION: EXCLUDED
REASON: exposition: announces the Frostman argument of Section 5.3 and the case s > S
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2244:prop53-motivation
KIND: proof-region
SOURCE: source/paper.txt#prop53-motivation@L2244-L2251
DISPOSITION: EXCLUDED
REASON: exposition: purpose of Prop 5.3 and the reason for B_{7/8}(0); the argument is Prop 5.20
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2258:proof-outline
KIND: proof-region
SOURCE: source/paper.txt#sec5-outline@L2258-L2306
DISPOSITION: EXCLUDED
REASON: outline of Sections 5.1 and 5.2 (spec section 7: outline text); each claim is proved and modelled in the nodes of the lemmas (5.5-5.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2365:K-independence
KIND: proof-region
SOURCE: source/paper.txt#K-independence@L2365-L2368
DISPOSITION: NODE lem:5.7
REASON: remark that R does not depend on K (truncation on E_low); recorded in the statement of lem:5.7 and in def:K-choice
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2430:K-choice
KIND: proof-region
SOURCE: source/paper.txt#K-choice@L2430-L2434
DISPOSITION: NODE def:K-choice
REASON: choice of K after R
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2837:perfect-point-char
KIND: claim
SOURCE: source/paper.txt#eq-5.44@L2837-L2841
DISPOSITION: NODE def:perfect-pts
REASON: sequence characterization of P
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2871:thick-part
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.18@L2871-L2889
DISPOSITION: NODE lem:5.18#circle-avg-modulus, lem:5.18#circle-avg-transfer, lem:5.18#thick
REASON: second part of Lemma 5.18: P subset T^alpha
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2890:metric-thick-part
KIND: proof-region
SOURCE: source/paper.txt#proof-lem-5.18@L2890-L2925
DISPOSITION: NODE lem:5.18#N-choice, lem:5.18#metric-lower, lem:5.18#metric-upper, lem:5.18#metric-thick
REASON: third part of Lemma 5.18: P subset T-hat^alpha
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2996:eq-5.57
KIND: display
SOURCE: source/paper.txt#eq-5.57@L2962-L3003
DISPOSITION: NODE prop:5.19#second-moment, prop:5.19#exponent-ineq
REASON: second moment (5.57) (not in the mechanical inventory) and the exponent inequality L3000-L3003
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3046:frostman-glue
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.19@L3046-L3049
DISPOSITION: NODE prop:5.19#weak-limit, ext:mww16-prop4.8
REASON: 'the usual argument' reference to [MWW16, Prop 4.8] (SOURCE_GAP S3-22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3050:paley-zygmund
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.19@L3050-L3057
DISPOSITION: NODE prop:5.19#paley-zygmund, ext:standard-paley-zygmund
REASON: Chebyshev and Paley-Zygmund
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3063:gamma-limsup
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.19@L3063-L3066
DISPOSITION: NODE prop:5.19#limsup-event
REASON: Gamma_n infinitely often has positive probability, F_C on Gamma
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3064:prokhorov-limit
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.19@L3064-L3075
DISPOSITION: NODE prop:5.19#weak-limit, prop:5.19#finite-energy, prop:5.19#support, ext:standard-prokhorov, ext:standard-portmanteau
REASON: weak limit, finite energy and support in P
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3084:ball-containment
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.20@L3084-L3086
DISPOSITION: NODE prop:5.20#large-s
REASON: F_s implies B_s subset B_{7/8}(0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L3095:abs-cont-paragraph
KIND: proof-region
SOURCE: source/paper.txt#proof-prop-5.20@L3095-L3104
DISPOSITION: NODE prop:5.20#abs-cont
REASON: locality and absolute continuity paragraph (S3-25 gap)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2686:geometry-claim
KIND: claim
SOURCE: source/paper.txt#proof-lem-5.13@L2686-L2690
DISPOSITION: NODE lem:5.13#geometry
REASON: disjointness claim of Lemma 5.13 (S3-13 F)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L3122
KIND: heading
SOURCE: source/paper.txt#inv-inv-heading-L3122@L3122-L3122
DISPOSITION: EXCLUDED
REASON: section heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:heading:L3127
KIND: heading
SOURCE: source/paper.txt#inv-inv-heading-L3127@L3127-L3127
DISPOSITION: EXCLUDED
REASON: section heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.1
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.1@L3132-L3134
DISPOSITION: NODE lem:6.1, lem:6.1#route-paper, lem:6.1#route-bump
REASON: statement node with both routes (AUTO-7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3136
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3136@L3136-L3151
DISPOSITION: NODE lem:6.1#EC-positive, lem:6.1#paper-shift, lem:6.1#paper-abscont, lem:6.1#bump-choice, lem:6.1#bump-length, lem:6.1#bump-distance, lem:6.1#bump-abscont, lem:6.1#route-paper, lem:6.1#route-bump
REASON: proof of Lemma 6.1 split into the shared positivity step and the literal (S4-01 gap) and adopted bump routes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.1
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.1@L3143-L3143
DISPOSITION: NODE lem:6.1#paper-shift, lem:6.1#bump-choice
REASON: the shift h~: literal constant (source gap) and the bump version
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:heading:L3153
KIND: heading
SOURCE: source/paper.txt#inv-inv-heading-L3153@L3153-L3153
DISPOSITION: EXCLUDED
REASON: section heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.2
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.2@L3164-L3164
DISPOSITION: NODE lem:6.2
REASON: Lemma 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.2
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.2@L3166-L3166
DISPOSITION: NODE lem:6.2
REASON: statement display of Lemma 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3174
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3174@L3174-L3211
DISPOSITION: NODE eq:6.3, lem:6.2#squares, lem:6.2#chain-triangle, eq:6.4, eq:6.5, lem:6.2#chain, eq:6.6, lem:6.2#moment, lem:6.2#measurable
REASON: proof of Lemma 6.2: application of DFG+19 Lemma 3.20, chaining combinatorics, tail to moment
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.3
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.3@L3179-L3179
DISPOSITION: NODE eq:6.3
REASON: display (6.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.4
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.4@L3190-L3190
DISPOSITION: NODE eq:6.4
REASON: display (6.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.5
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.5@L3203-L3203
DISPOSITION: NODE eq:6.5
REASON: display (6.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.6
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.6@L3209-L3209
DISPOSITION: NODE eq:6.6
REASON: display (6.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.3
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.3@L3215-L3215
DISPOSITION: NODE lem:6.3
REASON: Lemma 6.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.7
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.7@L3218-L3218
DISPOSITION: NODE lem:6.3
REASON: statement display of Lemma 6.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3226
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3226@L3226-L3243
DISPOSITION: NODE lem:6.3#invariance, eq:6.9, lem:6.3#bm-moment, lem:6.3#holder
REASON: proof of Lemma 6.3: reduction, Weyl split, Brownian moment, Holder
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.8
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.8@L3230-L3230
DISPOSITION: NODE lem:6.3#invariance
REASON: display (6.8): reduced quantity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.9
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.9@L3235-L3235
DISPOSITION: NODE eq:6.9
REASON: display (6.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:heading:L3244
KIND: heading
SOURCE: source/paper.txt#inv-inv-heading-L3244@L3244-L3244
DISPOSITION: EXCLUDED
REASON: section heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.4
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.4@L3249-L3249
DISPOSITION: NODE lem:6.4
REASON: Lemma 6.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.10
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.10@L3255-L3255
DISPOSITION: NODE lem:6.4
REASON: statement display of Lemma 6.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.5
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.5@L3260-L3260
DISPOSITION: NODE lem:6.5
REASON: Lemma 6.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.11
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.11@L3265-L3265
DISPOSITION: NODE lem:6.5
REASON: statement display of Lemma 6.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.6
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.6@L3277-L3277
DISPOSITION: NODE lem:6.6
REASON: Lemma 6.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.12
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.12@L3280-L3280
DISPOSITION: NODE lem:6.6
REASON: statement display of Lemma 6.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3283
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3283@L3283-L3293
DISPOSITION: NODE lem:6.6#cauchy-estimate, lem:6.6#induction, ext:standard-harmonic-gradient
REASON: proof of Lemma 6.6 (the m = 1 case cites the standard gradient estimate)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.13
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.13@L3290-L3290
DISPOSITION: NODE lem:6.6#induction
REASON: display (6.13): induction step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3295
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3295@L3295-L3371
DISPOSITION: NODE eq:6.14, lem:A.2#zero-boundary, eq:6.15, eq:6.16, eq:6.19, eq:6.20, lem:6.5#borell-tis, eq:6.21, lem:6.5#prob-from-as
REASON: proof of Lemma 6.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.14
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.14@L3303-L3303
DISPOSITION: NODE eq:6.14
REASON: display (6.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.15
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.15@L3313-L3313
DISPOSITION: NODE eq:6.15
REASON: display (6.15)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.16
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.16@L3319-L3319
DISPOSITION: NODE eq:6.16
REASON: display (6.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.17
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.17@L3323-L3323
DISPOSITION: NODE eq:6.16
REASON: display (6.17) grouped with (6.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.18
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.18@L3326-L3326
DISPOSITION: NODE eq:6.16
REASON: display (6.18) grouped with (6.16)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.19
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.19@L3332-L3332
DISPOSITION: NODE eq:6.19
REASON: display (6.19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.20
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.20@L3349-L3349
DISPOSITION: NODE eq:6.20
REASON: display (6.20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3355:Bor75
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3355-Bor75@L3355-L3355
DISPOSITION: NODE ext:at07-borell-tis
REASON: Borell-TIS inequality cited with [AT07]; one external node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3356:AT07
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3356-AT07@L3356-L3356
DISPOSITION: NODE ext:at07-borell-tis
REASON: [AT07, Theorem 2.1.1]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.21
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.21@L3367-L3367
DISPOSITION: NODE eq:6.21
REASON: display (6.21)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3372
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3372@L3372-L3378
DISPOSITION: NODE lem:6.4#plane-ac, lem:6.4#rn-product, lem:6.4#transfer, lem:6.4
REASON: proof of Lemma 6.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:heading:L3379
KIND: heading
SOURCE: source/paper.txt#inv-inv-heading-L3379@L3379-L3379
DISPOSITION: EXCLUDED
REASON: section heading (structure only)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.7
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.7@L3387-L3387
DISPOSITION: NODE lem:6.7
REASON: Lemma 6.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3391
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3391@L3391-L3399
DISPOSITION: NODE lem:6.7#orthogonal-independence, lem:6.7#bm-increments, lem:6.7#determination
REASON: proof of Lemma 6.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3393:DMS14
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3393-DMS14@L3393-L3393
DISPOSITION: NODE ext:dms14-lem4.9
REASON: [DMS14, Lemma 4.9]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.22
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.22@L3426-L3426
DISPOSITION: NODE eq:6.22
REASON: display (6.22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.8
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.8@L3431-L3431
DISPOSITION: NODE lem:6.8
REASON: Lemma 6.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3436
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3436@L3436-L3439
DISPOSITION: NODE lem:6.8, prop:4.8#invariance-reduction
REASON: proof of Lemma 6.8: invariance reduction and Lemma 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.23
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.23@L3462-L3462
DISPOSITION: NODE eq:6.23
REASON: display (6.23)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.9
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.9@L3467-L3467
DISPOSITION: NODE lem:6.9
REASON: Lemma 6.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.24
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.24@L3476-L3476
DISPOSITION: NODE lem:6.9
REASON: statement display of Lemma 6.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3482
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3482@L3482-L3511
DISPOSITION: NODE lem:6.9#choose-A, lem:6.9#markov-conditional
REASON: proof of Lemma 6.9
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.10
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.10@L3513-L3513
DISPOSITION: NODE lem:6.10
REASON: Lemma 6.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3518
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3518@L3518-L3540
DISPOSITION: NODE lem:6.10#abc, lem:6.10#markov-cond
REASON: proof of Lemma 6.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.25
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.25@L3564-L3564
DISPOSITION: NODE eq:6.25
REASON: display (6.25)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.11
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.11@L3571-L3571
DISPOSITION: NODE lem:6.11
REASON: Lemma 6.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3576
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3576@L3576-L3589
DISPOSITION: NODE lem:6.11#cond-a, lem:6.11#cond-bcde
REASON: proof of Lemma 6.11
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.26
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.26@L3599-L3599
DISPOSITION: NODE eq:6.26
REASON: display (6.26)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.27
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.27@L3609-L3609
DISPOSITION: NODE eq:6.26
REASON: display (6.27) grouped with (6.26) (annuli and radii)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.28
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.28@L3620-L3620
DISPOSITION: NODE prop:4.8#E-dagger
REASON: display (6.28): definition of E^dagger
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.29
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.29@L3627-L3627
DISPOSITION: NODE eq:6.29
REASON: display (6.29)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.12
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.12@L3628-L3629
DISPOSITION: NODE lem:6.12
REASON: Lemma 6.12 (label split over L3628-L3629)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3634
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3634@L3634-L3656
DISPOSITION: NODE eq:6.30, eq:6.31, lem:6.12
REASON: proof of Lemma 6.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.30
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.30@L3640-L3640
DISPOSITION: NODE eq:6.30
REASON: display (6.30)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.31
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.31@L3651-L3651
DISPOSITION: NODE eq:6.31
REASON: display (6.31)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.32
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.32@L3661-L3661
DISPOSITION: NODE prop:4.8#E-circ
REASON: display (6.32): definition of E^circ
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.33
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.33@L3665-L3665
DISPOSITION: NODE eq:6.33
REASON: display (6.33)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:6.13
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-6.13@L3668-L3668
DISPOSITION: NODE lem:6.13
REASON: Lemma 6.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3675
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-proof-L3675@L3675-L3684
DISPOSITION: NODE lem:6.13#gaussian-window, lem:6.13#bridge
REASON: proof of Lemma 6.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.34
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.34@L3694-L3694
DISPOSITION: NODE eq:6.34
REASON: display (6.34)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.36
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.36@L3748-L3748
DISPOSITION: NODE eq:6.36
REASON: display (6.36)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:6.37
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-6.37@L3778-L3778
DISPOSITION: NODE eq:6.37
REASON: display (6.37)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3793:She07
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3793-She07@L3793-L3793
DISPOSITION: EXCLUDED
REASON: attribution only ('more detail can be found in [She07, SS13, DS11, ...]'); no statement used
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:A.1
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-A.1@L3802-L3802
DISPOSITION: NODE app:A#gff-def
REASON: Dirichlet inner product (A.1), part of the definition of H(U) and of the GFF
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:A.2
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-A.2@L3816-L3816
DISPOSITION: NODE app:A#gff-def
REASON: formal sum (A.2) defining the zero-boundary GFF
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3834:MS17
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3834-MS17@L3834-L3834
DISPOSITION: NODE app:A#gff-def, asm:setting
REASON: [MS17, Section 2.2] definition of the whole-plane GFF modulo constants: part of the GFF definition node; the normalised field is the field of asm:setting
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3838:DS11
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3838-DS11@L3838-L3838
DISPOSITION: NODE app:A#circleavg-def, ext:ds11-circleavg
REASON: [DS11, Section 3.1] circle averages
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3842:DS11
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3842-DS11@L3842-L3842
DISPOSITION: NODE app:A#circleavg-def, ext:ds11-circleavg
REASON: [DS11, Section 3.1] continuous modification
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3844:DS11
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3844-DS11@L3844-L3844
DISPOSITION: NODE app:A#circleavg-def, ext:ds11-circleavg
REASON: [DS11, Section 3.1] covariance of the circle-average process
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3869:She07
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3869-She07@L3869-L3869
DISPOSITION: EXCLUDED
REASON: [She07, Section 2.6] zero-boundary Markov property; background only. The proofs cite the whole-plane version Lemma A.1 (ext:gms19-lem2.2); the zero-boundary GFF Markov property is built into that statement (feeds no root separately)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3875:GMS19
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3875-GMS19@L3875-L3875
DISPOSITION: NODE ext:gms19-lem2.2
REASON: [GMS19, Lemma 2.2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:A.1
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-A.1@L3876-L3876
DISPOSITION: NODE lem:A.1
REASON: Lemma A.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3886:MS17
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3886-MS17@L3886-L3886
DISPOSITION: NODE ext:ms17-prop2.9
REASON: [MS17, Proposition 2.9]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:A.2
KIND: lemma
SOURCE: source/paper.txt#inv-inv-lemma-A.2@L3887-L3887
DISPOSITION: NODE lem:A.2, lem:A.2#normalised
REASON: Lemma A.2 with the normalisation step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:A.3
KIND: display
SOURCE: source/paper.txt#inv-inv-eq-A.3@L3894-L3894
DISPOSITION: NODE lem:A.2
REASON: display (A.3): the two RN densities in the conclusion of Lemma A.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3170:eta-remark
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3170-eta-remark@L3170-L3172
DISPOSITION: EXCLUDED
REASON: remark: expectation that Lemma 6.2 holds for eta < 4 d_gamma/gamma^2 (exposition; not used)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3123:section-intro
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3123-section-intro@L3123-L3125
DISPOSITION: EXCLUDED
REASON: section introduction (outline of Sections 6.1-6.4; exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3128:sec6.1-intro
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3128-sec6.1-intro@L3128-L3131
DISPOSITION: EXCLUDED
REASON: remark that condition 3 is the only condition with uniformly positive probability (exposition; the use is in Lemma 6.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3183:maximal-squares
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3183-maximal-squares@L3183-L3198
DISPOSITION: NODE lem:6.2#squares
REASON: maximal squares and counting claims in the proof of Lemma 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3270:lemma-6.5-idea
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3270-lemma-6.5-idea@L3270-L3276
DISPOSITION: EXCLUDED
REASON: proof idea paragraph of Lemma 6.5 (exposition; the proof is at L3295 ff.)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3341:inf-positive
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3341-inf-positive@L3339-L3350
DISPOSITION: NODE eq:6.20
REASON: a.s. positivity of inf_f M~_f from (6.18), (6.19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3354:borell-tis-use
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3354-borell-tis-use@L3354-L3358
DISPOSITION: NODE lem:6.5#borell-tis
REASON: application of Borell-TIS to the Gaussian process (h ring, psi f)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3381:reduce-K
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3381-reduce-K@L3381-L3384
DISPOSITION: NODE prop:4.8#reduce-K
REASON: it suffices to prove Prop 4.8 with K = A
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3400:apply-6.7
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3400-apply-6.7@L3400-L3419
DISPOSITION: NODE prop:4.8#apply-6.7
REASON: application of Lemma 6.7 to the rescaled field and the plan of the four sub-events
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3421:E3-def
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3421-E3-def@L3421-L3425
DISPOSITION: NODE prop:4.8#E-3, eq:6.22
REASON: definition of E^3_{z,j} and its measurability
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3441:E-in-def
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3441-E-in-def@L3441-L3455
DISPOSITION: NODE prop:4.8#E-in
REASON: definition of E^in_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3456:E-in-msrble
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3456-E-in-msrble@L3456-L3463
DISPOSITION: NODE eq:6.23
REASON: measurability of E^in_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3541:E-out-def
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3541-E-out-def@L3541-L3559
DISPOSITION: NODE prop:4.8#E-out
REASON: definition of E^out_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3560:E-out-msrble
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3560-E-out-msrble@L3560-L3565
DISPOSITION: NODE eq:6.25
REASON: measurability of E^out_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3591:annuli-def
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3591-annuli-def@L3591-L3611
DISPOSITION: NODE eq:6.26
REASON: definition of M_j and the annuli A^m_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3612:E-dagger-def
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3612-E-dagger-def@L3612-L3626
DISPOSITION: NODE prop:4.8#E-dagger, prop:4.8#zeta-choice
REASON: choice of zeta and definition of E^dagger_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3657:E-circ-def
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3657-E-circ-def@L3657-L3664
DISPOSITION: NODE prop:4.8#E-circ
REASON: definition of E^circ_{z,j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3686:reduce-K-2
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3686-reduce-K-2@L3686-L3688
DISPOSITION: NODE prop:4.8#reduce-K
REASON: restatement of the reduction to K = A at the start of 6.4.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3696:independence
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3696-independence@L3696-L3699
DISPOSITION: NODE prop:4.8#independence
REASON: independence of E^circ from the other four sub-events (6.23), (6.25), (6.29), (6.33), Lemma 6.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3700:eq-6.35
KIND: display
SOURCE: source/paper.txt#inv-inv-L3700-eq-6.35@L3700-L3706
DISPOSITION: NODE eq:6.35, prop:4.8#param-order
REASON: the (unnumbered in the inventory) display (6.35) and the choice of A, L
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3707:inclusion
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3707-inclusion@L3707-L3723
DISPOSITION: NODE prop:4.8#inclusion, prop:4.8#incl-cond1, prop:4.8#incl-direct, prop:4.8#incl-cond7
REASON: inclusion E~_{z,j}(A,L) in E_{z,j}(A',L) intersect H^out intersect H^in: conditions 1, 3, 4, 5, 7, 8, 9, 10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3724:cond2
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3724-cond2@L3724-L3733
DISPOSITION: NODE prop:4.8#incl-cond2
REASON: condition 2 on E~ with larger A~
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3734:cond6
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3734-cond6@L3734-L3785
DISPOSITION: NODE prop:4.8#incl-cond6, eq:6.36, eq:6.37
REASON: condition 6 on E~ via the annuli; AUTO-4 weakened (S2-F2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3786:E-z0
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3786-E-z0@L3786-L3790
DISPOSITION: NODE prop:4.8#E-z0
REASON: the scale-0 event E_{z,0}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3379:prop-4.8-proof
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3379-prop-4.8-proof@L3379-L3790
DISPOSITION: NODE prop:4.8#proof
REASON: the proof of Proposition 4.8 as a whole: assembly node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3791:appendix-intro
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3791-appendix-intro@L3791-L3796
DISPOSITION: EXCLUDED
REASON: appendix introduction (exposition and references)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3797:gff-definition
KIND: definition
SOURCE: source/paper.txt#inv-inv-L3797-gff-definition@L3797-L3833
DISPOSITION: NODE app:A#gff-def, asm:setting
REASON: definition of the zero-boundary and whole-plane GFF, Hilbert spaces H(U), H(C): app:A#gff-def carries the definition; asm:setting covers only the normalised whole-plane field (base IsNormalizedWPGFF)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3836:circleavg-def
KIND: definition
SOURCE: source/paper.txt#inv-inv-L3836-circleavg-def@L3836-L3846
DISPOSITION: NODE app:A#circleavg-def
REASON: definition of circle averages and their continuous modification (S4-06)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3848:app-invariance
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3848-app-invariance@L3848-L3850
DISPOSITION: NODE app:A#invariance
REASON: scale and translation invariance modulo constants
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3853:app-bm
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3853-app-bm@L3853-L3855
DISPOSITION: NODE app:A#circleavg-bm
REASON: two-sided Brownian motion in log radius
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3856:app-variance
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3856-app-variance@L3856-L3858
DISPOSITION: NODE app:A#circleavg-variance
REASON: variance log r^{-1} + O(1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3859:restrictions
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3859-restrictions@L3859-L3864
DISPOSITION: NODE lem:A.1, lem:6.7#determination
REASON: definition of the restriction h|_V and the closed-set sigma-algebra convention sigma(h|_K) = intersection over eps of sigma(h|_{B_eps(K)}); used by the statements of Lemma A.1 ('determined by h|_{C minus V}') and Lemma 6.7 and in (6.22)-(6.25); the closed-set form is the content of S4-09 (recorded in the nodes' NOTEs)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3865:markov-zero-boundary
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3865-markov-zero-boundary@L3865-L3873
DISPOSITION: EXCLUDED
REASON: zero-boundary Markov property [She07, Section 2.6]: background statement; the proofs cite Lemma A.1 for the whole-plane field
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3883:abs-cont-intro
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3883-abs-cont-intro@L3883-L3886
DISPOSITION: EXCLUDED
REASON: introductory sentences of the Absolute continuity paragraph (exposition; the statement is Lemma A.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3153:sec6.2-intro
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3153-sec6.2-intro@L3153-L3163
DISPOSITION: EXCLUDED
REASON: introduction of Section 6.2 (exposition; what is needed from [DFG+19])
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3244:sec6.3-intro
KIND: proof-region
SOURCE: source/paper.txt#inv-inv-L3244-sec6.3-intro@L3245-L3248
DISPOSITION: EXCLUDED
REASON: introduction of Section 6.3 (exposition)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3176:DFG19
KIND: citation
SOURCE: source/paper.txt#inv-inv-cite-L3176-DFG19@L3176-L3178
DISPOSITION: NODE ext:dfg19-lem3.20, eq:6.3
REASON: [DFG+19, Lemma 3.20] (not in the mechanical inventory): the polynomially-high-probability bound used for (6.3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3297:zero-boundary-A2
KIND: claim
SOURCE: source/paper.txt#inv-inv-L3297-zero-boundary-A2@L3297-L3302
DISPOSITION: NODE lem:A.2#zero-boundary, eq:6.14
REASON: 'zero-boundary GFF analog of Lemma A.2' invoked in the proofs of Lemmas 6.4, 6.5 (S4-G11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:orch:aux:nonvacuity
KIND: claim
SOURCE: source/paper.txt#thm1.5@L423-L426
DISPOSITION: NODE aux:nonvacuity
REASON: theorem node without its own inventory line: Non-vacuity of the standing hypotheses
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:dg-dgamma-gt-two
KIND: citation
SOURCE: external:DG18#dgamma-gt-two
DISPOSITION: NODE ext:dg-dgamma-gt-two
REASON: external input invoked by a consumer proof: [DG18] the LQG dimension exponent satisfies d_gamma > 2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:base-normalized-wpgff
KIND: citation
SOURCE: external:base-LQGMetric#normalized-wpgff
DISPOSITION: NODE ext:base-normalized-wpgff
REASON: external input invoked by a consumer proof: Base library: existence of a normalized whole-plane GFF (unit-circle average 0)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:base-circleavg-version
KIND: citation
SOURCE: external:base-LQGMetric#circleavg-version
DISPOSITION: NODE ext:base-circleavg-version
REASON: external input invoked by a consumer proof: Base/KPZ: existence of a continuous circle-average version of a distribution-valued random field
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:aux:thm2.9-nonvacuity#h2-trivial
KIND: claim
SOURCE: source/paper.txt#thm-2.9-42@L1040-L1048
DISPOSITION: NODE aux:thm2.9-nonvacuity#h2-trivial
REASON: step node without its own inventory line: Hypothesis (2) for F=univ is trivial
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:dfg19-prop3.9
KIND: citation
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-diam-moment@L1747-L1754
DISPOSITION: NODE ext:dfg19-prop3.9
REASON: external input invoked by a consumer proof: [DFG+19, Prop 3.9]: moment bound for D_h-diameters
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:dfg19-prop3.1
KIND: citation
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-two-set-dist@L1414-L1421
DISPOSITION: NODE ext:dfg19-prop3.1
REASON: external input invoked by a consumer proof: [DFG+19, Prop 3.1]: two-set distance and its negative moments
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:dfg19-thm1.7
KIND: citation
SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L457
DISPOSITION: NODE ext:dfg19-thm1.7
REASON: external input invoked by a consumer proof: [DFG+19, Thm 1.7]: optimal Holder exponents
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-hausdorff-covering
KIND: citation
SOURCE: external:standard#hausdorff-covering
DISPOSITION: NODE ext:standard-hausdorff-covering
REASON: external input invoked by a consumer proof: Hausdorff dimension: countable stability and covers at a sequence of scales
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:ext:standard-lebesgue-differentiation
KIND: citation
SOURCE: external:standard#lebesgue-differentiation
DISPOSITION: NODE ext:standard-lebesgue-differentiation
REASON: external input invoked by a consumer proof: Lebesgue differentiation: locally Lipschitz functions are differentiable a.e.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:prop:5.19#dim-conclusion
KIND: claim
SOURCE: source/paper.txt#proof-prop-5.19@L3072-L3075
DISPOSITION: NODE prop:5.19#dim-conclusion
REASON: step node without its own inventory line: Frostman closure: on Gamma, nu is a nontrivial finite measure on P of finite Delta-energy, so dim_H P >= Delta and F_C holds
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet

ITEM: inv:orch:lem:5.14#hyp-monotone
KIND: claim
SOURCE: source/paper.txt#eq-5.41@L2810-L2817
DISPOSITION: NODE lem:5.14#hyp-monotone
REASON: step node without its own inventory line: Index monotonicity of the hypothesis event of Lemma 5.14 and 5.15
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-b1a3465a
REVIEWER: reviewer-global/sonnet
