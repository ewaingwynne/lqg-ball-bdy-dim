# Proof dependency database: The dimension of the boundary of a Liouville quantum gravity metric ball

GRAPH_VERSION: 4
ROOTS: thm:1.1.euclid, thm:1.1.euclid.ae-le, thm:1.1.euclid.lower, thm:1.1.quantum, thm:1.1.quantum.ae-le, thm:1.1.quantum.lower, thm:1.1.sqrt83, thm:1.2.euclid.metric, thm:1.2.euclid.metric.ae-le, thm:1.2.euclid.metric.lower, thm:1.2.euclid.both, thm:1.2.euclid.both.ae-le, thm:1.2.euclid.both.lower, thm:1.2.quantum.metric, thm:1.2.quantum.metric.ae-le, thm:1.2.quantum.metric.lower, thm:1.2.quantum.both, thm:1.2.quantum.both.ae-le, thm:1.2.quantum.both.lower, thm:1.2.empty, thm:1.5, aux:nonvacuity, aux:xi-mem-interval, thm:2.9.alpha, thm:2.9.full, aux:thm2.9-nonvacuity
CORPUS: source/paper.txt sha256:9c4c30d2dedd2f849ee449e7d19159265b8c940ace2ed89ff45921d5effd3490; formulas source/arxiv-src/lqg-ball-bdy-final.tex sha256:9607871ee7434f60325ea75d43e90c829138c53310d1df4ab3a41e0a1ba39f75; cited inputs in source/secondary (hashes in source/SHA256SUMS); repair records for SOURCE_GAP and adopted re-route steps review/source-audit/S1.md, S2.md, S3.md, S4.md (hashes in graph/EXTRACTION_SPEC.md §2)
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R7, AUTO-1-AUTO-8, source findings S1-S4)
STANDING_ASSUMPTIONS: asm:setting
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); results formalized in the base LQGMetric library or the KPZ dependency are ext:dfg19-*, ext:gp19b-*, ext:kpz-* leaves; adopted re-routes are KIND route alternatives beside the source's route
FROZEN_ANCHORS: thm:1.1.euclid, thm:1.1.euclid.ae-le, thm:1.1.euclid.lower, thm:1.1.quantum, thm:1.1.quantum.ae-le, thm:1.1.quantum.lower, thm:1.1.sqrt83, thm:1.2.euclid.metric, thm:1.2.euclid.metric.ae-le, thm:1.2.euclid.metric.lower, thm:1.2.euclid.both, thm:1.2.euclid.both.ae-le, thm:1.2.euclid.both.lower, thm:1.2.quantum.metric, thm:1.2.quantum.metric.ae-le, thm:1.2.quantum.metric.lower, thm:1.2.quantum.both, thm:1.2.quantum.both.ae-le, thm:1.2.quantum.both.lower, thm:1.2.empty, thm:1.5, aux:nonvacuity, aux:xi-mem-interval, thm:2.9.alpha, thm:2.9.full, aux:thm2.9-nonvacuity, def:ballBdy, def:esssupP, def:supDistBall, def:metricThickPts, def:genBdySet
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:813cf17d536cbd431ce87b2d7018bd472d71476cf824fb584783b0705bb12966
WRITER: orchestrator/opus-5.5/session-b1a3465a
GLOBAL_REVIEWER: reviewer-global/sonnet
GLOBAL_REVIEW_REF: graph/reviews/global.review.md

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are initialized planning metadata and are not evaluated here.

## Nodes
NODE: asm:setting
KIND: assumption
TITLE: Standing setting of the paper: gamma-LQG metric D_h, normalized whole-plane GFF h
STATEMENT_SOURCE: source/paper.txt#setting@L169-L196
PROOF_SOURCE: -
CONTRACT_ID: S1.setting
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ ∈ (0,2); D is the γ-LQG metric of Definition 1.4 for U = C (base IsStrongLQGMetric; existence and uniqueness is thm:1.5); h is a whole-plane GFF normalized so that the circle average over the unit circle is 0 (base IsNormalizedWPGFF); ξ = γ/d_γ and Q = 2/γ + γ/2 as in (1.3) with d_γ the LQG dimension exponent (base dGamma); B_s = B_s(0; D_h) for s > 0
SOURCE_QUANTIFIERS: γ; D; (Ω,P,h); s
SOURCE_CONCLUSION: none (standing assumption bundle)
CONSTANT_SCOPE: none; ξ, Q, d_γ depend only on γ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: ASSUMED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covers Definitions 1.3, 1.4, (1.13), (1.14), (1.15) (paper.txt L374-L421; Def 1.3 internal metric, Axioms I-IV) and (1.3). Per R1/S1-13 the base metric is the whole-plane U = C one with Axiom IV for affine maps only; nothing in the corpus needs more (S1-13). The multiplicative constant of D (L435-L439) plays no role since every statement quantifies over all D. Other U follow by absolute continuity (L189-L190, exposition, unused). Not a theorem; consumed by every non-parameter-only node.

NODE: def:ballBdy
KIND: definition
TITLE: Boundary of the D_h-ball B_s
STATEMENT_SOURCE: source/paper.txt#ball-bdy@L195-L196
PROOF_SOURCE: -
CONTRACT_ID: paper.BallBdy
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D a continuous metric on C; s > 0
SOURCE_QUANTIFIERS: D; s
SOURCE_CONCLUSION: ∂B_s := boundary (Euclidean frontier) of the open D-ball {w : D(0,w) < s}
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Defs/BallBdy.lean
FROZEN_DECL: LQGBallBdyDim.ballBdy
FROZEN_ANCHOR_ID: def.BallBdy.v1
FROZEN_ABI_SHA256: 013ce982ae2560a90d967bb2723eaeaf8acb8f0156719f47bce0bfb55bd8eb01
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Source states B_s = B_s(0;D_h) is the D_h-ball of radius s (open ball by the notation L469-L471 of tex, S1-01); the boundary is the frontier. The identity ∂B_s = {D(0,.) = s} a.s. is not stated in the source (S1-01); it is a repair needed by Lemma 2.1 and the lower bound, owned where used (B, D).

NODE: def:esssupP
KIND: definition
TITLE: Essential supremum (1.5), outer-measure form
STATEMENT_SOURCE: source/paper.txt#esssup@L197-L199
PROOF_SOURCE: -
CONTRACT_ID: paper.EsssupP
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a function Ω → [0,∞]; P a measure
SOURCE_QUANTIFIERS: P; X
SOURCE_CONCLUSION: ess sup X = sup{x : P[x ≤ X] > 0}, with P applied as an outer measure and values in [0,∞] (R2)
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Defs/EsssupP.lean
FROZEN_DECL: LQGBallBdyDim.esssupP
FROZEN_ANCHOR_ID: def.EsssupP.v1
FROZEN_ABI_SHA256: a6e7fa363b56815559e80f0571f75b30807b8c70b65c49892b64b0afbd732f0a
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Literal (1.5) with the outer measure because dimensions of random sets are not shown measurable (R2, S1-03).

NODE: def:supDistBall
KIND: definition
TITLE: Supremum of D(u,v) over u,v in B_eps(z)
STATEMENT_SOURCE: source/paper.txt#sup-dist-ball@L314-L319
PROOF_SOURCE: -
CONTRACT_ID: paper.SupDistBall
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D a continuous metric; z ∈ C; ε > 0
SOURCE_QUANTIFIERS: D; z; ε
SOURCE_CONCLUSION: S_ε(z) := sup over u,v ∈ B_ε(z) of D(u,v)
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Defs/SupDistBall.lean
FROZEN_DECL: LQGBallBdyDim.supDistBall
FROZEN_ANCHOR_ID: def.SupDistBall.v1
FROZEN_ABI_SHA256: cc362f43df8c99d1a551f7dcaa89186951ef68aa338340ba399b48ed0d3c96a0
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (used inside (1.10) and (2.1)). Finite and positive for continuous D (S1-06) is a lemma, not part of the definition.

NODE: def:metricThickPts
KIND: definition
TITLE: Metric alpha-thick points T-hat^alpha (1.10)
STATEMENT_SOURCE: source/paper.txt#metric-thick-pts@L310-L319
PROOF_SOURCE: -
CONTRACT_ID: paper.MetricThickPts
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ ∈ (0,2); D continuous metric; α ∈ R
SOURCE_QUANTIFIERS: γ; D; α
SOURCE_CONCLUSION: T̂^α := {z : lim_{ε→0} log sup_{u,v∈B_ε(z)} D(u,v) / log ε = ξ(Q−α)} with ξ = ξ_γ, Q = Q_γ
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Defs/MetricThickPts.lean
FROZEN_DECL: LQGBallBdyDim.metricThickPts
FROZEN_ANCHOR_ID: def.MetricThickPts.v1
FROZEN_ABI_SHA256: 8bc8466c8cda176ca33b85f8b51c3475493695b9fc15a7eee92b30cf42176d0c
DEPS: def:supDistBall
ROUTES: -
ROUTE_FOR: -
EDGE: def:supDistBall | source/paper.txt#metric-thick-pts@L310-L319 | the limit in (1.10) is taken of log of the supremum S_ε(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Borel measurability of T̂^α and emptiness for abs(α) > 2 are lemmas (S1-06, S1-07), not part of the definition.

NODE: thm:1.1.euclid.ae-le
KIND: theorem
TITLE: Thm 1.1 (euclid), a.s. upper bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.1@L203-L205
PROOF_SOURCE: source/paper.txt#thm1.1-proof-upper@L853-L908
CONTRACT_ID: paper.thm_1_1_euclid_ae_le
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0
SOURCE_CONCLUSION: a.s. dim⁰_H (Euclidean Hausdorff dimension) of ∂B_s is at most 2 − ξQ + ξ²/2
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_1_euclid_ae_le.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_1_euclid_ae_le
FROZEN_ANCHOR_ID: thm.thm_1_1_euclid_ae_le.v1
FROZEN_ABI_SHA256: f653fb366d2ca9b72021240b0a6105c077c6534277b4ddffff4c2410fd1d3b2f
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-upper-euclid
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.1-proof-upper@L853-L908 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.1-proof-upper@L853-L908 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: thm:1.1#proof-upper-euclid | source/paper.txt#thm1.1-proof-upper@L861-L880 | the a.s. Euclidean upper bound (2.28) is the content of this sub-assembly (owned by slice B); the quantum half is not used
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion: the upper half of the ess sup equality; the paper's proof L853-L908 shows (2.28) a.s. for each V and exhausts C minus {0} (0 is not in ∂B_s). Upper-bound assembly is slice B.

NODE: thm:1.1.euclid.lower
KIND: theorem
TITLE: Thm 1.1 (euclid), positive-probability lower bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.1@L203-L205
PROOF_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
CONTRACT_ID: paper.thm_1_1_euclid_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ Δ < value (real); ∃ measurable E ⊂ Ω (E may depend on Δ and all data)
SOURCE_CONCLUSION: for every Δ < 2 − ξQ + ξ²/2 there is a measurable event E with P[E] > 0 on which dim⁰_H (Euclidean Hausdorff dimension) of ∂B_s is at least Δ
CONSTANT_SCOPE: E depends on (γ, D, P, h, s, Δ)
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_1_euclid_lower.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_1_euclid_lower
FROZEN_ANCHOR_ID: thm.thm_1_1_euclid_lower.v1
FROZEN_ABI_SHA256: 42126db212f6c4e5863456027d9464503b0b4b479a298044411bb84f9bdb1f75
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-lower-euclid
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.1-proof-lower@L3118-L3121 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.1-proof-lower@L3118-L3121 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: thm:1.1#proof-lower-euclid | source/paper.txt#thm1.1-proof-lower@L3118-L3120 | the Euclidean lower bound is Thm 1.2 at alpha = xi (measurable event of positive probability), owned by slice D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion: lower half of the ess sup equality, with a measurable event of positive probability. The deduction from Thm 1.2 needs xi in the open interval of Thm 1.2 (aux:xi-mem-interval) and the value arithmetic; both are inside slice D's step thm:1.1#proof-lower-euclid (the combined assembly thm:1.1#proof-lower was removed by the orchestrator). Source proves 'ess sup >=', here a measurable event is required (R2).

NODE: thm:1.1.euclid
KIND: theorem
TITLE: Thm 1.1 (euclid): ess sup of the Euclidean dimension of ∂B_s equals 2 − ξQ + ξ²/2
STATEMENT_SOURCE: source/paper.txt#thm1.1@L203-L205
PROOF_SOURCE: source/paper.txt#thm1.1-proof-upper@L853-L908
CONTRACT_ID: paper.thm_1_1_euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0
SOURCE_CONCLUSION: ess sup of ω ↦ dim⁰_H (Euclidean Hausdorff dimension) of ∂B_s equals 2 − ξQ + ξ²/2 (outer-measure esssupP, R2)
CONSTANT_SCOPE: none; value depends only on γ
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_1_euclid.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_1_euclid
FROZEN_ANCHOR_ID: thm.thm_1_1_euclid.v1
FROZEN_ABI_SHA256: 7c7ecc971dc8c061ff60fb3e521c5220441dca524fd977035209659845b57720
DEPS: asm:setting, def:ballBdy, def:esssupP, thm:1.1.euclid.ae-le, thm:1.1.euclid.lower, aux:esssup-of-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.1@L203-L205 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.1@L203-L205 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:esssupP | source/paper.txt#thm1.1@L203-L205 | the ess sup (1.5) is the outer-measure esssupP
EDGE: thm:1.1.euclid.ae-le | source/paper.txt#thm1.1-proof-upper@L853-L908 | upper half of the equality: a.s. dimension at most the value, proved in the upper-bound proof
EDGE: thm:1.1.euclid.lower | source/paper.txt#thm1.1-proof-lower@L3118-L3121 | lower half of the equality: positive probability of dimension at least any Δ below the value
EDGE: aux:esssup-of-bounds | source/paper.txt#thm1.1-esssup-remark@L207-L214 | the two bounds are combined into the ess sup identity (the paper only states the lower bound gives ess sup, L207-L214)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R2): literal ess sup statement. The PDF statement (1.6) is the ess sup equality; the proof splits into the a.s. upper bound (L853-L908) and the positive-probability lower bound (L3118-L3121, derived from Thm 1.2), joined by aux:esssup-of-bounds. A zero-one law is not available (L207-L217, exposition).

NODE: thm:1.1.quantum.ae-le
KIND: theorem
TITLE: Thm 1.1 (quantum), a.s. upper bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.1@L203-L205
PROOF_SOURCE: source/paper.txt#thm1.1-proof-upper@L853-L908
CONTRACT_ID: paper.thm_1_1_quantum_ae_le
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0
SOURCE_CONCLUSION: a.s. dim^γ_H (quantum, D_h-metric Hausdorff dimension, KPZ dimQ) of ∂B_s is at most d_γ − 1
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_1_quantum_ae_le.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_1_quantum_ae_le
FROZEN_ANCHOR_ID: thm.thm_1_1_quantum_ae_le.v1
FROZEN_ABI_SHA256: fa75f58cbf9beecf7ff0e91cde74279c19053599dca8a2bce8d64d3b1ffec899
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-upper-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.1-proof-upper@L853-L908 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.1-proof-upper@L853-L908 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: thm:1.1#proof-upper-quantum | source/paper.txt#thm1.1-proof-upper@L885-L908 | the a.s. quantum upper bound d_gamma - 1 is the content of this sub-assembly (owned by slice B); the Euclidean half is not used
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion: the upper half of the ess sup equality; the paper's proof L853-L908 shows (2.28) a.s. for each V and exhausts C minus {0} (0 is not in ∂B_s). Upper-bound assembly is slice B.

NODE: thm:1.1.quantum.lower
KIND: theorem
TITLE: Thm 1.1 (quantum), positive-probability lower bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.1@L203-L205
PROOF_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
CONTRACT_ID: paper.thm_1_1_quantum_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ Δ < value (real); ∃ measurable E ⊂ Ω (E may depend on Δ and all data)
SOURCE_CONCLUSION: for every Δ < d_γ − 1 there is a measurable event E with P[E] > 0 on which dim^γ_H (quantum, D_h-metric Hausdorff dimension, KPZ dimQ) of ∂B_s is at least Δ
CONSTANT_SCOPE: E depends on (γ, D, P, h, s, Δ)
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_1_quantum_lower.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_1_quantum_lower
FROZEN_ANCHOR_ID: thm.thm_1_1_quantum_lower.v1
FROZEN_ABI_SHA256: e7c875a5c2c5adb13ab926633658451d213021d5173e69cc9025e1b70306033d
DEPS: asm:setting, def:ballBdy, thm:1.1#proof-lower-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.1-proof-lower@L3118-L3121 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.1-proof-lower@L3118-L3121 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: thm:1.1#proof-lower-quantum | source/paper.txt#thm1.1-proof-lower@L3119-L3121 | the quantum lower bound is Thm 1.2 at alpha = gamma (measurable event of positive probability), owned by slice D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion: lower half of the ess sup equality, with a measurable event of positive probability. The deduction from Thm 1.2 needs gamma in the open interval of Thm 1.2 (aux:xi-mem-interval) and, for the quantum value, the identity q(gamma) = d_gamma - 1 (S1-10b); both are inside slice D's step thm:1.1#proof-lower-quantum (the combined assembly thm:1.1#proof-lower was removed by the orchestrator). Source proves 'ess sup >=', here a measurable event is required (R2).

NODE: thm:1.1.quantum
KIND: theorem
TITLE: Thm 1.1 (quantum): ess sup of the quantum dimension of ∂B_s equals d_γ − 1
STATEMENT_SOURCE: source/paper.txt#thm1.1@L203-L205
PROOF_SOURCE: source/paper.txt#thm1.1-proof-upper@L853-L908
CONTRACT_ID: paper.thm_1_1_quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0
SOURCE_CONCLUSION: ess sup of ω ↦ dim^γ_H (quantum, D_h-metric Hausdorff dimension, KPZ dimQ) of ∂B_s equals d_γ − 1 (outer-measure esssupP, R2)
CONSTANT_SCOPE: none; value depends only on γ
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_1_quantum.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_1_quantum
FROZEN_ANCHOR_ID: thm.thm_1_1_quantum.v1
FROZEN_ABI_SHA256: 9bc0737f4e8ea91d5c6812f10d220dc02f4caeb17a2775af9c51bb0b7083b696
DEPS: asm:setting, def:ballBdy, def:esssupP, thm:1.1.quantum.ae-le, thm:1.1.quantum.lower, aux:esssup-of-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.1@L203-L205 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.1@L203-L205 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:esssupP | source/paper.txt#thm1.1@L203-L205 | the ess sup (1.5) is the outer-measure esssupP
EDGE: thm:1.1.quantum.ae-le | source/paper.txt#thm1.1-proof-upper@L853-L908 | upper half of the equality: a.s. dimension at most the value, proved in the upper-bound proof
EDGE: thm:1.1.quantum.lower | source/paper.txt#thm1.1-proof-lower@L3118-L3121 | lower half of the equality: positive probability of dimension at least any Δ below the value
EDGE: aux:esssup-of-bounds | source/paper.txt#thm1.1-esssup-remark@L207-L214 | the two bounds are combined into the ess sup identity (the paper only states the lower bound gives ess sup, L207-L214)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R2): literal ess sup statement. The PDF statement (1.6) is the ess sup equality; the proof splits into the a.s. upper bound (L853-L908) and the positive-probability lower bound (L3118-L3121, derived from Thm 1.2), joined by aux:esssup-of-bounds. A zero-one law is not available (L207-L217, exposition).

NODE: thm:1.1.sqrt83#arith
KIND: step
TITLE: Arithmetic at gamma = sqrt(8/3) with d_gamma = 4
STATEMENT_SOURCE: source/paper.txt#sqrt83@L282-L283
PROOF_SOURCE: source/paper.txt#sqrt83@L282-L283
CONTRACT_ID: S1.sqrt83_arith
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ = √(8/3); d_γ = 4 (hypothesis of R3, the Miller-Sheffield value, not proved here)
SOURCE_QUANTIFIERS: none (pure arithmetic)
SOURCE_CONCLUSION: ξ = γ/4 with ξ² = 1/6; ξQ = (2 + γ²/2)/d_γ = 5/6; hence 2 − ξQ + ξ²/2 = 5/4 and d_γ − 1 = 3 (source: ξ = 1/√6, Q = 5/√6)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root-level arithmetic (S1-04 checked it: radicand 4 − 2ξQ + ξ² = 5/2). The source asserts the values ξ = 1/√6 and Q = 5/√6 at L282 without stating that d_{√(8/3)} = 4 is an input; R3 makes it a hypothesis.

NODE: thm:1.1.sqrt83
KIND: theorem
TITLE: Thm 1.1 at gamma = sqrt(8/3): values 5/4 and 3, conditional on d_gamma = 4
STATEMENT_SOURCE: source/paper.txt#sqrt83@L282-L283
PROOF_SOURCE: source/paper.txt#thm1.1-proof-upper@L853-L908
CONTRACT_ID: paper.thm_1_1_sqrt83_of_dGamma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ = √(8/3); d_γ = 4 (R3); setting asm:setting: D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0
SOURCE_QUANTIFIERS: ∀ D; ∀ (Ω,P,h); ∀ s > 0 (γ fixed to √(8/3))
SOURCE_CONCLUSION: ess sup of the Euclidean dimension of ∂B_s equals 5/4 and ess sup of the quantum dimension of ∂B_s equals 3 (outer-measure esssupP)
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_1_sqrt83_of_dGamma.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_1_sqrt83_of_dGamma
FROZEN_ANCHOR_ID: thm.thm_1_1_sqrt83_of_dGamma.v1
FROZEN_ABI_SHA256: 0c4d4db1dcffb43ecd64153392ccd0b19fc975e804a6873e385a84bfc0bf81ce
DEPS: asm:setting, def:ballBdy, def:esssupP, thm:1.1.euclid, thm:1.1.quantum, thm:1.1.sqrt83#arith
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#sqrt83@L282-L283 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#sqrt83@L282-L283 | statement is about ∂B_s
EDGE: def:esssupP | source/paper.txt#sqrt83@L282-L283 | statement is about the ess sup (1.5)
EDGE: thm:1.1.euclid | source/paper.txt#sqrt83@L282-L283 | the Euclidean ess sup of Thm 1.1 specialised at γ = √(8/3)
EDGE: thm:1.1.quantum | source/paper.txt#sqrt83@L282-L283 | the quantum ess sup of Thm 1.1 specialised at γ = √(8/3)
EDGE: thm:1.1.sqrt83#arith | source/paper.txt#sqrt83@L282-L283 | evaluates 2 − ξQ + ξ²/2 and d_γ − 1 to 5/4 and 3 using d_γ = 4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R3). Conditional on the hypothesis d_{√(8/3)} = 4, which is part of the statement and not a graph node; no proof of that value is in the paper's corpus. PROOF_SOURCE points to the upper-bound proof only as the nearest source; the paper gives only the sentence L282-L283.

NODE: thm:1.2.euclid.metric.ae-le
KIND: theorem
TITLE: Thm 1.2 (euclid, metric), a.s. upper bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_euclid_metric_ae_le
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; α in the CLOSED interval Ī (R2 companion; value 0 at the endpoints, S1-10)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ α in the stated interval
SOURCE_CONCLUSION: a.s. dim⁰_H (Euclidean) of ∂B_s ∩ T̂^α_h is at most 2 − ξ(Q−α) − α²/2
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_euclid_metric_ae_le.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_euclid_metric_ae_le
FROZEN_ANCHOR_ID: thm.thm_1_2_euclid_metric_ae_le.v1
FROZEN_ABI_SHA256: 3050113dcdb295b3c5c14a5d443e79496656bc08e4c54f90f72da5fdd1fb23db
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-euclid-total
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-upper@L949-L1017 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-upper@L949-L1017 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: thm:1.2#proof-upper-euclid-total | source/paper.txt#thm1.2-proof-upper@L951-L1011 | the Euclidean upper bound (2.35)/(2.37) for dim0_H(boundary of B_s cap T-hat^alpha), alpha in the closed interval, owned by slice B
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion on the CLOSED interval Ī (S1-10: the printed theorem leaves the two endpoints uncovered; the upper bound (2.37) holds there with value 0).

NODE: thm:1.2.euclid.metric.lower
KIND: theorem
TITLE: Thm 1.2 (euclid, metric), positive-probability lower bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3117
CONTRACT_ID: paper.thm_1_2_euclid_metric_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ α in the stated interval; ∀ real Δ < value; ∃ measurable E (may depend on Δ and all data)
SOURCE_CONCLUSION: for every Δ < 2 − ξ(Q−α) − α²/2 there is a measurable event E with P[E] > 0 on which dim⁰_H (Euclidean) of ∂B_s ∩ T̂^α_h is at least Δ
CONSTANT_SCOPE: E depends on (γ, D, P, h, s, α, H if present, Δ)
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_euclid_metric_lower.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_euclid_metric_lower
FROZEN_ANCHOR_ID: thm.thm_1_2_euclid_metric_lower.v1
FROZEN_ABI_SHA256: 840aedfd3f94bd1e750221ce7e1798d61a5c4cc4efbf17ff321ccbc75050df1b
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-euclid, aux:thick-mono, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: aux:thick-mono | source/paper.txt#thm1.2-versions@L327-L336 | the lower bound for ∂B_s ∩ T^α ∩ T̂^α gives the lower bound for the superset ∂B_s ∩ T̂^α
EDGE: ext:base-circleavg-version | source/paper.txt#thick-pts@L298-L309 | some continuous circle-average version H must exist to apply the T^α ∩ T̂^α lower bound and then drop T^α
EDGE: thm:1.2#proof-lower-euclid | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | Prop 5.20 in measurable-event form for T^alpha cap T-hat^alpha (any continuous version H), owned by slice D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion (open interval). The metric-only lower bound is the both-version bound plus monotonicity; the source only proves the both-version (L3105-L3117). The anchor demands a measurable E; the source says 'with positive probability' (measurability of the event of Prop 5.20 is for slice D).

NODE: thm:1.2.euclid.metric
KIND: theorem
TITLE: Thm 1.2 (euclid, metric): ess sup of the euclid dimension of ∂B_s ∩ T̂^α_h equals the formula (1.11)
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_euclid_metric
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ α in the stated interval
SOURCE_CONCLUSION: ess sup of ω ↦ dim⁰_H (Euclidean) of ∂B_s ∩ T̂^α_h equals 2 − ξ(Q−α) − α²/2 (outer-measure esssupP)
CONSTANT_SCOPE: none; value and interval depend only on γ and α
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_euclid_metric.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_euclid_metric
FROZEN_ANCHOR_ID: thm.thm_1_2_euclid_metric.v1
FROZEN_ABI_SHA256: 224dbb892a2fbed1edefda7cd844ec6d720576bfb823b40ee387d9f4c6f6a4f4
DEPS: asm:setting, def:ballBdy, def:metricThickPts, def:esssupP, thm:1.2.euclid.metric.ae-le, thm:1.2.euclid.metric.lower, aux:esssup-of-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2@L327-L340 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2@L327-L340 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: def:esssupP | source/paper.txt#thm1.2@L327-L340 | the ess sup (1.5) is the outer-measure esssupP
EDGE: thm:1.2.euclid.metric.ae-le | source/paper.txt#thm1.2-proof-upper@L949-L1017 | upper half of the equality; the open interval I is inside the closed interval Ī of the companion
EDGE: thm:1.2.euclid.metric.lower | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | lower half of the equality
EDGE: aux:esssup-of-bounds | source/paper.txt#esssup@L197-L199 | combines the a.s. upper bound and the positive-probability lower bounds into the ess sup identity (1.5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R2, AUTO-2): literal ess sup for α in the open interval. Proof = upper (L949-L1017) + lower (L3105-L3117) joined by aux:esssup-of-bounds; the endpoint values of Ī are covered only by the ae-le companion (S1-10). The 'metric' and 'both' versions are related by aux:thick-mono.

NODE: thm:1.2.euclid.both.ae-le
KIND: theorem
TITLE: Thm 1.2 (euclid, both), a.s. upper bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_euclid_both_ae_le
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; H a continuous circle-average version of h (AUTO-2, S1-05); α in the CLOSED interval Ī (R2 companion; value 0 at the endpoints, S1-10)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ H circle-average version; ∀ α in the stated interval
SOURCE_CONCLUSION: a.s. dim⁰_H (Euclidean) of ∂B_s ∩ T^α_h ∩ T̂^α_h is at most 2 − ξ(Q−α) − α²/2
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_euclid_both_ae_le.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_euclid_both_ae_le
FROZEN_ANCHOR_ID: thm.thm_1_2_euclid_both_ae_le.v1
FROZEN_ABI_SHA256: c68217b9e2aedeac5c84236b1e878a4e722c0f63ee853113d92774162ab0e088
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-euclid-total, aux:thick-mono
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-upper@L949-L1017 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-upper@L949-L1017 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: aux:thick-mono | source/paper.txt#thm1.2-versions@L327-L336 | ∂B_s ∩ T^α ∩ T̂^α is a subset of ∂B_s ∩ T̂^α, so its dimension is bounded by that of the metric version
EDGE: thm:1.2#proof-upper-euclid-total | source/paper.txt#thm1.2-proof-upper@L951-L1011 | the Euclidean upper bound for the metric thick set T-hat^alpha, which contains the both-set (owned by slice B)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion on the CLOSED interval Ī (S1-10: the printed theorem leaves the two endpoints uncovered; the upper bound (2.37) holds there with value 0). T^α_h is KPZ thickPts of H (AUTO-2). Obtained from the metric upper bound by monotonicity; no version independence is needed for an upper bound.

NODE: thm:1.2.euclid.both.lower
KIND: theorem
TITLE: Thm 1.2 (euclid, both), positive-probability lower bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3117
CONTRACT_ID: paper.thm_1_2_euclid_both_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; H a continuous circle-average version of h (AUTO-2, S1-05); α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ H circle-average version; ∀ α in the stated interval; ∀ real Δ < value; ∃ measurable E (may depend on Δ and all data)
SOURCE_CONCLUSION: for every Δ < 2 − ξ(Q−α) − α²/2 there is a measurable event E with P[E] > 0 on which dim⁰_H (Euclidean) of ∂B_s ∩ T^α_h ∩ T̂^α_h is at least Δ
CONSTANT_SCOPE: E depends on (γ, D, P, h, s, α, H if present, Δ)
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_euclid_both_lower.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_euclid_both_lower
FROZEN_ANCHOR_ID: thm.thm_1_2_euclid_both_lower.v1
FROZEN_ABI_SHA256: 87f5bd8c60b81566e89868cf64059b16d972a617ad164c348a9a2c6db604979e
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-euclid
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: thm:1.2#proof-lower-euclid | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | Prop 5.20 in measurable-event form for T^alpha cap T-hat^alpha with any continuous version H (the version transfer aux:thickpts-version is consumed inside thm:1.2#proof-lower-event), owned by slice D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion (open interval). T^α_h is KPZ thickPts of H (AUTO-2). The source proves the bound for T^α with its own circle average; transfer to every H uses aux:thickpts-version (S1-05). The anchor demands a measurable E; the source says 'with positive probability' (measurability of the event of Prop 5.20 is for slice D).

NODE: thm:1.2.euclid.both
KIND: theorem
TITLE: Thm 1.2 (euclid, both): ess sup of the euclid dimension of ∂B_s ∩ T^α_h ∩ T̂^α_h equals the formula (1.11)
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_euclid_both
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; H a continuous circle-average version of h (AUTO-2, S1-05); α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ H circle-average version; ∀ α in the stated interval
SOURCE_CONCLUSION: ess sup of ω ↦ dim⁰_H (Euclidean) of ∂B_s ∩ T^α_h ∩ T̂^α_h equals 2 − ξ(Q−α) − α²/2 (outer-measure esssupP)
CONSTANT_SCOPE: none; value and interval depend only on γ and α
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_euclid_both.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_euclid_both
FROZEN_ANCHOR_ID: thm.thm_1_2_euclid_both.v1
FROZEN_ABI_SHA256: ba1a15f6465a94a06838f198b658f3ea7d025bf4db071033de5d154498fb509b
DEPS: asm:setting, def:ballBdy, def:metricThickPts, def:esssupP, thm:1.2.euclid.both.ae-le, thm:1.2.euclid.both.lower, aux:esssup-of-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2@L327-L340 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2@L327-L340 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: def:esssupP | source/paper.txt#thm1.2@L327-L340 | the ess sup (1.5) is the outer-measure esssupP
EDGE: thm:1.2.euclid.both.ae-le | source/paper.txt#thm1.2-proof-upper@L949-L1017 | upper half of the equality; the open interval I is inside the closed interval Ī of the companion
EDGE: thm:1.2.euclid.both.lower | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | lower half of the equality
EDGE: aux:esssup-of-bounds | source/paper.txt#esssup@L197-L199 | combines the a.s. upper bound and the positive-probability lower bounds into the ess sup identity (1.5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R2, AUTO-2): literal ess sup for α in the open interval. T^α_h is KPZ thickPts of H (AUTO-2). Proof = upper (L949-L1017) + lower (L3105-L3117) joined by aux:esssup-of-bounds; the endpoint values of Ī are covered only by the ae-le companion (S1-10). The 'metric' and 'both' versions are related by aux:thick-mono.

NODE: thm:1.2.quantum.metric.ae-le
KIND: theorem
TITLE: Thm 1.2 (quantum, metric), a.s. upper bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_quantum_metric_ae_le
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; α in the CLOSED interval Ī (R2 companion; value 0 at the endpoints, S1-10)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ α in the stated interval
SOURCE_CONCLUSION: a.s. dim^γ_H (quantum, KPZ dimQ) of ∂B_s ∩ T̂^α_h is at most (2 − α²/2)/(ξ(Q−α)) − 1
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_metric_ae_le.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_quantum_metric_ae_le
FROZEN_ANCHOR_ID: thm.thm_1_2_quantum_metric_ae_le.v1
FROZEN_ABI_SHA256: 506ac1fc01661640d3d68b78eb9fc2b3bb10dd342d80e43546ba432736ad1136
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-upper@L949-L1017 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-upper@L949-L1017 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: thm:1.2#proof-upper-quantum | source/paper.txt#thm1.2-proof-upper@L949-L950 | the quantum upper bound for dimQ(boundary of B_s cap T-hat^alpha) via Lemma 2.8 from the Euclidean bound (sub-assembly owned by slice B)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion on the CLOSED interval Ī (S1-10: the printed theorem leaves the two endpoints uncovered; the upper bound (2.37) holds there with value 0).

NODE: thm:1.2.quantum.metric.lower
KIND: theorem
TITLE: Thm 1.2 (quantum, metric), positive-probability lower bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3117
CONTRACT_ID: paper.thm_1_2_quantum_metric_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ α in the stated interval; ∀ real Δ < value; ∃ measurable E (may depend on Δ and all data)
SOURCE_CONCLUSION: for every Δ < (2 − α²/2)/(ξ(Q−α)) − 1 there is a measurable event E with P[E] > 0 on which dim^γ_H (quantum, KPZ dimQ) of ∂B_s ∩ T̂^α_h is at least Δ
CONSTANT_SCOPE: E depends on (γ, D, P, h, s, α, H if present, Δ)
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_metric_lower.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_quantum_metric_lower
FROZEN_ANCHOR_ID: thm.thm_1_2_quantum_metric_lower.v1
FROZEN_ABI_SHA256: 932545fe3ffcd425713a584b725e26a3d29317f349250120603f47e0dd42706d
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-quantum, aux:thick-mono, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: aux:thick-mono | source/paper.txt#thm1.2-versions@L327-L336 | the lower bound for ∂B_s ∩ T^α ∩ T̂^α gives the lower bound for the superset ∂B_s ∩ T̂^α
EDGE: ext:base-circleavg-version | source/paper.txt#thick-pts@L298-L309 | some continuous circle-average version H must exist to apply the T^α ∩ T̂^α lower bound and then drop T^α
EDGE: thm:1.2#proof-lower-quantum | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | [GP19b, Prop 2.5] applied pathwise to X = boundary of B_s cap T-hat^alpha on the measurable event of the Euclidean bound, owned by slice D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion (open interval). The metric-only lower bound is the both-version bound plus monotonicity; the source only proves the both-version (L3105-L3117). The anchor demands a measurable E; the source says 'with positive probability' (measurability of the event of Prop 5.20 is for slice D).

NODE: thm:1.2.quantum.metric
KIND: theorem
TITLE: Thm 1.2 (quantum, metric): ess sup of the quantum dimension of ∂B_s ∩ T̂^α_h equals the formula (1.11)
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_quantum_metric
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ α in the stated interval
SOURCE_CONCLUSION: ess sup of ω ↦ dim^γ_H (quantum, KPZ dimQ) of ∂B_s ∩ T̂^α_h equals (2 − α²/2)/(ξ(Q−α)) − 1 (outer-measure esssupP)
CONSTANT_SCOPE: none; value and interval depend only on γ and α
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_metric.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_quantum_metric
FROZEN_ANCHOR_ID: thm.thm_1_2_quantum_metric.v1
FROZEN_ABI_SHA256: fe3384673fe42e3d4ae0cac9c6d51e7725757d5d8fa0f41a0ff16985c8f553e6
DEPS: asm:setting, def:ballBdy, def:metricThickPts, def:esssupP, thm:1.2.quantum.metric.ae-le, thm:1.2.quantum.metric.lower, aux:esssup-of-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2@L327-L340 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2@L327-L340 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: def:esssupP | source/paper.txt#thm1.2@L327-L340 | the ess sup (1.5) is the outer-measure esssupP
EDGE: thm:1.2.quantum.metric.ae-le | source/paper.txt#thm1.2-proof-upper@L949-L1017 | upper half of the equality; the open interval I is inside the closed interval Ī of the companion
EDGE: thm:1.2.quantum.metric.lower | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | lower half of the equality
EDGE: aux:esssup-of-bounds | source/paper.txt#esssup@L197-L199 | combines the a.s. upper bound and the positive-probability lower bounds into the ess sup identity (1.5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R2, AUTO-2): literal ess sup for α in the open interval. Proof = upper (L949-L1017) + lower (L3105-L3117) joined by aux:esssup-of-bounds; the endpoint values of Ī are covered only by the ae-le companion (S1-10). The 'metric' and 'both' versions are related by aux:thick-mono.

NODE: thm:1.2.quantum.both.ae-le
KIND: theorem
TITLE: Thm 1.2 (quantum, both), a.s. upper bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_quantum_both_ae_le
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; H a continuous circle-average version of h (AUTO-2, S1-05); α in the CLOSED interval Ī (R2 companion; value 0 at the endpoints, S1-10)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ H circle-average version; ∀ α in the stated interval
SOURCE_CONCLUSION: a.s. dim^γ_H (quantum, KPZ dimQ) of ∂B_s ∩ T^α_h ∩ T̂^α_h is at most (2 − α²/2)/(ξ(Q−α)) − 1
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_both_ae_le.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_quantum_both_ae_le
FROZEN_ANCHOR_ID: thm.thm_1_2_quantum_both_ae_le.v1
FROZEN_ABI_SHA256: 1490245b6aa8afbaed50f3f8638af5971638d8ded7e3fdfe361b399a87369564
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-upper-quantum, aux:thick-mono
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-upper@L949-L1017 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-upper@L949-L1017 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: aux:thick-mono | source/paper.txt#thm1.2-versions@L327-L336 | ∂B_s ∩ T^α ∩ T̂^α is a subset of ∂B_s ∩ T̂^α, so its dimension is bounded by that of the metric version
EDGE: thm:1.2#proof-upper-quantum | source/paper.txt#thm1.2-proof-upper@L949-L950 | the quantum upper bound for the metric thick set T-hat^alpha, which contains the both-set (owned by slice B)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion on the CLOSED interval Ī (S1-10: the printed theorem leaves the two endpoints uncovered; the upper bound (2.37) holds there with value 0). T^α_h is KPZ thickPts of H (AUTO-2). Obtained from the metric upper bound by monotonicity; no version independence is needed for an upper bound.

NODE: thm:1.2.quantum.both.lower
KIND: theorem
TITLE: Thm 1.2 (quantum, both), positive-probability lower bound companion
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3117
CONTRACT_ID: paper.thm_1_2_quantum_both_lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; H a continuous circle-average version of h (AUTO-2, S1-05); α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ H circle-average version; ∀ α in the stated interval; ∀ real Δ < value; ∃ measurable E (may depend on Δ and all data)
SOURCE_CONCLUSION: for every Δ < (2 − α²/2)/(ξ(Q−α)) − 1 there is a measurable event E with P[E] > 0 on which dim^γ_H (quantum, KPZ dimQ) of ∂B_s ∩ T^α_h ∩ T̂^α_h is at least Δ
CONSTANT_SCOPE: E depends on (γ, D, P, h, s, α, H if present, Δ)
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_both_lower.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_quantum_both_lower
FROZEN_ANCHOR_ID: thm.thm_1_2_quantum_both_lower.v1
FROZEN_ABI_SHA256: 029e6bea7cb25be424d47229059184a9d554ab20a2ee8aa5d7e3cdd019830cc4
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2#proof-lower-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: thm:1.2#proof-lower-quantum | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | [GP19b, Prop 2.5] on the measurable event of the Euclidean lower bound, for any continuous version H (version transfer consumed inside thm:1.2#proof-lower-event), owned by slice D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor, R2 companion (open interval). T^α_h is KPZ thickPts of H (AUTO-2). The source proves the bound for T^α with its own circle average; transfer to every H uses aux:thickpts-version (S1-05). The anchor demands a measurable E; the source says 'with positive probability' (measurability of the event of Prop 5.20 is for slice D).

NODE: thm:1.2.quantum.both
KIND: theorem
TITLE: Thm 1.2 (quantum, both): ess sup of the quantum dimension of ∂B_s ∩ T^α_h ∩ T̂^α_h equals the formula (1.11)
STATEMENT_SOURCE: source/paper.txt#thm1.2@L327-L340
PROOF_SOURCE: source/paper.txt#thm1.2-proof-upper@L949-L1017
CONTRACT_ID: paper.thm_1_2_quantum_both
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; H a continuous circle-average version of h (AUTO-2, S1-05); α in the OPEN interval I = (ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ H circle-average version; ∀ α in the stated interval
SOURCE_CONCLUSION: ess sup of ω ↦ dim^γ_H (quantum, KPZ dimQ) of ∂B_s ∩ T^α_h ∩ T̂^α_h equals (2 − α²/2)/(ξ(Q−α)) − 1 (outer-measure esssupP)
CONSTANT_SCOPE: none; value and interval depend only on γ and α
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_quantum_both.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_quantum_both
FROZEN_ANCHOR_ID: thm.thm_1_2_quantum_both.v1
FROZEN_ABI_SHA256: d039c668c3f186553a54fcdec41ae406c6c2357fe265ec25e444a626b7636717
DEPS: asm:setting, def:ballBdy, def:metricThickPts, def:esssupP, thm:1.2.quantum.both.ae-le, thm:1.2.quantum.both.lower, aux:esssup-of-bounds
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2@L327-L340 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2@L327-L340 | statement is about the boundary ∂B_s of the D_h-ball
EDGE: def:metricThickPts | source/paper.txt#thm1.2@L327-L340 | the intersected set T̂^α is the metric thick point set of (1.10)
EDGE: def:esssupP | source/paper.txt#thm1.2@L327-L340 | the ess sup (1.5) is the outer-measure esssupP
EDGE: thm:1.2.quantum.both.ae-le | source/paper.txt#thm1.2-proof-upper@L949-L1017 | upper half of the equality; the open interval I is inside the closed interval Ī of the companion
EDGE: thm:1.2.quantum.both.lower | source/paper.txt#thm1.2-proof-lower@L3105-L3117 | lower half of the equality
EDGE: aux:esssup-of-bounds | source/paper.txt#esssup@L197-L199 | combines the a.s. upper bound and the positive-probability lower bounds into the ess sup identity (1.5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (R2, AUTO-2): literal ess sup for α in the open interval. T^α_h is KPZ thickPts of H (AUTO-2). Proof = upper (L949-L1017) + lower (L3105-L3117) joined by aux:esssup-of-bounds; the endpoint values of Ī are covered only by the ae-le companion (S1-10). The 'metric' and 'both' versions are related by aux:thick-mono.

NODE: thm:1.2.empty
KIND: theorem
TITLE: Thm 1.2: a.s. emptiness of ∂B_s ∩ T-hat^alpha for alpha outside the closed interval
STATEMENT_SOURCE: source/paper.txt#thm1.2-empty@L338-L340
PROOF_SOURCE: source/paper.txt#thm1.2-empty-proof@L951-L1017
CONTRACT_ID: paper.thm_1_2_empty
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: setting asm:setting: γ ∈ (0,2); D the γ-LQG metric of Def 1.4 for U = C; h whole-plane GFF with unit-circle average 0; Ω, P probability space; s > 0; α real; α ∉ Ī (closed interval)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2); ∀ D; ∀ (Ω,P,h); ∀ s > 0; ∀ α ∉ Ī
SOURCE_CONCLUSION: a.s. ∂B_s ∩ T̂^α_h = ∅
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_2_empty.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_2_empty
FROZEN_ANCHOR_ID: thm.thm_1_2_empty.v1
FROZEN_ABI_SHA256: 3fd867a5100a1e892076bea88b955f50c959bae6193cd2a3495bb0d20de192b3
DEPS: asm:setting, def:ballBdy, def:metricThickPts, thm:1.2.empty#proof
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm1.2-empty-proof@L951-L1017 | statement and proof are stated and proved in the standing setting (γ, D, h)
EDGE: def:ballBdy | source/paper.txt#thm1.2-empty@L338-L340 | statement is about ∂B_s
EDGE: def:metricThickPts | source/paper.txt#thm1.2-empty@L338-L340 | statement is about T̂^α
EDGE: thm:1.2.empty#proof | source/paper.txt#thm1.2-empty-proof@L951-L1017 | the emptiness is shown at the end of Step 3 of the upper-bound proof (assembly owned by slice B)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The source proof (Step 1 and the end of Step 3, L1011-L1015) uses Prop 2.2 for α in [−2,2] only; the case abs(α) > 2 needs T̂^α = ∅ a.s. (gap S1-07, S1-11), which belongs to slice B's assembly thm:1.2.empty#proof, not to this root.

NODE: aux:esssup-of-bounds
KIND: step
TITLE: Ess sup from an a.s. upper bound and positive-probability lower bounds
STATEMENT_SOURCE: source/paper.txt#thm1.1-esssup-remark@L207-L214
PROOF_SOURCE: source/paper.txt#esssup@L197-L199
CONTRACT_ID: aux.esssup_of_bounds
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Y : Ω → [0,∞] an arbitrary function (not assumed measurable); c a real number; a.s. Y ≤ ofReal c; for every real Δ < c there is a measurable E with P[E] > 0 and ofReal Δ ≤ Y on E
SOURCE_QUANTIFIERS: ∀ P probability measure; ∀ Y; ∀ c real
SOURCE_CONCLUSION: esssupP P Y = ofReal c (outer-measure esssupP; for c ≤ 0 both sides are 0 and the lower hypothesis is vacuous)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:esssupP
ROUTES: -
ROUTE_FOR: -
EDGE: def:esssupP | source/paper.txt#esssup@L197-L199 | unfolds the ess sup (1.5) as the sup of {x : P[x ≤ Y] > 0} with P an outer measure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not a source result (S1-03 gives the two-line argument and the outer-measure remark). Used by every ess sup root of Thm 1.1/1.2 (R2). The source only says that the lower bound yields the ess sup (L207-L214).

NODE: aux:thick-mono
KIND: step
TITLE: Monotonicity of dimension: T^alpha ∩ T-hat^alpha is inside T-hat^alpha
STATEMENT_SOURCE: source/paper.txt#thm1.2-versions@L327-L336
PROOF_SOURCE: source/paper.txt#thm1.2-versions@L327-L336
CONTRACT_ID: aux.thick_mono
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A ⊂ B ⊂ C; D a continuous metric
SOURCE_QUANTIFIERS: ∀ A ⊂ B; both dimensions evaluated pointwise in ω
SOURCE_CONCLUSION: dim⁰_H A ≤ dim⁰_H B and dim^γ_H A ≤ dim^γ_H B; applied to A = ∂B_s ∩ T^α_h ∩ T̂^α_h, B = ∂B_s ∩ T̂^α_h, so an upper bound for the metric version bounds the both version, and a lower bound for the both version bounds the metric version (same event E)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root-level reduction named by the spec (R2 shape). Reduction between the two variants of Thm 1.2 is implicit in the statement (1.11) listing both sets. The source never spells this step out; it is not a gap (elementary).

NODE: aux:thickpts-version
KIND: step
TITLE: Version independence of the thick point set T^alpha (S1-05)
STATEMENT_SOURCE: source/paper.txt#thick-pts@L298-L309
PROOF_SOURCE: source/paper.txt#thick-pts@L298-L309
CONTRACT_ID: aux.thickpts_version
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H, H' two continuous circle-average versions of h: each jointly continuous on (0,∞) × C and a.s. equal to the circle average h_ε(z) for each fixed (ε,z)
SOURCE_QUANTIFIERS: ∀ (Ω,P,h); ∀ H, H'; ∀ α real
SOURCE_CONCLUSION: a.s. H = H' on all of (0,∞) × C, hence a.s. thickPts H α = thickPts H' α for every α simultaneously; consequently any statement 'a.s.' or 'on an event of positive probability' about ∂B_s ∩ T^α ∩ T̂^α for one version holds for every version (up to a null set)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thick-pts@L298-L309 | h and P are the setting objects whose circle-average versions are compared (equality at rational (ε,z), then continuity)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not stated in the source: (1.9) uses h_ε(z) without naming a version; S1-05 supplies the repair; AUTO-2 fixes T^α := thickPts of a continuous version H and makes the anchors quantify over every H. Also covers the definition (1.9) of T^α (the thick-point set itself is KPZ thickPts, reused, not a node).

NODE: thm:1.5
KIND: theorem
TITLE: Thm 1.5: existence and uniqueness of the gamma-LQG metric
STATEMENT_SOURCE: source/paper.txt#thm1.5@L423-L426
PROOF_SOURCE: source/paper.txt#thm1.5-proof@L427-L434
CONTRACT_ID: paper.thm_1_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ ∈ (0,2)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2): ∃ D, then ∀ D, D' two such metrics ∃ deterministic C > 0 such that ∀ h GFF plus continuous function, a.s. D'_h = C D_h
SOURCE_CONCLUSION: for each γ ∈ (0,2) a γ-LQG metric exists, and any two differ by a deterministic multiplicative constant
CONSTANT_SCOPE: C depends only on (D, D', γ), not on h
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_1_5.lean
FROZEN_DECL: LQGBallBdyDim.thm_1_5
FROZEN_ANCHOR_ID: thm.thm_1_5.v1
FROZEN_ABI_SHA256: a2d275125c2f7e4586426aee9566731241dd282348155c4078f36dd3a713f342
DEPS: ext:kpz-thm1.3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:kpz-thm1.3 | source/paper.txt#thm1.5-proof@L427-L434 | the paper cites [GM19c, Thm 1.2] and companions; in this project the statement is the sealed KPZ anchor (ruling R1), re-exported
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (re-export of KPZ thm_1_3, ruling R1). The source states Thm 1.5 for all open U and all conformal φ in Axiom IV; the frozen statement is the whole-plane one (U = C, affine Axiom IV; S1-13, S1-13b). The proof is by citation (L427-L434); modelled as one external leaf. The cited sources GM19c Remark 1.5 (other U) and GM19b Thm 1.1 (Axiom IV for non-affine maps) are not used by any root.

NODE: aux:nonvacuity
KIND: theorem
TITLE: Non-vacuity of the standing hypotheses
STATEMENT_SOURCE: source/paper.txt#thm1.5@L423-L426
PROOF_SOURCE: source/paper.txt#thm1.5@L423-L426
CONTRACT_ID: paper.hypotheses_satisfiable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ ∈ (0,2)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2): ∃ D with D strong γ-LQG metric, ∃ (Ω, P) probability space, ∃ h normalized whole-plane GFF, ∃ H a continuous circle-average version of h
SOURCE_CONCLUSION: the hypotheses of the Thm 1.1/1.2 anchors (D, h, H) are simultaneously satisfiable for every γ ∈ (0,2)
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/hypotheses_satisfiable.lean
FROZEN_DECL: LQGBallBdyDim.hypotheses_satisfiable
FROZEN_ANCHOR_ID: thm.hypotheses_satisfiable.v1
FROZEN_ABI_SHA256: 16a4edfeda0032a5fc2482ca48856775b5da49df69dd68ebccb0916c5209341e
DEPS: thm:1.5, ext:base-normalized-wpgff, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5 | source/paper.txt#thm1.5@L423-L426 | existence of D
EDGE: ext:base-normalized-wpgff | source/paper.txt#setting@L187-L189 | the unit-circle normalization can be imposed on a whole-plane GFF
EDGE: ext:base-circleavg-version | source/paper.txt#thick-pts@L298-L309 | existence of a continuous circle-average version H of h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (project rule 3, not a source result). Source-statement fields describe the project-level claim, not a paper statement. No asm:setting dependency (it proves the setting is satisfiable). Audit S1 notes the normalized-GFF witness as a gap in the dependency (K1.5); this is a Lean-orchestration matter.

NODE: aux:xi-mem-interval
KIND: theorem
TITLE: xi and gamma lie in the open interval of Thm 1.2
STATEMENT_SOURCE: source/paper.txt#xi-mem@L342-L354
PROOF_SOURCE: source/paper.txt#xi-mem@L342-L354
CONTRACT_ID: paper.xi_gamma_mem_interval
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ ∈ (0,2)
SOURCE_QUANTIFIERS: ∀ γ ∈ (0,2)
SOURCE_CONCLUSION: with r = 4 − 2ξQ + ξ² and I = (ξ − √r, ξ + √r): ξ ∈ I and γ ∈ I (so r > 0)
CONSTANT_SCOPE: none; depends only on γ through d_γ
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/xi_gamma_mem_interval.lean
FROZEN_DECL: LQGBallBdyDim.xi_gamma_mem_interval
FROZEN_ANCHOR_ID: thm.xi_gamma_mem_interval.v1
FROZEN_ABI_SHA256: de031d37b291bbedc207e02965404808de931c7ebf2b5569c5f263e1ad24c355
DEPS: ext:dg-dgamma-gt-two
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#xi-mem@L342-L354 | r = 2(2 − ξQ + ξ²/2) > 0 needs d_γ > 1, supplied by d_γ > 2; the remaining checks (abs(γ − ξ) < √r) are γ-only arithmetic
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (not a source result): the source asserts only that the Thm 1.2 formula is maximised at α = ξ (Euclidean) and α = γ (quantum) and that these maxima are the Thm 1.1 values (L347-L354), implicitly using ξ, γ ∈ I (S1-10, S1-10b). No asm:setting (γ-only). d_γ > 1 is available in the base only conditionally (S1-41); the project external ext:dg-dgamma-gt-two is the intended input. Consumed by slice D's steps thm:1.1#proof-lower-euclid and thm:1.1#proof-lower-quantum (not listed as DEPS of the Thm 1.1 roots to avoid a transitive shortcut).

NODE: ext:kpz-thm1.3
KIND: external
TITLE: [GP19b] Thm 1.3 (KPZ dependency): existence and uniqueness of the whole-plane gamma-LQG metric
STATEMENT_SOURCE: external:GP19b#thm1.3
PROOF_SOURCE: external:GP19b#proof
CONTRACT_ID: ext.kpz_thm1.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ ∈ (0,2)
SOURCE_QUANTIFIERS: see statement
SOURCE_CONCLUSION: ∃ strong γ-LQG metric D (U = C); two such differ by a deterministic constant C > 0 a.s. for every GFF plus continuous function h
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sealed anchor of the KPZ formalization (R1); the same statement as thm:1.5. First cited in slice A.

NODE: ext:dg-dgamma-gt-two
KIND: external
TITLE: [DG18] the LQG dimension exponent satisfies d_gamma > 2
STATEMENT_SOURCE: external:DG18#dgamma-gt-two
PROOF_SOURCE: external:DG18#proof
CONTRACT_ID: ext.dg_dgamma_gt_two
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: γ ∈ (0,2)
SOURCE_QUANTIFIERS: see statement
SOURCE_CONCLUSION: d_γ > 2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Quoted in the corpus at S1-10/S1-41 and in the pinned secondary DFG+19 (d_γ > 2 from DG18). Base provides d_γ > 1 only conditionally (S1-41).

NODE: ext:base-normalized-wpgff
KIND: external
TITLE: Base library: existence of a normalized whole-plane GFF (unit-circle average 0)
STATEMENT_SOURCE: external:base-LQGMetric#normalized-wpgff
PROOF_SOURCE: external:base-LQGMetric#proof
CONTRACT_ID: ext.base_normalized_wpgff
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: see statement
SOURCE_CONCLUSION: there exist a probability space and h with IsNormalizedWPGFF
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: See S1 'K1.5 gap' note: audit records that this witness may need to be supplied; Lean orchestration, not a graph gap. Depends on plain GFF existence plus the normalization constant.

NODE: ext:base-circleavg-version
KIND: external
TITLE: Base/KPZ: existence of a continuous circle-average version of a distribution-valued random field
STATEMENT_SOURCE: external:base-LQGMetric#circleavg-version
PROOF_SOURCE: external:base-LQGMetric#proof
CONTRACT_ID: ext.base_circleavg_version
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a normalized whole-plane GFF on a probability space (Ω, P) (base IsNormalizedWPGFF)
SOURCE_QUANTIFIERS: see statement
SOURCE_CONCLUSION: there exists H : ℝ → ℂ → Ω → ℝ with DFGPS.IsCircleAvgVersion h P H, i.e. H jointly continuous on (0,∞) × C and H(ε,z) = h_ε(z) a.s. for each fixed (ε,z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Audit S1-05 cites KPZ exists_circleAvgVersion (K1.4). Used for non-vacuity and to apply the both-version lower bound in the metric-only statement.

NODE: eq:2.1
KIND: display
TITLE: One-point event E_alpha^eps(z) (2.1)
STATEMENT_SOURCE: source/paper.txt#eq-2.1@L486-L494
PROOF_SOURCE: -
CONTRACT_ID: B.eq.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: fixed s>0, fixed zeta>0, alpha in R, z in C, eps>0
SOURCE_QUANTIFIERS: fixed zeta; alpha, z, eps
SOURCE_CONCLUSION: E_alpha^eps(z) := {D_h(0,z) in [s - eps^{xi(Q-alpha)-zeta}, s + eps^{xi(Q-alpha)-zeta}]} intersect {S_eps(z) in [eps^{xi(Q-alpha)+zeta}, eps^{xi(Q-alpha)-zeta}]}, where S_eps(z) = sup_{u,v in B_eps(z)} D_h(u,v)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:supDistBall
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-2.1@L486-L494 | D_h, h, B_s are those of the standing setting
EDGE: def:supDistBall | source/paper.txt#eq-2.1@L491-L493 | the short-range factor is the sup of D_h(u,v) over u,v in B_eps(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node for the event (2.1). The event is also used with h+X*phi in place of h (Lemma 2.6, Prop 2.10): read as a set of fields. S1-14: statements using it should restrict to eps in (0,eps0), eps0<=1/4.

NODE: lem:2.1
KIND: lemma
TITLE: Containment of ball-boundary hits in the one-point event
STATEMENT_SOURCE: source/paper.txt#lem-2.1@L496-L498
PROOF_SOURCE: source/paper.txt#proof-lem-2.1@L500-L508
CONTRACT_ID: B.lem.2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; B_eps(z) meets the ball boundary [printed: B_s; S1-12 unique repair: boundary of B_s]; S_eps(z) in [eps^{xi(Q-alpha)+zeta}, eps^{xi(Q-alpha)-zeta}]
SOURCE_QUANTIFIERS: z, eps, alpha, zeta (deterministic given h)
SOURCE_CONCLUSION: E_alpha^eps(z) occurs
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.1, def:ballBdy, def:supDistBall, lem:2.1#bdy-point, lem:2.1#triangle, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.1 | source/paper.txt#lem-2.1@L496-L498 | conclusion is occurrence of the event (2.1)
EDGE: def:ballBdy | source/paper.txt#proof-lem-2.1@L500-L501 | hypothesis B_eps(z) meets the boundary of B_s
EDGE: def:supDistBall | source/paper.txt#proof-lem-2.1@L500-L505 | triangle inequality uses the sup of D_h over B_eps(z)
EDGE: lem:2.1#bdy-point | source/paper.txt#proof-lem-2.1@L500-L501 | existence of w in B_eps(z) with D_h(0,w)=s
EDGE: lem:2.1#triangle | source/paper.txt#proof-lem-2.1@L501-L507 | triangle inequality gives D_h(0,z) in the required s-window
EDGE: asm:setting | source/paper.txt#proof-lem-2.1@L500-L508 | D_h is a continuous metric on C
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The printed statement says B_s (open ball) and is false (S1-12, class F); the proof and every use (Prop 2.7, Thm 1.2 Step 2) take the boundary of B_s. Fields record the S1-12 repair. Alpha range: no restriction in the source.

NODE: lem:2.1#bdy-point
KIND: step
TITLE: Boundary points have D_h(0,w)=s
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.1@L500-L501
PROOF_SOURCE: source/paper.txt#proof-lem-2.1@L500-L501
CONTRACT_ID: B.lem.2.1.bdy.point
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: w in boundary of B_s
SOURCE_CONCLUSION: w in boundary of B_s implies D_h(0,w) = s
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:ballBdy
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.1@L500-L501 | continuity of D_h(0,.) and openness of B_s (deterministic direction only)
EDGE: def:ballBdy | source/paper.txt#proof-lem-2.1@L500-L501 | definition of the boundary of B_s
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-01 (G). The source asserts 'there is a w in B_eps(z) such that D_h(0,w)=s' without proof; S1-01(i) gives the deterministic argument (B_s open by continuity of D_h(0,.), closure subset {D<=s}, hence frontier subset {D=s}). Only this direction is used in Section 2; the converse (a.s. frontier = sphere) is needed only in the lower bound.

NODE: lem:2.1#triangle
KIND: step
TITLE: Triangle inequality places D_h(0,z) in the s-window
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.1@L501-L507
PROOF_SOURCE: source/paper.txt#proof-lem-2.1@L501-L507
CONTRACT_ID: B.lem.2.1.triangle
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: w in B_eps(z), D_h(0,w)=s
SOURCE_CONCLUSION: if S_eps(z) <= eps^{xi(Q-alpha)-zeta} then D_h(0,z) in [D_h(0,w)-S_eps(z), D_h(0,w)+S_eps(z)] subset [s - eps^{xi(Q-alpha)-zeta}, s + eps^{xi(Q-alpha)-zeta}]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.1#bdy-point, def:supDistBall, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.1#bdy-point | source/paper.txt#proof-lem-2.1@L501-L505 | supplies D_h(0,w)=s
EDGE: def:supDistBall | source/paper.txt#proof-lem-2.1@L501-L505 | S_eps(z) bounds D_h(u,v) for u,v in B_eps(z), in particular D_h(z,w) and the sup of the diameter
EDGE: asm:setting | source/paper.txt#proof-lem-2.1@L501-L505 | triangle inequality for the metric D_h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary; kept as a step because it is the only place the upper end of the sup-band is used.

NODE: def:bump-phi
KIND: definition
TITLE: Bump function phi, open set O and uniform variable X
STATEMENT_SOURCE: source/paper.txt#def-bump-phi@L619-L627
PROOF_SOURCE: -
CONTRACT_ID: B.def.bump.phi
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: V bounded open with 0 not in closure(V) (as in Section 2.1); [S1-19 repair, unique: O = B_rho(0) with rho < min(1, dist(0, closure V)), so that cl(O minus B_r(0)) is a round closed annulus and every z in V lies in its unbounded complementary component]
SOURCE_QUANTIFIERS: O, phi chosen depending only on O,V; X uniform on [0,1] independent of h
SOURCE_CONCLUSION: O open, 0 in O, at positive distance from V and from the unit circle; phi: C->[0,1] smooth, compactly supported, phi=1 on O, phi=0 on V union the unit circle; X ~ Unif[0,1] independent of h
CONSTANT_SCOPE: O and phi are chosen depending only on V (and, in the application to Theorem 2.9, on the open set U of hypothesis (2): phi supported in a compact subset of B_rho(0) with closure of B_rho(0) in U and rho<1, S1-35); not on z, eps, zeta, alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#def-bump-phi@L619-L627 | h is the normalised whole-plane GFF; X independent of h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-19 (P, unique repair): O must be a disc B_rho(0) with rho < min(1, dist(0,closure V)) so that the closed annuli used in Lemma 2.4 are round and z in V lies in the unbounded complementary component; supp(phi) subset the open unit disc minus closure(V). S1-35: in Thm 2.9 phi is supported in B_rho(0) with closure subset U, rho<1. phi vanishing on the unit circle keeps the normalisation h_1(0)=0 unchanged under h -> h+X*phi.

NODE: lem:2.3
KIND: lemma
TITLE: Tail estimates for D_h-diameters of small balls
STATEMENT_SOURCE: source/paper.txt#lem-2.3@L544-L556
PROOF_SOURCE: source/paper.txt#proof-lem-2.3@L558-L612
CONTRACT_ID: B.lem.2.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in V (V bounded open, 0 not in closure V); eps>0 [S1-14: eps in (0,eps0), eps0<=1/4]
SOURCE_QUANTIFIERS: z in V, eps, alpha in [0,2] for (2.3), alpha<0 for (2.4); implicit o_eps(1) depends only on V (and alpha, gamma)
SOURCE_CONCLUSION: (2.3) for alpha in [0,2]: P[S_eps(z) > eps^{xi(Q-alpha)}] <= eps^{alpha^2/2+o_eps(1)}; (2.4) for alpha<0: P[S_eps(z) < eps^{xi(Q-alpha)}] <= eps^{alpha^2/2+o_eps(1)}
CONSTANT_SCOPE: o_eps(1) rate depends only on V, alpha, gamma, not on z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:2.3#moment-2.6, lem:2.3#moment-holder, lem:2.3#chebyshev, lem:2.3#lower-tail
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.3@L558-L612 | uses Axioms II, III, whole-plane GFF circle averages
EDGE: lem:2.3#moment-2.6 | source/paper.txt#proof-lem-2.3@L574-L590 | p-th moment bound (2.6)/(2.7) feeds the Chebyshev step
EDGE: lem:2.3#moment-holder | source/paper.txt#proof-lem-2.3@L590-L597 | removal of the h_1(z) weight gives (2.7)
EDGE: lem:2.3#chebyshev | source/paper.txt#proof-lem-2.3@L599-L609 | Chebyshev with p=alpha/xi gives (2.3)
EDGE: lem:2.3#lower-tail | source/paper.txt#proof-lem-2.3@L610-L612 | negative-moment version gives (2.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Inventory displays (2.3),(2.4) are the two conclusions. The proof covers 'each eps>0'; S1-14 restricts to eps<eps0<=1/4 (2eps<=1 needed for the variance log((2eps)^{-1}) and independence).

NODE: lem:2.3#diam-moment
KIND: application
TITLE: Diameter moment bound (2.5) from [DFG+19, Prop 3.9]
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.3@L560-L564
PROOF_SOURCE: source/paper.txt#proof-lem-2.3@L560-L564
CONTRACT_ID: B.lem.2.3.diam.moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z in V, eps>0, p in [0,4d_gamma/gamma^2)
SOURCE_CONCLUSION: E[(eps^{-xi Q} e^{-xi h_{2eps}(z)} sup_{u,v in B_eps(z)} D_h(u,v; B_{2eps}(z)))^p] <= C(V,p,gamma)
CONSTANT_SCOPE: constant depends only on V, p, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-prop3.9, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-prop3.9 | source/paper.txt#proof-lem-2.3@L560-L563 | direct application (r=eps, B_1(0) for K, B_2(0) for U), premises K compact connected non-singleton
EDGE: asm:setting | source/paper.txt#proof-lem-2.3@L560-L564 | translation covariance and scaling (1.15) of D_h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-18 (P): the weight is e^{-xi h_{2eps}(z)}, so the correct application is r=2eps, K=closed disc of radius 1/2, U=B_1(0) (then rK=closed B_eps, rU=B_{2eps}); the factor 2^{xi Q p} is absorbed in the constant.

NODE: lem:2.3#independence
KIND: step
TITLE: Independence of h_{2eps}(z)-h_1(z) from the local internal metric
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.3@L565-L574
PROOF_SOURCE: source/paper.txt#proof-lem-2.3@L565-L574
CONTRACT_ID: B.lem.2.3.independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z in V, eps with 2eps<=1
SOURCE_CONCLUSION: h_{2eps}(z)-h_1(z) is centred Gaussian of variance log((2eps)^{-1}) and independent of the internal metric e^{-xi h_{2eps}(z)} D_h(.,.;B_{2eps}(z)), by Axiom III (D_{h-c}=e^{-xi c}D_h), locality (Axiom II) and independence of (h-h_{2eps}(z))|_{B_{2eps}(z)} from h_{2eps}(z)-h_1(z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.3@L565-L574 | Axioms II and III for D_h; GFF circle-average increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Independence claim (spec section 6). SOURCE_GAP: S1-17 (G): the source states the independence and Gaussianity without citation; the formal steps are (1) circle-average process is a Brownian motion in log-radius, (2) independence of h_{2eps}(z)-h_1(z) from (h-h_{2eps}(z))|_{B_{2eps}(z)}, (3) Axiom III with the random constant c=h_{2eps}(z), (4) measurability of the internal metric w.r.t. that field. No external node is invented because the source cites nothing here; the cited-GFF-fact externals (ext:ds11-circleavg, ext:dms14-lem4.9) may be wanted by the reviewer; see report. Needs 2eps<=1 (S1-14).

NODE: lem:2.3#moment-2.6
KIND: step
TITLE: Moment bound (2.6) with the Gaussian factor
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.3@L574-L590
PROOF_SOURCE: source/paper.txt#proof-lem-2.3@L574-L590
CONTRACT_ID: B.lem.2.3.moment.2.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z in V, eps, p in [0,4d_gamma/gamma^2)
SOURCE_CONCLUSION: E[(e^{-xi h_1(z)} S_eps(z))^p] <= E[(e^{-xi h_{2eps}(z)} sup_{u,v in B_eps(z)} D_h(u,v;B_{2eps}(z)))^p] * E[e^{p xi (h_{2eps}(z)-h_1(z))}] = eps^{xi Q p - xi^2 p^2/2 + o_eps(1)}
CONSTANT_SCOPE: o_eps(1) depends only on V,p,gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3#diam-moment, lem:2.3#independence
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3#diam-moment | source/paper.txt#proof-lem-2.3@L574-L583 | (2.5) bounds the first factor
EDGE: lem:2.3#independence | source/paper.txt#proof-lem-2.3@L574-L583 | factorisation of the expectation and the Gaussian mgf of h_{2eps}(z)-h_1(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses D_h(u,v) <= D_h(u,v;B_{2eps}(z)) (the internal metric on B_{2eps}(z) dominates D_h, since it takes the infimum over fewer paths) to pass from the internal metric to D_h in the first factor. Corresponds to display (2.6) (no separate inventory item; mapped to this node).

NODE: lem:2.3#moment-holder
KIND: step
TITLE: Removal of the h_1(z) weight by Holder: moment bound (2.7)
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.3@L586-L597
PROOF_SOURCE: source/paper.txt#proof-lem-2.3@L586-L597
CONTRACT_ID: B.lem.2.3.moment.holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z in V, eps, p in [0,4d_gamma/gamma^2)
SOURCE_CONCLUSION: E[S_eps(z)^p] = eps^{xi Q p - xi^2 p^2/2 + o_eps(1)}, uniformly for z in V
CONSTANT_SCOPE: o_eps(1) depends only on V,p,gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3#moment-2.6, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3#moment-2.6 | source/paper.txt#proof-lem-2.3@L586-L595 | (2.6) is the input to Holder with exponents 1+delta and (1+delta)/delta
EDGE: asm:setting | source/paper.txt#proof-lem-2.3@L586-L590 | h_1(z) centred Gaussian of variance bounded on V, so E[e^{q h_1(z)}] bounded
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Moment / Holder step with delta->0 'sufficiently slowly'. SOURCE_GAP: S1-15 (G): explicit choice delta(eps)=(log 1/eps)^{-1/2}, exponent loss O(delta), second factor exp(O(1/delta))=eps^{-o(1)}. The displayed equality in (2.7) is only an upper bound in the proof's use.

NODE: lem:2.3#chebyshev
KIND: step
TITLE: Chebyshev and optimisation p=alpha/xi: proof of (2.3)
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.3@L599-L609
PROOF_SOURCE: source/paper.txt#proof-lem-2.3@L599-L609
CONTRACT_ID: B.lem.2.3.chebyshev
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in [0,2], p in [0,4d_gamma/gamma^2)
SOURCE_CONCLUSION: P[S_eps(z) > eps^{xi(Q-alpha)}] <= eps^{p xi alpha - xi^2 p^2/2 + o_eps(1)} (2.8); the exponent is maximised at p=alpha/xi where it equals alpha^2/2, and alpha/xi in [0,4d_gamma/gamma^2) for alpha in [0,2]
CONSTANT_SCOPE: o_eps(1) depends only on V,alpha,gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3#moment-holder
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3#moment-holder | source/paper.txt#proof-lem-2.3@L599-L603 | (2.7) is the moment input to Chebyshev
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chebyshev is routine; the parameter choice p=alpha/xi and the admissibility check alpha/xi < 4d_gamma/gamma^2 are the content.

NODE: lem:2.3#lower-tail
KIND: step
TITLE: Lower tail (2.4) for alpha<0 via negative moments
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.3@L610-L612
PROOF_SOURCE: source/paper.txt#proof-lem-2.3@L610-L612
CONTRACT_ID: B.lem.2.3.lower.tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha<0, z in V, eps
SOURCE_CONCLUSION: P[S_eps(z) < eps^{xi(Q-alpha)}] <= eps^{alpha^2/2+o_eps(1)}, via E[S_eps(z)^{-p}] <= eps^{-xi Q p - xi^2 p^2/2 + o(1)} and Chebyshev at p=-alpha/xi
CONSTANT_SCOPE: o_eps(1) depends only on V,alpha,gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-prop3.1, lem:2.3#independence, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-prop3.1 | source/paper.txt#proof-lem-2.3@L610-L612 | lower bound D_h(z,boundary of B_eps(z)) <= S_eps(z) and its negative moments
EDGE: lem:2.3#independence | source/paper.txt#proof-lem-2.3@L610-L612 | 'essentially identical' to the upper-tail argument: same Gaussian factor and locality
EDGE: asm:setting | source/paper.txt#proof-lem-2.3@L610-L612 | D_h(z,boundary of B_eps(z)) is determined by h restricted to B_eps(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-16 (T): the source writes D_h(0,boundary of B_eps(z)); the centre is z. Also [G, small]: Prop 3.1 needs connected non-singleton sets, so use D_h(closed B_{eps/2}(z), boundary of B_eps(z)) <= D_h(z, boundary of B_eps(z)). 'Essentially identical' is the source's only argument.

NODE: lem:2.4
KIND: lemma
TITLE: Conditional density bound for D_{h+X phi}(0,z)
STATEMENT_SOURCE: source/paper.txt#lem-2.4@L628-L636
PROOF_SOURCE: source/paper.txt#proof-lem-2.4@L695-L711
CONTRACT_ID: B.lem.2.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: delta>0, z in V, s>0; phi, O, X as in def:bump-phi, with the S1-19 repair O = B_rho(0), rho < min(1, dist(0, closure V)) (as printed, with O an arbitrary open set, the annulus cl(O minus B_r(0)) of the proof need not be an annulus and z need not lie in the unbounded component; same kind of repair as lem:2.5); X independent of h
SOURCE_QUANTIFIERS: delta, z, s; one a.s. event for all delta>0,s>0 (S1-22)
SOURCE_CONCLUSION: a.s., P[D_{h+X phi}(0,z) in [s-delta,s+delta] | h] <= C delta / D_h(0,boundary of O) (2.9), with C deterministic depending only on gamma
CONSTANT_SCOPE: C depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:bump-phi, lem:2.5, lem:2.4#derivative-bound, lem:2.4#inverse-bound, lem:2.4#conditional-prob
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.4@L695-L711 | h whole-plane GFF, D_h metric
EDGE: def:bump-phi | source/paper.txt#proof-lem-2.4@L695-L700 | phi, O and X
EDGE: lem:2.5 | source/paper.txt#proof-lem-2.4@L695-L700 | applied with K1={0}, K2={z}, A=closed annulus O minus B_r(0)
EDGE: lem:2.4#derivative-bound | source/paper.txt#proof-lem-2.4@L698-L704 | theta' >= c D_h(0,boundary of O) a.e. on [0,1]
EDGE: lem:2.4#inverse-bound | source/paper.txt#proof-lem-2.4@L704-L708 | inverse of theta is Lipschitz with constant 1/(c D_h(0,boundary of O))
EDGE: lem:2.4#conditional-prob | source/paper.txt#proof-lem-2.4@L706-L710 | conditional probability equals Lebesgue measure of the sublevel set (2.14)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement as printed has 'a.s.' (S1-22 [P]: formal reading on Omega x [0,1] with P x Leb; one a.s. event works for all delta, s, z fixed). The implicit constant is 2/xi (S1-21).

NODE: lem:2.4#derivative-bound
KIND: step
TITLE: Derivative bound theta'(x) >= c D_h(0,boundary O) on [0,1]
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.4@L695-L704
PROOF_SOURCE: source/paper.txt#proof-lem-2.4@L695-L704
CONTRACT_ID: B.lem.2.4.derivative.bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: theta(x)=D_{h+x phi}(0,z); r<dist(0,boundary O)
SOURCE_CONCLUSION: a.s. theta is strictly increasing, absolutely continuous, theta'(x) >= xi e^{xi x} D_h(boundary B_r(0), boundary O) for a.e. x>=0; letting r->0 (r=1/n) gives theta'(x) >= xi D_h(0,boundary O) for a.e. x in [0,1]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.5, def:bump-phi, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.5 | source/paper.txt#proof-lem-2.4@L695-L700 | Lemma 2.5 with K1={0}, K2={z}, A = {r<=abs(w)<=rho} (round annulus, S1-19); phi=1 on A
EDGE: def:bump-phi | source/paper.txt#proof-lem-2.4@L695-L698 | phi equals 1 on O and is >= 0; z in V lies outside A
EDGE: asm:setting | source/paper.txt#proof-lem-2.4@L700-L704 | continuity of D_h at 0: D_h(boundary B_{1/n}(0), boundary O) increases to D_h(0,boundary O)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit r->0 step. S1-21 (T): 'for each x' should be 'for a.e. x'; the a.e. set depends on r, take r=1/n (countable). Application of Lemma 2.5 with A=O minus B_r(0) requires O a disc (S1-19).

NODE: lem:2.4#inverse-bound
KIND: step
TITLE: Inverse of theta is Lipschitz
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.4@L704-L708
PROOF_SOURCE: source/paper.txt#proof-lem-2.4@L704-L708
CONTRACT_ID: B.lem.2.4.inverse.bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: theta absolutely continuous with theta' >= c D_h(0,boundary O) a.e. on [0,1]
SOURCE_CONCLUSION: theta(y)-theta(x) >= c (y-x) D_h(0,boundary O) for x<y in [0,1]; hence theta^{-1}(b)-theta^{-1}(a) <= (b-a)/(c D_h(0,boundary O)) for a<b in [theta(0),theta(1)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.4#derivative-bound
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4#derivative-bound | source/paper.txt#proof-lem-2.4@L704-L707 | integrate the a.e. derivative bound (absolute continuity)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Integration and inversion of a strictly increasing function.

NODE: lem:2.4#conditional-prob
KIND: step
TITLE: Conditional probability given h as a Lebesgue measure (2.14)
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.4@L706-L710
PROOF_SOURCE: source/paper.txt#proof-lem-2.4@L706-L710
CONTRACT_ID: B.lem.2.4.conditional.prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: X ~ Unif[0,1] independent of h
SOURCE_CONCLUSION: P[D_{h+X phi}(0,z) in [s-delta,s+delta] | h] = Leb{x in [0,1]: theta(x) in [s-delta,s+delta]} <= 2 delta/(xi D_h(0,boundary O))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.4#inverse-bound, def:bump-phi
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4#inverse-bound | source/paper.txt#proof-lem-2.4@L706-L710 | length of the sublevel set bounded via the Lipschitz inverse
EDGE: def:bump-phi | source/paper.txt#proof-lem-2.4@L706-L708 | X uniform and independent of h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Independence/Fubini step. S1-22 (P): needs joint measurability of (omega,x) -> theta_omega(x) (measurable in omega, Lipschitz in x). The source's chain '= |{x}| = theta^{-1}(s+delta)-theta^{-1}(s-delta)' implicitly assumes s-delta,s+delta in [theta(0),theta(1)] (clip otherwise).

NODE: lem:2.5
KIND: lemma
TITLE: Weyl-scaling derivative bound for D_{h+x phi}(K1,K2)
STATEMENT_SOURCE: source/paper.txt#lem-2.5@L655-L663
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L665-L693
CONTRACT_ID: B.lem.2.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K1,K2 compact subsets of C; A a region with the topology of a closed Euclidean annulus [AUTO-5/S1-19: round closed annulus {r1<=|w-c|<=r2}]; K1 in the bounded and K2 in the unbounded component of C minus A; phi: C->[0,1] continuous, identically 1 on A; theta(x):=D_{h+x phi}(K1,K2), x>=0
SOURCE_QUANTIFIERS: K1,K2,A,phi deterministic, then a.s.
SOURCE_CONCLUSION: a.s. theta is strictly increasing and locally Lipschitz and theta'(x) >= xi e^{xi x} D_h(inner boundary of A, outer boundary of A) for Lebesgue-a.e. x>=0 (2.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: lem:2.5#route-nearmin, lem:2.5#route-paper
ROUTE_FOR: -
EDGE: lem:2.5#route-nearmin | source/paper.txt#lem-2.5-routes@L665-L693 | alternative proof of the consumer lemma
EDGE: lem:2.5#route-paper | source/paper.txt#lem-2.5-routes@L665-L693 | alternative proof of the consumer lemma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Two routes (AUTO-5): the adopted route-nearmin (near-minimising paths and weighted lengths, S1-20) beside the source's geodesic route route-paper. Per spec this deterministic lemma lists no asm:setting at the statement level (it works with the Weyl-scaling axiom for D_h of the setting; the routes list asm:setting). Used by Lemma 2.4 and by Lemmas 5.8, 5.14 (slice D). The source's last line says 'gives (5.12)'; it means (2.10) (typo).

NODE: lem:2.5#weyl-monotone
KIND: step
TITLE: theta is non-decreasing and locally Lipschitz (Weyl scaling)
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.5@L665-L667
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L665-L667
CONTRACT_ID: B.lem.2.5.weyl.monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: phi >= 0 continuous
SOURCE_CONCLUSION: a.s. theta is non-decreasing, theta(y) <= e^{xi(y-x)} theta(x) for y>x, hence locally Lipschitz and absolutely continuous
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.5@L665-L667 | Weyl scaling (Axiom III) D_{h+f} <= e^{xi sup f} D_h for f continuous
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Common to both routes.

NODE: lem:2.5#limit-derivative
KIND: step
TITLE: From the difference-quotient bound to (2.10) and strict monotonicity
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.5@L691-L693
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L691-L693
CONTRACT_ID: B.lem.2.5.limit.derivative
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: theta locally Lipschitz; (theta(y)-theta(x))/(y-x) >= ((1-e^{-xi(y-x)})/(y-x)) e^{xi y} c for all y>x>=0 with c=D_h(inner boundary, outer boundary)>0
SOURCE_CONCLUSION: theta'(x) >= xi e^{xi x} c for a.e. x>=0 (send y->x), and theta strictly increasing; c>0 since the boundaries are disjoint compact sets
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-lebesgue-differentiation
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-lebesgue-differentiation | source/paper.txt#proof-lem-2.5@L691-L693 | locally Lipschitz theta is differentiable a.e.; derivative bound from the limit of the quotient
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit y->x. Shared by both routes, whose conclusion (2.13) is its premise. Strictness uses c>0 (not stated in the source).

NODE: lem:2.5#route-paper
KIND: route
TITLE: Lemma 2.5 via D_{h+y phi}-geodesics (the source's route)
STATEMENT_SOURCE: source/paper.txt#lem-2.5@L655-L663
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L665-L693
CONTRACT_ID: B.lem.2.5.route.paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the conclusion of Lemma 2.5 (via the quotient bound (2.13))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:2.5#weyl-monotone, lem:2.5#paper-geodesic, lem:2.5#paper-first-last, lem:2.5#paper-length-comparison, lem:2.5#paper-quotient, lem:2.5#limit-derivative
ROUTES: -
ROUTE_FOR: lem:2.5
EDGE: asm:setting | source/paper.txt#proof-lem-2.5@L668-L672 | D_h, Weyl scaling, internal metrics
EDGE: lem:2.5#weyl-monotone | source/paper.txt#proof-lem-2.5@L665-L667 | monotonicity and Lipschitz continuity of theta
EDGE: lem:2.5#paper-geodesic | source/paper.txt#proof-lem-2.5@L668-L672 | existence of a D_{h+y phi}-geodesic P_y from K1 to K2
EDGE: lem:2.5#paper-first-last | source/paper.txt#proof-lem-2.5@L672-L676 | first hitting time sigma of outer boundary, last time tau before sigma on inner boundary
EDGE: lem:2.5#paper-length-comparison | source/paper.txt#proof-lem-2.5@L676-L683 | lengths of the pieces of P_y in the metrics D_{h+y phi} and D_{h+x phi}
EDGE: lem:2.5#paper-quotient | source/paper.txt#proof-lem-2.5@L683-L691 | (2.12)-(2.13): lower bound for the difference quotient
EDGE: lem:2.5#limit-derivative | source/paper.txt#proof-lem-2.5@L691-L693 | send y->x
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Literal source proof (geodesic). Two SOURCE_GAPs inside (S1-20): simultaneous existence of geodesics for all y; D_{h+f}-length identities. Not adopted; kept beside the adopted route.

NODE: lem:2.5#paper-geodesic
KIND: step
TITLE: Existence of a D_{h+y phi}-geodesic from K1 to K2
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.5@L668-L672
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L668-L672
CONTRACT_ID: B.lem.2.5.paper.geodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: y>=0
SOURCE_CONCLUSION: a path P_y:[0,theta(y)]->C from K1 to K2 of minimal D_{h+y phi}-length, parametrised by D_{h+y phi}-length
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.5@L668-L672 | length space structure and compactness of D_h-bounded sets
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-20(i) (G): the source says 'such a geodesic exists by a straightforward compactness argument'. For each fixed y it exists a.s.; existence simultaneously for all y in [0,infinity) on one a.s. event does not follow from 'a.s. for each y' (uncountable union) and needs a deterministic argument from properties of D_h on one a.s. event. Repair given by S1-20 is the nearmin route.

NODE: lem:2.5#paper-first-last
KIND: step
TITLE: First/last hitting times sigma, tau; (2.11)
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.5@L672-L676
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L672-L676
CONTRACT_ID: B.lem.2.5.paper.first.last
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: P_y path from K1 to K2 crossing the annulus A
SOURCE_CONCLUSION: with sigma = first time P_y hits the outer boundary, tau = last time before sigma on the inner boundary, P_y([tau,sigma]) subset A and sigma-tau >= e^{xi y} D_h(inner,outer) (2.11), because on A the D_{h+y phi}-length of P_y|[tau,sigma] is e^{xi y} times its D_h-length and this piece joins the inner to the outer boundary
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.5#paper-geodesic, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.5#paper-geodesic | source/paper.txt#proof-lem-2.5@L672-L676 | the path P_y
EDGE: asm:setting | source/paper.txt#proof-lem-2.5@L672-L676 | phi=1 on A so the internal metric of D_{h+y phi} on A is e^{xi y} times that of D_h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Topological step (K1 in the bounded and K2 in the unbounded component; elementary for round annuli, S1-19). SOURCE_GAP: not recorded in S1. The printed chain "sigma-tau >= D_{h+y phi}(inner,outer) = e^{xi y} D_h(inner,outer)" (paper.txt L676) has a false middle equality for the whole-plane distances: phi <= 1 off A only gives D_{h+y phi} <= e^{xi y} D_h, and the equality holds only for the internal metrics on A. The needed inequality sigma-tau >= e^{xi y} D_h(inner,outer) is true by the length route above (the same chain as in route-nearmin); the source conflates internal and global distance. Orchestrator to confirm.

NODE: lem:2.5#paper-length-comparison
KIND: step
TITLE: Weyl length identities for the pieces of P_y
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.5@L676-L683
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L676-L683
CONTRACT_ID: B.lem.2.5.paper.length.comparison
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: y>x>=0, phi=1 on A, phi>=0
SOURCE_CONCLUSION: the D_{h+x phi}-length of P_y|[tau,sigma] is e^{-xi(y-x)}(sigma-tau); the D_{h+x phi}-length of the complementary pieces is at most their D_{h+y phi}-length theta(y)-(sigma-tau)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.5#paper-first-last, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.5#paper-first-last | source/paper.txt#proof-lem-2.5@L676-L680 | the segments the piece of P_y between tau and sigma and the complement
EDGE: asm:setting | source/paper.txt#proof-lem-2.5@L676-L683 | Weyl scaling at the level of lengths
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-20(ii) (G): the source uses the identity length_{D_{h+f}}(P) = integral e^{xi f} d(length_{D_h}) without stating it; the base states only distance versions of Weyl scaling.

NODE: lem:2.5#paper-quotient
KIND: step
TITLE: Difference quotient bound (2.12)-(2.13), geodesic version
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.5@L683-L691
PROOF_SOURCE: source/paper.txt#proof-lem-2.5@L683-L691
CONTRACT_ID: B.lem.2.5.paper.quotient
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: y>x>=0
SOURCE_CONCLUSION: theta(x) <= theta(y) - (1-e^{-xi(y-x)}) e^{xi y} D_h(inner,outer); hence (theta(y)-theta(x))/(y-x) >= ((1-e^{-xi(y-x)})/(y-x)) e^{xi y} D_h(inner,outer)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.5#paper-length-comparison, lem:2.5#paper-first-last
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.5#paper-length-comparison | source/paper.txt#proof-lem-2.5@L683-L688 | Dh+x phi-length of P_y bounds theta(x) from above
EDGE: lem:2.5#paper-first-last | source/paper.txt#proof-lem-2.5@L683-L688 | (2.11) bounds sigma-tau from below
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display chain (2.12), (2.13).

NODE: lem:2.5#route-nearmin
KIND: route
TITLE: Lemma 2.5 via near-minimising paths and weighted lengths (adopted, AUTO-5)
STATEMENT_SOURCE: source/paper.txt#lem-2.5@L655-L663
PROOF_SOURCE: review/source-audit/S1.md#S1-20@L188-L194
CONTRACT_ID: B.lem.2.5.route.nearmin
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the conclusion of Lemma 2.5 (via the quotient bound (2.13) with an eta-error that is sent to 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:2.5#weyl-monotone, lem:2.5#nearmin-weighted-length, lem:2.5#nearmin-split, lem:2.5#nearmin-quotient, lem:2.5#limit-derivative
ROUTES: -
ROUTE_FOR: lem:2.5
EDGE: asm:setting | review/source-audit/S1.md#S1-20@L188-L194 | D_h, Axiom III (D_{h+f}(K1,K2) as an infimum of weighted lengths)
EDGE: lem:2.5#weyl-monotone | source/paper.txt#proof-lem-2.5@L665-L667 | monotonicity and Lipschitz continuity of theta, as in the source
EDGE: lem:2.5#nearmin-weighted-length | review/source-audit/S1.md#S1-20@L188-L194 | theta(x) is the infimum over D_h-rectifiable curves of the weighted length
EDGE: lem:2.5#nearmin-split | source/paper.txt#proof-lem-2.5@L672-L683 | split a near-minimiser at tau<sigma as in the source's geodesic argument
EDGE: lem:2.5#nearmin-quotient | source/paper.txt#proof-lem-2.5@L683-L691 | (2.12)-(2.13) with eta, then eta->0
EDGE: lem:2.5#limit-derivative | source/paper.txt#proof-lem-2.5@L691-L693 | send y->x
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route (AUTO-5, S1-20 'Recommended route'): no geodesic, weighted lengths L_f(P)=integral e^{xi f(P(t))} d len_{D_h}. Statement of Lemma 2.5 unchanged except that A is a round closed annulus (S1-19).

NODE: lem:2.5#nearmin-weighted-length
KIND: step
TITLE: Axiom III as infimum of weighted lengths
STATEMENT_SOURCE: source/paper.txt#lem-2.5@L655-L663
PROOF_SOURCE: review/source-audit/S1.md#S1-20@L188-L194
CONTRACT_ID: B.lem.2.5.nearmin.weighted.length
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: f continuous, K1,K2 compact
SOURCE_CONCLUSION: a.s. for all continuous f simultaneously, D_{h+f}(K1,K2) = inf over D_h-rectifiable curves P from K1 to K2 of L_f(P) = integral e^{xi f(P(t))} d len_{D_h}(t)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | review/source-audit/S1.md#S1-20@L188-L194 | Axiom III and length-space structure of D_h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Introduced by the adopted re-route (AUTO-5); not in the source. Cost note: weighted-length API (~250-400 lines per S1-20). Replaces the source's two geodesic claims.

NODE: lem:2.5#nearmin-split
KIND: step
TITLE: Split of a near-minimiser at tau<sigma on a round annulus
STATEMENT_SOURCE: source/paper.txt#lem-2.5@L655-L663
PROOF_SOURCE: review/source-audit/S1.md#S1-20@L188-L194
CONTRACT_ID: B.lem.2.5.nearmin.split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: y>x>=0, eta>0, round closed annulus A with phi=1 on A, phi>=0
SOURCE_CONCLUSION: choose a curve P from K1 to K2 with L_{y phi}(P) <= theta(y)+eta; with sigma, tau as in the source, L_{y phi}(P|[tau,sigma]) = e^{xi y} len(P|[tau,sigma]) >= e^{xi y} D_h(inner,outer), L_{x phi}(P|[tau,sigma]) = e^{-xi(y-x)} L_{y phi}(P|[tau,sigma]), and L_{x phi} <= L_{y phi} off the piece
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.5#nearmin-weighted-length, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.5#nearmin-weighted-length | review/source-audit/S1.md#S1-20@L188-L194 | existence of near-minimisers and the weighted length formula
EDGE: asm:setting | source/paper.txt#proof-lem-2.5@L672-L683 | phi=1 on A and phi>=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Analogue of paper-first-last and paper-length-comparison with eta-slack; round annulus makes hitting times elementary (S1-19).

NODE: lem:2.5#nearmin-quotient
KIND: step
TITLE: Difference quotient bound with eta, then eta->0
STATEMENT_SOURCE: source/paper.txt#lem-2.5@L655-L663
PROOF_SOURCE: review/source-audit/S1.md#S1-20@L188-L194
CONTRACT_ID: B.lem.2.5.nearmin.quotient
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: y>x>=0
SOURCE_CONCLUSION: theta(x) <= theta(y) + eta - (1-e^{-xi(y-x)}) e^{xi y} D_h(inner,outer) for all eta>0, hence (2.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.5#nearmin-split, lem:2.5#nearmin-weighted-length
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.5#nearmin-split | review/source-audit/S1.md#S1-20@L188-L194 | the near-minimiser's split gives the inequality with eta
EDGE: lem:2.5#nearmin-weighted-length | review/source-audit/S1.md#S1-20@L188-L194 | theta(x) is at most the weighted length L_{x phi}(P) of the chosen curve (infimum characterisation)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit eta->0.

NODE: lem:2.6
KIND: lemma
TITLE: One-point estimate for the event with h+X phi in place of h
STATEMENT_SOURCE: source/paper.txt#lem-2.6@L715-L721
PROOF_SOURCE: source/paper.txt#proof-lem-2.6@L722-L762
CONTRACT_ID: B.lem.2.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_alpha^eps(z; h+X phi) defined as (2.1) with h+X phi in place of h; z in V; eps>0 [S1-14: eps<eps0]; alpha in [-2,2]
SOURCE_QUANTIFIERS: z in V, eps, alpha; o_zeta(1) rate depends only on gamma, o_eps(1) on V,alpha,zeta,gamma
SOURCE_CONCLUSION: P[E_alpha^eps(z; h+X phi)] <= eps^{xi(Q-alpha)+alpha^2/2+o_zeta(1)+o_eps(1)} (2.15)
CONSTANT_SCOPE: rates as in Prop 2.2
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, eq:2.1, def:bump-phi, lem:2.6#G-bound, lem:2.6#conditional-density, lem:2.6#holder-q
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.6@L722-L762 | h GFF, D_h metric, Axiom III
EDGE: eq:2.1 | source/paper.txt#lem-2.6@L715-L721 | the event E_alpha^eps(z;.) of (2.1)
EDGE: def:bump-phi | source/paper.txt#proof-lem-2.6@L722-L730 | phi, O, X
EDGE: lem:2.6#G-bound | source/paper.txt#proof-lem-2.6@L722-L737 | short-range comparison event G and its probability (2.16)
EDGE: lem:2.6#conditional-density | source/paper.txt#proof-lem-2.6@L739-L750 | (2.17)-(2.18): long-range factor from Lemma 2.4
EDGE: lem:2.6#holder-q | source/paper.txt#proof-lem-2.6@L754-L762 | (2.19) and q->1 give (2.15)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement allows alpha in [-2,2]; S1-14 restricts eps.

NODE: lem:2.6#G-bound
KIND: step
TITLE: Event G_alpha^eps(z), inclusion by Weyl scaling, and (2.16)
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.6@L722-L737
PROOF_SOURCE: source/paper.txt#proof-lem-2.6@L722-L737
CONTRACT_ID: B.lem.2.6.G.bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z in V, alpha in [-2,2], zeta
SOURCE_CONCLUSION: G_alpha^eps(z) := {S_eps(z) in [e^{-xi} eps^{xi(Q-alpha)+zeta}, e^{xi} eps^{xi(Q-alpha)-zeta}]} contains {sup_{u,v in B_eps(z)} D_{h+X phi}(u,v) in [eps^{xi(Q-alpha)+zeta}, eps^{xi(Q-alpha)-zeta}]} (Weyl scaling, X in [0,1]) and P[G_alpha^eps(z)] <= eps^{alpha^2/2+o_zeta(1)+o_eps(1)} (2.16)
CONSTANT_SCOPE: rates as in Prop 2.2
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3, def:bump-phi, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#proof-lem-2.6@L733-L737 | applied with alpha +- zeta/xi in place of alpha to the two endpoints of the band
EDGE: asm:setting | source/paper.txt#proof-lem-2.6@L730-L733 | Weyl scaling (Axiom III): e^{-xi X} D_h <= D_{h+X phi} <= e^{xi X} D_h
EDGE: def:bump-phi | source/paper.txt#proof-lem-2.6@L730-L733 | phi in [0,1] and X in [0,1] give the Weyl-scaling inclusion by factors e^{-xi} and e^{xi}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses Lemma 2.3 at shifted parameters alpha -+ zeta/xi, by cases on the sign of alpha. If alpha >= zeta/xi, G is contained in the upper-tail event {S_eps >= e^{-xi} eps^{xi(Q-alpha')}} with alpha' = alpha - zeta/xi in [0,2] ((2.3); e^{-xi} is absorbed in o_eps(1)). If alpha <= -zeta/xi, G is contained in the lower-tail event of (2.4) with alpha'' = alpha + zeta/xi < 0. If abs(alpha) < zeta/xi, the trivial bound P <= 1 is used and alpha^2/2 < zeta^2/(2 xi^2) is absorbed into o_zeta(1) (which may be negative). In every case the exponent is at least alpha^2/2 - 2 zeta/xi - zeta^2/(2 xi^2), so one rate r_zeta(zeta) = -(2 zeta/xi + zeta^2/(2 xi^2)) serves all alpha in [-2,2]. SOURCE_GAP: S1-31/S1-38 (the case split is not written in the source). The earlier remark that Lemma 2.3 is needed above alpha = 2 was mistaken: only the upper tail at alpha - zeta/xi <= 2 is used. Event G is in sigma(h) (measurable via rational points).

NODE: lem:2.6#conditional-density
KIND: step
TITLE: Condition on h: long-range factor via Lemma 2.4 (2.17)-(2.18)
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.6@L739-L750
PROOF_SOURCE: source/paper.txt#proof-lem-2.6@L739-L750
CONTRACT_ID: B.lem.2.6.conditional.density
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z in V, alpha, eps, zeta
SOURCE_CONCLUSION: since G_alpha^eps(z) is sigma(h)-measurable, a.s. P[D_{h+X phi}(0,z) in [s-eps^{xi(Q-alpha)-zeta}, s+eps^{xi(Q-alpha)-zeta}] | h] 1_G <= C eps^{xi(Q-alpha)-zeta} D_h(0,boundary O)^{-1} 1_G (2.17); hence P[E_alpha^eps(z;h+X phi)] <= C eps^{xi(Q-alpha)-zeta} E[D_h(0,boundary O)^{-1} 1_G] (2.18)
CONSTANT_SCOPE: C depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.4, lem:2.6#G-bound, def:bump-phi
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4 | source/paper.txt#proof-lem-2.6@L739-L745 | applied with delta=eps^{xi(Q-alpha)-zeta}
EDGE: lem:2.6#G-bound | source/paper.txt#proof-lem-2.6@L739-L750 | E_alpha^eps(z;h+X phi) is contained in the intersection with G, and G is sigma(h)-measurable
EDGE: def:bump-phi | source/paper.txt#proof-lem-2.6@L745-L750 | X independent of h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability claim 'G in sigma(h)' (spec section 6). Taking expectations over X and h uses Fubini on the product space.

NODE: lem:2.6#holder-q
KIND: step
TITLE: Holder with negative moments of D_h(0,boundary O); q->1
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.6@L754-L762
PROOF_SOURCE: source/paper.txt#proof-lem-2.6@L754-L762
CONTRACT_ID: B.lem.2.6.holder.q
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: p,q>1, 1/p+1/q=1
SOURCE_CONCLUSION: E[D_h(0,boundary O)^{-1} 1_G] <= E[D_h(0,boundary O)^{-p}]^{1/p} P[G]^{1/q} <= eps^{alpha^2/(2q)+o_zeta(1)+o_eps(1)} (2.19); sending q->1 gives (2.15)
CONSTANT_SCOPE: constant depends on p,V only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-prop3.1, lem:2.6#G-bound, lem:2.6#conditional-density
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-prop3.1 | source/paper.txt#proof-lem-2.6@L754-L756 | D_h(0,boundary O) has finite negative moments of all orders
EDGE: lem:2.6#G-bound | source/paper.txt#proof-lem-2.6@L756-L761 | (2.16) bounds P[G]
EDGE: lem:2.6#conditional-density | source/paper.txt#proof-lem-2.6@L756-L761 | (2.18) is the quantity to which Holder is applied
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Moment/Holder step and limit q->1. S1-42 (G): Prop 3.1 needs non-singleton connected sets, so use D_h(0,boundary O) >= D_h(closed B_{rho/2}(0), boundary B_rho(0)) with O=B_rho(0); constants depend on V through rho.

NODE: prop:2.2
KIND: proposition
TITLE: One-point upper bound for the event E_alpha^eps(z)
STATEMENT_SOURCE: source/paper.txt#prop-2.2@L510-L517
PROOF_SOURCE: source/paper.txt#proof-prop-2.2@L764-L795
CONTRACT_ID: B.prop.2.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in [-2,2]; z in V (V bounded open, 0 not in closure V); eps>0 [S1-14: eps in (0,eps0), eps0<=1/4]; fixed zeta>0
SOURCE_QUANTIFIERS: alpha, z in V, eps; o_zeta(1) rate depends only on gamma; o_eps(1) rate depends only on V, alpha, zeta, gamma, not on z
SOURCE_CONCLUSION: P[E_alpha^eps(z)] <= eps^{xi(Q-alpha)+alpha^2/2+o_zeta(1)+o_eps(1)} (2.2)
CONSTANT_SCOPE: o_zeta(1) depends only on gamma; o_eps(1) depends only on V, alpha, zeta, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, eq:2.1, lem:2.6, prop:2.2#rn-density, prop:2.2#rn-holder, prop:2.2#jensen
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-prop-2.2@L764-L795 | h whole-plane GFF, D_h, Axiom III
EDGE: eq:2.1 | source/paper.txt#prop-2.2@L510-L517 | the event E_alpha^eps(z)
EDGE: lem:2.6 | source/paper.txt#proof-prop-2.2@L764-L795 | the h+X phi version, (2.15), is what is transferred to h
EDGE: prop:2.2#rn-density | source/paper.txt#proof-prop-2.2@L764-L772 | RN derivative M_X between the laws of h and h+X phi given X
EDGE: prop:2.2#rn-holder | source/paper.txt#proof-prop-2.2@L772-L789 | Holder with exponents p,q (2.21)
EDGE: prop:2.2#jensen | source/paper.txt#proof-prop-2.2@L789-L795 | expectation over X, Jensen, q->1 (2.22)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Inventory display (2.2) is the conclusion. Rates: S1-23 (T): the constant in (2.21) is exp((p-1)(phi,phi)_nabla/2), which depends on phi (i.e. on V), not on gamma; absorbed into the o_eps rate.

NODE: prop:2.2#rn-density
KIND: step
TITLE: Radon-Nikodym density of the law of h w.r.t. h+X phi given X (2.20)
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.2@L764-L772
PROOF_SOURCE: source/paper.txt#proof-prop-2.2@L764-L772
CONTRACT_ID: B.prop.2.2.rn.density
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: X in [0,1], phi smooth compactly supported with phi=0 on the unit circle
SOURCE_CONCLUSION: conditionally on X, the law of h is absolutely continuous w.r.t. the law of h+X phi with density M_X = exp(-X (h+X phi, phi)_nabla + X^2 (phi,phi)_nabla/2); h and h+X phi have the same additive-constant normalisation
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2, def:bump-phi, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2 | source/paper.txt#proof-prop-2.2@L764-L768 | Cameron-Martin / RN derivative for the GFF
EDGE: def:bump-phi | source/paper.txt#proof-prop-2.2@L768-L772 | phi vanishes on the unit circle
EDGE: asm:setting | source/paper.txt#proof-prop-2.2@L764-L772 | normalised whole-plane GFF
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Change-of-measure step (spec section 6). SOURCE_GAP: S1-24 (G): the transfer of Lemma A.2 (mean-zero pairings) to the normalised whole-plane GFF and the Fubini over X in [0,1] are to be built; the sign of the density was re-checked in the audit. Lemma A.2 is slice E's node.

NODE: prop:2.2#rn-holder
KIND: step
TITLE: Holder inequality with the exact moment of M_X (2.21)
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.2@L772-L789
PROOF_SOURCE: source/paper.txt#proof-prop-2.2@L772-L789
CONTRACT_ID: B.prop.2.2.rn.holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: p,q>1, 1/p+1/q=1, X in [0,1]
SOURCE_CONCLUSION: P[E_alpha^eps(z) | X] = E[M_X 1_{E_alpha^eps(z;h+X phi)} | X] <= E[M_X^p | X]^{1/p} P[E_alpha^eps(z;h+X phi) | X]^{1/q} <= C P[E_alpha^eps(z;h+X phi) | X]^{1/q}, E[M_X^p|X] Gaussian moment with (h,phi)_nabla ~ N(0,(phi,phi)_nabla)
CONSTANT_SCOPE: C depends on p, phi (S1-23), not on eps, z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.2#rn-density, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.2#rn-density | source/paper.txt#proof-prop-2.2@L772-L786 | M_X is the density used in the change of measure
EDGE: asm:setting | source/paper.txt#proof-prop-2.2@L776-L786 | (h,phi)_nabla is centred Gaussian with variance (phi,phi)_nabla
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Holder step with the Gaussian moment calculation; X in [0,1] bounds the constant.

NODE: prop:2.2#jensen
KIND: step
TITLE: Average over X, Jensen, q->1: (2.22) and conclusion
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.2@L789-L795
PROOF_SOURCE: source/paper.txt#proof-prop-2.2@L789-L795
CONTRACT_ID: B.prop.2.2.jensen
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: q>1
SOURCE_CONCLUSION: P[E_alpha^eps(z)] <= C P[E_alpha^eps(z;h+X phi)]^{1/q} (2.22) by concavity of x->x^{1/q}; since q is arbitrarily close to 1 and (2.15), (2.2) follows
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.2#rn-holder, lem:2.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.2#rn-holder | source/paper.txt#proof-prop-2.2@L789-L792 | (2.21) integrated over X
EDGE: lem:2.6 | source/paper.txt#proof-prop-2.2@L792-L795 | (2.15) with the exponent divided by q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit q->1: the o_zeta rate and o_eps rate absorb the 1/q factor.

NODE: eq:2.23
KIND: display
TITLE: Holder event H^eps (2.23) (sup form)
STATEMENT_SOURCE: source/paper.txt#eq-2.23@L797-L800
PROOF_SOURCE: -
CONTRACT_ID: B.eq.2.23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: fixed zeta>0; V as in Section 2.1; eps>0
SOURCE_QUANTIFIERS: zeta, V, eps
SOURCE_CONCLUSION: H^eps := {for all z in V: S_eps(z) in [eps^{xi(Q+2)+zeta}, eps^{xi(Q-2)-zeta}]} (AUTO-6, sup form)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:supDistBall
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-2.23@L797-L800 | D_h of the standing setting
EDGE: def:supDistBall | source/paper.txt#eq-2.23@L797-L800 | S_eps(z) is the sup of D_h over B_eps(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6 / S1-25 (class F): as printed, H^eps = {D_h(u,v) in [eps^{xi(Q+2)+zeta}, eps^{xi(Q-2)-zeta}] for all u,v in B_{2eps}(V) with |u-v|<=2eps} is empty (u=v gives 0, and D_h(u,v)<=C|u-v|^chi below the lower end for 0<|u-v|<<eps), so P[H^eps]->1 is false. The adopted reading is the sup form above, which is all Prop 2.7 uses (S_eps(z) in the band for every z in V). Measurable via rational z for eps<eps0.

NODE: eq:2.23#prob-one
KIND: application
TITLE: P[H^eps] -> 1 from [DFG+19, Thm 1.7]
STATEMENT_SOURCE: source/paper.txt#eq-2.23-prob@L801-L801
PROOF_SOURCE: source/paper.txt#eq-2.23-prob@L801-L801
CONTRACT_ID: B.eq.2.23.prob.one
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: fixed zeta>0, V
SOURCE_CONCLUSION: P[H^eps] -> 1 as eps->0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.23, ext:dfg19-thm1.7, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.23 | source/paper.txt#eq-2.23-prob@L801-L801 | the event whose probability tends to 1
EDGE: ext:dfg19-thm1.7 | source/paper.txt#eq-2.23-prob@L801-L801 | a.s. local Holder continuity of the identity map and of its inverse
EDGE: asm:setting | source/paper.txt#eq-2.23-prob@L801-L801 | D_h-diameter lower/upper Holder bounds
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-25 (F-type repair bridge): [DFG+19, Thm 1.7] is the a.s. local Holder statement, not a scale-eps probability. P[H^eps]->1 follows in a few lines: a.s. exists a random eps_1 with D_h(u,v)<=|u-v|^{xi(Q-2)-zeta/2} and >=|u-v|^{xi(Q+2)+zeta/2} for u,v in closure B_{2 eps_1}(V), |u-v|<=2eps_1, so S_eps(z) in the band for eps<eps_1; P[H^eps]>=P[eps_1>eps]->1. The source does not write this argument; the argument is the audit's.

NODE: prop:2.7
KIND: proposition
TITLE: Worst-case one-point estimates (ball hits boundary, Holder event)
STATEMENT_SOURCE: source/paper.txt#prop-2.7@L804-L816
PROOF_SOURCE: source/paper.txt#proof-prop-2.7@L819-L851
CONTRACT_ID: B.prop.2.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in V; eps>0 [S1-14: eps<eps0]; for (2.25) p in [0,2d_gamma/gamma-1]; fixed zeta>0
SOURCE_QUANTIFIERS: z in V, eps, p; o_zeta(1) depends only on gamma, o_eps(1) on V,zeta,p,gamma
SOURCE_CONCLUSION: (2.24) P[B_eps(z) meets boundary of B_s, H^eps] <= eps^{xi Q - xi^2/2+o_zeta(1)+o_eps(1)}; (2.25) for p in [0,2d_gamma/gamma-1]: E[S_eps(z)^p 1{B_eps(z) meets boundary of B_s, H^eps}] <= eps^{(p+1) xi Q-(p+1)^2 xi^2/2+o_zeta(1)+o_eps(1)}
CONSTANT_SCOPE: rates as in Prop 2.2
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, eq:2.23, prop:2.7#discretize, prop:2.7#exponent-min, prop:2.7#bound-2.24, prop:2.7#bound-2.25
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-prop-2.7@L819-L851 | setting for the events
EDGE: eq:2.23 | source/paper.txt#proof-prop-2.7@L819-L825 | H^eps truncation
EDGE: prop:2.7#discretize | source/paper.txt#proof-prop-2.7@L821-L830 | grid of alpha values and covering of the exponent range
EDGE: prop:2.7#exponent-min | source/paper.txt#proof-prop-2.7@L833-L837 | minimum of the exponent over alpha
EDGE: prop:2.7#bound-2.24 | source/paper.txt#proof-prop-2.7@L830-L837 | union bound over the grid with Prop 2.2 gives (2.24)
EDGE: prop:2.7#bound-2.25 | source/paper.txt#proof-prop-2.7@L838-L851 | moment version gives (2.25)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Inventory displays (2.24),(2.25),(2.26),(2.27) mapped here/to the steps.

NODE: prop:2.7#discretize
KIND: step
TITLE: Grid of alpha values and covering by sup-bands
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.7@L821-L830
PROOF_SOURCE: source/paper.txt#proof-prop-2.7@L821-L830
CONTRACT_ID: B.prop.2.7.discretize
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta>0
SOURCE_CONCLUSION: choose -2=alpha_0<...<alpha_N=2 with mesh <= zeta/xi, N=ceil(4 xi/zeta) depending only on zeta; then on H^eps with B_eps(z) meeting the boundary of B_s, E_{alpha_j}^eps(z) occurs for some j in [0,N]
CONSTANT_SCOPE: N depends only on zeta, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.23, lem:2.1, eq:2.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.23 | source/paper.txt#proof-prop-2.7@L822-L825 | on H^eps, S_eps(z) lies in [eps^{xi(Q+2)+zeta}, eps^{xi(Q-2)-zeta}]
EDGE: lem:2.1 | source/paper.txt#proof-prop-2.7@L825-L829 | the covering gives the sup-condition; Lemma 2.1 gives E_{alpha_j}^eps(z)
EDGE: eq:2.1 | source/paper.txt#proof-prop-2.7@L825-L829 | the events E_{alpha_j}^eps(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice and covering. S1-26 (T): 'N depends only on alpha, zeta' should read 'only on zeta' (no alpha in the partition); the covered interval is the exponent range [xi(Q-2)-zeta, xi(Q+2)+zeta], not [-2-zeta,2+zeta].

NODE: prop:2.7#exponent-min
KIND: step
TITLE: Minimum of the exponents over alpha (worst case)
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.7@L833-L837
PROOF_SOURCE: source/paper.txt#proof-prop-2.7@L833-L837
CONTRACT_ID: B.prop.2.7.exponent.min
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: p in [0,2d_gamma/gamma-1]
SOURCE_CONCLUSION: alpha -> xi(Q-alpha)+alpha^2/2 is convex on [-2,2] with minimum at alpha=xi equal to xi Q - xi^2/2; alpha -> xi(Q-alpha)(p+1)+alpha^2/2 has minimum at alpha=(p+1) xi in [-2,2] iff p<=2d_gamma/gamma-1, value (p+1) xi Q-(p+1)^2 xi^2/2
CONSTANT_SCOPE: gamma-only arithmetic
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-27 (T): the source says 'maximum ... attained at alpha=xi'; it is the minimum of the exponent (largest probability). Pure calculus; kept as a step because the parameter alpha=(p+1)xi must lie in [-2,2], which fixes the p range.

NODE: prop:2.7#bound-2.24
KIND: step
TITLE: Union bound over the grid: (2.26) and (2.24)
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.7@L830-L837
PROOF_SOURCE: source/paper.txt#proof-prop-2.7@L830-L837
CONTRACT_ID: B.prop.2.7.bound.2.24
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z in V
SOURCE_CONCLUSION: P[B_eps(z) meets boundary of B_s, H^eps] <= sum_{j=0}^N P[E_{alpha_j}^eps(z)] <= (N+1) eps^{xi Q-xi^2/2+o_zeta(1)+o_eps(1)} = eps^{xi Q - xi^2/2+o_zeta(1)+o_eps(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.2, prop:2.7#discretize, prop:2.7#exponent-min
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.2 | source/paper.txt#proof-prop-2.7@L830-L832 | (2.2) for each alpha_j in [-2,2]
EDGE: prop:2.7#discretize | source/paper.txt#proof-prop-2.7@L826-L830 | event inclusion into the union over j
EDGE: prop:2.7#exponent-min | source/paper.txt#proof-prop-2.7@L833-L837 | smallest exponent dominates the sum
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union bound over a finite grid; the o_zeta(1) rate must be uniform over grid points, which is why Prop 2.2's rate depends only on gamma (S1-34).

NODE: prop:2.7#bound-2.25
KIND: step
TITLE: Moment version: (2.27) and (2.25)
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.7@L838-L851
PROOF_SOURCE: source/paper.txt#proof-prop-2.7@L838-L851
CONTRACT_ID: B.prop.2.7.bound.2.25
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: p in [0,2d_gamma/gamma-1], z in V
SOURCE_CONCLUSION: E[S_eps(z)^p 1{B_eps(z) meets boundary of B_s, H^eps}] <= sum_j eps^{xi(Q-alpha_j)p+o_zeta(1)} P[E_{alpha_j}^eps(z)] <= sum_j eps^{xi(Q-alpha_j)(p+1)+alpha_j^2/2+o_zeta(1)+o_eps(1)} <= eps^{(p+1) xi Q-(p+1)^2 xi^2/2+o_zeta(1)+o_eps(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.2, prop:2.7#discretize, prop:2.7#exponent-min
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.2 | source/paper.txt#proof-prop-2.7@L838-L846 | (2.2) at each grid point
EDGE: prop:2.7#discretize | source/paper.txt#proof-prop-2.7@L838-L842 | on E_{alpha_j}^eps(z) the sup is at most eps^{xi(Q-alpha_j)-zeta}
EDGE: prop:2.7#exponent-min | source/paper.txt#proof-prop-2.7@L846-L851 | minimum at alpha=(p+1) xi, in [-2,2] iff p in [0,2d_gamma/gamma-1]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Moment step; the 'eps^{xi(Q-alpha_j)p+o_zeta(1)}' bound for the sup uses the band upper end of E_alpha_j.

NODE: thm:1.1#proof-upper-reduce
KIND: step
TITLE: Reduction to V in C minus {0}: (2.28)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L853-L859
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L853-L859
CONTRACT_ID: B.thm.1.1.proof.upper.reduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0 fixed; V bounded open with 0 not in closure V
SOURCE_CONCLUSION: it suffices to show: for each V as in Section 2.1, a.s. dim^0_H(boundary of B_s intersect V) <= 2-xi Q+xi^2/2 and dim^gamma_H(boundary of B_s intersect V) <= d_gamma-1 (2.28)
CONSTANT_SCOPE: V ranges over a countable exhaustion of C minus {0}
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-hausdorff-covering, def:ballBdy
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-1.1-upper@L853-L856 | countable stability of Hausdorff dimension (Euclidean and quantum) over V_n={1/n<abs(z)<n}
EDGE: def:ballBdy | source/paper.txt#proof-thm-1.1-upper@L853-L856 | 0 is in B_s so 0 is not in the boundary and the boundary is the union of its intersections with V_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier/exhaustion step. S1-29(a): V_n={1/n<|z|<n}; 0 not in the boundary of B_s since D_h(0,0)=0<s.

NODE: thm:1.1#proof-upper-cover-Z
KIND: step
TITLE: Covering set Z^eps of at most O(eps^{-2}) points
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L861-L863
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L861-L863
CONTRACT_ID: B.thm.1.1.proof.upper.cover.Z
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: V bounded, eps>0
SOURCE_CONCLUSION: there is a finite Z^eps subset V with #Z^eps <= O_V(eps^{-2}) and union of B_eps(z), z in Z^eps, covering V (and, per S1-36(b), Z^eps can be taken in V intersect Q^2)
CONSTANT_SCOPE: O(.) depends on V only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covering construction (spec section 6). Deterministic. Shared with Thm 1.2 and Thm 2.9 (S1-29(d)). In the source's Thm 1.2 emptiness line 'the balls B_eps(z) for z in Z^eps cover Z^eps' is a typo for V.

NODE: thm:1.1#proof-upper-subsequence
KIND: step
TITLE: Probability tending to 1 gives a.s. a random subsequence of scales
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L865-L870
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L865-L870
CONTRACT_ID: B.thm.1.1.proof.upper.subsequence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: events A_k measurable with P[A_k]->1 along eps_k->0
SOURCE_CONCLUSION: P[limsup A_k] >= limsup P[A_k] = 1 (reverse Fatou), so a.s. A_k holds for infinitely many k; for countably many parameters (zeta=zeta_m, rational p) simultaneously
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Borel-Cantelli-type closure over scales (spec section 6). The source says 'it holds with probability tending to 1; in particular a.s. there is a random sequence E of eps-values'. S1-29(b). Used by the Euclidean, quantum and Thm 1.2 arguments.

NODE: thm:1.1#proof-upper-euclid-count
KIND: step
TITLE: Expected number of boundary-meeting balls: (2.29)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L861-L868
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L861-L868
CONTRACT_ID: B.thm.1.1.proof.upper.euclid.count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: eps>0, zeta>0
SOURCE_CONCLUSION: E[#{z in Z^eps: B_eps(z) meets boundary of B_s} 1_{H^eps}] <= eps^{-2+xi Q-xi^2/2+o_zeta(1)+o_eps(1)} (2.29)
CONSTANT_SCOPE: o_eps(1) uniform in z in V
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.7#bound-2.24, thm:1.1#proof-upper-cover-Z
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.1-upper@L861-L867 | the covering set and its cardinality
EDGE: prop:2.7#bound-2.24 | source/paper.txt#proof-thm-1.1-upper@L862-L867 | (2.24) summed over the O(eps^{-2}) points of Z^eps (only the hitting-probability half of Prop 2.7; the moment bound (2.25) is quantum-only)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union bound over Z^eps; displays (2.28),(2.29) are mapped to this and the reduction node.

NODE: thm:1.1#proof-upper-euclid-markov
KIND: step
TITLE: Markov and P[H^eps]->1: covers with probability -> 1, then a.s. subsequence
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L868-L877
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L868-L877
CONTRACT_ID: B.thm.1.1.proof.upper.euclid.markov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta>0
SOURCE_CONCLUSION: with probability tending to 1 as eps->0, boundary of B_s intersect V is covered by at most eps^{-2+xi Q-xi^2/2+o_zeta(1)+o_eps(1)} Euclidean balls of radius eps; hence a.s. this holds along a random sequence of eps values tending to 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.1#proof-upper-euclid-count, thm:1.1#proof-upper-cover-Z, eq:2.23#prob-one, thm:1.1#proof-upper-subsequence
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.23#prob-one | source/paper.txt#proof-thm-1.1-upper@L868-L871 | P[H^eps]->1 allows dropping the indicator 1_{H^eps}
EDGE: thm:1.1#proof-upper-subsequence | source/paper.txt#proof-thm-1.1-upper@L871-L876 | passage from probability tending to 1 to a.s. along a subsequence
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.1-upper@L868-L870 | the balls B_eps(z), z in Z^eps, cover V, so the counted balls cover boundary of B_s intersect V
EDGE: thm:1.1#proof-upper-euclid-count | source/paper.txt#proof-thm-1.1-upper@L868-L871 | Markov applied to the count (2.29)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Markov is routine; the closure step is the subsequence node.

NODE: thm:1.1#proof-upper-euclid-dim
KIND: step
TITLE: From covers at a sequence of scales to dim^0_H bound; zeta->0
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L874-L880
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L874-L880
CONTRACT_ID: B.thm.1.1.proof.upper.euclid.dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta=zeta_m->0
SOURCE_CONCLUSION: a.s. dim^0_H(boundary of B_s intersect V) <= 2-xi Q+xi^2/2+o_zeta(1), then zeta->0 gives (2.28) Euclidean part
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.1#proof-upper-euclid-markov, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.1#proof-upper-euclid-markov | source/paper.txt#proof-thm-1.1-upper@L874-L877 | covers at scales eps in E
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-1.1-upper@L877-L880 | covering numbers at scales tending to 0 bound the Hausdorff dimension (lower box dimension)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covering to dimension; limit zeta->0 along countably many zeta (S1-29(c)). Mathlib has no box-counting lemma for dimH (S1-29(c)).

NODE: thm:1.1#proof-upper-euclid
KIND: step
TITLE: Proof of (2.28) for Euclidean dimension (assembly)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L857-L860
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L861-L880
CONTRACT_ID: B.thm.1.1.proof.upper.euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0
SOURCE_CONCLUSION: a.s. dim^0_H(boundary of B_s) <= 2-xi Q+xi^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, thm:1.1#proof-upper-reduce, thm:1.1#proof-upper-euclid-dim
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-1.1-upper@L861-L880 | standing setting
EDGE: thm:1.1#proof-upper-reduce | source/paper.txt#proof-thm-1.1-upper@L853-L860 | reduction to V and (2.28)
EDGE: thm:1.1#proof-upper-euclid-dim | source/paper.txt#proof-thm-1.1-upper@L874-L880 | covering to dimension
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sub-assembly 'euclid' of thm:1.1#proof-upper (L861-L880).

NODE: thm:1.1#proof-upper-quantum-sum
KIND: step
TITLE: Sum of (2.25) over Z^eps: (2.30)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L885-L890
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L885-L890
CONTRACT_ID: B.thm.1.1.proof.upper.quantum.sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: p in [0,2d_gamma/gamma-1]
SOURCE_CONCLUSION: sum_{z in Z^eps} E[S_eps(z)^p 1{B_eps(z) meets boundary of B_s, H^eps}] <= eps^{xi Q(p+1)-(p+1)^2 xi^2/2-2+o_zeta(1)+o_eps(1)} (2.30)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.7, thm:1.1#proof-upper-cover-Z
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.7 | source/paper.txt#proof-thm-1.1-upper@L885-L888 | (2.25) summed over z in Z^eps
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.1-upper@L885-L888 | #Z^eps <= O(eps^{-2})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union/sum bound; display (2.30) (no separate inventory item) is mapped here.

NODE: thm:1.1#proof-upper-quantum-p-choice
KIND: step
TITLE: Parameter choice p in (d_gamma-1, 2/xi-1] with positive exponent
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L893-L902
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L893-L902
CONTRACT_ID: B.thm.1.1.proof.upper.quantum.p.choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: gamma in (0,2)
SOURCE_CONCLUSION: H(p):=xi Q (p+1)-(p+1)^2 xi^2/2-2 satisfies H(d_gamma-1)=0, is quadratic with vertex at p=Q/xi-1 and value Q^2/2-2>0, so H>0 on (d_gamma-1, 2Q/xi-d_gamma-1); the admissible range of (2.25) is p<=2/xi-1<Q/xi-1, so p can be chosen in (d_gamma-1, 2/xi-1], which is non-empty
CONSTANT_SCOPE: gamma-only arithmetic (uses xi Q = 2 + gamma^2/2 over d_gamma identities from (1.3))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, ext:dg-dgamma-gt-two
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-1.1-upper@L893-L897 | definitions of xi, Q, d_gamma from (1.3)
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#proof-thm-1.1-upper@L906-L907 | sending p to (d_gamma-1)+ inside the admissible range p in [0, 2/xi-1] of (2.25) requires d_gamma-1 >= 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice (spec section 6). S1-28 (P): the source says p in (d_gamma-1,Q/xi-1) but (2.25) only holds for p<=2/xi-1; the intersection is nonempty since gamma<2; only p->(d_gamma-1)+ is used. Identity H(d_gamma-1)=0 is gamma Q-gamma^2/2-2=0, independent of d_gamma. The step does use d_gamma >= 1 (so that p >= 0 is admissible in Prop 2.7); this is stronger than the 'Q>2, xi>0, gamma<2' of S1-41 and is supplied by the external d_gamma > 2.

NODE: thm:1.1#proof-upper-quantum-markov
KIND: step
TITLE: Markov: sum of p-th powers of D_h-diameters tends to 0, then a.s. subsequence
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L901-L906
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L901-L906
CONTRACT_ID: B.thm.1.1.proof.upper.quantum.markov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: p in (d_gamma-1, 2/xi-1], zeta small
SOURCE_CONCLUSION: with probability tending to 1 as eps->0, boundary of B_s intersect V is covered by Euclidean balls whose D_h-diameters' p-th powers sum to <= eps^{c}->0; a.s. along a random sequence of eps values
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.1#proof-upper-quantum-sum, thm:1.1#proof-upper-quantum-p-choice, thm:1.1#proof-upper-cover-Z, eq:2.23#prob-one, thm:1.1#proof-upper-subsequence
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.1#proof-upper-quantum-sum | source/paper.txt#proof-thm-1.1-upper@L901-L904 | (2.30) tends to 0 for the chosen p and small zeta
EDGE: thm:1.1#proof-upper-quantum-p-choice | source/paper.txt#proof-thm-1.1-upper@L901-L904 | positivity of the exponent
EDGE: eq:2.23#prob-one | source/paper.txt#proof-thm-1.1-upper@L901-L904 | P[H^eps]->1
EDGE: thm:1.1#proof-upper-subsequence | source/paper.txt#proof-thm-1.1-upper@L904-L906 | a.s. along a subsequence
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.1-upper@L903-L905 | the balls B_eps(z), z in Z^eps, cover V, so the balls in (2.30) cover boundary of B_s intersect V
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Markov routine.

NODE: thm:1.1#proof-upper-quantum-dim
KIND: step
TITLE: Quantum dimension from covers with small sum of D_h-diameters^p; zeta->0, p->(d_gamma-1)+
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L904-L908
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L904-L908
CONTRACT_ID: B.thm.1.1.proof.upper.quantum.dim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta=zeta_m->0, p_m->(d_gamma-1)+
SOURCE_CONCLUSION: a.s. dim^gamma_H(boundary of B_s intersect V) <= d_gamma-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.1#proof-upper-quantum-markov, ext:standard-hausdorff-covering, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.1#proof-upper-quantum-markov | source/paper.txt#proof-thm-1.1-upper@L904-L907 | covers with sum of p-th powers of diameters ->0
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-1.1-upper@L904-L908 | covers with small sum of p-th powers of diameters bound the quantum dimension
EDGE: asm:setting | source/paper.txt#proof-thm-1.1-upper@L904-L908 | carrier change: D_h-diameters of Euclidean balls; uniform continuity of D_h on compacts so max diameter ->0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change Euclidean cover -> D_h-gauge. S1-29(c): need max_z diam_{D_h} B_eps(z) -> 0 uniformly over V (deterministic by uniform continuity of D_h on compacts). The dimQ of the KPZ dependency is defined through images/covers; reduces to this covering statement.

NODE: thm:1.1#proof-upper-quantum
KIND: step
TITLE: Proof of (2.28) for quantum dimension (assembly)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.1-upper@L857-L860
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L885-L908
CONTRACT_ID: B.thm.1.1.proof.upper.quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0
SOURCE_CONCLUSION: a.s. dim^gamma_H(boundary of B_s) <= d_gamma-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, thm:1.1#proof-upper-reduce, thm:1.1#proof-upper-quantum-dim
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-1.1-upper@L885-L908 | standing setting
EDGE: thm:1.1#proof-upper-reduce | source/paper.txt#proof-thm-1.1-upper@L853-L860 | reduction to V and (2.28)
EDGE: thm:1.1#proof-upper-quantum-dim | source/paper.txt#proof-thm-1.1-upper@L904-L908 | covering to quantum dimension
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Sub-assembly 'quantum' of thm:1.1#proof-upper (L885-L908).

NODE: lem:2.8
KIND: lemma
TITLE: Quantum dimension of a set of metric thick points vs Euclidean dimension
STATEMENT_SOURCE: source/paper.txt#lem-2.8@L912-L917
PROOF_SOURCE: source/paper.txt#proof-lem-2.8@L918-L946
CONTRACT_ID: B.lem.2.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in [-2,2]; T-hat^alpha as in (1.10)
SOURCE_QUANTIFIERS: alpha; then a.s., simultaneously for every Borel X subset C
SOURCE_CONCLUSION: dim^gamma_H(X intersect T-hat^alpha) <= dim^0_H(X intersect T-hat^alpha)/(xi(Q-alpha)) (2.31)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:metricThickPts, lem:2.8#X-alpha-delta, lem:2.8#cover-estimate, lem:2.8#limit
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-2.8@L918-L946 | standing setting
EDGE: def:metricThickPts | source/paper.txt#lem-2.8@L912-L917 | the set T-hat^alpha
EDGE: lem:2.8#X-alpha-delta | source/paper.txt#proof-lem-2.8@L918-L926 | decomposition of X intersect T-hat^alpha into the sets X^alpha(1/n)
EDGE: lem:2.8#cover-estimate | source/paper.txt#proof-lem-2.8@L927-L945 | covering estimate (2.34) transferring Euclidean covers to quantum covers
EDGE: lem:2.8#limit | source/paper.txt#proof-lem-2.8@L925-L946 | countable stability and limits eps,zeta,Delta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-30 (P): the printed proof covers the wrong set; with X^alpha(delta) defined as a subset of X intersect T-hat^alpha the argument is verbatim correct. Consequence: the statement holds deterministically (every omega, every X, not only Borel) and for every alpha<Q. The a.s. and Borel qualifiers are not needed. Inventory displays (2.31)-(2.34) mapped to this node and its steps.

NODE: lem:2.8#X-alpha-delta
KIND: definition
TITLE: The sets X^alpha(delta) (2.32) and the decomposition of X intersect T-hat^alpha
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.8@L918-L926
PROOF_SOURCE: source/paper.txt#proof-lem-2.8@L918-L926
CONTRACT_ID: B.lem.2.8.X.alpha.delta
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta>0, delta>0
SOURCE_QUANTIFIERS: X subset C
SOURCE_CONCLUSION: X^alpha(delta) := {z in X intersect T-hat^alpha: S_r(z) in [r^{xi(Q-alpha)+zeta}, r^{xi(Q-alpha)-zeta}] for all r in (0,delta]} (S1-30 repair; printed without 'intersect T-hat^alpha'); X intersect T-hat^alpha subset union_n X^alpha(1/n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:metricThickPts, def:supDistBall
ROUTES: -
ROUTE_FOR: -
EDGE: def:metricThickPts | source/paper.txt#proof-lem-2.8@L918-L925 | z in T-hat^alpha means log S_r(z)/log r -> xi(Q-alpha), so the band holds for small r
EDGE: def:supDistBall | source/paper.txt#proof-lem-2.8@L918-L925 | S_r(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-30 repair. Inclusion uses log r<0.

NODE: lem:2.8#cover-estimate
KIND: step
TITLE: Covering estimate (2.34): Euclidean cover radii to D_h-diameters
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.8@L930-L945
PROOF_SOURCE: source/paper.txt#proof-lem-2.8@L930-L945
CONTRACT_ID: B.lem.2.8.cover.estimate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: Delta > dim^0_H(X intersect T-hat^alpha) (hence >= Euclidean dimension of X^alpha(delta)); eps>0; Euclidean balls B_j centred in X^alpha(delta) with radii r_j in (0,delta], sum r_j^Delta <= eps
SOURCE_CONCLUSION: sum_j (sup_{u,v in B_j} D_h(u,v))^{Delta/(xi(Q-alpha)-zeta)} <= sum_j r_j^Delta <= eps (2.34); the denominator is positive for alpha<=2 and zeta<xi(Q-2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8#X-alpha-delta, lem:2.8#recentre, def:supDistBall
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8#X-alpha-delta | source/paper.txt#proof-lem-2.8@L936-L945 | the band S_{r_j}(centre) <= r_j^{xi(Q-alpha)-zeta} for centres in X^alpha(delta)
EDGE: def:supDistBall | source/paper.txt#proof-lem-2.8@L936-L945 | diameter of B_j in D_h
EDGE: lem:2.8#recentre | source/paper.txt#proof-lem-2.8@L934-L937 | the cover by balls B_j centred in X^alpha(delta) with radii r_j <= delta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change Euclidean cover -> D_h-diameter cover. S1-30: reduction to centred balls of radius <= delta is the only bookkeeping (a cover of X^alpha(delta) can be arranged with centres in X^alpha(delta) at the cost of factor 2 in radii; source says 'we can arrange').

NODE: lem:2.8#limit
KIND: step
TITLE: Limits: delta,epsilon,Delta,zeta and countable stability
STATEMENT_SOURCE: source/paper.txt#proof-lem-2.8@L925-L946
PROOF_SOURCE: source/paper.txt#proof-lem-2.8@L925-L946
CONTRACT_ID: B.lem.2.8.limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta,delta>0
SOURCE_CONCLUSION: dim^gamma_H(X^alpha(delta)) <= dim^0_H(X intersect T-hat^alpha)/(xi(Q-alpha)-zeta); then zeta->0 and countable stability over delta=1/n give (2.31)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8#cover-estimate, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8#cover-estimate | source/paper.txt#proof-lem-2.8@L944-L946 | (2.34) with eps>0 arbitrary and Delta close to dim^0_H gives (2.33)
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-lem-2.8@L925-L928 | countable stability of dim^gamma_H
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit Delta->dim, zeta->0; edge case X intersect T-hat^alpha empty gives 0 on both sides.

NODE: thm:1.2#interval-in-range
KIND: step
TITLE: The closed interval lies in [-2,2] (Prop 2.2 applicable)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L951-L954
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L951-L954
CONTRACT_ID: B.thm.1.2.interval.in.range
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: gamma in (0,2)
SOURCE_CONCLUSION: I-bar subset (2 xi-2, 2) subset (-2,2): for alpha in I-bar the hypothesis alpha in [-2,2] of Prop 2.2 holds
CONSTANT_SCOPE: gamma-only arithmetic
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-10 (P): the source applies Prop 2.2 (stated for alpha in [-2,2]) to alpha in the interval without recording the containment; the audit verifies I-bar subset (2xi-2,2) subset (-2,2) iff Q>2 i.e. gamma<2 (uses r=4-2 xi Q+xi^2>=0). Non-emptiness of I needs d_gamma>1 (S1-41) but is not used in the upper bound.

NODE: thm:1.2#proof-upper-reduce
KIND: step
TITLE: Step 1: reductions to T-hat^alpha(delta) and V; displays (2.35)-(2.37)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L951-L975
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L951-L975
CONTRACT_ID: B.thm.1.2.proof.upper.reduce
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in R; delta>0; zeta>0; V as in Section 2.1
SOURCE_CONCLUSION: it suffices to show: (2.37) for alpha in I-bar: a.s. dim^0_H(boundary of B_s intersect T-hat^alpha(delta) intersect V) <= 2-xi(Q-alpha)-alpha^2/2, and for alpha outside I-bar: a.s. boundary of B_s intersect T-hat^alpha(delta) intersect V is empty; where T-hat^alpha(delta) := {z: S_r(z) in [r^{xi(Q-alpha)+zeta/2}, r^{xi(Q-alpha)-zeta/2}] for all r in (0,delta]} (2.36) and T-hat^alpha subset union_n T-hat^alpha(1/n)
CONSTANT_SCOPE: zeta in the definition (2.36) is the same as in the rest of the argument
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.1#proof-upper-reduce, def:metricThickPts, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.1#proof-upper-reduce | source/paper.txt#proof-thm-1.2-upper@L951-L953 | 'as in the discussion immediately preceding (2.28)': exhaustion by V and countable stability
EDGE: def:metricThickPts | source/paper.txt#proof-thm-1.2-upper@L958-L967 | T-hat^alpha subset union_n T-hat^alpha(1/n): log S_r/log r -> xi(Q-alpha) implies the band for small r
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-1.2-upper@L965-L969 | countable stability of dim^0_H
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Quantifier reduction (S1-29). The source's displays (2.35), (2.36), (2.37) are mapped to this node. The emptiness clause is handled by thm:1.2.empty#proof.

NODE: thm:1.2#proof-upper-step2
KIND: step
TITLE: Step 2: ball hits boundary and T-hat^alpha(delta) implies E_alpha^{2 eps}(z)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L977-L990
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L977-L990
CONTRACT_ID: B.thm.1.2.proof.upper.step2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: eps in (0,delta/4] small, z in V, B_eps(z) meets boundary of B_s intersect T-hat^alpha(delta)
SOURCE_CONCLUSION: S_{4 eps}(w) <= (4 eps)^{xi(Q-alpha)-zeta/2} and S_eps(w)>=eps^{xi(Q-alpha)+zeta/2} for w in B_eps(z) intersect boundary of B_s intersect T-hat^alpha(delta) (2.38); with B_eps(w) subset B_{2eps}(z) subset B_{4eps}(w) this gives S_{2eps}(z) in [(2eps)^{xi(Q-alpha)+zeta},(2eps)^{xi(Q-alpha)-zeta}] (2.39) for small eps; hence E_alpha^{2eps}(z) occurs by Lemma 2.1
CONSTANT_SCOPE: eps small depending on delta, zeta, alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.1, eq:2.1, thm:1.2#proof-upper-reduce, def:supDistBall
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.1 | source/paper.txt#proof-thm-1.2-upper@L985-L990 | Lemma 2.1 with 2 eps in place of eps gives E_alpha^{2 eps}(z)
EDGE: eq:2.1 | source/paper.txt#proof-thm-1.2-upper@L985-L990 | the event E_alpha^{2 eps}(z)
EDGE: thm:1.2#proof-upper-reduce | source/paper.txt#proof-thm-1.2-upper@L977-L983 | definition (2.36) of T-hat^alpha(delta)
EDGE: def:supDistBall | source/paper.txt#proof-thm-1.2-upper@L980-L987 | monotonicity of S under inclusion of balls
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Event inclusion with scale change eps->2 eps; 'eps sufficiently small' absorbs the constants 2^{+-zeta} and 4^{...}. Needs ball nesting B_eps(w) subset B_{2eps}(z) subset B_{4eps}(w).

NODE: thm:1.2#proof-upper-step3-count
KIND: step
TITLE: Step 3: expected number of eps-balls meeting the set, (2.40)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L991-L1006
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L991-L1006
CONTRACT_ID: B.thm.1.2.proof.upper.step3.count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in [-2,2] (premise of Prop 2.2, discharged at each consumer)
SOURCE_QUANTIFIERS: alpha in [-2,2], delta, zeta, eps
SOURCE_CONCLUSION: for z in Z^eps: P[B_eps(z) meets boundary of B_s intersect T-hat^alpha(delta)] <= P[E_alpha^{2 eps}(z)] <= eps^{xi(Q-alpha)+alpha^2/2+o_zeta(1)+o_eps(1)}; summing over Z^eps, E[#{z in Z^eps: B_eps(z) meets ...}] <= eps^{-2+xi(Q-alpha)+alpha^2/2+o_zeta(1)+o_eps(1)} (2.40)
CONSTANT_SCOPE: o_eps(1) uniform in z in V
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-upper-step2, prop:2.2, thm:1.1#proof-upper-cover-Z
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-upper-step2 | source/paper.txt#proof-thm-1.2-upper@L991-L1002 | containment in E_alpha^{2 eps}(z)
EDGE: prop:2.2 | source/paper.txt#proof-thm-1.2-upper@L991-L1002 | (2.2) at scale 2 eps (alpha in [-2,2] by interval-in-range)
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.2-upper@L991-L1003 | the covering set Z^eps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union bound over Z^eps. The step holds for every alpha in [-2,2]; the premise alpha in [-2,2] is discharged by thm:1.2#interval-in-range in thm:1.2#proof-upper-euclid (alpha in I-bar) and by the case alpha in [-2,2] outside I-bar in thm:1.2.empty#no-points.

NODE: thm:1.2#proof-upper-euclid
KIND: step
TITLE: Euclidean bound (2.37) for alpha in I-bar from the count (2.40)
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L1007-L1011
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L1007-L1011
CONTRACT_ID: B.thm.1.2.proof.upper.euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in I-bar, delta>0
SOURCE_CONCLUSION: a.s. dim^0_H(boundary of B_s intersect T-hat^alpha(delta) intersect V) <= 2-xi(Q-alpha)-alpha^2/2+o_zeta(1), then zeta->0 gives (2.37)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-upper-step3-count, thm:1.2#interval-in-range, thm:1.1#proof-upper-cover-Z, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-upper-step3-count | source/paper.txt#proof-thm-1.2-upper@L1007-L1009 | Markov on the count (2.40): covers with probability tending to 1
EDGE: thm:1.1#proof-upper-subsequence | source/paper.txt#proof-thm-1.2-upper@L1007-L1010 | a.s. along a random sequence of scales
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-1.2-upper@L1008-L1010 | covers at scales eps->0 bound the Hausdorff dimension; zeta->0
EDGE: thm:1.2#interval-in-range | source/paper.txt#proof-thm-1.2-upper@L951-L954 | alpha in I-bar lies in [-2,2], the premise of the count (2.40) via Prop 2.2
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.2-upper@L1007-L1009 | the balls B_eps(z), z in Z^eps, cover V so the counted balls cover the set
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covering-to-dimension step and limit zeta->0; analogous to the Euclidean part of Thm 1.1. T-hat^alpha(delta) depends on zeta (2.36).

NODE: thm:1.2#proof-upper-quantum
KIND: application
TITLE: Quantum upper bound from the Euclidean one via Lemma 2.8
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L949-L950
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L949-L950
CONTRACT_ID: B.thm.1.2.proof.upper.quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in I-bar, X = boundary of B_s
SOURCE_CONCLUSION: a.s. dim^gamma_H(boundary of B_s intersect T-hat^alpha) <= (2-xi(Q-alpha)-alpha^2/2)/(xi(Q-alpha)) = (2-alpha^2/2)/(xi(Q-alpha))-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, thm:1.2#proof-upper-euclid-total, thm:1.2#interval-in-range, def:ballBdy
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#proof-thm-1.2-upper@L949-L950 | 'immediately implies the quantum bound due to Lemma 2.8' with X=boundary of B_s (a random Borel set; a.s. statement of Lemma 2.8 is simultaneous in X)
EDGE: thm:1.2#proof-upper-euclid-total | source/paper.txt#proof-thm-1.2-upper@L949-L950 | the Euclidean bound for dim^0_H(boundary of B_s intersect T-hat^alpha)
EDGE: thm:1.2#interval-in-range | source/paper.txt#proof-thm-1.2-upper@L949-L950 | Lemma 2.8 requires alpha in [-2,2]; alpha in I-bar subset [-2,2]
EDGE: def:ballBdy | source/paper.txt#proof-thm-1.2-upper@L949-L950 | X = boundary of B_s is a closed, hence Borel, set (premise of Lemma 2.8 as printed)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Application of Lemma 2.8 (premises alpha in [-2,2], X random Borel set; hence simultaneous-in-X form is essential). Algebra: (2-xi(Q-alpha)-alpha^2/2)/(xi(Q-alpha)) = (2-alpha^2/2)/(xi(Q-alpha))-1.

NODE: thm:1.2#proof-upper-euclid-total
KIND: step
TITLE: Euclidean upper bound (2.35) for dim^0_H(boundary of B_s intersect T-hat^alpha), alpha in I-bar
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L951-L956
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L951-L1011
CONTRACT_ID: B.thm.1.2.proof.upper.euclid.total
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in I-bar, s>0
SOURCE_CONCLUSION: a.s. dim^0_H(boundary of B_s intersect T-hat^alpha) <= 2-xi(Q-alpha)-alpha^2/2 (2.35)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-upper-reduce, thm:1.2#proof-upper-euclid
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-upper-reduce | source/paper.txt#proof-thm-1.2-upper@L951-L970 | reduction of (2.35) to (2.37) over V_n and delta=1/n
EDGE: thm:1.2#proof-upper-euclid | source/paper.txt#proof-thm-1.2-upper@L1007-L1011 | (2.37) for fixed delta, V
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Countable union over n of V_n and delta=1/n (countable stability).

NODE: thm:1.2.empty#positive-exponent
KIND: step
TITLE: Positive exponent outside the closed interval
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-empty@L1011-L1012
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-empty@L1011-L1012
CONTRACT_ID: B.thm.1.2.empty.positive.exponent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in [-2,2] outside I-bar
SOURCE_CONCLUSION: -2+xi(Q-alpha)+alpha^2/2 > 0, since -2+xi Q-xi alpha+alpha^2/2 = (alpha-xi)^2/2 - (4-2 xi Q+xi^2)/2
CONSTANT_SCOPE: gamma-only arithmetic
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter fact; the radicand 4-2 xi Q+xi^2 can be negative only if I is empty, which is excluded by d_gamma>1 (S1-41), and then the statement is trivially true for all alpha (exponent positive everywhere).

NODE: thm:1.2.empty#no-points
KIND: step
TITLE: No eps-ball meets the set with probability -> 1: a.s. emptiness
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-empty@L1011-L1015
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-empty@L1011-L1015
CONTRACT_ID: B.thm.1.2.empty.no.points
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in [-2,2] outside I-bar; delta, zeta small
SOURCE_CONCLUSION: if zeta is small enough then P[exists z in Z^eps with B_eps(z) meets boundary of B_s intersect T-hat^alpha(delta)] <= eps^{c}->0 for every small eps; since Z^eps balls cover V, a.s. boundary of B_s intersect T-hat^alpha(delta) intersect V is empty
CONSTANT_SCOPE: zeta small depending on alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-upper-step3-count, thm:1.2.empty#positive-exponent, thm:1.1#proof-upper-cover-Z
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-upper-step3-count | source/paper.txt#proof-thm-1.2-empty@L1011-L1014 | expected count (2.40) at alpha outside I-bar
EDGE: thm:1.2.empty#positive-exponent | source/paper.txt#proof-thm-1.2-empty@L1011-L1014 | exponent -2+xi(Q-alpha)+alpha^2/2>0 makes the count tend to 0
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.2-empty@L1013-L1015 | the covering set Z^eps covers V (source typo: 'cover Z^eps')
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-29(f): P[non-empty] <= P[count_eps >= 1] <= eps^c for every small eps hence outer measure 0 (the emptiness of the set is not claimed measurable). This clause is a probability-to-a.s. step without the Fatou direction; also used outside the statement's quantifier 'zeta sufficiently small'. The source's last sentence 'Since the balls B_eps(z) for z in Z^eps cover Z^eps' is a typo for V.

NODE: thm:1.2.empty#large-alpha
KIND: step
TITLE: T-hat^alpha is empty a.s. for abs(alpha)>2
STATEMENT_SOURCE: source/paper.txt#proof-thm-1.2-upper@L949-L1015
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L949-L1015
CONTRACT_ID: B.thm.1.2.empty.large.alpha
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in R with abs(alpha)>2
SOURCE_CONCLUSION: a.s. T-hat^alpha = emptyset for every |alpha|>2 (simultaneously)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-thm1.7, def:metricThickPts, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-thm1.7 | source/paper.txt#proof-thm-1.2-upper@L949-L1015 | a.s. local Holder bounds D_h(u,v)<=C abs(u-v)^chi, >= c abs(u-v)^{chi-prime} on compacts for chi<xi(Q-2), chi'>xi(Q+2)
EDGE: def:metricThickPts | source/paper.txt#proof-thm-1.2-upper@L949-L1015 | possible limits of log S_eps/log eps lie in [xi(Q-2),xi(Q+2)]
EDGE: asm:setting | source/paper.txt#proof-thm-1.2-upper@L949-L1015 | standing setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-11 (G), S1-07 (G), S1-37 (P): the source's emptiness proof (L1011-L1015) uses Prop 2.2, which is stated only for alpha in [-2,2]; for |alpha|>2 it says nothing. Repair (audit): S_eps(z) <= C(2eps)^chi and >= c(eps/2)^{chi'} for small eps, so every limit point of log S_eps/log eps lies in [xi(Q-2),xi(Q+2)], i.e. alpha in [-2,2]. Also used by thm:2.9#proof for alpha outside [-2,2] (where q_alpha is undefined).

NODE: thm:1.2.empty#proof
KIND: step
TITLE: Emptiness of boundary of B_s intersect T-hat^alpha for alpha outside the closed interval (assembly)
STATEMENT_SOURCE: source/paper.txt#thm-1.2@L327-L340
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-empty@L951-L1015
CONTRACT_ID: B.thm.1.2.empty.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0, alpha outside I-bar
SOURCE_CONCLUSION: a.s. boundary of B_s intersect T-hat^alpha = emptyset
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, thm:1.2#proof-upper-reduce, thm:1.2#proof-upper-step2, thm:1.2.empty#no-points, thm:1.2.empty#large-alpha, def:ballBdy
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-1.2-empty@L951-L1015 | standing setting
EDGE: thm:1.2#proof-upper-reduce | source/paper.txt#proof-thm-1.2-empty@L951-L975 | reduction to T-hat^alpha(delta) and V; emptiness clause of (2.37)
EDGE: thm:1.2#proof-upper-step2 | source/paper.txt#proof-thm-1.2-empty@L977-L990 | connection to E_alpha^{2 eps}(z)
EDGE: thm:1.2.empty#no-points | source/paper.txt#proof-thm-1.2-empty@L1011-L1015 | a.s. emptiness for alpha in [-2,2] outside I-bar
EDGE: thm:1.2.empty#large-alpha | source/paper.txt#proof-thm-1.2-empty@L949-L1015 | alpha outside [-2,2]
EDGE: def:ballBdy | source/paper.txt#proof-thm-1.2-empty@L951-L953 | the set in question
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source proves the emptiness within the proof of the Thm 1.2 upper bound (L949-L1017, last lines, 'If alpha not in [..], then ...'). Case alpha in [-2,2]: via the count; |alpha|>2: SOURCE_GAP S1-11 carried by the node large-alpha. Statement: the anchor takes alpha not in the closed interval; S1-10: endpoints are covered by the upper bound (dim<=0), not by emptiness.

NODE: def:genBdySet
KIND: definition
TITLE: The set Y_s of Theorem 2.9 (rational-scale form)
STATEMENT_SOURCE: source/paper.txt#def-Y-s@L1050-L1060
PROOF_SOURCE: -
CONTRACT_ID: paper.GenBdySet
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F^eps(w) events (as fields) for eps>0, w in C; s>0
SOURCE_QUANTIFIERS: s>0, F, field f; z ranges over C
SOURCE_CONCLUSION: Y_s := {z in boundary of B_s: exists eps>0, for all rational r in (0,eps), for all w in B_r(z) intersect Q^2: F^r(w) occurs} (= genBdySet)
CONSTANT_SCOPE: none
FROZEN_FILE: LQGBallBdyDim/Frozen/Defs/GenBdySet.lean
FROZEN_DECL: LQGBallBdyDim.genBdySet
FROZEN_ANCHOR_ID: def.GenBdySet.v1
FROZEN_ABI_SHA256: a8a47ef12ae8109a2f6d481ea3de886db98802dce77e3009b347c18fb66cffb7
DEPS: def:ballBdy
ROUTES: -
ROUTE_FOR: -
EDGE: def:ballBdy | source/paper.txt#def-Y-s@L1050-L1060 | Y_s is a subset of the boundary of B_s
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen definition anchor (identity copied from graph/anchor-table.md). The rational scales and rational centres are the source's device to avoid measurability issues; S1-36(a): union over eps>0 can be taken over rational eps. The F^r(w) with r rational: r ranges over rationals in (0,eps).

NODE: prop:2.10
KIND: proposition
TITLE: One-point estimate for E_alpha^eps(z) intersect F^eps(z)
STATEMENT_SOURCE: source/paper.txt#prop-2.10@L1080-L1088
PROOF_SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1095
CONTRACT_ID: B.prop.2.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in [-2,2]; z in V; eps>0 [S1-14: eps<eps0]; hypotheses (1),(2) of Theorem 2.9 (fixed zeta in (0,1), V with 0 not in closure V)
SOURCE_QUANTIFIERS: alpha, z in V, eps; o_zeta(1) rate depends only on alpha,gamma; o_eps(1) on V,alpha,zeta,gamma (not on z)
SOURCE_CONCLUSION: P[E_alpha^eps(z) intersect F^eps(z)] <= eps^{xi(Q-alpha)+alpha^2/2+q_alpha+o_zeta(1)+o_eps(1)} (2.45)
CONSTANT_SCOPE: o_zeta(1) depends only on alpha, gamma; o_eps(1) on V,alpha,zeta,gamma, not z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, eq:2.1, prop:2.10#short-range, prop:2.10#F-invariance, prop:2.10#long-range, prop:2.10#rn-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-prop-2.10@L1089-L1095 | standing setting
EDGE: eq:2.1 | source/paper.txt#thm-2.9-adapt@L1074-L1076 | events E_alpha^eps(z) as in (2.1)
EDGE: prop:2.10#short-range | source/paper.txt#proof-prop-2.10@L1089-L1092 | hypothesis (2.41) replaces Lemma 2.3
EDGE: prop:2.10#F-invariance | source/paper.txt#proof-prop-2.10@L1092-L1095 | F^eps(z) unchanged by adding X phi
EDGE: prop:2.10#long-range | source/paper.txt#proof-prop-2.10@L1089-L1092 | analogue of Lemmas 2.4/2.6 with G intersect F
EDGE: prop:2.10#rn-transfer | source/paper.txt#proof-prop-2.10@L1089-L1092 | RN transfer from h+X phi to h for the event E intersect F, as in the proof of Prop 2.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-31 (G): 'exactly the same argument' works with (i) slack in the sup-band, (ii) F invariance, (iii) rest verbatim. The source does not write the details; the reused steps are the nodes of Prop 2.2 applied with events E intersect F (the generic Holder/RN steps hold for any event of the field). S1-39: o_zeta rate depends only on alpha,gamma, not uniform in alpha.

NODE: prop:2.10#short-range
KIND: step
TITLE: Short-range factor from hypothesis (2.41) in place of Lemma 2.3
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1091
PROOF_SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1091
CONTRACT_ID: B.prop.2.10.short.range
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in [-2,2], z in V, zeta in (0,1)
SOURCE_CONCLUSION: P[F^eps(z) intersect {S_eps(z) in [e^{-xi} eps^{xi(Q-alpha)+zeta}, e^{xi} eps^{xi(Q-alpha)-zeta}]}] <= eps^{alpha^2/2+q_alpha+o_zeta(1)+o_eps(1)}, obtained from (2.41) with zeta'=2 zeta absorbing e^{+-xi} for eps<eps_0(zeta)
CONSTANT_SCOPE: o_zeta(1) rate depends on alpha,gamma only (re-parametrised)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-prop-2.10@L1089-L1091 | hypothesis (2.41) of Theorem 2.9 is a hypothesis of the theorem, applied here; no source node supplies it
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter/slack step (S1-31(i)): hypothesis (2.41) is for the band [eps^{e+zeta},eps^{e-zeta}], while the proof (as in Lemma 2.6) needs the e^{-xi}, e^{xi}-widened band. Theorem hypotheses are not DEPS; the dependency on the theorem statement is recorded at the consumer (thm:2.9.alpha / thm:2.9.full) which carries (2.41) in SOURCE_HYPOTHESES. The edge to asm:setting is for the objects S_eps, h.

NODE: prop:2.10#F-invariance
KIND: step
TITLE: F^eps(z) is unchanged when h is replaced by h+X phi (a.s.)
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.10@L1092-L1095
PROOF_SOURCE: source/paper.txt#proof-prop-2.10@L1092-L1095
CONTRACT_ID: B.prop.2.10.F.invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: phi supported in U (bump), eps<eps0(V), z in V
SOURCE_CONCLUSION: with phi supported in a compact subset of B_rho(0) subset U (rho<1), F^eps(z) occurs for h iff it occurs for h+X phi, a.s.; the a.s. transfers to h+X phi by absolute continuity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:bump-phi, lem:A.2, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:bump-phi | source/paper.txt#proof-prop-2.10@L1092-L1095 | phi can be arranged supported in U
EDGE: lem:A.2 | source/paper.txt#proof-prop-2.10@L1092-L1095 | mutual absolute continuity of the laws of h and h+X phi given X, to transfer the a.s. statement
EDGE: asm:setting | source/paper.txt#proof-prop-2.10@L1092-L1095 | condition (2): F^eps(z) is a.s. determined by h restricted to the complement of U
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability/determination claim (spec section 6). S1-32 (Q): F must be a function of the field (set of fields) and 'a.s. determined by h|_{C minus U}' means: a.s. equal to an event in the germ sigma-algebra of the complement of U. S1-35: choose phi in B_rho(0), closure subset U, rho<1 so phi=0 on the unit circle. S1-31(ii).

NODE: prop:2.10#long-range
KIND: step
TITLE: Long-range factor with F: analogue of Lemmas 2.4 and 2.6 for G intersect F
STATEMENT_SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1095
PROOF_SOURCE: source/paper.txt#proof-prop-2.10@L1089-L1095
CONTRACT_ID: B.prop.2.10.long.range
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in [-2,2], z in V, eps
SOURCE_CONCLUSION: P[E_alpha^eps(z; h+X phi) intersect F^eps(z; h+X phi)] <= eps^{xi(Q-alpha)+alpha^2/2+q_alpha+o_zeta(1)+o_eps(1)}: G intersect F is sigma(h)-measurable (since F invariant), Lemma 2.4 gives the conditional bound, Holder with E[D_h(0,boundary O)^{-p}]
CONSTANT_SCOPE: as in Lemma 2.6
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.4, ext:dfg19-prop3.1, prop:2.10#short-range, prop:2.10#F-invariance, def:bump-phi
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.4 | source/paper.txt#proof-prop-2.10@L1089-L1092 | conditional probability bound given h
EDGE: ext:dfg19-prop3.1 | source/paper.txt#proof-prop-2.10@L1089-L1092 | negative moments of D_h(0,boundary O)
EDGE: prop:2.10#short-range | source/paper.txt#proof-prop-2.10@L1089-L1092 | bounds P[G intersect F] in place of (2.16)
EDGE: prop:2.10#F-invariance | source/paper.txt#proof-prop-2.10@L1089-L1092 | F^eps(z;h+X phi)=F^eps(z;h), so G intersect F in sigma(h)
EDGE: def:bump-phi | source/paper.txt#proof-prop-2.10@L1089-L1092 | phi, O, X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-31(iii): 'the rest (Lemmas 2.4 and 2.6 with G intersect F in sigma(h)) is verbatim'. Restates Lemma 2.6's two steps for E intersect F (cannot reuse lem:2.6 verbatim since its event has no F).

NODE: thm:2.9#reductions
KIND: step
TITLE: Reductions for Theorem 2.9: V exhaustion, rational construction of Y_s, thickness discretisation
STATEMENT_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.reductions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0, F, q as in Thm 2.9
SOURCE_CONCLUSION: (a) Y_s = union_k Y_s^{(k)} with Y_s^{(k)} := {z in boundary of B_s: for all rational r in (0,1/k), all w in B_r(z) intersect Q^2: F^r(w)} (inner intersection decreases in eps, so the union over eps>0 is over rational eps); (b) it suffices to treat V with 0 not in closure V; (c) T-hat^alpha subset union_n T-hat^alpha(1/n)
CONSTANT_SCOPE: countable unions over k, V_n, delta=1/n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:genBdySet, thm:1.2#proof-upper-reduce, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: def:genBdySet | source/paper.txt#proof-thm-2.9@L1096-L1099 | Y_s and its rational form
EDGE: thm:1.2#proof-upper-reduce | source/paper.txt#proof-thm-2.9@L1096-L1099 | 'exactly the same argument as in Section 2.2': V and delta reductions
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-2.9@L1096-L1099 | countable stability of dim^0_H and dim^gamma_H over k, n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-36 (G): the source says 'we can now follow exactly the same argument as in Section 2.2'; the rational-construction bookkeeping (a),(b) is not written. Repair/tools in the audit: reduce to each Y_s^{(k)}, choose eps rational <= 1/(2k) and cover points Z^eps subset V intersect Q^2.

NODE: thm:2.9#step2-rational
KIND: step
TITLE: Step 2 analogue: ball meets Y_s^{(k)} and T-hat^alpha(delta) implies E_alpha^{2 eps}(z) intersect F^{2 eps}(z)
STATEMENT_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.step2.rational
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha, delta, k; eps rational <= 1/(2k), eps<=delta/4 small; z in Z^eps subset V intersect Q^2
SOURCE_CONCLUSION: if B_eps(z) meets Y_s^{(k)} intersect T-hat^alpha(delta) then E_alpha^{2 eps}(z) and F^{2 eps}(z) both occur (the latter because z in B_{2eps}(y) intersect Q^2 and 2 eps is rational in (0,1/k))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-upper-step2, thm:1.1#proof-upper-cover-Z, def:genBdySet, thm:2.9#reductions
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-upper-step2 | source/paper.txt#proof-thm-2.9@L1096-L1099 | E_alpha^{2 eps}(z) part is Step 2 of the Thm 1.2 proof
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | cover points chosen in V intersect Q^2
EDGE: def:genBdySet | source/paper.txt#proof-thm-2.9@L1096-L1099 | definition of Y_s: F^r(w) for rational r and rational w
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | the sets Y_s^(k) with rational scales
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-36(b) (G): the F^{2 eps}(z) part (using rational scale 2 eps and rational centre z) is not in the source; the source only says 'same argument'.

NODE: thm:2.9#fixed-alpha-euclid
KIND: step
TITLE: Fixed alpha: Euclidean bound dim^0_H(Y_s intersect T-hat^alpha) <= max{0, 2-xi(Q-alpha)-alpha^2/2-q_alpha}
STATEMENT_SOURCE: source/paper.txt#thm-2.9-43@L1050-L1060
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.fixed.alpha.euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in [-2,2], s>0
SOURCE_CONCLUSION: a.s. dim^0_H(Y_s intersect T-hat^alpha) <= max{0, 2-xi(Q-alpha)-alpha^2/2-q_alpha}
CONSTANT_SCOPE: alpha fixed, a.s. event depends on alpha (S1-33)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.10, thm:2.9#step2-rational, thm:2.9#reductions, thm:1.1#proof-upper-cover-Z, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.10 | source/paper.txt#proof-thm-2.9@L1096-L1099 | one-point bound for E intersect F at scale 2 eps
EDGE: thm:2.9#step2-rational | source/paper.txt#proof-thm-2.9@L1096-L1099 | containment of the hitting event
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | reduction to Y_s^{(k)}, V, T-hat^alpha(delta)
EDGE: thm:1.1#proof-upper-subsequence | source/paper.txt#proof-thm-2.9@L1096-L1099 | probability to a.s. subsequence
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-2.9@L1096-L1099 | covers at a sequence of scales; zeta->0
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | sum of (2.45) over Z^eps with #Z^eps <= O(eps^-2), Z^eps in V intersect Q^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Count of Z^eps, Markov, covering to dimension and zeta->0 as in Thm 1.2 Step 3, with exponent -2+xi(Q-alpha)+alpha^2/2+q_alpha; when that exponent is positive the set is a.s. empty (dimension 0). S1-33 (Q): quantifier is for-all-alpha then a.s. (R6).

NODE: thm:2.9#fixed-alpha-quantum
KIND: step
TITLE: Fixed alpha: quantum bound via Lemma 2.8 and the algebra max{0,e-q}/(xi(Q-alpha)) = max{0,(2-alpha^2/2-q)/(xi(Q-alpha))-1}
STATEMENT_SOURCE: source/paper.txt#thm-2.9-43@L1050-L1060
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.fixed.alpha.quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in [-2,2]
SOURCE_CONCLUSION: a.s. dim^gamma_H(Y_s intersect T-hat^alpha) <= max{0, (2-alpha^2/2-q_alpha)/(xi(Q-alpha))-1}
CONSTANT_SCOPE: alpha fixed
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, thm:2.9#fixed-alpha-euclid
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#proof-thm-2.9@L1096-L1099 | dim^gamma <= dim^0/(xi(Q-alpha)) for the random set Y_s
EDGE: thm:2.9#fixed-alpha-euclid | source/paper.txt#proof-thm-2.9@L1096-L1099 | Euclidean bound of the same set
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-31 end: algebra checked in the audit. Carrier change Euclid -> quantum via Lemma 2.8 (valid for every set X).

NODE: thm:2.9#alpha-large
KIND: step
TITLE: alpha outside [-2,2]: T-hat^alpha empty so the bounds hold trivially
STATEMENT_SOURCE: source/paper.txt#thm-2.9-43@L1050-L1060
PROOF_SOURCE: source/paper.txt#thm-2.9-43@L1050-L1060
CONTRACT_ID: B.thm.2.9.alpha.large
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: alpha in R outside [-2,2]
SOURCE_CONCLUSION: a.s. Y_s intersect T-hat^alpha subset T-hat^alpha = emptyset, hence both dimensions are 0 <= the right sides (which are >= 0 through max{0,.})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2.empty#large-alpha
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2.empty#large-alpha | source/paper.txt#thm-2.9-43@L1050-L1060 | emptiness of T-hat^alpha for abs(alpha)>2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-37 (P): the theorem says 'a.s. for each alpha in R' while q_alpha is defined only on [-2,2]; the audit's repair is exactly this a.s. emptiness (S1-07), not argued in the source.

NODE: thm:2.9#sup-grid-euclid
KIND: step
TITLE: Sup over alpha, Euclidean: dim^0_H(Y_s) <= max{0, sup_alpha (2-xi(Q-alpha)-alpha^2/2-q_alpha)} (grid argument)
STATEMENT_SOURCE: source/paper.txt#thm-2.9-44@L1062-L1070
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.sup.grid.euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta>0, grid alpha_j(zeta) of mesh <= zeta/xi, with the alpha-uniform o_zeta rate (R7)
SOURCE_CONCLUSION: a.s. dim^0_H(Y_s) <= max{0, sup_{alpha in [-2,2]}(2-xi(Q-alpha)-alpha^2/2-q_alpha)}
CONSTANT_SCOPE: a single a.s. event; rate o_zeta(1) uniform in alpha
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.10, thm:2.9#grid-containment, eq:2.23#prob-one, thm:2.9#reductions, thm:1.1#proof-upper-cover-Z, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.10 | source/paper.txt#proof-thm-2.9@L1096-L1099 | (2.45) at each grid point alpha_j
EDGE: eq:2.23#prob-one | source/paper.txt#proof-thm-2.9@L1096-L1099 | P[H^eps]->1
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | reduction to Y_s^{(k)}, V
EDGE: thm:1.1#proof-upper-subsequence | source/paper.txt#proof-thm-2.9@L1096-L1099 | a.s. along a subsequence
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-2.9@L1096-L1099 | covers to dimension
EDGE: thm:2.9#grid-containment | source/paper.txt#proof-thm-2.9@L1096-L1099 | on H^eps a ball meeting Y_s^(k) gives E_{alpha_j}^eps(z) intersect F^eps(z) for some grid point
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | cover points Z^eps in V intersect Q^2, at most O(eps^-2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-34 (Q): the source's hypothesis lets the rate of o_zeta(1) depend on alpha, but the grid points alpha_j(zeta) move with zeta, so r_{alpha_j(zeta)}(zeta) need not tend to 0. R7: (2.44) is anchored with the o_zeta rate uniform in alpha (stronger hypothesis). The same uniformity is needed for (2.45) at the grid points: Prop 2.10 is re-run with the uniform hypothesis (1), all other o_zeta(1) in Lemmas 2.4/2.6 depending only on gamma (not recorded in prop:2.10, whose node states the alpha-dependent rate of (2.45)); the same holds in thm:2.9#quantum-moment-F. The source writes no argument for (2.44) beyond 'follow exactly the same argument as in Section 2.2' (Prop 2.7 grid).

NODE: thm:2.9#sup-grid-quantum
KIND: step
TITLE: Sup over alpha, quantum: dim^gamma_H(Y_s) <= max{0, sup_alpha ((2-alpha^2/2-q_alpha)/(xi(Q-alpha))-1)}
STATEMENT_SOURCE: source/paper.txt#thm-2.9-44@L1062-L1070
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1096-L1099
CONTRACT_ID: B.thm.2.9.sup.grid.quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: zeta>0, alpha-uniform rate (R7)
SOURCE_CONCLUSION: a.s. dim^gamma_H(Y_s) <= max{0, sup_alpha ((2-alpha^2/2-q_alpha)/(xi(Q-alpha))-1)}
CONSTANT_SCOPE: a single a.s. event
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.9#quantum-moment-F, eq:2.23#prob-one, thm:2.9#reductions, thm:1.1#proof-upper-subsequence, ext:standard-hausdorff-covering, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-hausdorff-covering | source/paper.txt#proof-thm-2.9@L1096-L1099 | covers with small sum of p-th powers of D_h-diameters bound dim^gamma_H
EDGE: thm:2.9#quantum-moment-F | source/paper.txt#proof-thm-2.9@L1096-L1099 | the moment sum with F and q over the grid, and the choice of p
EDGE: eq:2.23#prob-one | source/paper.txt#proof-thm-2.9@L1096-L1099 | P[H^eps] -> 1 to drop the indicator of H^eps
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | reduction to Y_s^(k) and V
EDGE: thm:1.1#proof-upper-subsequence | source/paper.txt#proof-thm-2.9@L1096-L1099 | a.s. along a random subsequence of scales
EDGE: asm:setting | source/paper.txt#proof-thm-2.9@L1096-L1099 | carrier change: D_h-diameters of Euclidean balls, uniform continuity of D_h on compacts
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-34 (Q) (as above). The source does not state the p-moment version for (2.44) with F; it is the analogue of Prop 2.7 (2.25) and Thm 1.1's quantum part, which 'the same argument' invokes. The audit gives no separate repair; the dependence on prop:2.7 is to the generic grid/moment pattern, not to a result that carries F.

NODE: thm:2.9#proof
KIND: step
TITLE: Proof of Theorem 2.9: shared structure (assembly)
STATEMENT_SOURCE: source/paper.txt#thm-2.9@L1027-L1070
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1073-L1099
CONTRACT_ID: B.thm.2.9.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0, F, q as in Thm 2.9
SOURCE_CONCLUSION: common part of (2.43) and (2.44): the one-point bound (2.45) of Prop 2.10, the reductions to Y_s^{(k)} and V, and the cover points Z^eps in V intersect Q^2; the T-hat^alpha-specific containment (thm:2.9#step2-rational), Lemma 2.8 and the grid steps enter through thm:2.9#fixed-alpha-euclid/-quantum (2.43) and thm:2.9#sup-grid-euclid/-quantum (2.44)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:genBdySet, prop:2.10, thm:2.9#reductions, thm:1.1#proof-upper-cover-Z
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-2.9@L1073-L1099 | standing setting
EDGE: def:genBdySet | source/paper.txt#proof-thm-2.9@L1073-L1099 | Y_s
EDGE: prop:2.10 | source/paper.txt#proof-thm-2.9@L1073-L1099 | one-point bound for E intersect F
EDGE: thm:2.9#reductions | source/paper.txt#proof-thm-2.9@L1096-L1099 | reductions
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-2.9@L1096-L1099 | cover points Z^eps in V intersect Q^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly consumed by both thm:2.9.alpha and thm:2.9.full; it carries only the structure shared by (2.43) and (2.44): Prop 2.10, the reductions and the cover points. The T-hat^alpha-specific containment (thm:2.9#step2-rational) and Lemma 2.8 are used only by (2.43) and enter through thm:2.9#fixed-alpha-euclid and -quantum; (2.44) enters through thm:2.9#sup-grid-euclid and -quantum (R6/R7 split).

NODE: thm:2.9.alpha
KIND: theorem
TITLE: Theorem 2.9, display (2.43): for each alpha, almost surely
STATEMENT_SOURCE: source/paper.txt#thm-2.9-43@L1027-L1060
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1073-L1099
CONTRACT_ID: paper.thm_2_9_alpha
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing setting (asm:setting); events F^eps(z), eps>0, z in C, given as measurable sets of fields (S1-32); exponents q_alpha>=0 for alpha in [-2,2]; (1) for every alpha in [-2,2], zeta in (0,1), bounded open V with 0 not in closure V and every z in V: P[F^eps(z) intersect {S_eps(z) in [eps^{xi(Q-alpha)+zeta}, eps^{xi(Q-alpha)-zeta}]}] <= eps^{alpha^2/2+q_alpha+o_zeta(1)+o_eps(1)}, rate of o_zeta(1) depends only on alpha,gamma (paper's alpha-dependent rate; R6), rate of o_eps(1) depends only on V,alpha,zeta,gamma (not on z); (2) for each such V there is an open U containing 0 at positive distance from V such that for each small enough eps>0 (depending on V) every F^eps(z), z in V, is a.s. determined by h restricted to C minus U (S1-32: AEEventIn for the germ sigma-algebra fieldSigmaClosed of the complement of U); s>0
SOURCE_QUANTIFIERS: events F, exponents q, s>0 fixed; then alpha in R (R6); then almost surely
SOURCE_CONCLUSION: for each alpha in R: a.s. dim^0_H(Y_s intersect T-hat^alpha) <= max{0, 2-xi(Q-alpha)-alpha^2/2-q_alpha} and dim^gamma_H(Y_s intersect T-hat^alpha) <= max{0, (2-alpha^2/2-q_alpha)/(xi(Q-alpha))-1}
CONSTANT_SCOPE: o_zeta rate depends only on alpha,gamma; o_eps rate on V,alpha,zeta,gamma not z; a.s. event depends on alpha
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_2_9_alpha.lean
FROZEN_DECL: LQGBallBdyDim.thm_2_9_alpha
FROZEN_ANCHOR_ID: thm.thm_2_9_alpha.v1
FROZEN_ABI_SHA256: aa906c182abce3a01bf49ceda8d5b966fee0ce159dc49ccf37dc05fbb7e63d08
DEPS: asm:setting, def:genBdySet, def:metricThickPts, def:supDistBall, thm:2.9#proof, thm:2.9#fixed-alpha-euclid, thm:2.9#fixed-alpha-quantum, thm:2.9#alpha-large
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-2.9@L1027-L1060 | standing setting
EDGE: def:genBdySet | source/paper.txt#thm-2.9-43@L1050-L1060 | Y_s
EDGE: def:metricThickPts | source/paper.txt#thm-2.9-43@L1056-L1060 | T-hat^alpha
EDGE: def:supDistBall | source/paper.txt#thm-2.9-41@L1034-L1040 | S_eps in hypothesis (1)
EDGE: thm:2.9#proof | source/paper.txt#proof-thm-2.9@L1073-L1099 | proof of Theorem 2.9
EDGE: thm:2.9#fixed-alpha-euclid | source/paper.txt#proof-thm-2.9@L1096-L1099 | Euclidean part of (2.43)
EDGE: thm:2.9#fixed-alpha-quantum | source/paper.txt#proof-thm-2.9@L1096-L1099 | quantum part of (2.43)
EDGE: thm:2.9#alpha-large | source/paper.txt#thm-2.9-43@L1050-L1060 | alpha outside [-2,2]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen root (identity copied from graph/anchor-table.md; statement read in LQGBallBdyDim/Frozen/Anchors/thm_2_9_alpha.lean). R6: for each alpha, a.s. S1-32: F as a family of measurable sets of fields; (2) via AEEventIn for fieldSigmaClosed. S1-33 (Q): a.s. scope is per alpha. S1-37: alpha outside [-2,2] handled by an emptiness step. Standing hypotheses gamma in (0,2), D, h are asm:setting. In the frozen statement (1) quantifies eps>0 (all); S1-14 would restrict to small eps but the frozen rate rho_eps can absorb the large-eps range.

NODE: thm:2.9.full
KIND: theorem
TITLE: Theorem 2.9, display (2.44): sup over alpha, with alpha-uniform o_zeta rate
STATEMENT_SOURCE: source/paper.txt#thm-2.9-44@L1027-L1070
PROOF_SOURCE: source/paper.txt#proof-thm-2.9@L1073-L1099
CONTRACT_ID: paper.thm_2_9_full
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing setting (asm:setting); events F^eps(z), eps>0, z in C, given as measurable sets of fields (S1-32); exponents q_alpha>=0 for alpha in [-2,2]; (1) for every alpha in [-2,2], zeta in (0,1), bounded open V with 0 not in closure V and every z in V: P[F^eps(z) intersect {S_eps(z) in [eps^{xi(Q-alpha)+zeta}, eps^{xi(Q-alpha)-zeta}]}] <= eps^{alpha^2/2+q_alpha+o_zeta(1)+o_eps(1)}, rate of o_zeta(1) is a single function rzeta, uniform in alpha in [-2,2] (R7, S1-34; strengthened hypothesis), rate of o_eps(1) depends only on V,alpha,zeta,gamma (not on z); (2) for each such V there is an open U containing 0 at positive distance from V such that for each small enough eps>0 (depending on V) every F^eps(z), z in V, is a.s. determined by h restricted to C minus U (S1-32: AEEventIn for the germ sigma-algebra fieldSigmaClosed of the complement of U); s>0
SOURCE_QUANTIFIERS: events F, exponents q, s>0 fixed; then almost surely, for the whole sup over alpha in [-2,2]
SOURCE_CONCLUSION: a.s. dim^0_H(Y_s) <= max{0, sup_{alpha in [-2,2]}(2-xi(Q-alpha)-alpha^2/2-q_alpha)} and dim^gamma_H(Y_s) <= max{0, sup_{alpha in [-2,2]}((2-alpha^2/2-q_alpha)/(xi(Q-alpha))-1)}
CONSTANT_SCOPE: a single rzeta (depends only on gamma) for all alpha; o_eps rate depends on V,alpha,zeta,gamma, not z
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_2_9_full.lean
FROZEN_DECL: LQGBallBdyDim.thm_2_9_full
FROZEN_ANCHOR_ID: thm.thm_2_9_full.v1
FROZEN_ABI_SHA256: 47f3e74312ec9e08f3ad686eec8c0cb90211c7c4315c6e3fecb40cc700323120
DEPS: asm:setting, def:genBdySet, def:supDistBall, thm:2.9#proof, thm:2.9#sup-grid-euclid, thm:2.9#sup-grid-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-2.9@L1027-L1070 | standing setting
EDGE: def:genBdySet | source/paper.txt#thm-2.9-44@L1062-L1070 | Y_s
EDGE: def:supDistBall | source/paper.txt#thm-2.9-41@L1034-L1040 | S_eps in hypothesis (1)
EDGE: thm:2.9#proof | source/paper.txt#proof-thm-2.9@L1073-L1099 | proof of Theorem 2.9
EDGE: thm:2.9#sup-grid-euclid | source/paper.txt#proof-thm-2.9@L1096-L1099 | Euclidean part of (2.44)
EDGE: thm:2.9#sup-grid-quantum | source/paper.txt#proof-thm-2.9@L1096-L1099 | quantum part of (2.44)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen root (identity copied; statement read from LQGBallBdyDim/Frozen/Anchors/thm_2_9_full.lean). R7: hypothesis (1) has a single o_zeta rate uniform in alpha (strengthening of the source's hypothesis, S1-34); the supremum is over alpha in Icc(-2,2).

NODE: aux:thm2.9-nonvacuity#h1-from-lem2.3
KIND: step
TITLE: Hypothesis (1) for F=univ, q=0 from the short-range estimate (alpha-uniform rate)
STATEMENT_SOURCE: source/paper.txt#lem-2.3-use@L614-L616
PROOF_SOURCE: source/paper.txt#proof-lem-2.6@L722-L737
CONTRACT_ID: B.aux.thm2.9.nonvacuity.h1.from.lem2.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: F^eps(z)=Omega (field set univ), q_alpha=0, alpha in [-2,2], zeta in (0,1), V bounded open with 0 not in closure V
SOURCE_CONCLUSION: P[S_eps(z) in [eps^{xi(Q-alpha)+zeta}, eps^{xi(Q-alpha)-zeta}]] <= eps^{alpha^2/2+r_zeta(zeta)+r_eps(eps)} for z in V, all eps>0, with r_zeta a single rate uniform in alpha and r_eps depending on V,alpha,zeta,gamma
CONSTANT_SCOPE: r_zeta before alpha (uniform), r_eps after V, alpha, zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.6#G-bound, lem:2.3, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.6#G-bound | source/paper.txt#proof-lem-2.6@L722-L737 | (2.16): P[G] <= eps^{alpha^2/2+o_zeta+o_eps}, G contains the event {S_eps in band}
EDGE: lem:2.3 | source/paper.txt#lem-2.3-use@L614-L616 | 'Lemma 2.3 gives an upper bound eps^{alpha^2/2+o_zeta(1)+o_eps(1)} for the probability of the short-range event in (2.1)'
EDGE: asm:setting | source/paper.txt#lem-2.3-use@L614-L616 | standing setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-38 (P): not a source statement; Thm 2.9's package must be non-vacuous (CLAUDE.md rule 3). Argument per the audit: apply Lemma 2.3 at alpha -+ zeta/xi by the three cases of lem:2.6#G-bound (upper tail at alpha - zeta/xi in [0,2] if alpha >= zeta/xi, lower tail at alpha + zeta/xi < 0 if alpha <= -zeta/xi, trivial bound if abs(alpha) < zeta/xi); the exponent shift is O(zeta) uniformly in alpha, giving one alpha-uniform r_zeta (negative values allowed). There is no range problem near alpha = 2 (only the upper tail at alpha - zeta/xi <= 2 is used). For eps beyond the small range the rate r_eps is free (it only has to tend to 0 at 0). Prop 2.2 itself is not the right input (it carries the long-range factor); the short-range estimate (2.16) of Lemma 2.6 is.

NODE: aux:thm2.9-nonvacuity#h2-trivial
KIND: step
TITLE: Hypothesis (2) for F=univ is trivial
STATEMENT_SOURCE: source/paper.txt#thm-2.9-42@L1040-L1048
PROOF_SOURCE: source/paper.txt#thm-2.9-42@L1040-L1048
CONTRACT_ID: B.aux.thm2.9.nonvacuity.h2.trivial
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: V bounded open, 0 not in closure V
SOURCE_CONCLUSION: U := a ball B_rho(0) with rho<dist(0,V)/2 is open, contains 0, at positive distance from V; F^eps(z)=univ so h^{-1}(univ)=Omega is a.s. equal to the sure event in every sigma-algebra
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Elementary: the preimage of the full set of fields is the whole space, trivially a.s. determined by any sigma-algebra including the germ sigma-algebra of the complement of U.

NODE: aux:thm2.9-nonvacuity
KIND: theorem
TITLE: Non-vacuity of the hypotheses of Theorem 2.9 (F=univ, q=0)
STATEMENT_SOURCE: source/paper.txt#thm-2.9-hyps@L1027-L1050
PROOF_SOURCE: source/paper.txt#thm-2.9-hyps@L1027-L1050
CONTRACT_ID: paper.thm_2_9_hyp_satisfiable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: standing setting (asm:setting)
SOURCE_QUANTIFIERS: F^eps(z)=univ, q=0 fixed; then (1) with a single alpha-uniform rate and (2)
SOURCE_CONCLUSION: (1) there is r_zeta -> 0 such that for all alpha in [-2,2], zeta in (0,1), V bounded open with 0 not in closure V there is r_eps -> 0 with P[h in univ and S_eps(z) in the band] <= eps^{alpha^2/2+0+r_zeta+r_eps} for all z in V, eps>0; and (2) for each such V there are U open containing 0 at positive distance from V and eps_0>0 with h^{-1}(univ) a.s. in the germ sigma-algebra of the complement of U for all eps<eps_0, z in V
CONSTANT_SCOPE: r_zeta uniform in alpha (R7)
FROZEN_FILE: LQGBallBdyDim/Frozen/Anchors/thm_2_9_hyp_satisfiable.lean
FROZEN_DECL: LQGBallBdyDim.thm_2_9_hyp_satisfiable
FROZEN_ANCHOR_ID: thm.thm_2_9_hyp_satisfiable.v1
FROZEN_ABI_SHA256: 31ae22435bea17d8b518240b92df52ba96576a970940d831dbff5e3602e4bfc0
DEPS: asm:setting, aux:thm2.9-nonvacuity#h1-from-lem2.3, aux:thm2.9-nonvacuity#h2-trivial
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#thm-2.9-hyps@L1027-L1050 | standing setting
EDGE: aux:thm2.9-nonvacuity#h1-from-lem2.3 | source/paper.txt#thm-2.9-41@L1034-L1040 | hypothesis (1)
EDGE: aux:thm2.9-nonvacuity#h2-trivial | source/paper.txt#thm-2.9-42@L1040-L1048 | hypothesis (2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen non-source root (identity copied from graph/anchor-table.md; statement read from LQGBallBdyDim/Frozen/Anchors/thm_2_9_hyp_satisfiable.lean): satisfiability of the (R7, alpha-uniform) hypotheses of Theorem 2.9 for F=univ, q=0; it rests on the short-range estimate of Lemma 2.3 as used in (2.16), via the step node. SOURCE_HYPOTHESES here are the standing assumptions only; the theorem is not a source statement (S1-38).

NODE: ext:dfg19-prop3.9
KIND: external
TITLE: [DFG+19, Prop 3.9]: moment bound for D_h-diameters
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-diam-moment@L1747-L1754
PROOF_SOURCE: -
CONTRACT_ID: B.ext.dfg19.prop3.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U subset C open, K subset U compact connected with more than one point; p in (-infinity, 4 d_gamma/gamma^2)
SOURCE_QUANTIFIERS: p; then r>0
SOURCE_CONCLUSION: there is C_p depending on U,K (and gamma) but not on r such that for each r>0: E[(c_r^{-1} e^{-xi h_r(0)} sup_{z,w in rK} D_h(z,w; rU))^p] <= C_p
CONSTANT_SCOPE: C_p depends on U,K,p,gamma, not on r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L560 with r=eps, B_1(0) for K, B_2(0) for U. S1-18 (P): correct normalisation is r=2 eps, K=closed B_{1/2}(0), U=B_1(0). Moment range p<4 d_gamma/gamma^2; the paper uses p in [0,4 d_gamma/gamma^2).

NODE: ext:dfg19-prop3.1
KIND: external
TITLE: [DFG+19, Prop 3.1]: two-set distance and its negative moments
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#prop-two-set-dist@L1414-L1421
PROOF_SOURCE: -
CONTRACT_ID: B.ext.dfg19.prop3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U subset C open, K1,K2 subset U connected disjoint compact sets, neither a singleton
SOURCE_QUANTIFIERS: r>0, A->infinity
SOURCE_CONCLUSION: for each r>0, with superpolynomially high probability as A->infinity (uniformly in r): A^{-1} c_r e^{xi h_r(0)} <= D_h(rK1,rK2; rU) <= A c_r e^{xi h_r(0)}; in particular D_h(K1,K2) has finite moments of all negative orders
CONSTANT_SCOPE: constants depend on K1,K2,U, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L610 (lower tail in Lemma 2.3) and L754 (negative moments of D_h(0,boundary O), Lemma 2.6, Prop 2.10). S1-16/S1-42: singletons excluded; use closed disc versus circle (e.g. D_h(closed B_{eps/2}(z), boundary B_eps(z)), D_h(closed B_{rho/2}(0), boundary B_rho(0))).

NODE: ext:dfg19-thm1.7
KIND: external
TITLE: [DFG+19, Thm 1.7]: optimal Holder exponents
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#thm-optimal-holder@L453-L457
PROOF_SOURCE: -
CONTRACT_ID: B.ext.dfg19.thm1.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U subset C open bounded
SOURCE_QUANTIFIERS: U; then almost surely
SOURCE_CONCLUSION: a.s. the identity map (U,Euclidean) -> (U,D_h) is locally Holder continuous with every exponent below xi(Q-2) and not with any above; the inverse is a.s. locally Holder with every exponent below 1/(xi(Q+2)) and not above
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L801 for 'P[H^eps]->1'. S1-25: this is the a.s. local Holder statement, not a scale-eps probability; P[H^eps]->1 follows from it (see eq:2.23#prob-one). Also used for emptiness of T-hat^alpha for |alpha|>2 (S1-07).

NODE: ext:standard-hausdorff-covering
KIND: external
TITLE: Hausdorff dimension: countable stability and covers at a sequence of scales
STATEMENT_SOURCE: external:standard#hausdorff-covering
PROOF_SOURCE: -
CONTRACT_ID: B.ext.standard.hausdorff.covering
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X subset C; Euclidean or quantum (D_h-gauge) Hausdorff dimension
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (i) countable stability: dim(union_n X_n)=sup_n dim(X_n); (ii) if for scales eps_k->0 the set is covered by at most eps_k^{-a} balls of radius eps_k then dim^0_H <= a; if sum of p-th powers of the D_h-diameters of an eps_k-cover tends to 0 along eps_k with max diameter ->0, then dim^gamma_H <= p
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Named standard facts the proofs invoke ('by the countable stability', 'by the definition of Hausdorff dimension', 'covered by balls...'). S1-29(c): Mathlib has no box-counting lemma for dimH, so (ii) must be built; the quantum version uses the definition of dimQ in the KPZ dependency.

NODE: ext:standard-lebesgue-differentiation
KIND: external
TITLE: Lebesgue differentiation: locally Lipschitz functions are differentiable a.e.
STATEMENT_SOURCE: external:standard#lebesgue-differentiation
PROOF_SOURCE: -
CONTRACT_ID: B.ext.standard.lebesgue.differentiation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: theta: [0,infinity)->R locally Lipschitz (hence absolutely continuous)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: theta is differentiable at Lebesgue-a.e. x and theta(y)-theta(x)=integral of theta' on [x,y]; the one-sided derivative bound passes to the limit y->x
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in the last step of the proof of Lemma 2.5 ('sending y->x') and in Lemma 2.4 ('by integrating').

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-30 (bookkeeping the audit calls the only non-trivial one). The source says 'We can arrange that each B_j is centered at a point of X^alpha(delta)' without argument. A cover by arbitrary balls of radii <= delta/2 meeting X^alpha(delta) is replaced by balls of twice the radius centred at a point of X^alpha(delta) (cost 2^Delta in the sum); the radii cutoff delta is why delta/2 is used.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Replaces the reuse of prop:2.2#rn-holder and prop:2.2#jensen, which are written for the event E and whose premise (lem:2.6) is F-free. The source says only 'exactly the same argument'; the argument transfers verbatim for any event of the field.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-34, S1-36(b). The source says only 'follow exactly the same argument as in Section 2.2' for (2.44). The grid version (scale eps, no thickness restriction, with H^eps) is not the Step 2 containment of thm:2.9#step2-rational (fixed alpha, T-hat^alpha(delta), scale 2 eps).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-34. The source writes no argument for the quantum part of (2.44) beyond 'exactly the same argument as in Section 2.2'. The F-and-q version of (2.27)/(2.30) is not a consequence of prop:2.7#bound-2.25 (which carries neither F nor q and optimises at alpha=(p+1)xi); it is a re-run of that computation with (2.45).

NODE: def:eps-j
KIND: definition
TITLE: The factorial scale sequence ε_j
STATEMENT_SOURCE: source/paper.txt#eps-def@L1240-L1255
PROOF_SOURCE: -
CONTRACT_ID: S2.eps-j
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: j ∈ ℕ₀
SOURCE_CONCLUSION: ε₀ := 1/3 and ε_j := 1/(100 j!) for j ∈ ℕ, (4.1), as printed. The source intends ε_{j−1}/ε_j → ∞ and ε_j/ε_{j−1} = ε_j^{o_j(1)}
CONSTANT_SCOPE: absolute constants; no dependence on α, γ, A, K, L
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3: ADOPTED reading ε₀ = 1/3, ε_j = 1/(100 (j+18)!) for j ≥ 1 (S2-F1, S2-Q2), so ε_{j−1}/ε_j = j+18 ≥ 19; the printed ε_j = 1/(100 j!) makes the annulus A_{ε_j,ε_{j−1}/3} empty for j = 2,3 and makes Lemma 4.3 false for 2 ≤ j ≤ 17. Both factorial properties persist after the shift; log(1/ε_n) ≍ n log n is what Lemma 4.9 needs. The printed text at L1247 says 'ε_j/ε_{j−1} tend to ∞', it should read ε_{j−1}/ε_j (S2-T1). Numerals quoted in §5 must be rechecked by slice D (S2-F1).

NODE: def:frakh-zj
KIND: definition
TITLE: Harmonic parts 𝔥_{z,j}, 𝔥^out_{z,j}, 𝔥^in_{z,j} and the bump φ
STATEMENT_SOURCE: source/paper.txt#harmonic-parts@L1266-L1286
PROOF_SOURCE: -
CONTRACT_ID: S2.harmonic-parts
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; j ∈ ℕ₀; h the whole-plane GFF
SOURCE_QUANTIFIERS: z; j; ω
SOURCE_CONCLUSION: ℎ_{z,j} := harmonic part of (h−h_{ε_j}(z))|_{B_{ε_j}(z)}; 𝔥^out_{z,j}: harmonic on A_{ε_j/3,ε_j}(z) with boundary data of h−h_{ε_j}(z) on ∂B_{ε_j}(z) and 0 on ∂B_{ε_j/3}(z); 𝔥^in_{z,j}: harmonic on A_{ε_j/3,ε_j}(z) with boundary data of h−h_{ε_j}(z) on ∂B_{ε_j/3}(z) and 0 on ∂B_{ε_j}(z); 𝔥^in+𝔥^out is the harmonic part of (h−h_{ε_j}(z))|_{A_{ε_j/3,ε_j}(z)}; fixed smooth bump φ: ℂ→[0,1] with φ=1 on A_{2,3}(0) and φ=0 off A_{1,4}(0) (4.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#harmonic-parts@L1272-L1276 | the field h and its circle averages h_{ε_j}(z) are the objects of the standing setting
EDGE: def:eps-j | source/paper.txt#harmonic-parts@L1272-L1272 | radii ε_j, ε_j/3 of the balls and annuli
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The harmonic parts are random harmonic functions on the (open) ball/annulus, defined a.s. (base HarmExist.exists_isHarmPart-type objects; measurability of (ω,u) ↦ 𝔥(ω,u) is a design point, S2-§8). S2-T3: in conditions 9 and in E^out the printed '|𝔥^out_{z,j}(z)|' should read |𝔥^out_{z,j}(u)|. The chosen bump φ is fixed once and for all.

NODE: def:E-zj#cond1
KIND: definition
TITLE: Condition 1 of E_{z,j}: circle-average increment ε_{j−1} → ε_j is α-thick
STATEMENT_SOURCE: source/paper.txt#E-zj-cond1@L1292-L1293
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none beyond the scale/parameter setting
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: |h_{ε_j}(z) − h_{ε_{j−1}}(z) − α log(ε_{j−1}/ε_j)| ≤ A [log(ε_{j−1}/ε_j)]^{3/4}
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#E-zj-cond1@L1292-L1292 | scales ε_j, ε_{j−1} and their ratio in the condition
EDGE: asm:setting | source/paper.txt#E-zj-cond1@L1292-L1292 | circle averages of the GFF h (continuous version)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Function of the circle-average process only (a Brownian increment of variance log(ε_{j−1}/ε_j), Lemma 4.9). Measurability needs a continuous version of the circle average (S2-§8, KPZ IsCircleAvgVersion).

NODE: def:E-zj#cond2
KIND: definition
TITLE: Condition 2 of E_{z,j}: supremum over r of the circle-average deviation
STATEMENT_SOURCE: source/paper.txt#E-zj-cond2@L1294-L1296
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: j = 1: constant K; j ≥ 2: constant A
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: sup_{r ∈ [ε_j, ε_{j−1}/3]} |h_r(z) − h_{ε_{j−1}}(z) − α log(ε_{j−1}/r)| ≤ K [log(ε_{j−1}/ε_j)]^{3/4} if j = 1, ≤ A [log(ε_{j−1}/ε_j)]^{3/4} if j ≥ 2
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#E-zj-cond2@L1294-L1294 | range of r and the log-ratio
EDGE: asm:setting | source/paper.txt#E-zj-cond2@L1294-L1294 | circle averages of h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The sup is over an uncountable family, so a continuous version H of the circle average is needed for measurability (S2-§8 item 1). The K/A split exists so that E_{z,1} survives adding xφ_{z,1} (Remark 4.2 item 2; used in §5).

NODE: def:E-zj#cond3
KIND: definition
TITLE: Condition 3 of E_{z,j}: a cheap separating path in A_{5ε_j,6ε_j}(z)
STATEMENT_SOURCE: source/paper.txt#E-zj-cond3@L1299-L1303
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: there is a path in A_{5ε_j,6ε_j}(z) disconnecting the inner and outer boundaries of that annulus with D_h-length ≤ (1/100) D_h(∂B_{4ε_j}(z), ∂B_{5ε_j}(z))
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#E-zj-cond3@L1299-L1299 | radii 4ε_j, 5ε_j, 6ε_j
EDGE: asm:setting | source/paper.txt#E-zj-cond3@L1299-L1299 | D_h-length of paths and D_h-distance
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G1(c): the infimum of lengths of separating paths in the open annulus need not be attained; measurability of the 'there exists a path' event needs an explicit sup/inf (or closed-annulus) form (150-300 Lean lines). Scale-free condition; fits inside A_{ε_j,ε_{j−1}/3} only for j ≥ 18 in the printed scales (S2-F1), all j after AUTO-3.

NODE: def:E-zj#cond4
KIND: definition
TITLE: Condition 4 of E_{z,j}: lower bound on D_h(∂B_{2ε_j}, ∂B_{3ε_j})
STATEMENT_SOURCE: source/paper.txt#E-zj-cond4@L1304-L1307
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: D_h(∂B_{2ε_j}(z), ∂B_{3ε_j}(z)) ≥ A^{−1} ε_j^{ξQ} e^{ξ h_{ε_j}(z)}
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#E-zj-cond4@L1304-L1304 | radii 2ε_j, 3ε_j
EDGE: asm:setting | source/paper.txt#E-zj-cond4@L1304-L1304 | D_h and the constants ξ, Q
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Equal to a condition on D_{h−h_{ε_{j−1}}(z)} by Weyl scaling; the distance is realised inside the closed annulus (S2-G3 last sentence). Needs j ≥ 9 to lie inside A_{ε_j,ε_{j−1}/3} in the printed scales (S2-F1).

NODE: def:E-zj#cond5
KIND: definition
TITLE: Condition 5 of E_{z,j}: Dirichlet inner product with the bump φ_{z,j}
STATEMENT_SOURCE: source/paper.txt#E-zj-cond5@L1308-L1311
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: φ_{z,j}(u) := φ(ε_j^{−1}(u−z)), supported on A_{ε_j,4ε_j}(z) and equal to 1 on A_{2ε_j,3ε_j}(z); j = 1: constant K; j ≥ 2: constant A
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: |(h,φ_{z,j})_∇| ≤ K if j = 1, ≤ A if j ≥ 2
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:frakh-zj, def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:frakh-zj | source/paper.txt#E-zj-cond5@L1308-L1308 | the fixed bump φ of (4.2)
EDGE: def:eps-j | source/paper.txt#E-zj-cond5@L1308-L1308 | scale ε_j in φ_{z,j}
EDGE: asm:setting | source/paper.txt#E-zj-cond5@L1308-L1308 | the GFF h and its Dirichlet pairing
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: (h+c,φ)_∇ = (h,φ)_∇ for constants c, so it is a function of h modulo constants (S2-§6). Lives in A_{ε_j,ε_{j−1}/3} only for j ≥ 12 in the printed scales (S2-F1).

NODE: def:E-zj#cond6
KIND: definition
TITLE: Condition 6 of E_{z,j}: upper bound on the internal diameter of A_{ε_j,ε_{j−1}/3}(z)
STATEMENT_SOURCE: source/paper.txt#E-zj-cond6@L1351-L1361
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: j = 1: constant K; j ≥ 2: constant A
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: sup_{u,v ∈ A_{ε_j,ε_{j−1}/3}(z)} D_h(u,v; A_{ε_j,ε_{j−1}/3}(z)) ≤ K ε_{j−1}^{ξQ} e^{ξ h_{ε_{j−1}}(z)} if j = 1, ≤ A ε_{j−1}^{ξQ} e^{ξ h_{ε_{j−1}}(z)} if j ≥ 2 (as printed)
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#E-zj-cond6@L1351-L1351 | radii ε_j, ε_{j−1}/3
EDGE: asm:setting | source/paper.txt#E-zj-cond6@L1351-L1351 | internal metric D_h(·,·;V) and locality of D_h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-4: condition 6 is weakened for j >= 2 by the factor exp(xi A (log(eps_{j-1}/eps_j))^{3/4}) (S2-F2 repair R-a, S2-Q3); at j = 1 it is unchanged (K). The printed condition 6 does not follow from the event Ẽ_{z,j} used in the proof of Prop 4.8 (S2-F2, tex:L3127). The sup over an open annulus is measurable via ContMetric.continuousOn_internal and a countable dense set (S2-§8 item 2). In Lemma 4.15 and §5, cite this node with the AUTO-4 weakening.

NODE: def:E-zj#cond7
KIND: definition
TITLE: Condition 7 of E_{z,j}: Radon-Nikodym control over the family 𝔉_{z,j−1}
STATEMENT_SOURCE: source/paper.txt#E-zj-cond7@L1362-L1372
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝔉_{z,j−1} := {harmonic 𝔣 on B_{ε_{j−1}}(z): 𝔣(z)=0 (printed 𝔣(0)=0), sup_{B_{ε_{j−1}/2}(z)} |𝔣| ≤ A}; h̊ a zero-boundary GFF on B_{ε_{j−1}}(z)
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: for each 𝔣 ∈ 𝔉_{z,j−1}, the Radon-Nikodym derivative of the law of (h̊+𝔣)|_{B_{ε_{j−1}/3}(z)} w.r.t. the law of (h−h_{ε_{j−1}}(z))|_{B_{ε_{j−1}/3}(z)} lies in [L^{−1}, L]
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#E-zj-cond7@L1365-L1365 | radii ε_{j−1}, ε_{j−1}/3, ε_{j−1}/2
EDGE: asm:setting | source/paper.txt#E-zj-cond7@L1369-L1369 | laws of the GFF and zero-boundary GFF
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G1(a), S2-Q1: as printed this is not an event (an uncountable family of Radon-Nikodym derivatives, each defined only a.s.). Adopted convention (S2-Q1): condition 7 := ∀𝔣 ∈ 𝔉, L^{−1} ≤ M(𝔣,x) ≤ L with an explicit jointly measurable version M(𝔣,x) (Lemma 6.5 formula); events live on distribution space. S2-T2: '𝔣(0) = 0' should read 𝔣(z) = 0. S2-P1: the family 𝔉_{z,j−1} grows with A, so cond. 7 is not monotone in A; the constants A, A', L must be chosen in the order p0 → A → A' → L (S2-P1, S2-G11), and cond. 7 at scale j and cond. 8 at scale j−1 must use the same A'. Condition 7 is the only one that is not manifestly a function of the annulus field (Lemma 4.3 uses Lemma 4.4).

NODE: def:E-zj#cond8
KIND: definition
TITLE: Condition 8 of E_{z,j}: the harmonic part 𝔥_{z,j} lies in 𝔉_{z,j}
STATEMENT_SOURCE: source/paper.txt#E-zj-cond8@L1373-L1377
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: sup_{u ∈ B_{ε_j/2}(z)} |𝔥_{z,j}(u)| ≤ A, i.e. 𝔥_{z,j} ∈ 𝔉_{z,j} (display (4.3))
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:frakh-zj, def:E-zj#cond7, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:frakh-zj | source/paper.txt#E-zj-cond8@L1373-L1373 | the harmonic part 𝔥_{z,j} of (h−h_{ε_j}(z))↾_{B_{ε_j}(z)}
EDGE: def:E-zj#cond7 | source/paper.txt#E-zj-cond8@L1375-L1375 | 𝔉_{z,j} is the family of condition 7 at scale j+1
EDGE: def:eps-j | source/paper.txt#E-zj-cond8@L1373-L1375 | radius eps_j/2 of the ball in (4.3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: A function of the circle data on ∂B_{ε_j}(z) (harmonic extension); circle data in the closure of the annulus are a.s. determined by the collar (S2-§6). 𝔉_{z,j} is the same family as in cond. 7 of E_{z,j+1}, hence the A-dependence matches only after S2-P1.

NODE: def:E-zj#cond9
KIND: definition
TITLE: Condition 9 of E_{z,j}: control of 𝔥^out_{z,j} and 𝔥^in_{z,j−1} on the intermediate annuli
STATEMENT_SOURCE: source/paper.txt#E-zj-cond9@L1382-L1389
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: sup_{u ∈ A_{ε_j/3,ε_j/2}(z)} |𝔥^out_{z,j}(u)| ≤ A and sup_{u ∈ A_{ε_{j−1}/2,ε_{j−1}}(z)} |𝔥^in_{z,j−1}(u)| ≤ A (display (4.4); printed with '(z)' in place of '(u)')
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:frakh-zj, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:frakh-zj | source/paper.txt#E-zj-cond9@L1382-L1382 | 𝔥^out_{z,j} and 𝔥^in_{z,j−1}
EDGE: def:eps-j | source/paper.txt#E-zj-cond9@L1384-L1384 | annuli A_{ε_j/3,ε_j/2}, A_{ε_{j−1}/2,ε_{j−1}}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T3: '|𝔥^out_{z,j}(z)|' should read |𝔥^out_{z,j}(u)| (and 𝔥^in_{z,j−1}(u)). The second half is the 'in' part of the intermediate-annulus control at scale j−1; at scale j the 'in' control comes from E_{z,j+1} (S2-T6).

NODE: def:E-zj#cond10
KIND: definition
TITLE: Condition 10 of E_{z,j}: conditional probability of H^out_{z,j−1} ∩ H^in_{z,j} given the annulus field
STATEMENT_SOURCE: source/paper.txt#E-zj-cond10@L1391-L1398
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj.cond10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H^out_{z,j−1}, H^in_{z,j} as in (4.6)
SOURCE_QUANTIFIERS: z ∈ ℂ; j ∈ ℕ; parameters A, K, L
SOURCE_CONCLUSION: P[H^out_{z,j−1} ∩ H^in_{z,j} | (h−h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)}] ≥ 3/4
CONSTANT_SCOPE: A,K,L large constants with K,L ≥ A; α, γ fixed (Section 4 fixes α only implicitly, S2-P5)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:H-zj, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:H-zj | source/paper.txt#E-zj-cond10@L1392-L1392 | the events H^out_{z,j−1}, H^in_{z,j}
EDGE: def:eps-j | source/paper.txt#E-zj-cond10@L1392-L1392 | annulus A_{ε_j,ε_{j−1}/3}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G1(b), S2-Q1, S2-G12: a conditional probability is only a.s. defined; adopted convention: Φ(trace) ≥ 3/4 with Φ the explicit Markov-kernel evaluation (Lemma 4.5); conversion from 'given circle data' to 'given the annulus field' needs Lemma 4.5 (conditional independence) and the circle-trace σ-algebra (S2-G2). 3/4 = 1 − 1/8 − 1/8 by a union bound (no independence needed).

NODE: def:E-zj
KIND: definition
TITLE: The single-scale event E_{z,j}(A,K,L)
STATEMENT_SOURCE: source/paper.txt#E-zj-def@L1286-L1397
PROOF_SOURCE: -
CONTRACT_ID: S2.E-zj
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; j ∈ ℕ; constants A, K, L > 0 with K, L ≥ A
SOURCE_QUANTIFIERS: z; j; A, K, L
SOURCE_CONCLUSION: E_{z,j} = E_{z,j}(A,K,L) is the event that conditions 1–10 hold (α-thickness 1–2; geometric 3–6; Radon-Nikodym control 7–8; intermediate annuli 9–10)
CONSTANT_SCOPE: A, L chosen depending only on α, γ (Prop 4.8); K ≥ A free (appears only at j = 1: conditions 2, 5, 6)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond1, def:E-zj#cond2, def:E-zj#cond3, def:E-zj#cond4, def:E-zj#cond5, def:E-zj#cond6, def:E-zj#cond7, def:E-zj#cond8, def:E-zj#cond9, def:E-zj#cond10, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond1 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond2 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond3 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond4 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond5 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond6 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond7 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond8 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond9 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:E-zj#cond10 | source/paper.txt#E-zj-def@L1288-L1289 | the event E_{z,j} is the intersection of its ten conditions
EDGE: def:eps-j | source/paper.txt#E-zj-def@L1288-L1288 | scales entering all conditions
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3: scales are eps_0 = 1/3, eps_j = 1/(100 (j+18)!) for j >= 1 (S2-F1, S2-Q2), so eps_{j-1}/eps_j = j+18 >= 19. AUTO-4: condition 6 is weakened for j >= 2 by the factor exp(xi A (log(eps_{j-1}/eps_j))^{3/4}) (S2-F2 repair R-a, S2-Q3); at j = 1 it is unchanged (K). The event must be a measurable subset of distribution space (S2-Q1), because §5 evaluates E_{z,1}(h + xφ) for a perturbed field. Per-condition nodes exist because their measurability (Lemma 4.3) and probability (Prop 4.8, slice E) are proved separately. Standing α: Section 4 never fixes α; α ∈ (ξ − √(4−2ξQ+ξ²), ξ + √(4−2ξQ+ξ²)) gives |α| < 2 < Q (S2-P5).

NODE: def:h-in-out
KIND: definition
TITLE: The fields h^out_{z,j} and h^in_{z,j} on A_{ε_j/3,ε_j}(z)
STATEMENT_SOURCE: source/paper.txt#h-in-out@L1471-L1486
PROOF_SOURCE: -
CONTRACT_ID: S2.h-in-out
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; j ∈ ℕ₀
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: h^out_{z,j} := (h − h_{ε_j}(z) − 𝔥^out_{z,j})|_{A_{ε_j/3,ε_j}(z)} and h^in_{z,j} := (h − h_{ε_j}(z) − 𝔥^in_{z,j})|_{A_{ε_j/3,ε_j}(z)} (4.5); then (h−h_{ε_j}(z))|_{A_{ε_j/3,ε_j}(z)} = h^out_{z,j} + 𝔥^out_{z,j} = h^in_{z,j} + 𝔥^in_{z,j}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:frakh-zj, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:frakh-zj | source/paper.txt#h-in-out@L1478-L1479 | h^out and h^in subtract the harmonic functions 𝔥^out, 𝔥^in
EDGE: def:eps-j | source/paper.txt#h-in-out@L1479-L1479 | annulus A_{ε_j/3,ε_j}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The fields are GFF-like fields (zero-boundary part plus the other-side harmonic function), not GFFs; the metrics D_{h^out}, D_{h^in} are obtained via Weyl scaling with a random continuous function (see def:H-zj).

NODE: def:H-zj
KIND: definition
TITLE: The intermediate-annulus events H^out_{z,j}, H^in_{z,j}
STATEMENT_SOURCE: source/paper.txt#H-def@L1530-L1552
PROOF_SOURCE: -
CONTRACT_ID: S2.H-zj
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; j ∈ ℕ₀; constant A
SOURCE_QUANTIFIERS: z; j; A
SOURCE_CONCLUSION: H^out_{z,j} := {sup_{u,v ∈ A_{ε_j/3,ε_j/2}(z)} D_{h^out_{z,j}}(u,v; A_{ε_j/3,ε_j/2}(z)) ≤ A ε_j^{ξQ}} ∩ {sup_{r ∈ [ε_j/3,ε_j/2]} |(h^out_{z,j})_r(z)| ≤ A}; H^in_{z,j} := {sup_{u,v ∈ A_{ε_j/2,ε_j}(z)} D_{h^in_{z,j}}(u,v; A_{ε_j/2,ε_j}(z)) ≤ A ε_j^{ξQ}} ∩ {sup_{r ∈ [ε_j/2,ε_j]} |(h^in_{z,j})_r(z)| ≤ A} (4.6)
CONSTANT_SCOPE: A depends only on α, γ (Prop 4.8)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:h-in-out, def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:h-in-out | source/paper.txt#H-def@L1530-L1530 | the fields h^out_{z,j}, h^in_{z,j} whose metrics and circle averages are bounded
EDGE: def:eps-j | source/paper.txt#H-def@L1530-L1530 | radii ε_j/3, ε_j/2, ε_j
EDGE: asm:setting | source/paper.txt#H-def@L1530-L1530 | internal metric D_h(·,·;V) transported to h^out by Weyl scaling
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G3: D_{h^out}, D_{h^in} are metrics of non-GFF fields; defined only through Weyl scaling 'a.s. for every continuous f' (random f allowed, S2-§6 last bullet): D_{h^out}(·,·;V) := e^{−ξ(h_{ε_j}(z)+𝔥^out)}-rescaled D_h(·,·;V) with locality D_h(·,·;V) = D_{h|_V}. Circle-average part uses a continuous version. S2-T6: in display (4.49)-(4.51) the 'in' part must use D_{h^in}. A is the same constant as in E_{z,j}.

NODE: def:E-z0
KIND: definition
TITLE: The scale-0 event E_{z,0}
STATEMENT_SOURCE: source/paper.txt#E-z0-def@L1590-L1614
PROOF_SOURCE: -
CONTRACT_ID: S2.E-z0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; constant A
SOURCE_QUANTIFIERS: z; A
SOURCE_CONCLUSION: E_{z,0} is the event: (1) |h_{ε_0}(z)| ≤ A; (7) 𝔥_{z,0} ∈ 𝔉_{z,0} i.e. sup_{B_{ε_0/2}(z)} |𝔥_{z,0}| ≤ A (4.7); (9) sup_{u ∈ A_{ε_0/3,ε_0/2}(z)} |𝔥^out_{z,0}(u)| ≤ A; (10) P[H^in_{z,0} | h|_{∂B_{ε_0}(z)}] ≥ 3/4
CONSTANT_SCOPE: A depends only on α, γ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond7, def:frakh-zj, def:H-zj, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond7 | source/paper.txt#E-z0-def@L1600-L1604 | the family 𝔉_{z,0} was defined in condition 7 of E_{z,1}
EDGE: def:frakh-zj | source/paper.txt#E-z0-def@L1600-L1600 | 𝔥_{z,0}, 𝔥^out_{z,0}
EDGE: def:H-zj | source/paper.txt#E-z0-def@L1610-L1613 | H^in_{z,0} in condition 10
EDGE: def:eps-j | source/paper.txt#E-z0-def@L1595-L1595 | ε_0 = 1/3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Numbering is kept consistent with E_{z,j}. Condition 10 is a conditional probability given the circle trace h|_{∂B_{ε_0}(z)} (S2-G1b/Q1, S2-G2). S2-P6: Prop 4.8 claims P[E_{z,0}] ≳ 1 for every z ∈ D; every use is z ∈ B_{1/3}(0), and the Markov property of the normalised field needs B_{ε_0}(z) ∩ ∂D = ∅ (|z| < 2/3).

NODE: eq:4.8
KIND: display
TITLE: E_{z,0} is measurable w.r.t. h|_{∂B_{ε_0}(z)}
STATEMENT_SOURCE: source/paper.txt#eq-4.8@L1615-L1616
PROOF_SOURCE: -
CONTRACT_ID: S2.eq-4.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ
SOURCE_QUANTIFIERS: z
SOURCE_CONCLUSION: E_{z,0} ∈ σ(h|_{∂B_{ε_0}(z)}) (4.8)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-z0
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-z0 | source/paper.txt#eq-4.8@L1615-L1615 | 'by inspection': the four conditions of E_{z,0} depend on h only through the circle trace on ∂B_{ε_0}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source gives only 'by inspection'. The circle-trace σ-algebra (Fourier-mode traces, S2-G2) is needed; the two-sided σ(h|_K) := ∩_ε σ(h|_{B_ε(K)}) of the paper does not directly give it (S2-P7). Conditions 1, 7, 9 are functions of the trace, 10 is a function of the trace by definition.

NODE: def:E-n
KIND: definition
TITLE: Multi-scale events 𝓔_m^n(z) and 𝓔^n(z)
STATEMENT_SOURCE: source/paper.txt#E-n-def@L1618-L1631
PROOF_SOURCE: -
CONTRACT_ID: S2.E-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; m, n ∈ ℕ with m ≤ n
SOURCE_QUANTIFIERS: z; m ≤ n
SOURCE_CONCLUSION: 𝓔_m^n(z) := ∩_{j=m}^n (E_{z,j} ∩ H^out_{z,j−1} ∩ H^in_{z,j−1}); 𝓔^n(z) := E_{z,0} ∩ 𝓔_1^n(z) (4.9); 𝓔_m^n(z) := whole probability space if m > n (empty intersection); 𝓔^0(z) := E_{z,0}
CONSTANT_SCOPE: constants A, K, L as in E_{z,j}
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj, def:H-zj, def:E-z0
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#E-n-def@L1620-L1620 | factors E_{z,j}
EDGE: def:H-zj | source/paper.txt#E-n-def@L1620-L1620 | factors H^out_{z,j−1}, H^in_{z,j−1}
EDGE: def:E-z0 | source/paper.txt#E-n-def@L1624-L1624 | E_{z,0} is the scale-0 factor of 𝓔^n(z) and 𝓔^0(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Degenerate cases (S2-§8): 𝓔_m^n for m > n is the whole space; 𝓔^0 = E_{z,0}; ε_{−1} is undefined so m = 0 never indexes 𝓔_m^n. The multi-scale event is the intersection of conditions at scales 0..n and H-events at scales 0..n−1.

NODE: eq:4.10
KIND: display
TITLE: Measurability of 𝓔_m^n(z) and 𝓔^n(z)
STATEMENT_SOURCE: source/paper.txt#eq-4.10@L1632-L1636
PROOF_SOURCE: -
CONTRACT_ID: S2.eq-4.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; m, n ∈ ℕ
SOURCE_QUANTIFIERS: z; m; n
SOURCE_CONCLUSION: 𝓔_m^n(z) ∈ σ((h−h_{ε_{m−1}}(z))|_{A_{ε_n,ε_{m−1}}(z)}) for all m, n ∈ ℕ, and 𝓔^n(z) ∈ σ(h|_{A_{ε_n,ε_0}(z)}) for all n ∈ ℕ (4.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, lem:4.6, eq:4.8, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#eq-4.10@L1631-L1631 | each E_{z,j} factor is measurable w.r.t. the annulus field (Lemma 4.3)
EDGE: lem:4.6 | source/paper.txt#eq-4.10@L1631-L1631 | each H-event factor is determined by the annulus field modulo constants (Lemma 4.6)
EDGE: eq:4.8 | source/paper.txt#eq-4.10@L1631-L1631 | the scale-0 factor E_{z,0} ∈ σ(h↾_{∂B_{ε_0}(z)}) for the second statement
EDGE: def:E-n | source/paper.txt#eq-4.10@L1631-L1631 | the intersection structure of 𝓔_m^n and 𝓔^n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited by Lemmas 4.11, 4.12, 4.13 (as 'Lemma 4.3 and (4.10)'). S2-P3: the printed σ-algebras carry an additive offset h_{6ε_j}(z) − h_{ε_{j−1}}(z) that is not independent of E^∘; the correct statements for E^in, E^around are about σ((h−h_{6ε_j}(z))|_{B_{6ε_j}(z)}) (slice E, §6.4); for (4.10) itself 'modulo additive constant' reading of the H-events is used. The factors H^out_{z,j−1}, H^in_{z,j−1} live in A_{ε_{j−1}/3,ε_{j−1}} ⊂ A_{ε_n,ε_{m−1}} for m ≤ j ≤ n.

NODE: lem:4.4
KIND: lemma
TITLE: Radon-Nikodym derivative of (h̊+𝔣)|_U w.r.t. h|_U is determined by h|_{∂U}
STATEMENT_SOURCE: source/paper.txt#lem-4.4@L1458-L1461
PROOF_SOURCE: source/paper.txt#lem-4.4-proof@L1462-L1470
CONTRACT_ID: S2.lem-4.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: U ⊂ 𝔻 a Jordan domain; 𝔣 a deterministic harmonic function on 𝔻; h̊ a zero-boundary GFF on 𝔻; h a whole-plane GFF normalised so that h_1(0) = 0
SOURCE_QUANTIFIERS: U; 𝔣; (h̊, h)
SOURCE_CONCLUSION: the Radon-Nikodym derivative of the law of (h̊+𝔣)|_U w.r.t. the law of h|_U is a.s. determined by h|_{∂U}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4#markov-strip, lem:4.4#rn-strip, lem:4.4#limit-eps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4#markov-strip | source/paper.txt#lem-4.4-proof@L1462-L1465 | first step of the proof: Markov property in U ∖ ∂^εU for both fields
EDGE: lem:4.4#rn-strip | source/paper.txt#lem-4.4-proof@L1465-L1467 | second step: the Radon-Nikodym derivatives on U and on ∂^εU coincide
EDGE: lem:4.4#limit-eps | source/paper.txt#lem-4.4-proof@L1467-L1470 | third step: ε → 0 passes from ∂^εU to ∂U
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F3: false as printed for U = 𝔻 (or when ∂U ∩ ∂𝔻 contains an arc): h̊|_U and h|_U have mutually singular laws. ADOPTED reading: Ū ⊂ 𝔻 and 𝔣 harmonic on a neighbourhood of Ū; all uses (U = B_{1/3}(0) after rescaling) satisfy it. The SOURCE_* fields transcribe the printed statement; the repaired hypothesis is the one Lean must state. S2-G4(iii): existence of the derivative needs mutual absolute continuity of h̊|_U and h|_U (uses Ū ⊂ 𝔻).

NODE: lem:4.4#markov-strip
KIND: step
TITLE: Markov property of h and of h̊+𝔣 on U ∖ ∂^εU
STATEMENT_SOURCE: source/paper.txt#lem-4.4-proof@L1462-L1465
PROOF_SOURCE: source/paper.txt#lem-4.4-proof@L1462-L1465
CONTRACT_ID: S2.step.lem.4.4.markov-strip
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ∂^εU := B_ε(∂U) ∩ U; Ū ⊂ 𝔻 (adopted); 𝔣 harmonic
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: the conditional law of h|_U given h|_{∂^εU} is a zero-boundary GFF on U ∖ ∂^εU plus the harmonic extension of h|_{∂^εU}; the same holds for h̊+𝔣 (𝔣 harmonic)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1 | source/paper.txt#lem-4.4-proof@L1462-L1464 | Markov property of the whole-plane GFF (Lemma A.1, from [GMS19 Lemma 2.2])
EDGE: asm:setting | source/paper.txt#lem-4.4-proof@L1462-L1462 | h is the normalised whole-plane GFF of the setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P7, S2-T11: 'U ∖ ∂^εU' is a closed set while the zero-boundary GFF and Markov property need an open set; use {u ∈ U: dist(u,∂U) > ε}. The strip σ-algebra ∂^εU is one-sided (inside U) whereas the paper's σ(h|_K) is two-sided; the argument needs only the one-sided version (S2-P7, S2-G2).

NODE: lem:4.4#rn-strip
KIND: step
TITLE: Radon-Nikodym derivative on U equals that on the strip ∂^εU
STATEMENT_SOURCE: source/paper.txt#lem-4.4-proof@L1465-L1467
PROOF_SOURCE: source/paper.txt#lem-4.4-proof@L1465-L1467
CONTRACT_ID: S2.step.lem.4.4.rn-strip
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the two fields have the same regular conditional law of the interior given the strip field (previous step)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: dLaw((h̊+𝔣)|_U)/dLaw(h|_U) = dLaw((h̊+𝔣)|_{∂^εU})/dLaw(h|_{∂^εU}), a measurable function of h|_{∂^εU}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4#markov-strip
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4#markov-strip | source/paper.txt#lem-4.4-proof@L1465-L1465 | equal conditional kernels given the strip field
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G4(i): the general lemma (pairs (X,Y), (X',Y') with equal conditional kernels have joint Radon-Nikodym derivative M(X)) is only in a \begin{comment} block of the TeX (tex:L1282-1325); it must be proved (about 80 lines via regular conditional laws or the freezing lemma). Existence of the strip derivative needs Ū ⊂ 𝔻 (S2-F3).

NODE: lem:4.4#limit-eps
KIND: step
TITLE: ε → 0: the Radon-Nikodym derivative is determined by h|_{∂U}
STATEMENT_SOURCE: source/paper.txt#lem-4.4-proof@L1467-L1470
PROOF_SOURCE: source/paper.txt#lem-4.4-proof@L1467-L1470
CONTRACT_ID: S2.step.lem.4.4.limit-eps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: for each ε the derivative is a function of h|_{∂^εU} (previous step)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: the a.s. limit as ε → 0 is measurable w.r.t. ∩_ε σ(h|_{∂^εU}) =: σ(h|_{∂U}), so the derivative is a.s. determined by h|_{∂U}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4#rn-strip
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4#rn-strip | source/paper.txt#lem-4.4-proof@L1467-L1467 | derivative as a function of the strip field for every ε
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G4(ii): the limit uses a reverse filtration (limsup of R_{ε_k}(h|_{∂^{ε_k}U}) is ∩_n σ(h|_{∂^{ε_n}U})-measurable and a.s. equal to the derivative). S2-G2/P7: σ(h|_{∂U}) must be the circle-trace (one-sided) σ-algebra, not the two-sided one.

NODE: lem:4.3
KIND: lemma
TITLE: E_{z,j} is measurable w.r.t. the annulus field (h−h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)}
STATEMENT_SOURCE: source/paper.txt#lem-4.3@L1441-L1445
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L1447-L1456
CONTRACT_ID: S2.lem-4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; j ∈ ℕ; fixed A, K, L
SOURCE_QUANTIFIERS: z; j; A, K, L
SOURCE_CONCLUSION: E_{z,j} ∈ σ((h − h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj, lem:4.3#inspection, lem:4.3#cond7, lem:4.3#circle-in-annulus
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#lem-4.3-proof@L1447-L1447 | the event whose measurability is claimed
EDGE: lem:4.3#inspection | source/paper.txt#lem-4.3-proof@L1447-L1450 | conditions 1-6 and 8-10 are determined by the annulus field 'by inspection' (locality for the D_h conditions)
EDGE: lem:4.3#cond7 | source/paper.txt#lem-4.3-proof@L1450-L1453 | condition 7 is determined by the circle ∂B_{ε_{j−1}/3}(z) via Lemma 4.4
EDGE: lem:4.3#circle-in-annulus | source/paper.txt#lem-4.3-proof@L1453-L1456 | the circle trace is determined by the annulus field
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F1: false as printed for 2 ≤ j ≤ 17 (and the annulus is empty for j = 2,3), because of the printed scales; true for all j ≥ 1 under AUTO-3 (ratios ≥ 19). Also S2-G1(d): for the Lean E_{z,j}(h') on distribution space this is statement-level only. The conditions 1, 2, 4, 6 are functions of the field modulo an additive constant (Weyl, D_h = e^{ξ h_{ε_{j−1}}(z)} D_{h−h_{ε_{j−1}}(z)}), 3 is scale-free, 5 is (h+c,φ)_∇ = (h,φ)_∇ (S2-§6).

NODE: lem:4.3#inspection
KIND: step
TITLE: Conditions 1-6, 8-10 of E_{z,j} are functions of the annulus field
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L1447-L1450
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L1447-L1450
CONTRACT_ID: S2.step.lem.4.3.inspection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all conditions except 7; D_h-conditions via locality of the metric
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: conditions 1, 2, 4, 6 (modulo constants via Weyl scaling), 3 (scale-free path condition), 5 (Dirichlet pairing), 8, 9 (harmonic extension of circle data on ∂B_{ε_j}(z), a.s. determined by the collar) and 10 (Markov kernel evaluated at the boundary trace) are functions of (h−h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond1, def:E-zj#cond2, def:E-zj#cond3, def:E-zj#cond4, def:E-zj#cond5, def:E-zj#cond6, def:E-zj#cond8, def:E-zj#cond9, def:E-zj#cond10, lem:4.3#circle-in-annulus, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond1 | source/paper.txt#lem-4.3-proof@L1447-L1447 | circle averages in the annulus
EDGE: def:E-zj#cond2 | source/paper.txt#lem-4.3-proof@L1447-L1447 | circle averages in the annulus
EDGE: def:E-zj#cond3 | source/paper.txt#lem-4.3-proof@L1447-L1447 | D_h-length of paths in the annulus, by locality
EDGE: def:E-zj#cond4 | source/paper.txt#lem-4.3-proof@L1447-L1447 | D_h-distance between circles, by locality
EDGE: def:E-zj#cond5 | source/paper.txt#lem-4.3-proof@L1447-L1447 | Dirichlet inner product, supported in the annulus
EDGE: def:E-zj#cond6 | source/paper.txt#lem-4.3-proof@L1447-L1447 | internal metric of the annulus, by locality
EDGE: def:E-zj#cond8 | source/paper.txt#lem-4.3-proof@L1447-L1447 | harmonic extension from ∂B_{ε_j}(z)
EDGE: def:E-zj#cond9 | source/paper.txt#lem-4.3-proof@L1447-L1447 | harmonic extensions of circle data
EDGE: def:E-zj#cond10 | source/paper.txt#lem-4.3-proof@L1447-L1447 | conditional probability given the annulus field
EDGE: asm:setting | source/paper.txt#lem-4.3-proof@L1448-L1449 | locality of D_h and Weyl scaling (Definition 1.4); the source cites Axiom III (locality)
EDGE: lem:4.3#circle-in-annulus | source/paper.txt#lem-4.3-proof@L1447-L1450 | conditions 8, 9 are functions of the circle traces on dB_{eps_j}(z) and dB_{eps_{j-1}/3}(z), which are determined by the annulus field only via the trace step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G1(a,b,c): conditions 3 (existence of a path in an open annulus), 7, 10 are not measurable as printed; S2-T10: the source labels the locality citation as Axiom III in the PDF (tex 'item-metric-f' is Weyl scaling, locality is 'item-metric-local'). The source gives only 'by inspection' for conditions 1-6, 8-10.

NODE: lem:4.3#cond7
KIND: step
TITLE: Condition 7 is determined by (h−h_{ε_{j−1}}(z))|_{∂B_{ε_{j−1}/3}(z)}
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L1450-L1453
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L1450-L1453
CONTRACT_ID: S2.step.lem.4.3.cond7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 4.4 applied to the rescaled field h(ε_{j−1}·+z) − h_{ε_{j−1}}(z) =_d h and U = B_{1/3}(0)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: the event of condition 7 is a.s. determined by the circle trace on ∂B_{ε_{j−1}/3}(z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.4, def:E-zj#cond7, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.4 | source/paper.txt#lem-4.3-proof@L1450-L1452 | Radon-Nikodym derivative determined by the boundary field (requires Ū ⊂ 𝔻, true for U = B_{1/3}(0))
EDGE: def:E-zj#cond7 | source/paper.txt#lem-4.3-proof@L1450-L1450 | the event being treated
EDGE: asm:setting | source/paper.txt#lem-4.3-proof@L1450-L1450 | scaling and translation invariance h(ε·+z) − h_ε(z) =_d h (S2-G13)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-G13: needs the scale/translation law h(ε·+z) − h_ε(z) =_d h. S2-G1(a): the sup/inf over the compact family 𝔉(A) reduces to a countable dense subset only with a jointly measurable and 𝔣-continuous version M(𝔣,x).

NODE: lem:4.3#circle-in-annulus
KIND: step
TITLE: Circle traces on dB_{ε_{j−1}/3}(z) and dB_{ε_j}(z) are determined by the annulus field
STATEMENT_SOURCE: source/paper.txt#lem-4.3-proof@L1453-L1456
PROOF_SOURCE: source/paper.txt#lem-4.3-proof@L1453-L1456
CONTRACT_ID: S2.step.lem.4.3.circle-in-annulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the circles lie in the closure of A_{ε_j,ε_{j−1}/3}(z); ε_j < ε_{j−1}/3
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: (h−h_{ε_{j−1}}(z))|_{∂B_{ε_{j−1}/3}(z)} and (h−h_{ε_{j−1}}(z))|_{∂B_{ε_j}(z)} are determined by (h−h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#lem-4.3-proof@L1453-L1453 | the annulus is non-empty and contains a collar of the circle only for the repaired scales (ε_{j−1}/ε_j ≥ 19)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G2: the source states only the outer circle (L1453-L1456, used for condition 7); the inner circle dB_{ε_j}(z) (conditions 8, 9, harmonic extension from dB_{ε_j}(z)) is covered by the "by inspection" sentence and S2 §6 ("circle data in the closure of the annulus, a.s. determined by the collar"). Needs the circle-trace sigma-algebra (Fourier-mode traces) with one-sided determination; the paper's two-sided sigma(h|_K) := ∩_ε sigma(h|_{B_ε(K)}) does not give it directly (S2-P7).

NODE: lem:4.5
KIND: lemma
TITLE: Conditional independence of h^out_{z,j} and h^in_{z,j} from the field outside the annulus
STATEMENT_SOURCE: source/paper.txt#lem-4.5@L1506-L1513
PROOF_SOURCE: source/paper.txt#lem-4.5-proof@L1514-L1520
CONTRACT_ID: S2.lem-4.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; j ∈ ℕ₀
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: h^out_{z,j} is conditionally independent from (h−h_{ε_j}(z))|_{ℂ∖A_{ε_j/3,ε_j}(z)} given (h−h_{ε_j}(z))|_{∂B_{ε_j/3}(z)}; h^in_{z,j} is conditionally independent from the same field given (h−h_{ε_j}(z))|_{∂B_{ε_j}(z)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:h-in-out, lem:4.5#decomp
ROUTES: -
ROUTE_FOR: -
EDGE: def:h-in-out | source/paper.txt#lem-4.5@L1506-L1506 | the fields h^out_{z,j}, h^in_{z,j}
EDGE: lem:4.5#decomp | source/paper.txt#lem-4.5-proof@L1514-L1520 | proof: decomposition into zero-boundary part plus a boundary-determined harmonic function
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited in Lemma 4.11 (conditional probabilities of H^out, H^in) and in condition 10. S2-G2: conditioning on the circle trace needs the circle-trace σ-algebra and the Markov property for any normalisation circle (markov_normAt). S2-P3: statements modulo constants.

NODE: lem:4.5#decomp
KIND: step
TITLE: h^out is zero-boundary part plus 𝔥^in; h^in is zero-boundary part plus 𝔥^out
STATEMENT_SOURCE: source/paper.txt#lem-4.5-proof@L1514-L1520
PROOF_SOURCE: source/paper.txt#lem-4.5-proof@L1514-L1520
CONTRACT_ID: S2.step.lem.4.5.decomp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the zero-boundary part of (h−h_{ε_j}(z))|_{A_{ε_j/3,ε_j}(z)} is independent of the field outside A_{ε_j/3,ε_j}(z)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: h^out_{z,j} = (zero-boundary part) + 𝔥^in_{z,j} with 𝔥^in_{z,j} determined by the circle trace on ∂B_{ε_j/3}(z); h^in_{z,j} = (zero-boundary part) + 𝔥^out_{z,j} with 𝔥^out_{z,j} determined by the trace on ∂B_{ε_j}(z); conditional independence of h^out (resp. h^in) from the outside given the inner (resp. outer) trace follows
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:frakh-zj, def:h-in-out, lem:A.1, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:frakh-zj | source/paper.txt#lem-4.5-proof@L1514-L1514 | definitions of 𝔥^out, 𝔥^in (boundary data)
EDGE: def:h-in-out | source/paper.txt#lem-4.5-proof@L1514-L1514 | decomposition h − h_{ε_j} = h^out + 𝔥^out = h^in + 𝔥^in
EDGE: lem:A.1 | source/paper.txt#lem-4.5-proof@L1514-L1516 | Markov property: the zero-boundary part is independent of the outside field
EDGE: asm:setting | source/paper.txt#lem-4.5-proof@L1514-L1514 | whole-plane GFF h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Independence claim of the §6 threshold. The printed proof (tex L1336, paper.txt L1514) already pairs h^out with 𝔥^in and h^in with 𝔥^out, exactly as in SOURCE_CONCLUSION; no swap is printed.

NODE: lem:4.6
KIND: lemma
TITLE: H^out_{z,j}, H^in_{z,j} are a.s. determined by h|_{A_{ε_j/3,ε_j}(z)} modulo constant
STATEMENT_SOURCE: source/paper.txt#lem-4.6@L1554-L1556
PROOF_SOURCE: source/paper.txt#lem-4.6-proof@L1557-L1572
CONTRACT_ID: S2.lem-4.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ ℂ; j ∈ ℕ₀
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: H^out_{z,j} and H^in_{z,j} are each a.s. determined by h|_{A_{ε_j/3,ε_j}(z)}, viewed modulo additive constant
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:H-zj, lem:4.6#diam-locality
ROUTES: -
ROUTE_FOR: -
EDGE: def:H-zj | source/paper.txt#lem-4.6@L1554-L1554 | the events
EDGE: lem:4.6#diam-locality | source/paper.txt#lem-4.6-proof@L1559-L1572 | the diameter condition is the only non-obvious part
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The circle-average part is 'obvious' in the source (a function of h modulo constants through a continuous version of the circle average). The H^in statement is 'identical' to the H^out one.

NODE: lem:4.6#diam-locality
KIND: step
TITLE: Diameter condition of H^out is determined by the annulus field modulo constants
STATEMENT_SOURCE: source/paper.txt#lem-4.6-proof@L1559-L1572
PROOF_SOURCE: source/paper.txt#lem-4.6-proof@L1559-L1572
CONTRACT_ID: S2.step.lem.4.6.diam-locality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: locality of D_h; h^out_{z,j}|_{A_{ε_j/3,ε_j}(z)} = zero-boundary part + 𝔥^in_{z,j}
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: D_{h^out_{z,j}}(u,v; A_{ε_j/3,ε_j/2}(z)) is a.s. determined by h^out_{z,j}|_{A_{ε_j/3,ε_j}(z)}, which is the sum of the zero-boundary part (determined by h modulo constants) and 𝔥^in_{z,j} (determined by the annulus field, hence by h modulo constants)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5#decomp, def:H-zj, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#decomp | source/paper.txt#lem-4.6-proof@L1565-L1567 | the decomposition of h^out as in the proof of Lemma 4.5
EDGE: def:H-zj | source/paper.txt#lem-4.6-proof@L1559-L1559 | metric D_{h^out} of the event
EDGE: asm:setting | source/paper.txt#lem-4.6-proof@L1561-L1562 | locality of D_h (the source says Axiom III)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G3: D_{h^out} is defined via Weyl scaling with a random continuous function; the measurability needs the internal metric D_h(·,·;V) continuous (ContMetric.continuousOn_internal) so the sup over V reduces to a countable set. S2-T10: axiom label mismatch (locality, not Weyl).

NODE: prop:4.8
KIND: proposition
TITLE: One-scale probability bound for E_{z,j} ∩ H^out_{z,j−1} ∩ H^in_{z,j−1}
STATEMENT_SOURCE: source/paper.txt#prop-4.8@L1638-L1646
PROOF_SOURCE: source/paper.txt#prop-4.8-proof@L3379-L3790
CONTRACT_ID: S2.prop-4.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: α, γ fixed (Section 4 never states a range for α; S2-P5); K ≥ A
SOURCE_QUANTIFIERS: ∃ A, L > 0 depending only on α, γ; ∀ K ≥ A; ∀ z ∈ ℂ; ∀ j ∈ ℕ
SOURCE_CONCLUSION: P[E_{z,j} ∩ H^out_{z,j−1} ∩ H^in_{z,j−1}] ≥ (ε_j/ε_{j−1})^{α²/2 + o_j(1)} (4.11), with the rate of the o_j(1) depending only on A, L, K, α, γ; moreover for each z ∈ 𝔻, P[E_{z,0}] ≳ 1 with the implicit constant depending only on A, L, K, α, γ
CONSTANT_SCOPE: A, L depend only on α, γ; the o_j(1) rate and the implicit constant depend on A, L, K, α, γ; no dependence on z or j
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#proof, asm:setting, def:E-zj, def:H-zj, def:E-z0, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#proof | source/paper.txt#prop-4.8-proof@L3379-L3790 | the proof of Proposition 4.8 is the assembly of Section 6.4 (owned by slice E)
EDGE: asm:setting | source/paper.txt#prop-4.8@L1638-L1638 | the field h and metric D_h in the events
EDGE: def:E-zj | source/paper.txt#prop-4.8@L1639-L1639 | the event E_{z,j}
EDGE: def:H-zj | source/paper.txt#prop-4.8@L1639-L1639 | the events H^out_{z,j−1}, H^in_{z,j−1}
EDGE: def:E-z0 | source/paper.txt#prop-4.8@L1643-L1644 | the scale-0 event in the last sentence
EDGE: def:eps-j | source/paper.txt#prop-4.8@L1639-L1639 | the scales in the exponent
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 and AUTO-4 apply: the statement is read with the repaired scales (ε_j = 1/(100 (j+18)!)) and with condition 6 weakened by exp(ξ A (log(ε_{j−1}/ε_j))^{3/4}). S2-F1: positivity for j ≤ 18 is never proved with the printed scales, yet Lemma 4.9 uses b_ζ > 0 for all j. S2-P1: the proof must be run with A' = A'(Ã, α, γ) and L = L(A') in the order p0 → A → A' → L. S2-P6: restrict the last sentence to z ∈ B_{1/3}(0). S2-P5: add the standing hypothesis |α| < 2 < Q. The statement node is the source statement; its proof is prop:4.8#proof (slice E). Source-locator of PROOF_SOURCE is the §6.4 conclusion range.

NODE: prop:4.8#param-AKL
KIND: step
TITLE: Parameter choice: A, L from Proposition 4.8; K ≥ A free
STATEMENT_SOURCE: source/paper.txt#param-AKL@L1256-L1260
PROOF_SOURCE: source/paper.txt#param-AKL@L1256-L1260
CONTRACT_ID: S2.step.prop.4.8.param-AKL
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A, L as in Proposition 4.8 (depending only on α, γ); K ≥ A
SOURCE_QUANTIFIERS: A, L fixed first; K ≥ A free
SOURCE_CONCLUSION: throughout Sections 4-5, A and L are fixed as in Prop 4.8 and K ≥ A is a free parameter to be chosen later; most implicit constants and the rates of the o(1) are allowed to depend on K
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8 | source/paper.txt#param-AKL@L1647-L1649 | 'we fix A and L as in Proposition 4.8, so that A and L depend only on α, γ'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P8: the source says K is chosen 'in Lemma 5.9 in a manner depending on A'; the actual choice is K = K(R, α, γ) with R = R(s, α, γ) (a Lemma of §5, S3 to confirm the label), so the rates in Lemmas 4.9-4.15 'depending only on K, α, γ' depend on the target radius through K; the Lean statements quantify K ≥ A as a free parameter. S2-P9: K appears only for j = 1 in conditions 2, 5, 6.

NODE: lem:4.11#sigma-eq
KIND: step
TITLE: σ(h|_{ℂ∖B_{ε_m}(z)}) = σ((h−h_{ε_m}(z))|_{ℂ∖B_{ε_m}(z)})
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1722-L1730
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1722-L1730
CONTRACT_ID: S2.step.lem.4.11.sigma-eq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ B_{1/3}(0); B_{ε_m}(z) ∩ ∂𝔻 = ∅; h_1(0) = 0 normalisation
SOURCE_QUANTIFIERS: z ∈ B_{1/3}(0); m ∈ ℕ₀
SOURCE_CONCLUSION: h_{ε_m}(z) is determined by each of h|_{ℂ∖B_{ε_m}(z)} and (h−h_{ε_m}(z))|_{ℂ∖B_{ε_m}(z)} (it equals −1 times the average of the latter over ∂𝔻), hence the two σ-algebras agree (4.16)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.11-proof@L1722-L1726 | normalisation h_1(0) = 0 of the whole-plane field
EDGE: def:eps-j | source/paper.txt#lem-4.11-proof@L1722-L1722 | ε_m ≤ ε_0 = 1/3, so the ball B_{ε_m}(z) misses ∂𝔻 when z ∈ B_{1/3}(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-§6: this is exactly why the lemma is stated for z ∈ B_{1/3}(0). Identification used 'without comment' in the rest of the proof.

NODE: lem:4.11#markov-harmonic
KIND: step
TITLE: Conditional law of the field inside B_{ε_m}(z) given the outside; 𝔥_{z,m} ∈ 𝔉_{z,m} on E_{z,m}
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1731-L1737
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1731-L1737
CONTRACT_ID: S2.step.lem.4.11.markov-harmonic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: condition on h|_{ℂ∖B_{ε_m}(z)}; E_{z,m} occurs
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: the conditional law of (h−h_{ε_m}(z))|_{B_{ε_m}(z)} is a zero-boundary GFF on B_{ε_m}(z) plus the harmonic function 𝔥_{z,m}; by condition 8 of E_{z,m}, 𝔥_{z,m} ∈ 𝔉_{z,m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1, def:E-zj#cond8, def:frakh-zj, lem:4.11#sigma-eq
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1 | source/paper.txt#lem-4.11-proof@L1731-L1733 | Markov property of the GFF
EDGE: def:E-zj#cond8 | source/paper.txt#lem-4.11-proof@L1733-L1735 | E_{z,m} gives 𝔥_{z,m} ∈ 𝔉_{z,m}
EDGE: def:frakh-zj | source/paper.txt#lem-4.11-proof@L1733-L1733 | 𝔥_{z,m} is the harmonic part
EDGE: lem:4.11#sigma-eq | source/paper.txt#lem-4.11-proof@L1731-L1731 | conditioning on either of the two equal σ-algebras
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-G1(a): the 'freezing lemma' P[F(h̊+𝔥, outside) | outside] = (E F(h̊+g, y))|_{g=𝔥, y=outside} must be used (never a general regular conditional probability); needs 𝔥_{z,m} measurable w.r.t. the outside σ-algebra and the joint measurable version of the RN density (S2-§8).

NODE: lem:4.11#rn-bound
KIND: step
TITLE: On E_{z,m+1} the conditional law has Radon-Nikodym derivative in [L^{−1}, L]
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1738-L1741
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1738-L1741
CONTRACT_ID: S2.step.lem.4.11.rn-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_{z,m} ∩ E_{z,m+1} occurs
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: on E_{z,m+1} the Radon-Nikodym derivative of the conditional law of (h−h_{ε_m}(z))|_{B_{ε_m/3}(z)} given h|_{ℂ∖B_{ε_{m−1}}(z)} (as printed) w.r.t. its marginal law is bounded above by L and below by L^{−1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond7, lem:4.11#markov-harmonic
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond7 | source/paper.txt#lem-4.11-proof@L1738-L1740 | condition 7 of E_{z,m+1} applied with 𝔣 = 𝔥_{z,m} ∈ 𝔉_{z,m}
EDGE: lem:4.11#markov-harmonic | source/paper.txt#lem-4.11-proof@L1738-L1738 | the conditional law is zero-boundary GFF plus 𝔥_{z,m} with 𝔥_{z,m} ∈ 𝔉_{z,m}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T4: the printed conditioning σ-algebra h|_{ℂ∖B_{ε_{m−1}}(z)} is wrong; the proof conditions on h|_{ℂ∖B_{ε_m}(z)} (ε_{−1} is undefined for m = 0). S2-P1: cond. 8 at scale m and cond. 7 at scale m+1 must use the same A'. L is the only appearance of the parameter L (Remark 4.2 item 7).

NODE: lem:4.11#cond-comparison
KIND: step
TITLE: (4.17): P[𝓔_{m+2}^n ∩ E_{z,m+1} | outside] 1_{E_{z,m}} ≍ P[𝓔_{m+2}^n ∩ E_{z,m+1}] 1_{E_{z,m}}
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1741-L1746
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1741-L1746
CONTRACT_ID: S2.step.lem.4.11.cond-comparison
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔_{m+2}^n(z) ∩ E_{z,m+1} ∈ σ((h−h_{ε_m}(z))|_{B_{ε_m/3}(z)})
SOURCE_QUANTIFIERS: z ∈ B_{1/3}(0); n ≥ m+1; m ∈ ℕ₀
SOURCE_CONCLUSION: P[𝓔_{m+2}^n(z) ∩ E_{z,m+1} | h|_{ℂ∖B_{ε_m}(z)}] 1_{E_{z,m}} ≍ P[𝓔_{m+2}^n(z) ∩ E_{z,m+1}] 1_{E_{z,m}} with implicit constants depending only on L (4.17)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, eq:4.10, lem:4.11#rn-bound
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#lem-4.11-proof@L1741-L1741 | E_{z,m+1} is measurable w.r.t. the inner field
EDGE: eq:4.10 | source/paper.txt#lem-4.11-proof@L1741-L1741 | 𝓔_{m+2}^n(z) is measurable w.r.t. the field inside B_{ε_m/3}(z) (4.10)
EDGE: lem:4.11#rn-bound | source/paper.txt#lem-4.11-proof@L1743-L1745 | Radon-Nikodym bound turns conditional probability into unconditional, within a factor L^{±1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F1: the measurability claim '𝓔_{m+2}^n ∩ E_{z,m+1} ∈ σ((h−h_{ε_m})|_{B_{ε_m/3}(z)})' fails for m+1 ≤ 17 in the printed scales; true after AUTO-3. S2-G1(a): the pointwise-in-x versions of the Radon-Nikodym density are needed so that inf_𝔣 ∫ ≥ ∫ inf_𝔣 holds without a.s. caveats.

NODE: lem:4.11#upper
KIND: step
TITLE: Upper bound (4.14)
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1746-L1750
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1746-L1750
CONTRACT_ID: S2.step.lem.4.11.upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔_{m+1}^n ⊂ 𝓔_{m+2}^n ∩ E_{z,m+1} ⊂ 𝓔_{m+2}^n
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_{m+1}^n(z) | h|_{ℂ∖B_{ε_m}(z)}] 1_{E_{z,m}} ≼ P[𝓔_{m+2}^n(z)] 1_{E_{z,m}}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.11#cond-comparison, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.11#cond-comparison | source/paper.txt#lem-4.11-proof@L1746-L1747 | (4.17) bounds the conditional probability by the unconditional one up to a constant, then the two inclusions are used
EDGE: def:E-n | source/paper.txt#lem-4.11-proof@L1747-L1749 | the inclusions E_{m+1}^n subset E_{m+2}^n cap E_{z,m+1} subset E_{m+2}^n follow from (4.9)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotonicity step; the implicit constant depends only on L (hence on K, α, γ).

NODE: lem:4.11#H-cond
KIND: step
TITLE: (4.18)-(4.20): conditional probability of H^out_{z,m} and H^in_{z,m} given the field outside A_{ε_m/3,ε_m}(z)
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1751-L1792
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1751-L1792
CONTRACT_ID: S2.step.lem.4.11.H-cond
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_{z,m+1} (for H^out) resp. E_{z,m} (for H^in) occurs; conditional independence of Lemma 4.5
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[H^out_{z,m} | (h−h_{ε_m}(z))|_{ℂ∖A_{ε_m/3,ε_m}(z)}] 1_{E_{z,m+1}} ≥ (3/4) 1_{E_{z,m+1}} (4.18), and on 𝓔_{m+2}^n ∩ E_{z,m+1} ∩ E_{z,m} the same for H^out (4.19) and H^in (4.20), with ≥ 3/4
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond10, def:H-zj, lem:4.5, eq:4.10, lem:4.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond10 | source/paper.txt#lem-4.11-proof@L1755-L1760 | condition 10 of E_{z,m+1} (for H^out_{z,m}) and of E_{z,m} (for H^in_{z,m}) gives ≥ 3/4 given the inner/outer annulus field
EDGE: lem:4.5 | source/paper.txt#lem-4.11-proof@L1755-L1757 | conditional independence of h^out (resp. h^in) from the outside given the circle trace
EDGE: eq:4.10 | source/paper.txt#lem-4.11-proof@L1769-L1771 | 𝓔_{m+2}^n ∩ E_{z,m+1} ∩ E_{z,m} ∈ σ((h−h_{ε_m}(z))↾_{ℂ∖A_{ε_m/3,ε_m}(z)})
EDGE: lem:4.3 | source/paper.txt#lem-4.11-proof@L1769-L1769 | measurability of E_{z,m+1}, E_{z,m}
EDGE: def:H-zj | source/paper.txt#lem-4.11-proof@L1755-L1757 | H^out_{z,m}, H^in_{z,m} of (4.6) are functions of h^out_{z,m}, h^in_{z,m}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G12: converting 'given the circle data' into 'given the annulus field 𝒢' needs Lemma 4.5 and the circle-trace σ-algebra (S2-G2). S2-T6: the 'in' control at scale m comes from E_{z,m}, the 'out' from E_{z,m+1}.

NODE: lem:4.11#H-union
KIND: step
TITLE: (4.21): union bound gives conditional probability ≥ 1/4 for H^out_{z,m} ∩ H^in_{z,m}
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1793-L1797
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1793-L1797
CONTRACT_ID: S2.step.lem.4.11.H-union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: each of H^out_{z,m}, H^in_{z,m} has conditional probability ≥ 3/4 on the same event
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[H^out_{z,m} ∩ H^in_{z,m} | (h−h_{ε_m}(z))|_{ℂ∖A_{ε_m/3,ε_m}(z)}] 1_{𝓔_{m+2}^n ∩ E_{z,m+1} ∩ E_{z,m}} ≥ (1/4) 1_{...}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.11#H-cond
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.11#H-cond | source/paper.txt#lem-4.11-proof@L1793-L1793 | (4.19) and (4.20): 1 − 1/4 − 1/4 = 1/2 ≥ 1/4 by a union bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-G12: the union bound actually gives 1/2 (printed 1/4); harmless. No independence is needed.

NODE: lem:4.11#lower
KIND: step
TITLE: Lower bound (4.15) via (4.22)-(4.23)
STATEMENT_SOURCE: source/paper.txt#lem-4.11-proof@L1798-L1816
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1798-L1816
CONTRACT_ID: S2.step.lem.4.11.lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔_{m+1}^n = 𝓔_{m+2}^n ∩ E_{z,m+1} ∩ H^out_{z,m} ∩ H^in_{z,m}; tower property
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_{m+1}^n(z) | h|_{ℂ∖B_{ε_{m−1}}(z)}] 1_{E_{z,m}} ≽ P[𝓔_{m+1}^n(z)] 1_{E_{z,m}} (as printed; see NOTE)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.11#H-union, lem:4.11#cond-comparison, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.11#H-union | source/paper.txt#lem-4.11-proof@L1798-L1805 | conditional probability of H^out ∩ H^in ≥ 1/4, then take conditional expectation given h↾_{ℂ∖B_{ε_m}(z)} (4.22)
EDGE: lem:4.11#cond-comparison | source/paper.txt#lem-4.11-proof@L1808-L1814 | combine with (4.17) to compare with the unconditional probability (4.23)
EDGE: def:E-n | source/paper.txt#lem-4.11-proof@L1798-L1798 | 𝓔_{m+1}^n = 𝓔_{m+2}^n ∩ E_{z,m+1} ∩ H^out_{z,m} ∩ H^in_{z,m}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T4: the printed conditioning σ-algebra in (4.15) (and in the proof sentence) is h|_{ℂ∖B_{ε_{m−1}}(z)}; the correct one is h|_{ℂ∖B_{ε_m}(z)} (1_{E_{z,m}} is not even measurable w.r.t. the printed one). In the proof 'on E_{z,m+1}' should read 'on E_{z,m} ∩ E_{z,m+1}'. Slice D uses this lemma with m = 1 (lem-Elower-prob).

NODE: lem:4.11
KIND: lemma
TITLE: Approximate independence across scales (conditional bounds for 𝓔_{m+1}^n)
STATEMENT_SOURCE: source/paper.txt#lem-4.11@L1705-L1721
PROOF_SOURCE: source/paper.txt#lem-4.11-proof@L1722-L1816
CONTRACT_ID: S2.lem-4.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, m ∈ ℕ₀ with n ≥ m+1; z ∈ B_{1/3}(0)
SOURCE_QUANTIFIERS: n; m; z
SOURCE_CONCLUSION: P[𝓔_{m+1}^n(z) | h|_{ℂ∖B_{ε_m}(z)}] 1_{E_{z,m}} ≼ P[𝓔_{m+2}^n(z)] 1_{E_{z,m}} (4.14) and P[𝓔_{m+1}^n(z) | h|_{ℂ∖B_{ε_{m−1}}(z)}] 1_{E_{z,m}} ≽ P[𝓔_{m+1}^n(z)] 1_{E_{z,m}} (4.15), implicit constants depending only on K, α, γ
CONSTANT_SCOPE: implicit constants depend only on K, α, γ (through A, L); not on n, m, z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, prop:4.8#param-AKL, lem:4.11#upper, lem:4.11#lower, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.11@L1705-L1705 | the setting: field and metric
EDGE: prop:4.8#param-AKL | source/paper.txt#lem-4.11@L1705-L1705 | A, L fixed as in Proposition 4.8, K ≥ A free
EDGE: lem:4.11#upper | source/paper.txt#lem-4.11-proof@L1746-L1750 | (4.14)
EDGE: lem:4.11#lower | source/paper.txt#lem-4.11-proof@L1798-L1816 | (4.15)
EDGE: def:E-n | source/paper.txt#lem-4.11@L1705-L1705 | the events 𝓔_m^n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T4: (4.15) as printed conditions on h|_{ℂ∖B_{ε_{m−1}}(z)}; correct is B_{ε_m}(z). Stated for z ∈ B_{1/3}(0) so that B_{ε_m}(z) ∩ ∂𝔻 = ∅. Constants uniformly depend on L = L(A', p) of Lemma 6.4 (slice E) via cond. 7 (S2-G11).

NODE: lem:4.12#inclusions
KIND: step
TITLE: 𝓔^n = 𝓔_{m+1}^n ∩ 𝓔^m, 𝓔^m ⊂ E_{z,m} and 𝓔^m ∈ σ(h|_{ℂ∖B_{ε_m}(z)})
STATEMENT_SOURCE: source/paper.txt#lem-4.12-proof@L1830-L1840
PROOF_SOURCE: source/paper.txt#lem-4.12-proof@L1830-L1840
CONTRACT_ID: S2.step.lem.4.12.inclusions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ B_{1/3}(0); n ≥ m+1
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: 𝓔^n(z) = 𝓔_{m+1}^n(z) ∩ 𝓔^m(z); 𝓔^m(z) ⊂ E_{z,m}; 𝓔^m(z) ∈ σ(h|_{ℂ∖B_{ε_m}(z)}) by (4.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-n, eq:4.10
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-n | source/paper.txt#lem-4.12-proof@L1830-L1830 | the decomposition of the intersection
EDGE: eq:4.10 | source/paper.txt#lem-4.12-proof@L1831-L1833 | measurability of 𝓔^m(z) w.r.t. the field outside B_{ε_m}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definitional / measurability step. S2-§6: 1_{E_{z,m}} ∈ σ(h|_{ℂ∖B_{ε_m}}), not σ(h|_{ℂ∖B_{ε_{m−1}}}).

NODE: lem:4.12#ratio
KIND: step
TITLE: (4.26): P[𝓔^n]/P[𝓔^m] = P[𝓔_{m+1}^n | 𝓔^m] and Lemma 4.11 applied
STATEMENT_SOURCE: source/paper.txt#lem-4.12-proof@L1834-L1846
PROOF_SOURCE: source/paper.txt#lem-4.12-proof@L1834-L1846
CONTRACT_ID: S2.step.lem.4.12.ratio
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ≥ m+1; z ∈ B_{1/3}(0); (4.26) read as a conditional probability
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔^n(z)]/P[𝓔^m(z)] = P[𝓔_{m+1}^n(z) | 𝓔^m(z)] (4.26), which is ≼ P[𝓔_{m+2}^n(z)] and ≽ P[𝓔_{m+1}^n(z)] by Lemma 4.11
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.12#inclusions, lem:4.11
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.12#inclusions | source/paper.txt#lem-4.12-proof@L1834-L1834 | 𝓔^m ⊂ E_{z,m} and measurability allow conditioning on 𝓔^m inside the outside σ-algebra
EDGE: lem:4.11 | source/paper.txt#lem-4.12-proof@L1845-L1845 | 'the lemma follows immediately from Lemma 4.11': average (4.14), (4.15) over 𝓔^m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G7/G11: the source writes (4.26) as P[E_{m+1}^n | E^m] without noting that it needs P[E^m(z)] > 0 (not a hypothesis of Lemma 4.12). Positivity follows from the repaired Prop 4.8 iterated through (4.25) (all scales under AUTO-3) but the source does not argue it. Lemma 4.11's lower bound uses the larger sigma-algebra B_{ε_{m−1}}; the version with B_{ε_m} (S2-T4) suffices since E^m ∈ sigma(h|_{C∖B_{ε_m}}).

NODE: lem:4.12
KIND: lemma
TITLE: Splitting of P[𝓔^n(z)] at scale m
STATEMENT_SOURCE: source/paper.txt#lem-4.12@L1817-L1829
PROOF_SOURCE: source/paper.txt#lem-4.12-proof@L1830-L1846
CONTRACT_ID: S2.lem-4.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n, m ∈ ℕ₀ with n ≥ m+1; z ∈ B_{1/3}(0)
SOURCE_QUANTIFIERS: n; m; z
SOURCE_CONCLUSION: P[𝓔^n(z)] ≼ P[𝓔_{m+2}^n(z)] P[𝓔^m(z)] (4.24) and P[𝓔^n(z)] ≽ P[𝓔_{m+1}^n(z)] P[𝓔^m(z)] (4.25), constants depending only on K, α, γ
CONSTANT_SCOPE: implicit constants depend only on K, α, γ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:4.12#ratio, prop:4.8#param-AKL
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.12@L1817-L1817 | setting
EDGE: lem:4.12#ratio | source/paper.txt#lem-4.12-proof@L1830-L1846 | the proof
EDGE: prop:4.8#param-AKL | source/paper.txt#lem-4.12@L1817-L1817 | constants depend on K, α, γ through A, L
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used by Lemma 4.9 (lower bound, applied n+1 times), Lemma 4.10 and by slice D (§5.2, lem-multiscale-split).

NODE: lem:4.9#cond1-prob
KIND: step
TITLE: Gaussian tail: P[condition 1 of E_{z,j}] ≤ (ε_j/ε_{j−1})^{α²/2 + o_j(1)}
STATEMENT_SOURCE: source/paper.txt#lem-4.9-proof@L1847-L1850
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1847-L1850
CONTRACT_ID: S2.step.lem.4.9.cond1-prob
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t ↦ h_{e^{−t}}(z) − h_1(z) is a standard linear Brownian motion; condition 1 is |B_t − αt| ≤ A t^{3/4} with t = log(ε_{j−1}/ε_j)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[|h_{ε_j}(z) − h_{ε_{j−1}}(z) − α log(ε_{j−1}/ε_j)| ≤ A [log(ε_{j−1}/ε_j)]^{3/4}] ≤ (ε_j/ε_{j−1})^{α²/2 + o_j(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg, ext:standard-gaussian-tail, def:E-zj#cond1, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg | source/paper.txt#lem-4.9-proof@L1847-L1847 | the circle-average process of z is a Brownian motion in t = −log ε
EDGE: ext:standard-gaussian-tail | source/paper.txt#lem-4.9-proof@L1848-L1848 | the Gaussian tail bound applied to the increment of variance log(ε_{j−1}/ε_j)
EDGE: def:E-zj#cond1 | source/paper.txt#lem-4.9-proof@L1848-L1848 | the event bounded
EDGE: def:eps-j | source/paper.txt#lem-4.9-proof@L1848-L1848 | log(ε_{j−1}/ε_j) = log(j+18) under AUTO-3, so the o_j(1) is explicit
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Per-scale estimate behind the exponent α²/2: exp(−(αt)²/(2t)) = (ε_j/ε_{j−1})^{α²/2}, with the window ±A t^{3/4} contributing e^{O(t^{3/4})} = (ε_j/ε_{j−1})^{o_j(1)}.

NODE: lem:4.9#cond1-indep
KIND: step
TITLE: Independence of the condition-1 events across j
STATEMENT_SOURCE: source/paper.txt#lem-4.9-proof@L1850-L1852
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1850-L1852
CONTRACT_ID: S2.step.lem.4.9.cond1-indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z fixed; Brownian increments over disjoint intervals [−log ε_{j−1}, −log ε_j] are independent
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: the events of condition 1 for different j ∈ ℕ (z fixed) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg, def:E-zj#cond1
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg | source/paper.txt#lem-4.9-proof@L1850-L1850 | independent increments of the Brownian motion t ↦ h_{e^{−t}}(z)
EDGE: def:E-zj#cond1 | source/paper.txt#lem-4.9-proof@L1850-L1850 | the events
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Independence claim (§6 threshold); S2-§8: use the circle-average process continuous version and CircleAvg.isPreBrownianReal_circleAvg-type facts.

NODE: lem:4.9#upper
KIND: step
TITLE: Upper bound P[𝓔^n(z)] ≤ ε_n^{α²/2 + o_n(1)}
STATEMENT_SOURCE: source/paper.txt#lem-4.9-proof@L1847-L1854
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1847-L1854
CONTRACT_ID: S2.step.lem.4.9.upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) ⊂ ∩_{j=1}^n {condition 1 at scale j}
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔^n(z)] ≤ ∏_{j=1}^n (ε_j/ε_{j−1})^{α²/2 + o_j(1)} = ε_n^{α²/2 + o_n(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.9#cond1-prob, lem:4.9#cond1-indep, def:E-n, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.9#cond1-prob | source/paper.txt#lem-4.9-proof@L1848-L1848 | each factor
EDGE: lem:4.9#cond1-indep | source/paper.txt#lem-4.9-proof@L1850-L1850 | the product of probabilities of the independent conditions
EDGE: def:E-n | source/paper.txt#lem-4.9-proof@L1852-L1852 | 𝓔^n(z) is contained in the intersection of the condition-1 events
EDGE: def:eps-j | source/paper.txt#lem-4.9-proof@L1853-L1853 | telescoping ∏ ε_j/ε_{j−1} = ε_n/ε_0 and Σ_{j≤n} T_j^{3/4} = o(log(1/ε_n)) for T_j = log(j+18)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-§6: the o_n(1) is correct but extremely slow (Σ T^{3/4}/log(1/ε_n) ≈ 0.55 at n = 10^5). 'ε_n^{o_n(1)}' needs log(1/ε_n) ≍ n log n (fails for ε_n = e^{−n}).

NODE: lem:4.9#iterate-split
KIND: step
TITLE: (4.27): iterate Lemma 4.12 n+1 times
STATEMENT_SOURCE: source/paper.txt#lem-4.9-proof@L1855-L1866
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1855-L1866
CONTRACT_ID: S2.step.lem.4.9.iterate-split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔_j^j(z) = E_{z,j} ∩ H^out_{z,j−1} ∩ H^in_{z,j−1} for j ∈ ℕ; 𝓔^0(z) = E_{z,0}
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔^n(z)] ≥ c^{n+1} ∏_{j=1}^n P[E_{z,j} ∩ H^out_{z,j−1} ∩ H^in_{z,j−1}] × P[E_{z,0}] with c = c(α, γ) > 0 (4.27)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.12, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.12 | source/paper.txt#lem-4.9-proof@L1855-L1857 | (4.25) applied n+1 times (m = 0, 1, ..., n−1)
EDGE: def:E-n | source/paper.txt#lem-4.9-proof@L1856-L1856 | 𝓔_j^j = E_{z,j} ∩ H^out ∩ H^in and 𝓔^0 = E_{z,0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-F1/G7: the induction starts at m = 0 and uses positivity at every scale j ≥ 1; the printed scales break this for j ≤ 18 (needs AUTO-3).

NODE: lem:4.9#zeta-bound
KIND: step
TITLE: Prop 4.8 with ζ: b_ζ > 0 such that P[E_{z,j} ∩ H ∩ H] ≥ b_ζ (ε_j/ε_{j−1})^{α²/2+ζ} for all j and P[E_{z,0}] ≥ b_ζ
STATEMENT_SOURCE: source/paper.txt#lem-4.9-proof@L1866-L1870
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1866-L1870
CONTRACT_ID: S2.step.lem.4.9.zeta-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ζ > 0; the o_j(1) of Prop 4.8 is < ζ for j ≥ j_ζ
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: for each ζ > 0 there is b_ζ > 0 (depending only on A, L, K, α, γ) such that for every z ∈ ℂ, j ∈ ℕ: P[E_{z,j} ∩ H^out_{z,j−1} ∩ H^in_{z,j−1}] ≥ b_ζ (ε_j/ε_{j−1})^{α²/2+ζ}, and P[E_{z,0}] ≥ b_ζ
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8 | source/paper.txt#lem-4.9-proof@L1866-L1868 | the asymptotic bound gives the lower bound for j ≥ j_ζ; positivity for the finitely many j < j_ζ is also needed
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G7, S2-F1: the 'b_ζ > 0 for all j' step requires explicit finite positive lower bounds for the finitely many j < j_ζ; Prop 4.8's o_j(1) clause says nothing about finitely many j, and with the printed scales positivity for j ≤ 18 is never proved. Needs AUTO-3 and the repaired Prop 4.8 holding for all j ≥ 1.

NODE: lem:4.9#lower-zeta
KIND: step
TITLE: Lower bound with ζ: P[𝓔^n(z)] ≥ ε_n^{α²/2 + ζ + o_n(1)}
STATEMENT_SOURCE: source/paper.txt#lem-4.9-proof@L1870-L1877
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1870-L1877
CONTRACT_ID: S2.step.lem.4.9.lower-zeta
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (4.27) and the ζ-bound; ∏_{j=1}^n (ε_j/ε_{j−1})^{α²/2+ζ} = ε_0^{−α²/2−ζ} ε_n^{α²/2+ζ}
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔^n(z)] ≥ (c b_ζ)^{n+1} ε_0^{−α²/2−ζ} ε_n^{α²/2+ζ} ≥ ε_n^{α²/2 + ζ + o_n(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.9#iterate-split, lem:4.9#zeta-bound, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.9#iterate-split | source/paper.txt#lem-4.9-proof@L1866-L1866 | (4.27)
EDGE: lem:4.9#zeta-bound | source/paper.txt#lem-4.9-proof@L1867-L1867 | the bound on each factor
EDGE: def:eps-j | source/paper.txt#lem-4.9-proof@L1873-L1875 | (c b_ζ)^{n+1} = ε_n^{o_n(1)} because log(1/ε_n) ≍ n log n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses the factorial growth of the scales: c^n = ε_n^{o_n(1)}.

NODE: lem:4.9#zeta-limit
KIND: step
TITLE: Send ζ → 0 (diagonal choice)
STATEMENT_SOURCE: source/paper.txt#lem-4.9-proof@L1876-L1877
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1876-L1877
CONTRACT_ID: S2.step.lem.4.9.zeta-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the lower bound holds for every ζ > 0
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔^n(z)] ≥ ε_n^{α²/2 + o_n(1)} with the rate of the o_n(1) depending only on K, α, γ
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.9#lower-zeta
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.9#lower-zeta | source/paper.txt#lem-4.9-proof@L1876-L1876 | the ζ-parametrised lower bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit ζ → 0 (§6 threshold). S2-G7: requires a diagonal choice ζ_n ↓ 0 and the statement that the o_n(1) rate depends only on K, α, γ (it depends on A, L, K, α, γ through b_ζ).

NODE: lem:4.9
KIND: lemma
TITLE: One-point estimate for 𝓔^n(z)
STATEMENT_SOURCE: source/paper.txt#lem-4.9@L1668-L1675
PROOF_SOURCE: source/paper.txt#lem-4.9-proof@L1847-L1877
CONTRACT_ID: S2.lem-4.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ B_{1/3}(0); n ∈ ℕ
SOURCE_QUANTIFIERS: z; n
SOURCE_CONCLUSION: P[𝓔^n(z)] = ε_n^{α²/2 + o_n(1)} (4.12), the rate of convergence of the o_n(1) depending only on K, α, γ
CONSTANT_SCOPE: rate depends only on K, α, γ; uniform in z ∈ B_{1/3}(0) and n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, prop:4.8#param-AKL, lem:4.9#upper, lem:4.9#zeta-limit
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.9@L1668-L1668 | setting
EDGE: prop:4.8#param-AKL | source/paper.txt#lem-4.9@L1668-L1668 | A, L, K
EDGE: lem:4.9#upper | source/paper.txt#lem-4.9-proof@L1847-L1854 | upper bound
EDGE: lem:4.9#zeta-limit | source/paper.txt#lem-4.9-proof@L1876-L1876 | lower bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 matters: the exponent identity needs log(1/ε_n) ≍ n log n. S2-P8: K is a free parameter K ≥ A (not tied to A).

NODE: lem:4.13#geometry
KIND: step
TITLE: Ball geometry for |z−w| ∈ [ε_{m+1}, ε_m]
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L1890-L1898
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L1890-L1898
CONTRACT_ID: S2.step.lem.4.13.geometry
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w ∈ B_{1/3}(0); |z−w| ∈ [ε_{m+1}, ε_m]
SOURCE_QUANTIFIERS: m ∈ ℕ
SOURCE_CONCLUSION: B_{ε_{m+2}}(z) ∩ B_{ε_{m+2}}(w) = ∅ and B_{ε_{m+2}}(z) ∪ B_{ε_{m+2}}(w) ⊂ B_{ε_{m−1}}(z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#lem-4.13-proof@L1892-L1894 | ε_{m+1} = (m+2) ε_{m+2} (printed scales; ratio ≥ 19 after AUTO-3) gives disjointness; ε_m + ε_{m+2} < ε_{m−1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-§6: for m = 1 use ε_1 + ε_3 < ε_0; verified in the audit. Normalisation circle ∂𝔻 is disjoint from both balls since z, w ∈ B_{1/3}(0).

NODE: lem:4.13#msrble
KIND: step
TITLE: (4.29): measurability statements
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L1893-L1900
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L1893-L1900
CONTRACT_ID: S2.step.lem.4.13.msrble
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w ∈ B_{1/3}(0); m ∈ ℕ with |z−w| ∈ [ε_{m+1}, ε_m]; n ≥ m+5 (so that all five events are non-degenerate)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: E_3^{m−1}(z), E_3^{m−1}(w), E_{z,m+3}, E_{w,m+3} ∈ σ(h|_{ℂ∖(B_{ε_{m+3}}(z)∪B_{ε_{m+3}}(w))}), E_{m+4}^n(z) ∈ σ(h|_{B_{ε_{m+3}}(z)}) and E_{m+4}^n(w) ∈ σ(h|_{B_{ε_{m+3}}(w)}) (4.29)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, eq:4.10, lem:4.13#geometry
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#lem-4.13-proof@L1893-L1895 | measurability of E_{z,j}
EDGE: eq:4.10 | source/paper.txt#lem-4.13-proof@L1893-L1893 | measurability of 𝓔_m^n
EDGE: lem:4.13#geometry | source/paper.txt#lem-4.13-proof@L1893-L1898 | the balls B_{ε_{m+2}} are disjoint and inside B_{ε_{m−1}}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-F1/T6: valid for the repaired scales; ℰ_3^{m−1}(w) lives in A_{ε_{m−1},ε_2}(w) ∌ z (S2-§6). Case m ≤ 3: 𝓔_3^{m−1} is the whole space.

NODE: lem:4.13#cond-indep
KIND: step
TITLE: (4.30)-(4.31): conditional independence given the field outside the two small balls
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L1901-L1920
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L1901-L1920
CONTRACT_ID: S2.step.lem.4.13.cond-indep
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: restrictions of h to the disjoint balls B_{ε_{m+3}}(z), B_{ε_{m+3}}(w) are conditionally independent given h outside both
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_{m+4}^n(z) ∩ 𝓔_{m+4}^n(w) | outside] = P[𝓔_{m+4}^n(z) | outside] P[𝓔_{m+4}^n(w) | outside] (4.30), and P[𝓔_{m+4}^n(z) | h|_{ℂ∖(B(z)∪B(w))}] = P[𝓔_{m+4}^n(z) | h|_{ℂ∖B_{ε_{m+3}}(z)}] (4.31)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1, lem:4.13#msrble
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1 | source/paper.txt#lem-4.13-proof@L1901-L1903 | Markov property of the GFF in the union of two disjoint balls
EDGE: lem:4.13#msrble | source/paper.txt#lem-4.13-proof@L1901-L1901 | the events are measurable w.r.t. the interior fields (4.29)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G8(ii): the zero-boundary GFF on a disconnected domain is the independent pair of zero-boundary GFFs; this is not stated in the base. Independence claim (§6 threshold). The printed text writes ∩ instead of ∪ in one σ-algebra before (4.31); the union is meant.

NODE: lem:4.13#apply-4.11
KIND: step
TITLE: (4.32): Lemma 4.11 applied at scale m+3
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L1961-L1969
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L1961-L1969
CONTRACT_ID: S2.step.lem.4.13.apply-4.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_{z,m+3} occurs; Lemma 4.11 with m replaced by m+3
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_{m+4}^n(z) | h|_{ℂ∖(B_{ε_{m+3}}(z)∪B_{ε_{m+3}}(w))}] 1_{E_{z,m+3}} ≼ P[𝓔_{m+5}^n(z)] 1_{E_{z,m+3}} (4.32), the constant depending only on α, γ
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.11, lem:4.13#cond-indep
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.11 | source/paper.txt#lem-4.13-proof@L1961-L1962 | (4.14) with 'm' = m+3
EDGE: lem:4.13#cond-indep | source/paper.txt#lem-4.13-proof@L1961-L1961 | reduction to conditioning on h↾_{ℂ∖B_{ε_{m+3}}(z)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T6: the source writes 'applied with m+1 in place of m'; the events E_{z,m+3}, 𝓔_{m+4}^n, 𝓔_{m+5}^n show it must be m+3.

NODE: lem:4.13#combine
KIND: step
TITLE: (4.33)-(4.34): multiply, take expectations, and use 𝓔_{m+3}^n ⊂ 𝓔_{m+4}^n ∩ E_{z,m+3}
STATEMENT_SOURCE: source/paper.txt#lem-4.13-proof@L1970-L1996
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L1970-L1996
CONTRACT_ID: S2.step.lem.4.13.combine
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the first measurability statement of (4.29) allows taking unconditional expectations
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_{m+3}^n(z) ∩ 𝓔_{m+3}^n(w) | 𝓔_3^{m−1}(z) ∩ 𝓔_3^{m−1}(w)] ≼ P[𝓔_{m+5}^n(z)] P[𝓔_{m+5}^n(w)] (4.28)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13#cond-indep, lem:4.13#apply-4.11, lem:4.13#msrble, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13#cond-indep | source/paper.txt#lem-4.13-proof@L1970-L1975 | (4.30) factorises the conditional probability
EDGE: lem:4.13#apply-4.11 | source/paper.txt#lem-4.13-proof@L1970-L1975 | (4.32) for z and for w, inserted into (4.30) to get (4.33)
EDGE: lem:4.13#msrble | source/paper.txt#lem-4.13-proof@L1983-L1985 | the indicator of 𝓔_3^{m−1}(z) ∩ 𝓔_3^{m−1}(w) ∩ E_{z,m+3} ∩ E_{w,m+3} is σ(h↾_{outside})-measurable, so expectations can be taken
EDGE: def:E-n | source/paper.txt#lem-4.13-proof@L1994-L1996 | E_{m+3}^n(z) subset E_{m+4}^n(z) cap E_{z,m+3} by (4.9), giving (4.28) from (4.34)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G8(i): the conditioning event 𝓔_3^{m−1}(z) ∩ 𝓔_3^{m−1}(w) has no shown positive probability; state (4.28) as a joint inequality P[A ∩ B ∩ C] ≤ c P[A'] P[B'] P[C]. S2-G8(iii): the tower property suffices; the equality printed at tex:L1648 is not needed. The case n < m+5 is trivial since the right side is 1.

NODE: lem:4.13
KIND: lemma
TITLE: Approximate independence of the two-point events
STATEMENT_SOURCE: source/paper.txt#lem-4.13@L1879-L1889
PROOF_SOURCE: source/paper.txt#lem-4.13-proof@L1890-L1996
CONTRACT_ID: S2.lem-4.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w ∈ B_{1/3}(0); m ∈ ℕ with |z−w| ∈ [ε_{m+1}, ε_m]; n ≥ m
SOURCE_QUANTIFIERS: z; w; m; n
SOURCE_CONCLUSION: P[𝓔_{m+3}^n(z) ∩ 𝓔_{m+3}^n(w) | 𝓔_3^{m−1}(z) ∩ 𝓔_3^{m−1}(w)] ≼ P[𝓔_{m+5}^n(z)] P[𝓔_{m+5}^n(w)] (4.28), the implicit constant depending only on K, α, γ
CONSTANT_SCOPE: implicit constant depends only on K, α, γ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, prop:4.8#param-AKL, lem:4.13#combine
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.13@L1879-L1879 | setting
EDGE: prop:4.8#param-AKL | source/paper.txt#lem-4.13@L1879-L1879 | constants A, L, K
EDGE: lem:4.13#combine | source/paper.txt#lem-4.13-proof@L1970-L1996 | the argument of the proof
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P4: the lemma is stated only for |z−w| ≤ ε_1 (m ∈ ℕ). The proof works verbatim with m = 1 for |z−w| ≥ ε_2, but under AUTO-8 no slice-D node consumes the separated case (see lem:4.10). Figure 4 (L1941) is an illustration. The geometry step is reached through lem:4.13#combine.

NODE: lem:4.10#inclusion
KIND: step
TITLE: First inequality of (4.13): 𝓔^n(z) ∩ 𝓔^n(w) ⊂ 𝓔_{m+3}^n(z) ∩ 𝓔_3^{m−1}(z) ∩ 𝓔_{m+3}^n(w) ∩ 𝓔_3^{m−1}(w)
STATEMENT_SOURCE: source/paper.txt#lem-4.10@L1676-L1690
PROOF_SOURCE: source/paper.txt#lem-4.10@L1676-L1690
CONTRACT_ID: S2.step.lem.4.10.inclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) = E_{z,0} ∩ 𝓔_1^n(z) ⊂ 𝓔_{m+3}^n(z) ∩ 𝓔_3^{m−1}(z)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔^n(z) ∩ 𝓔^n(w)] ≤ P[𝓔_{m+3}^n(z) ∩ 𝓔_3^{m−1}(z) ∩ 𝓔_{m+3}^n(w) ∩ 𝓔_3^{m−1}(w)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-n | source/paper.txt#lem-4.10@L1680-L1686 | dropping factors of the intersection (monotonicity)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotonicity (§6 threshold); the source never uses this inequality, only the second (L1696).

NODE: lem:4.10#small-n
KIND: step
TITLE: Degenerate case n < m+5: follows from the one-point estimate
STATEMENT_SOURCE: source/paper.txt#lem-4.10-proof@L1997-L1999
PROOF_SOURCE: source/paper.txt#lem-4.10-proof@L1997-L1999
CONTRACT_ID: S2.step.lem.4.10.small-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n < m+5; multiplicative error ε_m^{o_m(1)} allowed
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: (4.13) in the case n < m+5
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.9, lem:4.12, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.9 | source/paper.txt#lem-4.10-proof@L1997-L1999 | one-point estimate for E^n(z), E^n(w), the only input the source names
EDGE: lem:4.12 | source/paper.txt#lem-4.10-proof@L1997-L1999 | not named in the source: bounding the middle term of (4.13) when n < m+5 still needs P[E_3^{m-1}] <~ P[E^{m-1}]/P[E^2] as in (4.36)
EDGE: def:eps-j | source/paper.txt#lem-4.10-proof@L1997-L1999 | the multiplicative eps_m^{o_m(1)} error absorbs eps_{m+4} = eps_m^{1+o(1)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source says only "an easy consequence of Lemma 4.9 since we allow a multiplicative ε_m^{o_m(1)} error"; the middle term E_3^{m-1}(z) ∩ E_{m+3}^n(z) ∩ ... for n < m+5 is not a one-point probability of Lemma 4.9 and needs the ratio bounds of Lemma 4.12 (and m ≥ 4, S2-T5). S2-§8 degenerate cases: n = m, n < m+3 (E_{m+3}^n whole space), m ≤ 3 (E_3^{m-1} whole space).

NODE: lem:4.10#chain
KIND: step
TITLE: (4.35): apply Lemma 4.13 and drop 𝓔_3^{m−1}(w)
STATEMENT_SOURCE: source/paper.txt#lem-4.10-proof@L2000-L2012
PROOF_SOURCE: source/paper.txt#lem-4.10-proof@L2000-L2012
CONTRACT_ID: S2.step.lem.4.10.chain
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n ≥ m+5
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_{m+3}^n(z) ∩ 𝓔_3^{m−1}(z) ∩ 𝓔_{m+3}^n(w) ∩ 𝓔_3^{m−1}(w)] ≼ P[𝓔_{m+5}^n(z)] P[𝓔_{m+5}^n(w)] P[𝓔_3^{m−1}(z)] (4.35)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.13
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.13 | source/paper.txt#lem-4.10-proof@L2000-L2004 | (4.28) bounds the conditional probability; multiply by P[𝓔_3^{m−1}(z) ∩ 𝓔_3^{m−1}(w)] ≤ P[𝓔_3^{m−1}(z)]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotonicity step (dropping an event). Not positivity of the conditioning event (S2-G8(i)).

NODE: lem:4.10#ratios
KIND: step
TITLE: (4.36): P[𝓔_3^{m−1}] ≼ P[𝓔^{m−1}]/P[𝓔^2] and P[𝓔_{m+5}^n] ≼ P[𝓔^n]/P[𝓔^{m+4}]
STATEMENT_SOURCE: source/paper.txt#lem-4.10-proof@L2013-L2024
PROOF_SOURCE: source/paper.txt#lem-4.10-proof@L2013-L2024
CONTRACT_ID: S2.step.lem.4.10.ratios
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 4.12 (4.25) with (n,m) replaced by (m−1, 1) and (n, m+4)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_3^{m−1}(z)] ≼ P[𝓔^{m−1}(z)]/P[𝓔^2(z)] and P[𝓔_{m+5}^n(z)] ≼ P[𝓔^n(z)]/P[𝓔^{m+4}(z)], also for w (4.36)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.12
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.12 | source/paper.txt#lem-4.10-proof@L2014-L2017 | (4.25) applied twice
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T5: the first application must be (m−1, 2), not (m−1, 1), to get P[𝓔_3^{m−1}] ≲ P[𝓔^{m−1}]/P[𝓔^2], and it needs m ≥ 4 (for m ≤ 3, 𝓔_3^{m−1} is the whole space).

NODE: lem:4.10#exponent
KIND: step
TITLE: (4.37): apply Lemma 4.9 and compute the exponent ε_m^{−α²/2 + o_m(1)}
STATEMENT_SOURCE: source/paper.txt#lem-4.10-proof@L2025-L2034
PROOF_SOURCE: source/paper.txt#lem-4.10-proof@L2025-L2034
CONTRACT_ID: S2.step.lem.4.10.exponent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 4.9 lower bounds for 𝓔^{m+4}(z), 𝓔^{m+4}(w), 𝓔^2(z) and upper bound for 𝓔^{m−1}(z)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: P[𝓔_{m+3}^n(z) ∩ ... ] ≼ ε_m^{−α²/2 + o_m(1)} P[𝓔^n(z)] P[𝓔^n(w)] (4.37)-(4.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.9, lem:4.10#chain, lem:4.10#ratios, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.9 | source/paper.txt#lem-4.10-proof@L2030-L2034 | one-point estimates in the numerator and denominator
EDGE: lem:4.10#chain | source/paper.txt#lem-4.10-proof@L2025-L2027 | inserting (4.36) into (4.35) gives (4.37)
EDGE: lem:4.10#ratios | source/paper.txt#lem-4.10-proof@L2025-L2025 | (4.36)
EDGE: def:eps-j | source/paper.txt#lem-4.10-proof@L2030-L2034 | ε_{m+4}^{−α²} ε_{m−1}^{α²/2} = ε_m^{−α²/2 + o_m(1)} uses log(1/ε_{m+4}) ~ log(1/ε_m) ~ log(1/ε_{m−1})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-§6: exponent ratio [2 log(1/ε_{m+4}) − log(1/ε_{m−1})]/log(1/ε_m) → 1 verified numerically (1.2325, 1.0214, 1.0020, 1.0002 at m = 50, ..., 50000).

NODE: lem:4.10
KIND: lemma
TITLE: Two-point estimate for 𝓔^n(z)
STATEMENT_SOURCE: source/paper.txt#lem-4.10@L1676-L1700
PROOF_SOURCE: source/paper.txt#lem-4.10-proof@L1997-L2034
CONTRACT_ID: S2.lem-4.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w ∈ B_{1/3}(0); m ∈ ℕ with |z−w| ∈ [ε_{m+1}, ε_m]; n ∈ ℕ with n ≥ m
SOURCE_QUANTIFIERS: z; w; m; n
SOURCE_CONCLUSION: P[𝓔^n(z) ∩ 𝓔^n(w)] ≤ P[𝓔_{m+3}^n(z) ∩ 𝓔_3^{m−1}(z) ∩ 𝓔_{m+3}^n(w) ∩ 𝓔_3^{m−1}(w)] ≤ ε_m^{−α²/2 + o_m(1)} P[𝓔^n(z)] P[𝓔^n(w)] (4.13), the rate of the o_m(1) depending only on K, α, γ
CONSTANT_SCOPE: rate depends only on K, α, γ; not on n, z, w
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, prop:4.8#param-AKL, lem:4.10#inclusion, lem:4.10#small-n, lem:4.10#exponent
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.10@L1676-L1676 | setting
EDGE: prop:4.8#param-AKL | source/paper.txt#lem-4.10@L1676-L1676 | constants
EDGE: lem:4.10#inclusion | source/paper.txt#lem-4.10@L1680-L1686 | first inequality
EDGE: lem:4.10#small-n | source/paper.txt#lem-4.10-proof@L1997-L1997 | case n < m+5
EDGE: lem:4.10#exponent | source/paper.txt#lem-4.10-proof@L2025-L2034 | case n ≥ m+5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P4: the source states (4.13) only for |z−w| ∈ [ε_{m+1}, ε_m], m ∈ ℕ (so |z−w| ≤ ε_1). The separated case |z−w| ≥ ε_1 (constant C(K,α,γ); the proof of Lemma 4.13 works with m = 1 for |z−w| ≥ ε_2) is not in the source. Under AUTO-8 slice D takes Z_n ⊂ B_{ε_6}(z_0), so every pair has m ≥ 5 and no graph node consumes the separated case; hence no node is created for it (it would feed no root). A Lean statement that needs all pairs must add it as an AMEND. S2-T5: the proof applies Lemma 4.12 with (m−1, 2), not (m−1, 1). Only the second inequality of (4.13) is used in the paper (L1696-L1699).

NODE: lem:4.14#chi-sum
KIND: step
TITLE: (4.40)-(4.41): sum conditions 1 over j and E_{z,0} to get the χ(j) bound
STATEMENT_SOURCE: source/paper.txt#lem-4.14-proof@L2053-L2064
PROOF_SOURCE: source/paper.txt#lem-4.14-proof@L2053-L2064
CONTRACT_ID: S2.step.lem.4.14.chi-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) occurs; |h_{ε_0}(z)| ≤ A from E_{z,0}; condition 1 at scales 1..n
SOURCE_QUANTIFIERS: z ∈ B_{1/3}(0); n ∈ ℕ; j ∈ [0,n]
SOURCE_CONCLUSION: (α − χ(j)) log ε_j^{−1} ≤ h_{ε_j}(z) ≤ (α + χ(j)) log ε_j^{−1} for j ∈ [0,n], with χ(j) = (A + A Σ_{k=1}^j [log(ε_{k−1}/ε_k)]^{3/4}) / log(1/ε_j) as printed (4.41)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond1, def:E-z0, def:E-n, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond1 | source/paper.txt#lem-4.14-proof@L2053-L2056 | (4.40): the increment bound at each scale j ∈ [1,n]
EDGE: def:E-z0 | source/paper.txt#lem-4.14-proof@L2057-L2057 | E_{z,0} gives abs(h_{ε_0}(z)) ≤ A
EDGE: def:E-n | source/paper.txt#lem-4.14-proof@L2053-L2053 | on 𝓔^n(z) all E_{z,j}, j ≤ n, hold
EDGE: def:eps-j | source/paper.txt#lem-4.14-proof@L2057-L2064 | Σ_{k ≤ j} log(ε_{k−1}/ε_k) = log(ε_0/ε_j) and χ(j) → 0 since Σ_{k ≤ j} (log(k+18))^{3/4} = o(j log j)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2: the printed χ(j) is wrong by |α| log 3: Σ_k log(ε_{k−1}/ε_k) = log(1/ε_j) − log 3, so the extremal configuration violates the printed bound by exactly |α| log 3 (j = 0: |h_{ε_0}| ≤ A vs (α ∓ χ(0)) log 3). ADOPTED: χ(j) := (A + |α| log 3 + A Σ_{k=1}^j T_k^{3/4}) / log(1/ε_j), T_k = log(ε_{k−1}/ε_k). The lemma as an existential statement is true; only the witness is wrong. χ depends only on α, γ via A (S2-P9). Same |α| log 3 offset appears in E^∘ (S2-T8).

NODE: lem:4.14#cond2-range
KIND: step
TITLE: (4.42): condition 2 controls h_r(z) for r ∈ [ε_j, ε_{j−1}/3]
STATEMENT_SOURCE: source/paper.txt#lem-4.14-proof@L2066-L2070
PROOF_SOURCE: source/paper.txt#lem-4.14-proof@L2066-L2070
CONTRACT_ID: S2.step.lem.4.14.cond2-range
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) occurs; j ∈ [1,n]
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: |h_r(z) − h_{ε_{j−1}}(z) − α log(ε_{j−1}/r)| ≤ K [log(ε_{j−1}/ε_j)]^{3/4} for all r ∈ [ε_j, ε_{j−1}/3], j ∈ [1,n] (4.42)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond2, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond2 | source/paper.txt#lem-4.14-proof@L2066-L2068 | condition 2 of E_{z,j}
EDGE: def:E-n | source/paper.txt#lem-4.14-proof@L2066-L2066 | E_{z,j} holds on 𝓔^n(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: K is used in place of A for all j here (the lemma's χ̃_K depends on K because of condition 2 at j = 1; the printed text keeps K for every j, which is at most the true constant for j ≥ 2). S2-P9.

NODE: lem:4.14#intermediate-annuli
KIND: step
TITLE: (4.43)-(4.45): control of h_r(z) − h_{ε_j}(z) on A_{ε_j/3,ε_j}(z) from conditions 9 and H^out, H^in
STATEMENT_SOURCE: source/paper.txt#lem-4.14-proof@L2071-L2094
PROOF_SOURCE: source/paper.txt#lem-4.14-proof@L2071-L2094
CONTRACT_ID: S2.step.lem.4.14.intermediate-annuli
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) occurs; j ∈ [0,n−1]; h − h_{ε_j}(z) = h^out_{z,j} + 𝔥^out_{z,j} = h^in_{z,j} + 𝔥^in_{z,j} on A_{ε_j/3,ε_j}(z)
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: sup_{r ∈ [ε_j/3,ε_j/2]} |h_r(z) − h_{ε_j}(z)| ≤ 2A (4.44) and sup_{r ∈ [ε_j/2,ε_j]} |h_r(z) − h_{ε_j}(z)| ≤ 2A (4.45), j ∈ [0,n−1]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:h-in-out, def:E-zj#cond9, def:E-z0, def:H-zj, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: def:h-in-out | source/paper.txt#lem-4.14-proof@L2071-L2074 | decomposition of h − h_{ε_j}(z) into h^out + 𝔥^out and h^in + 𝔥^in
EDGE: def:E-zj#cond9 | source/paper.txt#lem-4.14-proof@L2079-L2082 | cond. 9: sup abs(𝔥^out_{z,j}) ≤ A (and 𝔥^in_{z,j} by the second half at the next scale)
EDGE: def:H-zj | source/paper.txt#lem-4.14-proof@L2079-L2082 | H^out_{z,j}, H^in_{z,j} bound the circle averages of h^out, h^in by A
EDGE: def:E-n | source/paper.txt#lem-4.14-proof@L2071-L2071 | 𝓔^n(z) contains H^out_{z,j}, H^in_{z,j} for j ≤ n−1
EDGE: def:E-z0 | source/paper.txt#lem-4.14-proof@L2079-L2082 | for j = 0 the bound sup abs(frak h^out_{z,0}) <= A is condition 9 of E_{z,0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-§6: circle averages of 𝔥^out_{z,j} vanish on both boundary circles ((𝔥^out)_r(z) ≡ 0 by the mean value property on circles about z), so the factor 2A can be A; harmless. S2-T3 on '(z)' vs '(u)'. 'in' half of cond 9 at scale j comes from E_{z,j+1} (S2-T6).

NODE: lem:4.14#combine-sup
KIND: step
TITLE: Combine (4.42), (4.44), (4.45) with (4.40) to get (4.39)
STATEMENT_SOURCE: source/paper.txt#lem-4.14-proof@L2095-L2100
PROOF_SOURCE: source/paper.txt#lem-4.14-proof@L2095-L2100
CONTRACT_ID: S2.step.lem.4.14.combine-sup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: supremum of |h_r(z) − h_{ε_{j−1}}(z)| over r ∈ [ε_j, ε_{j−1}] is bounded on each j ∈ [1,n]
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: (α − χ̃_K(r)) log r^{−1} ≤ h_r(z) ≤ (α + χ̃_K(r)) log r^{−1} for all r ∈ [ε_n, ε_0] (4.39), with χ̃_K → 0 as r → 0 depending only on K, α, γ
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.14#cond2-range, lem:4.14#intermediate-annuli, lem:4.14#chi-sum
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.14#cond2-range | source/paper.txt#lem-4.14-proof@L2095-L2095 | (4.42) on [ε_j, ε_{j−1}/3]
EDGE: lem:4.14#intermediate-annuli | source/paper.txt#lem-4.14-proof@L2095-L2095 | (4.44), (4.45) on [ε_j/3, ε_j]
EDGE: lem:4.14#chi-sum | source/paper.txt#lem-4.14-proof@L2095-L2096 | (4.40) at the scale ε_{j−1} controls the increment
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit r → 0 uniformly (rate χ̃_K) is the substantive point; χ̃_K depends on K only through j = 1.

NODE: lem:4.14
KIND: lemma
TITLE: Circle averages are approximately α-thick on 𝓔^n(z)
STATEMENT_SOURCE: source/paper.txt#lem-4.14@L2041-L2054
PROOF_SOURCE: source/paper.txt#lem-4.14-proof@L2053-L2100
CONTRACT_ID: S2.lem-4.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ B_{1/3}(0); n ∈ ℕ; on the event 𝓔^n(z)
SOURCE_QUANTIFIERS: ∃ deterministic χ: ℕ → (0,∞), χ̃_K: (0,∞) → (0,∞) (χ depends only on α, γ; χ̃_K only on K, α, γ); ∀ z, n: on 𝓔^n(z)
SOURCE_CONCLUSION: (α − χ(j)) log ε_j^{−1} ≤ h_{ε_j}(z) ≤ (α + χ(j)) log ε_j^{−1} for all j ∈ [0,n] (4.38), and (α − χ̃_K(r)) log r^{−1} ≤ h_r(z) ≤ (α + χ̃_K(r)) log r^{−1} for all r ∈ [ε_n, ε_0] (4.39), with lim_{j→∞} χ(j) = lim_{r→0} χ̃_K(r) = 0
CONSTANT_SCOPE: χ depends only on α, γ (not K); χ̃_K depends only on K, α, γ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, prop:4.8#param-AKL, lem:4.14#chi-sum, lem:4.14#combine-sup
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.14@L2041-L2041 | setting
EDGE: prop:4.8#param-AKL | source/paper.txt#lem-4.14@L2041-L2041 | A, L, K
EDGE: lem:4.14#chi-sum | source/paper.txt#lem-4.14-proof@L2053-L2064 | (4.38)
EDGE: lem:4.14#combine-sup | source/paper.txt#lem-4.14-proof@L2095-L2100 | (4.39)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-P2: the witness χ(j) printed in (4.41) must be replaced by the one with +|α| log 3 (SOURCE_GAP on lem:4.14#chi-sum). Used by Lemma 4.15 and by §5.

NODE: lem:4.15#lower
KIND: step
TITLE: (4.48): lower bound D_h(B_{ε_n}(z), ∂B_{ε_m}(z)) ≥ D_h(∂B_{2ε_{m+1}}, ∂B_{3ε_{m+1}}) ≥ ε_m^{ξ(Q−α)+o_m(1)}
STATEMENT_SOURCE: source/paper.txt#lem-4.15-proof@L2119-L2130
PROOF_SOURCE: source/paper.txt#lem-4.15-proof@L2119-L2130
CONTRACT_ID: S2.step.lem.4.15.lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) occurs; n ≥ m+1
SOURCE_QUANTIFIERS: z ∈ A_{1/4,1/3}(0); n, m ∈ ℕ₀ with n ≥ m+1
SOURCE_CONCLUSION: sup_{u,v ∈ A_{ε_n,ε_m}(z)} D_h(u,v) ≥ ε_m^{ξ(Q−α)+o_m(1)}, the o_m(1) deterministic with rate depending only on K, α, γ
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond4, lem:4.14, def:eps-j, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond4 | source/paper.txt#lem-4.15-proof@L2121-L2126 | condition 4 of E_{z,m+1} (at the scale m+1): D_h(∂B_{2ε_{m+1}}, ∂B_{3ε_{m+1}}) ≥ A^{−1} ε_{m+1}^{ξQ} e^{ξ h_{ε_{m+1}}(z)}
EDGE: lem:4.14 | source/paper.txt#lem-4.15-proof@L2126-L2129 | Lemma 4.14 bounds e^{ξ h_{ε_{m+1}}(z)} below by ε_{m+1}^{−ξ(α+χ(m+1))}
EDGE: def:eps-j | source/paper.txt#lem-4.15-proof@L2128-L2130 | ε_{m+1} = ε_m^{1+o_m(1)}
EDGE: def:E-n | source/paper.txt#lem-4.15-proof@L2119-L2119 | E_{z,m+1} holds on 𝓔^n(z) for n ≥ m+1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier step (path from B_{ε_n} to ∂B_{ε_m} crosses A_{2ε_{m+1},3ε_{m+1}}, so D_h(B_{ε_n}, ∂B_{ε_m}) ≥ D_h(∂B_{2ε_{m+1}}, ∂B_{3ε_{m+1}})); S2-T6: the printed text says 'condition 4 in the definition of E_{z,m}', it should be E_{z,m+1}. Lower bound uses 3ε_{m+1} < ε_m (m ≥ 3; the o_m(1) absorbs finitely many m).

NODE: lem:4.15#decomp
KIND: step
TITLE: (4.49): triangle-inequality decomposition of sup D_h over A_{ε_n,ε_m}(z) into three sums of internal diameters
STATEMENT_SOURCE: source/paper.txt#lem-4.15-proof@L2131-L2147
PROOF_SOURCE: source/paper.txt#lem-4.15-proof@L2131-L2147
CONTRACT_ID: S2.step.lem.4.15.decomp
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_h(u,v) ≤ D_h(u,v;W) for u,v ∈ W; A_{ε_n,ε_m}(z) covered by the annuli A_{ε_j,ε_{j−1}/3}, A_{ε_j/2,ε_j}, A_{ε_j/3,ε_j/2}
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: sup_{u,v ∈ A_{ε_n,ε_m}(z)} D_h(u,v) ≤ Σ_{j=m+1}^n sup D_h(·,·;A_{ε_j,ε_{j−1}/3}) + Σ_{j=m}^{n−1} sup D_h(·,·;A_{ε_j/2,ε_j}) + Σ_{j=m}^{n−1} sup D_h(·,·;A_{ε_j/3,ε_j/2}) (4.49)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#lem-4.15-proof@L2131-L2146 | the pieces A_{ε_j,ε_{j−1}/3}, A_{ε_j/2,ε_j}, A_{ε_j/3,ε_j/2} chain together to cover A_{ε_n,ε_m}(z)
EDGE: asm:setting | source/paper.txt#lem-4.15-proof@L2131-L2133 | D_h(u,v) ≤ D_h(u,v;W) and the triangle inequality for the length metric D_h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G9: the chain over open annuli sharing boundary circles needs each internal sup to equal the sup over the closure (continuity of D_h and D_h(·,·;V) ≥ D_h), and the cover of A_{ε_j,ε_{j−1}/3} by M_j = ⌊log(ε_{j−1}/(3ε_j))⌋+1 annuli of aspect ratio e needs log(j/3) ≥ 1, i.e. j ≥ 9 in the printed scales (S2-F1).

NODE: lem:4.15#sum-main
KIND: step
TITLE: (4.50): the first sum is ≤ ε_m^{ξ(Q−α)+o_m(1)} via condition 6 and Lemma 4.14
STATEMENT_SOURCE: source/paper.txt#lem-4.15-proof@L2148-L2157
PROOF_SOURCE: source/paper.txt#lem-4.15-proof@L2148-L2157
CONTRACT_ID: S2.step.lem.4.15.sum-main
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) occurs; j ∈ [m+1,n]
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: sup D_h(·,·;A_{ε_j,ε_{j−1}/3}(z)) ≼ ε_{j−1}^{ξQ} e^{ξ h_{ε_{j−1}}(z)} ≤ ε_{j−1}^{ξ(Q−α−χ(j−1))} (4.50), and Σ_{j=m+1}^n ε_{j−1}^{ξ(Q−α−χ(j−1))} ≤ ε_m^{ξ(Q−α)+o_m(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond6, lem:4.14, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond6 | source/paper.txt#lem-4.15-proof@L2148-L2151 | condition 6 of E_{z,j} bounds the internal diameter (AUTO-4: weakened by exp(ξ A T_j^{3/4}))
EDGE: lem:4.14 | source/paper.txt#lem-4.15-proof@L2151-L2153 | Lemma 4.14 bounds h_{ε_{j−1}}(z) ≤ (α+χ(j−1)) log ε_{j−1}^{−1}
EDGE: def:eps-j | source/paper.txt#lem-4.15-proof@L2153-L2157 | summation: the geometric-type sum is dominated by the first term ε_m^{ξ(Q−α)} up to ε_m^{o_m(1)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-4: condition 6 is weakened for j >= 2 by the factor exp(xi A (log(eps_{j-1}/eps_j))^{3/4}) (S2-F2 repair R-a, S2-Q3); at j = 1 it is unchanged (K). Downstream the sum Σ_j ε_{j−1}^{ξ(Q−α−χ(j−1))} acquires the factor exp(ξ A (log(j+18))^{3/4}) = ε_j^{o_j(1)}, absorbed in the o_m(1) and in S_K (S2-F2, S2-§7 cond6). S2-§6: sums verified for the printed scales.

NODE: lem:4.15#sum-in
KIND: step
TITLE: (4.51)-(4.52): second sum bounded via Weyl scaling, condition 9 and H^in
STATEMENT_SOURCE: source/paper.txt#lem-4.15-proof@L2158-L2183
PROOF_SOURCE: source/paper.txt#lem-4.15-proof@L2158-L2183
CONTRACT_ID: S2.step.lem.4.15.sum-in
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) occurs; j ∈ [m,n−1]; (h−h_{ε_j}(z))|_{A_{ε_j/3,ε_j}(z)} = h^in_{z,j} + 𝔥^in_{z,j}
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: sup_{A_{ε_j/2,ε_j}} D_h(·,·;A_{ε_j/2,ε_j}) ≤ A e^{ξ A} ε_j^{ξQ} e^{ξ h_{ε_j}(z)} ≼ ε_j^{ξ(Q−α−χ(j))} (4.52), the factor e^{ξ sup |𝔥^in|} ≤ e^{ξ A} from condition 9 and the diameter factor ≤ A ε_j^{ξQ} from H^in_{z,j}, and the sum over j ∈ [m,n−1] is ≤ ε_m^{ξ(Q−α)+o_m(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:h-in-out, asm:setting, def:E-zj#cond9, def:H-zj, lem:4.14
ROUTES: -
ROUTE_FOR: -
EDGE: def:h-in-out | source/paper.txt#lem-4.15-proof@L2158-L2161 | decomposition (h−h_{ε_j}(z)) = h^in + 𝔥^in
EDGE: asm:setting | source/paper.txt#lem-4.15-proof@L2162-L2168 | Weyl scaling: D_{h−h_{ε_j}(z)} ≤ (sup e^{ξ𝔥^in}) · D_{h^in} (4.51) and D_{h−h_{ε_j}(z)} = e^{−ξ h_{ε_j}(z)} D_h
EDGE: def:E-zj#cond9 | source/paper.txt#lem-4.15-proof@L2174-L2176 | condition 9 bounds sup abs(𝔥^in) by A
EDGE: def:H-zj | source/paper.txt#lem-4.15-proof@L2176-L2178 | H^in_{z,j} bounds the internal diameter of D_{h^in} on A_{ε_j/2,ε_j} by A ε_j^{ξQ}
EDGE: lem:4.14 | source/paper.txt#lem-4.15-proof@L2178-L2180 | bound on h_{ε_j}(z) from above
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-T6: display (4.51) as printed uses D_{h^out_{z,j}} on A_{ε_j/2,ε_j}; it must be D_{h^in_{z,j}} (the next line uses H^in). S2-G3: Weyl scaling with a random continuous f (the quantifier is inside the a.s. event). The 'in' part of cond. 9 at scale j comes from E_{z,j+1} (S2-T6).

NODE: lem:4.15#sum-out
KIND: step
TITLE: Third sum treated like the second with h^out_{z,j}, 𝔥^out_{z,j}
STATEMENT_SOURCE: source/paper.txt#lem-4.15-proof@L2184-L2187
PROOF_SOURCE: source/paper.txt#lem-4.15-proof@L2184-L2187
CONTRACT_ID: S2.step.lem.4.15.sum-out
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 𝓔^n(z) occurs; j ∈ [m,n−1]
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: Σ_{j=m}^{n−1} sup D_h(·,·;A_{ε_j/3,ε_j/2}) ≤ ε_m^{ξ(Q−α)+o_m(1)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.15#sum-in, def:H-zj, def:E-zj#cond9, def:E-z0
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.15#sum-in | source/paper.txt#lem-4.15-proof@L2184-L2184 | 'we similarly treat the third sum, using h^out and 𝔥^out instead of h^in and 𝔥^in'
EDGE: def:H-zj | source/paper.txt#lem-4.15-proof@L2184-L2184 | H^out_{z,j}
EDGE: def:E-zj#cond9 | source/paper.txt#lem-4.15-proof@L2184-L2184 | condition 9 bounds sup abs(𝔥^out)
EDGE: def:E-z0 | source/paper.txt#lem-4.15-proof@L2184-L2187 | at j = m = 0 (used for (4.47)) the bound on frak h^out_{z,0} is condition 9 of E_{z,0}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Symmetric to lem:4.15#sum-in; no new ingredient.

NODE: lem:4.15#S_K
KIND: step
TITLE: (4.47): D_h(0, B_{ε_n}(z)) ∈ [S_K^{−1}, S_K] with a constant S_K(α, γ, K)
STATEMENT_SOURCE: source/paper.txt#lem-4.15-proof@L2188-L2192
PROOF_SOURCE: source/paper.txt#lem-4.15-proof@L2188-L2192
CONTRACT_ID: S2.step.lem.4.15.S_K
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ A_{1/4,1/3}(0): 0 ∈ A_{ε_n,ε_0}(z) and 0 ∉ B_{3ε_1}(z); (4.46) with m = 0
SOURCE_QUANTIFIERS: fixed z, j and parameters
SOURCE_CONCLUSION: there is a deterministic S_K = S_K(α, γ) > 1 depending only on K, α, γ with D_h(0, B_{ε_n}(z)) ∈ [S_K^{−1}, S_K] on 𝓔^n(z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.15#lower, lem:4.15#decomp, lem:4.15#sum-main, lem:4.15#sum-in, lem:4.15#sum-out, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.15#lower | source/paper.txt#lem-4.15-proof@L2188-L2190 | (4.46) lower bound at m = 0 gives the lower bound for D_h(0, B_{ε_n}(z)) via the discussion after (4.48)
EDGE: lem:4.15#decomp | source/paper.txt#lem-4.15-proof@L2188-L2190 | (4.46) upper bound at m = 0 bounds the diameter of A_{ε_n,ε_0}(z) ∋ 0
EDGE: lem:4.15#sum-main | source/paper.txt#lem-4.15-proof@L2188-L2192 | the three sums at m = 0
EDGE: lem:4.15#sum-in | source/paper.txt#lem-4.15-proof@L2188-L2192 | the three sums at m = 0
EDGE: lem:4.15#sum-out | source/paper.txt#lem-4.15-proof@L2188-L2192 | the three sums at m = 0
EDGE: def:eps-j | source/paper.txt#lem-4.15-proof@L2188-L2190 | ε_0 = 1/3, abs(z) > 1/4 > 3/100 ≥ 3ε_1 (needs the shifted ε_1 ≤ 1/100)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice: 'for an appropriate choice of K' (the source text), i.e. S_K absorbs the o_m(1) at m = 0 and the constant of the first sum (K at j = 1). S2-§6: 0 ∈ A_{ε_n,ε_0}(z) and 0 ∉ B_{3ε_1}(z) verified. With AUTO-4 the constant also absorbs exp(ξ A T_j^{3/4}) factors.

NODE: lem:4.15
KIND: lemma
TITLE: Diameter and distance estimates on 𝓔^n(z)
STATEMENT_SOURCE: source/paper.txt#lem-4.15@L2103-L2115
PROOF_SOURCE: source/paper.txt#lem-4.15-proof@L2116-L2192
CONTRACT_ID: S2.lem-4.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z ∈ A_{1/4,1/3}(0); n, m ∈ ℕ₀ with n ≥ m+1; on the event 𝓔^n(z)
SOURCE_QUANTIFIERS: z; n; m
SOURCE_CONCLUSION: sup_{u,v ∈ A_{ε_n,ε_m}(z)} D_h(u,v) = ε_m^{ξ(Q−α)+o_m(1)} (4.46), the o_m(1) deterministic with rate depending only on K, α, γ; in particular there is a deterministic S_K = S_K(α, γ) > 1 depending only on K, α, γ such that D_h(0, B_{ε_n}(z)) ∈ [S_K^{−1}, S_K] on 𝓔^n(z) (4.47)
CONSTANT_SCOPE: o_m(1) rate and S_K depend only on K, α, γ
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, prop:4.8#param-AKL, lem:4.15#lower, lem:4.15#decomp, lem:4.15#sum-main, lem:4.15#sum-in, lem:4.15#sum-out, lem:4.15#S_K
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-4.15@L2103-L2103 | setting
EDGE: prop:4.8#param-AKL | source/paper.txt#lem-4.15@L2103-L2103 | constants A, L, K
EDGE: lem:4.15#lower | source/paper.txt#lem-4.15-proof@L2119-L2130 | lower bound of (4.46)
EDGE: lem:4.15#decomp | source/paper.txt#lem-4.15-proof@L2131-L2147 | upper bound of (4.46): decomposition
EDGE: lem:4.15#sum-main | source/paper.txt#lem-4.15-proof@L2148-L2157 | first sum
EDGE: lem:4.15#sum-in | source/paper.txt#lem-4.15-proof@L2158-L2183 | second sum
EDGE: lem:4.15#sum-out | source/paper.txt#lem-4.15-proof@L2184-L2187 | third sum
EDGE: lem:4.15#S_K | source/paper.txt#lem-4.15-proof@L2188-L2192 | (4.47)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-4: condition 6 is weakened for j >= 2 by the factor exp(xi A (log(eps_{j-1}/eps_j))^{3/4}) (S2-F2 repair R-a, S2-Q3); at j = 1 it is unchanged (K). The proof uses condition 6 of E_{z,j} (Lemma 4.15's sum, `lem:4.15#sum-main`); with the weakened condition 6 the extra factor exp(ξ A (log(j+18))^{3/4}) = ε_j^{o_j(1)} is absorbed in the o_m(1) and in S_K. S2-F1: the chain needs j ≥ 9 in the printed scales (all j after AUTO-3). Used by D (§5, S_K) through lem:4.15.

NODE: ext:ds11-circleavg
KIND: external
TITLE: [DS11] circle-average process: continuous modification; Brownian motion in log-radius
STATEMENT_SOURCE: source/secondary/0808.1560/src/ldpkpzrevclean.tex#p.browniancircleaverages@L1077-L1082
PROOF_SOURCE: -
CONTRACT_ID: ext.ds11_circleavg
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane (or zero-boundary) GFF; z fixed with B_{e^{−t}}(z) ⊂ domain for t ≥ t_0^z
SOURCE_QUANTIFIERS: h; z
SOURCE_CONCLUSION: the circle average process (z, ε) ↦ h_ε(z) has a modification that is a.s. locally η-Hölder (η < 1/2) in (z, ε) (p.holdercontinuous, tex:L973-L980), and for fixed z the process t ↦ h_{e^{−t}}(z) − h_{e^{−t_0^z}}(z) is a standard Brownian motion (Prop p.browniancircleaverages, tex:L1077-L1082)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used by C in Lemma 4.9 (circle averages as Brownian motion in t = −log ε, independent increments); base: CircleAvg.isPreBrownianReal_circleAvg / DFGPS.IsCircleAvgVersion. Statement identified in pinned secondary 0808.1560 only.

NODE: ext:standard-gaussian-tail
KIND: external
TITLE: Standard Gaussian tail bound
STATEMENT_SOURCE: external:standard#gaussian-tail
PROOF_SOURCE: -
CONTRACT_ID: ext.standard_gaussian_tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X ~ N(0, σ²)
SOURCE_QUANTIFIERS: σ > 0; x ≥ 0
SOURCE_CONCLUSION: P[|X| ≥ x] ≤ 2 exp(−x²/(2σ²)); equivalently the density bound used for P[|X − αt| ≤ A t^{3/4}] for X ~ N(0,t)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in Lemma 4.9 (Gaussian tail for the increment of variance log(ε_{j−1}/ε_j)); the source says 'by the Gaussian tail bound'. A Mathlib-level fact (gaussianReal).

NODE: eq:5.1
KIND: display
TITLE: Long-range one-scale event G_{z,n} (5.1)
STATEMENT_SOURCE: source/paper.txt#eq-5.1@L2196-L2198
PROOF_SOURCE: -
CONTRACT_ID: D.eq.5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; beta in (0, xi(Q-alpha)); z in C; n in N
SOURCE_QUANTIFIERS: s, alpha, beta fixed; then z, n
SOURCE_CONCLUSION: G_{z,n} := { D_h(0, B_{eps_n}(z)) in [s, s + eps_n^beta] }
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-5.1@L2196-L2198 | D_h, h and s (the radius of B_s) are those of the standing setting
EDGE: def:eps-j | source/paper.txt#eq-5.1@L2196-L2198 | the scale eps_n of the ball B_{eps_n}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node. S3-03: G_{z,n} is measurable (D_h(0,B) is an infimum over a countable dense subset of the ball by continuity). The event is also used with h~ in place of h (Notation 5.4). beta is a free parameter in (0, xi(Q-alpha)); the paper's remark 'which we will eventually take to be close to xi(Q-alpha)' is never used (S3-28 Q: any fixed beta suffices).

NODE: def:G-n
KIND: definition
TITLE: The event G^n(z) = E^n(z) intersect G_{z,n} (5.2)
STATEMENT_SOURCE: source/paper.txt#eq-5.2@L2199-L2200
PROOF_SOURCE: -
CONTRACT_ID: D.def.G-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; n in N; E^n(z) the multiscale event (4.9) with parameters A, L, K >= A
SOURCE_QUANTIFIERS: A, L from Prop 4.8; K >= A; then z, n
SOURCE_CONCLUSION: G^n(z) := E^n(z) intersect G_{z,n}  (script G^n(z); depends on K)
CONSTANT_SCOPE: depends on K (chosen in def:K-choice), beta, s
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.1, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.1 | source/paper.txt#eq-5.2@L2199-L2200 | the long-range factor G_{z,n}
EDGE: def:E-n | source/paper.txt#eq-5.2@L2199-L2200 | the short-range factor E^n(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node (display (5.2)). Measurable: G_{z,n} (S3-03), E^n(z) by Lemma 4.3 (S2 must fix everywhere-defined versions of conditions 7 and 10, S3-03/S3-04). Also used with h~ in place of h: G^n(z; h~) (Notation 5.4).

NODE: def:S-threshold
KIND: definition
TITLE: The threshold S = S_A(alpha,gamma) (Lemma 4.15 with K = A)
STATEMENT_SOURCE: source/paper.txt#S-threshold@L2203-L2210
PROOF_SOURCE: -
CONTRACT_ID: D.def.S-threshold
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha, gamma; A, L as in Prop 4.8 (depend only on alpha, gamma); K = A
SOURCE_QUANTIFIERS: alpha, gamma, then A, L, then K = A
SOURCE_CONCLUSION: S := S_A(alpha,gamma) > 1 is the constant of Lemma 4.15 for K = A: on E^n(z) (with K = A), D_h(0, B_{eps_n}(z)) lies in [S^{-1}, S]
CONSTANT_SCOPE: S depends only on (alpha, gamma) (through A)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8, lem:4.15
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8 | source/paper.txt#S-threshold@L2203-L2206 | A and L are fixed depending only on alpha, gamma
EDGE: lem:4.15 | source/paper.txt#S-threshold@L2206-L2210 | the constant S_K of (4.47) at K = A
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter-choice node (spec section 6). S3-01: order of choice (alpha,gamma) -> A, L -> S -> s > S -> R=R(s,alpha,gamma) (Lemma 5.7) -> K (Lemma 5.6) -> events E^n(z;A,K,L); no circularity. Covers the preamble paragraph L2201-L2210 (K >= A free, estimates of Section 4 hold for every K >= A). AUTO-4 enters through Lemma 4.15 (condition 6 weakened), not here.

NODE: def:F-C
KIND: definition
TITLE: The across-annulus event F_C (5.6)
STATEMENT_SOURCE: source/paper.txt#eq-5.6@L2308-L2311
PROOF_SOURCE: -
CONTRACT_ID: D.def.F-C
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C > 0
SOURCE_QUANTIFIERS: C
SOURCE_CONCLUSION: F_C := { D_h(partial B_{5/6}(0), partial B_{7/8}(0)) >= C }
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-5.6@L2308-L2311 | D_h and h of the standing setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node. S3-03: F_C is measurable but the paper does not say how (infimum over uncountably many paths; use the length-space identity with rational-radius shells or the lsc argument of S1-06; about 60 lines). F_C is decreasing in C (used in the C-monotone step of Prop 5.3). Also used as F_C(h~) via Notation 5.4.

NODE: def:E-lower
KIND: definition
TITLE: The K = A events E_low_{z,1} and E_low^n(z) (5.8)
STATEMENT_SOURCE: source/paper.txt#eq-5.8@L2320-L2327
PROOF_SOURCE: -
CONTRACT_ID: D.def.E-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; n in N; K = A
SOURCE_QUANTIFIERS: z, n; parameters A, L fixed by Prop 4.8
SOURCE_CONCLUSION: E_low_{z,1}, E_low^n(z) := the events E_{z,1}, E^n(z) of Section 4.1 with K = A. Since K >= A and K enters only the definition of E_{z,1}: E_low^n(z) subset E^n(z) and E_low^n(z) = E_low^1(z) intersect E_2^n(z), where E_low^1(z) = E_low_{z,1} intersect E_{z,0} intersect H^out_{z,0} intersect H^in_{z,0}
CONSTANT_SCOPE: no dependence on K (K = A); depends on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj, def:H-zj, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#eq-5.8@L2320-L2327 | E_{z,1} with K = A (K enters only conditions 2, 5, 6 at j = 1)
EDGE: def:H-zj | source/paper.txt#eq-5.8@L2320-L2327 | E_low^1(z) contains H^out_{z,0}, H^in_{z,0}
EDGE: def:E-n | source/paper.txt#eq-5.8@L2320-L2327 | E^n(z) = E_{z,0} intersect E_1^n(z), split as E_1 intersect E_2^n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node. The point of E_low is that Lemma 5.7 and the constant R do not depend on K. The inclusion E_low^n subset E^n and the factorization (5.8) are immediate from the definitions (K appears only at j = 1).

NODE: notn:5.4
KIND: definition
TITLE: Notation 5.4: events with h~ in place of h
STATEMENT_SOURCE: source/paper.txt#notn-5.4@L2253-L2257
PROOF_SOURCE: -
CONTRACT_ID: D.notn.5.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h~ a random distribution whose law is absolutely continuous with respect to the law of h (typically h~ = h + random smooth function); E an event depending on h
SOURCE_QUANTIFIERS: h~; E
SOURCE_CONCLUSION: E(h~) denotes the event E defined with h~ in place of h; e.g. G^n(z; h~) is G^n(z) defined with h~
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#notn-5.4@L2253-L2257 | h and the events E are those of the standing setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Notation node, used by every lemma of Sections 5.1 and 5.2 whose proof passes to the shifted field. Events are read as functionals of the field (S3 conventions: everywhere-defined measurable versions; Weyl scaling simultaneous in the shift).

NODE: def:E-bar-nm
KIND: definition
TITLE: The event Ebar^{n,m}(z) (5.24)
STATEMENT_SOURCE: source/paper.txt#eq-5.24@L2531-L2537
PROOF_SOURCE: -
CONTRACT_ID: D.def.E-bar-nm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; m, n in N
SOURCE_QUANTIFIERS: z, m, n
SOURCE_CONCLUSION: Ebar^{n,m}(z) := { there exists a continuous f: C -> [-1,1] supported on (C minus B_{eps_2}(z)) union A_{eps_{m+2},eps_{m-1}}(z) such that E^n(z) occurs with h + f in place of h }; Ebar^{n,m}(z) contains E^n(z) (take f = 0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-n, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-n | source/paper.txt#eq-5.24@L2531-L2537 | E^n(z) evaluated at h + f
EDGE: asm:setting | source/paper.txt#eq-5.24@L2531-L2537 | h of the standing setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node. Printed form is an uncountable existential; its measurability is never addressed (S3-09 G, see def:E-bar-nm#measurable-superset). The support clause is never used in Lemmas 5.13-5.14, only the sup-norm bound (S3-08(b)); Lean states the consequences with f of sup-norm <= L0 and no support clause, L0 = 2 where applied to the shifted field (S3-11).

NODE: def:E-bar-nm#measurable-superset
KIND: step
TITLE: Measurable replacement Hbar^{n,m}(z) for Ebar^{n,m}(z)
STATEMENT_SOURCE: source/paper.txt#eq-5.24@L2531-L2537
PROOF_SOURCE: review/source-audit/S3.md#S3-09@L85-L88
CONTRACT_ID: D.def.E-bar-nm.measurable-superset
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, m, n; E_{z,m}, E_3^{m-1}(z), E_{m+3}^n(z) as in Section 4
SOURCE_QUANTIFIERS: z, m, n
SOURCE_CONCLUSION: a measurable event Hbar^{n,m}(z) := E_3^{m-1}(z) intersect E_{m+3}^n(z) intersect C4 intersect CIRC, where C4 is condition 4 of E_{z,m} with constant e^{-2 xi} A^{-1} in place of A^{-1} (S3-08(a)) and CIRC is the bound abs(h_{eps_m}(z) - alpha log eps_m^{-1}) <= (chi(m)+1) log eps_m^{-1} (chi from Lemma 4.14), together with the path of condition 3 of E_{z,m} in the constant form used by Lemma 5.15 (S3-09, S3-14(c)); such that (i) E^n(z; h~) implies Hbar^{n,m}(z) whenever h~ - h is the shift of Lemma 5.11, (ii) Hbar^{n,m}(z) is contained in E_3^{m-1}(z) intersect E_{m+3}^n(z), (iii) Hbar carries every consequence of Ebar^{n,m}(z) used in Lemmas 5.12-5.15
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-bar-nm, lem:4.3, def:E-zj, def:E-n, lem:4.14
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-bar-nm | source/paper.txt#eq-5.24@L2531-L2537 | Hbar replaces Ebar
EDGE: lem:4.3 | source/paper.txt#eq-5.24@L2531-L2537 | measurability of E_j^n(z) and of conditions of E_{z,m}
EDGE: def:E-zj | source/paper.txt#eq-5.24@L2531-L2537 | conditions 3 and 4 of E_{z,m} enter the definition of Hbar
EDGE: def:E-n | source/paper.txt#eq-5.24@L2531-L2537 | E_3^{m-1}(z) and E_{m+3}^n(z) are partial multiscale events
EDGE: lem:4.14 | source/paper.txt#eq-5.24@L2531-L2537 | the circle-average bound with chi(m)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-09. The paper uses 1_{Ebar} P[G|h] (Lemmas 5.13, 5.14) and P[Ebar cap Ebar'] (Lemma 5.12), which need Ebar measurable, but Ebar is an uncountable existential over f and no measurability is claimed. Audit repair (unique shape, about 100-150 lines): replace Ebar^{n,m}(z) by the measurable set Hbar^{n,m}(z) described in the conclusion, i.e. exactly the consequences of 'E_{z,m}(h+f), E^n(z;h+f)' that Lemmas 5.14/5.15 consume. Not supplied here; recorded as a gap node.

NODE: def:K-choice
KIND: step
TITLE: Choice of the parameter K = K(s,alpha,gamma) after R
STATEMENT_SOURCE: source/paper.txt#K-choice@L2430-L2434
PROOF_SOURCE: source/paper.txt#K-choice@L2430-L2434
CONTRACT_ID: D.def.K-choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > S; R = R(s,alpha,gamma) from Lemma 5.7; K >= A
SOURCE_QUANTIFIERS: s, alpha, gamma, then R, then K
SOURCE_CONCLUSION: fix s > S, R = R(s,alpha,gamma) as in Lemma 5.7 and K = K(R,alpha,gamma) > A as in Lemma 5.6 for this R; hence K depends only on (s,alpha,gamma); all events E^n(z), G^n(z) of Sections 5.2-5.3 are those with this K
CONSTANT_SCOPE: K depends only on (s, alpha, gamma); R is independent of K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.7, lem:5.6, def:S-threshold
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.7 | source/paper.txt#K-choice@L2430-L2431 | R = R(s,alpha,gamma) independent of K
EDGE: lem:5.6 | source/paper.txt#K-choice@L2431-L2433 | K sufficiently large depending on R, alpha, gamma
EDGE: def:S-threshold | source/paper.txt#K-choice@L2430-L2431 | s > S is the hypothesis for Lemma 5.7
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter-choice node (spec section 6). S3-01: K >= max{A, A e^{xi R}, A + R(1 or (phi,phi)_grad)} (explicit thresholds of Lemma 5.6, S3-04). Consumed as 'K = K(s,alpha,gamma) chosen as in Proposition 5.1' by Props 5.1-5.3 and Lemmas 5.9-5.16 and 5.18-5.19.

NODE: def:Z-n
KIND: definition
TITLE: The lattice point sets Z_n and Z'_n (5.43)
STATEMENT_SOURCE: source/paper.txt#eq-5.43@L2827-L2841
PROOF_SOURCE: -
CONTRACT_ID: D.def.Z-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z_0 in A_{1/4,1/3}(0) at Euclidean distance >= 1/100 from the boundary of the annulus; n >= 3
SOURCE_QUANTIFIERS: z_0 fixed; n
SOURCE_CONCLUSION: Z_n := (eps_{n-3} Z^2) intersect B_{eps_6}(z_0) [AUTO-8, S3-13; printed B_{eps_4}(z_0)]; Z'_n := { z in Z_n : G^n(z) occurs }; consequently every pair of distinct points of Z_n has |z-w| <= 2 eps_6 < eps_5 and |z-w| >= eps_{n-3}
CONSTANT_SCOPE: z_0 fixed depending on nothing random
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:G-n, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:G-n | source/paper.txt#eq-5.43@L2833-L2836 | Z'_n is the set of z in Z_n at which G^n(z) occurs
EDGE: def:eps-j | source/paper.txt#eq-5.43@L2827-L2833 | scale eps_{n-3} and eps_4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covering/counting construction (spec section 6). AUTO-8 / S3-13: Z_n must be taken inside B_{eps_6}(z_0) (so that every pair has m >= 5); first-moment constant eps_4^2 becomes eps_6^2; z_0 distance >= 1/100 >= eps_6 keeps Z_n inside A_{1/4,1/3}(0). S3-16(3): the printed A_{1/3,1/4}(0) is the annulus A_{1/4,1/3}(0). S3-17(b): the KPZ nuMeasure API needs pairwise disjoint cells, so balls B_{eps_{n-3}}(z) are replaced by half-open squares z + [0,eps_{n-3})^2 (cell diameter <= 2 sqrt(2) eps_{n-3}); (5.44) is unchanged since cell diameters tend to 0.

NODE: def:perfect-pts
KIND: definition
TITLE: The set of perfect points P (5.44)
STATEMENT_SOURCE: source/paper.txt#eq-5.44@L2833-L2841
PROOF_SOURCE: -
CONTRACT_ID: D.def.perfect-pts
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z_n, Z'_n as in (5.43)
SOURCE_QUANTIFIERS: h fixed (random set)
SOURCE_CONCLUSION: P := intersection over N >= 1 of union over n >= N, z in Z'_n of B_{eps_{n-3}}(z). Equivalently P is the set of u in B_{eps_4}(z_0) for which there are n_j -> infinity and z_j in Z'_{n_j} with z_j -> u
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Z-n
ROUTES: -
ROUTE_FOR: -
EDGE: def:Z-n | source/paper.txt#eq-5.44@L2833-L2841 | Z'_n is built from Z_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node covering (5.44) and the 'Equivalently' characterization (L2837-L2841), which replaces the nestedness of [MWW16] (S3-22(i)); P is a limsup-type set, not a decreasing intersection of closed sets. S3-16(4): P is contained in the closure of B_{eps_4}(z_0).

NODE: eq:5.54
KIND: display
TITLE: Delta-energy I_Delta(nu) (5.54)
STATEMENT_SOURCE: source/paper.txt#eq-5.54@L2935-L2939
PROOF_SOURCE: -
CONTRACT_ID: D.eq.5.54
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu a Borel measure on C; Delta > 0
SOURCE_QUANTIFIERS: nu, Delta
SOURCE_CONCLUSION: I_Delta(nu) := double integral over C x C of abs(u-v)^{-Delta} dnu(u) dnu(v)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition display; no dependencies. Values in [0, infinity].

NODE: def:nu-n
KIND: definition
TITLE: The approximating measures nu_n (5.55)
STATEMENT_SOURCE: source/paper.txt#eq-5.55@L2946-L2952
PROOF_SOURCE: -
CONTRACT_ID: D.def.nu-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in N; Z_n, G^n(z) as above
SOURCE_QUANTIFIERS: n; h random
SOURCE_CONCLUSION: d nu_n(u) := sum over z in Z_n of (1_{G^n(z)} / P[G^n(z)]) 1_{u in B_{eps_{n-3}}(z)} du, a random measure on B_{eps_4}(z_0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Z-n, def:G-n, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:Z-n | source/paper.txt#eq-5.55@L2946-L2952 | sum over the lattice points of Z_n
EDGE: def:G-n | source/paper.txt#eq-5.55@L2946-L2952 | indicator 1_{G^n(z)} and the normalization P[G^n(z)] > 0 (positivity from Prop 5.1)
EDGE: asm:setting | source/paper.txt#eq-5.55@L2946-L2952 | h random
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node. S3-03: P[G^n(z)] > 0 for all n >= 1 follows from Prop 5.1 (rate is a finite function). S3-17(b): cells are half-open squares in Lean (see def:Z-n); nu_n is a finite random sum, so I_Delta(nu_n) and nu_n(B) are measurable (S3-23(iii)).

NODE: def:Gamma-n
KIND: definition
TITLE: The events Gamma_n and Gamma = limsup Gamma_n (5.59)
STATEMENT_SOURCE: source/paper.txt#eq-5.59@L3058-L3066
PROOF_SOURCE: -
CONTRACT_ID: D.def.Gamma-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C > 1 a constant; Delta < 2 - alpha^2/2 - xi(Q-alpha); n in N
SOURCE_QUANTIFIERS: C, Delta; n
SOURCE_CONCLUSION: Gamma_n := { C^{-1} <= 1_{F_C} nu_n(B_{eps_4}(z_0)) <= C, I_Delta(nu_n) <= C }; Gamma := { Gamma_n occurs for infinitely many n } = limsup Gamma_n
CONSTANT_SCOPE: C depends only on (C_F, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:nu-n, eq:5.54, def:F-C
ROUTES: -
ROUTE_FOR: -
EDGE: def:nu-n | source/paper.txt#eq-5.59@L3058-L3062 | the measures nu_n
EDGE: eq:5.54 | source/paper.txt#eq-5.59@L3058-L3062 | the energy I_Delta(nu_n)
EDGE: def:F-C | source/paper.txt#eq-5.59@L3058-L3062 | the indicator 1_{F_C}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node. S3-23(iii): Gamma_n and Gamma are measurable (nu_n finite random sum). Symbol clash: C is both the F_C parameter and the Paley-Zygmund constant (L3052, tex:L2584); rename in Lean.

NODE: prop:5.1
KIND: proposition
TITLE: One-point estimate for G^n(z)
STATEMENT_SOURCE: source/paper.txt#prop-5.1@L2211-L2219
PROOF_SOURCE: source/paper.txt#proof-prop-5.1@L2515-L2517
CONTRACT_ID: D.prop.5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S = S_A(alpha,gamma) > 1 from Lemma 4.15 for K = A; s > S; K >= A chosen sufficiently large depending only on (s,alpha,gamma); beta in (0, xi(Q-alpha))
SOURCE_QUANTIFIERS: alpha, gamma, s, beta; K = K(s,alpha,gamma); for each z in A_{1/4,1/3}(0) and each n in N
SOURCE_CONCLUSION: P[G^n(z)] >= eps_n^{alpha^2/2 + beta + o_n(1)} with the rate of the o_n(1) depending only on (s,alpha,gamma)
CONSTANT_SCOPE: o_n(1) rate depends only on (s, alpha, gamma) (through K), not on z or n; also D through its normalization constant (S3-02(a))
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:S-threshold, def:K-choice, def:G-n, lem:5.5, lem:4.9
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#prop-5.1@L2211-L2219 | h, D, B_s of the standing setting
EDGE: def:S-threshold | source/paper.txt#prop-5.1@L2211-L2213 | S and the hypothesis s > S
EDGE: def:K-choice | source/paper.txt#prop-5.1@L2214-L2216 | K chosen depending only on s, alpha, gamma
EDGE: def:G-n | source/paper.txt#prop-5.1@L2217-L2218 | the event whose probability is bounded
EDGE: lem:5.5 | source/paper.txt#proof-prop-5.1@L2515-L2517 | P[G^n(z) intersect F_C] >= c eps_n^beta P[E^n(z)] gives P[G^n(z)] >= c eps_n^beta P[E^n(z)]
EDGE: lem:4.9 | source/paper.txt#proof-prop-5.1@L2515-L2517 | P[E^n(z)] = eps_n^{alpha^2/2+o_n(1)} (lower bound)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-02(a): Lean states it as exists r: N -> R with r -> 0 and eps_n^{alpha^2/2+beta+r n} <= P[G^n(z)] for n >= 1, r depending on (D,s,alpha,gamma,beta) not on z, n. Requires alpha < Q (xi(Q-alpha) > 0). Proof is two lines (immediate).

NODE: prop:5.2
KIND: proposition
TITLE: Two-point estimate for G^n(z) and G^n(w)
STATEMENT_SOURCE: source/paper.txt#prop-5.2@L2222-L2230
PROOF_SOURCE: source/paper.txt#proof-prop-5.2@L2797-L2799
CONTRACT_ID: D.prop.5.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S as above; s > S; K = K(s,alpha,gamma) as in Prop 5.1; z, w in A_{1/4,1/3}(0); m >= 3 [printed; AUTO-8 / S3-13: m >= 5] with abs(z-w) in [eps_{m+1}, eps_m]; n >= m+2
SOURCE_QUANTIFIERS: alpha, gamma, s, beta, K; z, w, m, n
SOURCE_CONCLUSION: P[G^n(z) intersect G^n(w)] <= eps_m^{-alpha^2/2 - xi(Q-alpha) + o_m(1)} P[G^n(z)] P[G^n(w)] with the rate of the o_m(1) depending only on (s,alpha,gamma)
CONSTANT_SCOPE: o_m(1) rate depends only on (s, alpha, gamma), not on n, z, w
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:S-threshold, def:K-choice, lem:5.11, lem:5.5
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#prop-5.2@L2222-L2230 | h, D of the standing setting
EDGE: def:S-threshold | source/paper.txt#prop-5.2@L2222-L2224 | S and s > S
EDGE: def:K-choice | source/paper.txt#prop-5.2@L2223-L2224 | K as chosen in Prop 5.1
EDGE: lem:5.11 | source/paper.txt#proof-prop-5.2@L2797-L2799 | upper bound for P[G^n(z) intersect G^n(w)] by eps_m^{-alpha^2/2-xi(Q-alpha)-o_m(1)} eps_n^{2 beta} P[E^n(z)] P[E^n(w)]
EDGE: lem:5.5 | source/paper.txt#proof-prop-5.2@L2797-L2799 | eps_n^{2 beta} P[E^n(z)] P[E^n(w)] <= c P[G^n(z)] P[G^n(w)] (lower bound for each factor)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-8 / S3-13 (F): the printed hypothesis m >= 3 is false for m = 3, 4 (the geometric claim used in Lemma 5.13 holds iff m >= 5); the Lean statement and the whole chain (Lemmas 5.11, 5.13, Remark 5.17) is for m >= 5, with Z_n inside B_{eps_6}(z_0). S3-02(c): the sign of o_m(1) is immaterial (two-sided rate; Lemma 5.11 prints -o_m(1)); use +r m with r: N -> R tending to 0. S3-15(v): the proof applies Lemma 5.5 with C = 2 since Lemma 5.5 needs C > 1.

NODE: prop:5.3
KIND: proposition
TITLE: Truncated one-point estimate
STATEMENT_SOURCE: source/paper.txt#prop-5.3@L2236-L2242
PROOF_SOURCE: source/paper.txt#proof-prop-5.3@L2825-L2826
CONTRACT_ID: D.prop.5.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S as above; s > S; K = K(s,alpha,gamma) as in Prop 5.1; C > 0
SOURCE_QUANTIFIERS: alpha, gamma, s, beta, C; z in A_{1/4,1/3}(0), n in N
SOURCE_CONCLUSION: P[G^n(z) intersect {D_h(partial B_{5/6}(0), partial B_{7/8}(0)) >= C}] >= c P[G^n(z)] with c depending only on (C, s, alpha, gamma)
CONSTANT_SCOPE: c depends only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:K-choice, def:F-C, lem:5.5, lem:5.16, prop:5.3#C-monotone
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#prop-5.3@L2236-L2242 | h, D of the standing setting
EDGE: def:K-choice | source/paper.txt#prop-5.3@L2236-L2238 | K as chosen in Prop 5.1
EDGE: def:F-C | source/paper.txt#prop-5.3@L2238-L2242 | the event F_C of (5.6)
EDGE: lem:5.5 | source/paper.txt#proof-prop-5.3@L2825-L2826 | lower bound P[G^n(z) intersect F_C] >= c eps_n^beta P[E^n(z)]
EDGE: lem:5.16 | source/paper.txt#proof-prop-5.3@L2825-L2826 | upper bound P[G^n(z)] <= c eps_n^beta P[E^n(z)]; the ratio gives (5.5)
EDGE: prop:5.3#C-monotone | source/paper.txt#proof-prop-5.3@L2825-L2826 | Lemma 5.5 is for C > 1 but Prop 5.3 is for every C > 0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-02(b): Prop 5.3 is for each C > 0 and Lemma 5.5 for C > 1; one line of monotonicity bridges them (prop:5.3#C-monotone).

NODE: prop:5.3#C-monotone
KIND: step
TITLE: Monotonicity F_C decreasing in C: from C > 1 to C > 0
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.3@L2825-L2826
PROOF_SOURCE: source/paper.txt#proof-prop-5.3@L2825-L2826
CONTRACT_ID: D.prop.5.3.C-monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C > 0; C' >= C
SOURCE_QUANTIFIERS: C, C'
SOURCE_CONCLUSION: F_{C'} subset F_C for C <= C'; hence P[G^n(z) intersect F_C] >= P[G^n(z) intersect F_{max(C,2)}] and Lemma 5.5 with C replaced by max(C,2) yields the bound for every C > 0
CONSTANT_SCOPE: constant depends on max(C,2), s, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:F-C
ROUTES: -
ROUTE_FOR: -
EDGE: def:F-C | source/paper.txt#proof-prop-5.3@L2825-L2826 | monotonicity in C of the event
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-02(b) (P). The source says 'Combine Lemmas 5.5 and 5.16' without noting the C > 1 versus C > 0 mismatch; audit repair: F_C superset F_{C'} for C <= C'. Same step is used in the proof of Prop 5.2 (Lemma 5.5 with C = 2, S3-15(v)).

NODE: lem:5.5
KIND: lemma
TITLE: Lower bound P[G^n(z) intersect F_C] >= c eps_n^beta P[E^n(z)]
STATEMENT_SOURCE: source/paper.txt#lem-5.5@L2314-L2319
PROOF_SOURCE: source/paper.txt#proof-lem-5.5@L2472-L2514
CONTRACT_ID: D.lem.5.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S = S_A(alpha,gamma); s > S; C > 1; F_C as in (5.6); K = K(s,alpha,gamma); z in A_{1/4,1/3}(0); n in N
SOURCE_QUANTIFIERS: alpha, gamma, s, beta, C; z, n
SOURCE_CONCLUSION: P[G^n(z) intersect F_C] >= c eps_n^beta P[E^n(z)], c depending only on (C, s, alpha, gamma) [the printed symbol is the bounded-below-by-a-constant-multiple relation]
CONSTANT_SCOPE: c depends only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:G-n, def:F-C, def:K-choice, lem:5.5#shifted-lower, lem:5.5#transfer
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.5@L2314-L2319 | h, D of the standing setting
EDGE: def:G-n | source/paper.txt#lem-5.5@L2314-L2319 | the event G^n(z)
EDGE: def:F-C | source/paper.txt#lem-5.5@L2314-L2319 | the event F_C
EDGE: def:K-choice | source/paper.txt#lem-5.5@L2314-L2316 | K = K(s,alpha,gamma)
EDGE: lem:5.5#shifted-lower | source/paper.txt#proof-lem-5.5@L2472-L2487 | conditional bound (5.20) averaged over h gives (5.21)
EDGE: lem:5.5#transfer | source/paper.txt#proof-lem-5.5@L2485-L2514 | absolute continuity of law(h~) and law(h) transfers (5.21) to P[G^n(z) intersect F_C]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Key estimate of Section 5.1 (spec section 6). S3-02(b): the printed C > 1 is bridged to C > 0 by prop:5.3#C-monotone. The statement printed 'with the implicit constant' in the preceding symbol; the relation is >= up to a constant.

NODE: lem:5.5#FC-invariance
KIND: step
TITLE: F_C(h~) = F_C(h) for h~ = h + X phi_{z,1}
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.5@L2478-L2480
PROOF_SOURCE: source/paper.txt#proof-lem-5.5@L2478-L2480
CONTRACT_ID: D.lem.5.5.FC-invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X in [0,R]; supp phi_{z,1} disjoint from the closed annulus A_{5/6,7/8}(0)
SOURCE_QUANTIFIERS: z, X
SOURCE_CONCLUSION: D_h(partial B_{5/6}(0), partial B_{7/8}(0)) = D_{h~}(partial B_{5/6}(0), partial B_{7/8}(0)); hence F_C = F_C(h~)
CONSTANT_SCOPE: deterministic
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:F-C, def:E-zj
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-5.5@L2478-L2480 | Weyl scaling Axiom III and the internal-metric form: minimal crossings stay in the closed annulus where phi_{z,1} = 0
EDGE: def:F-C | source/paper.txt#proof-lem-5.5@L2478-L2480 | the event F_C
EDGE: def:E-zj | source/paper.txt#proof-lem-5.5@L2478-L2480 | phi_{z,1} supported in A_{eps_1,4eps_1}(z) (condition 5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (invariance claim). S3-06: needs supp(phi_{z,1}) disjoint from the closed annulus A_{5/6,7/8}(0): phi_{z,1} supported in B_{0.38}(0) for abs(z) < 1/3; minimal crossings stay in the closed annulus, so no geodesics are needed.

NODE: lem:5.5#shifted-lower
KIND: step
TITLE: Averaging (5.20) over h: P[G^n(z; h~) intersect F_C(h~)] >= c eps_n^beta P[E^n(z)]
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.5@L2472-L2484
PROOF_SOURCE: source/paper.txt#proof-lem-5.5@L2472-L2484
CONTRACT_ID: D.lem.5.5.shifted-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R = R(s,alpha,gamma) as in Lemma 5.7; X uniform on [0,R] independent of h; h~ := h + X phi_{z,1}
SOURCE_QUANTIFIERS: z, n; X
SOURCE_CONCLUSION: P[G^n(z; h~) intersect F_C(h~)] >= P[G_{z,n}(h~) intersect E_low^n(z) intersect F_C] >= c eps_n^beta P[E_low^n(z) intersect F_C] >= c eps_n^beta P[E^n(z)]  (5.21)
CONSTANT_SCOPE: c depends only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.7, lem:5.6, lem:5.9, lem:5.5#FC-invariance, notn:5.4, asm:setting, def:K-choice, def:E-lower, def:G-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.7 | source/paper.txt#proof-lem-5.5@L2473-L2476 | conditional bound (5.20): P[G_{z,n}(h~) given h] >= c eps_n^beta on E_low^n(z)
EDGE: lem:5.6 | source/paper.txt#proof-lem-5.5@L2479-L2480 | E_low^n(z) subset E^n(z; h~): so G_{z,n}(h~) intersect E_low^n(z) is inside G^n(z; h~)
EDGE: lem:5.9 | source/paper.txt#proof-lem-5.5@L2481-L2484 | P[E_low^n(z) intersect F_C] >= c P[E^n(z)]
EDGE: lem:5.5#FC-invariance | source/paper.txt#proof-lem-5.5@L2478-L2480 | F_C(h~) = F_C so the intersection with F_C survives the shift
EDGE: notn:5.4 | source/paper.txt#proof-lem-5.5@L2472-L2484 | events with h~ in place of h
EDGE: asm:setting | source/paper.txt#proof-lem-5.5@L2472-L2484 | X independent of h; Fubini on Omega x [0,R]
EDGE: def:K-choice | source/paper.txt#proof-lem-5.5@L2473-L2476 | K = K(R, alpha, gamma) with R from Lemma 5.7 discharges the premise of Lemma 5.6 (K large depending on R)
EDGE: def:E-lower | source/paper.txt#proof-lem-5.5@L2472-L2484 | the truncation event E_low^n(z) on which Lemmas 5.6 and 5.7 apply
EDGE: def:G-n | source/paper.txt#proof-lem-5.5@L2481-L2484 | G^n(z; h~) contains G_{z,n}(h~) intersect E_low^n(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (reused intermediate claim; Fubini form). S3-06: 'Fubini form for Lean: on Omega x [0,R] with P tensor Leb(.)/R, X the coordinate' (S1-22); joint measurability of (omega,x) -> theta_omega(x) follows from Lipschitz in x. The proof cites '(5.38)' for (5.21) and (5.39) for (5.22): typos (S3-06, S3-16).

NODE: lem:5.5#rn-density
KIND: step
TITLE: Radon-Nikodym density (5.22) and its deterministic bounds on E^n(z; h~)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.5@L2485-L2499
PROOF_SOURCE: source/paper.txt#proof-lem-5.5@L2485-L2499
CONTRACT_ID: D.lem.5.5.rn-density
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X in [0,R]; h~ = h + X phi_{z,1}; on E^n(z; h~) condition 5 gives abs((h~, phi_{z,1})_grad) <= K
SOURCE_QUANTIFIERS: X fixed, then z, h~
SOURCE_CONCLUSION: conditionally on X, law(h~) is mutually absolutely continuous with law(h) with d law(h)/d law(h~) = M_X(h~) = exp(-X (h~, phi_{z,1})_grad + X^2/2 (phi_{z,1}, phi_{z,1})_grad); on E^n(z; h~), M_X is bounded above and below by deterministic constants depending only on (s,alpha,gamma), since (phi_{z,1}, phi_{z,1})_grad = (phi,phi)_grad and X in [0,R]
CONSTANT_SCOPE: bounds depend only on (s, alpha, gamma) via K and R
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2, def:E-zj, notn:5.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2 | source/paper.txt#proof-lem-5.5@L2485-L2491 | Cameron-Martin change of measure for the shift X phi_{z,1} (phi vanishes on the unit circle so the normalization is preserved)
EDGE: def:E-zj | source/paper.txt#proof-lem-5.5@L2493-L2497 | condition 5 of E_{z,1}(h~): abs((h~, phi_{z,1})_grad) <= K
EDGE: notn:5.4 | source/paper.txt#proof-lem-5.5@L2485-L2499 | E^n(z; h~)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Change-of-measure step (spec section 6). S3-06: RN formula verified by quadrature; M is evaluated at h~, not at h. Only the lower bound M_X >= e^{-RK} is needed here, the upper bound is used by Lemma 5.16. phi_{z,1} is smooth, compactly supported, vanishes on the unit circle so h~_1(0) = 0 is preserved (what Lemma A.2 needs).

NODE: lem:5.5#transfer
KIND: step
TITLE: Transfer from h~ back to h: P[G^n(z) intersect F_C] >= c P[G^n(z; h~) intersect F_C(h~)]
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.5@L2500-L2514
PROOF_SOURCE: source/paper.txt#proof-lem-5.5@L2500-L2514
CONTRACT_ID: D.lem.5.5.transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X independent of h; M_X bounded below on E^n(z; h~)
SOURCE_QUANTIFIERS: X, h
SOURCE_CONCLUSION: P[G^n(z) intersect F_C] = P[G^n(z) intersect F_C given X] = E[M_X 1_{G^n(z;h~) intersect F_C(h~)} given X] >= c P[G^n(z; h~) intersect F_C(h~) given X]; integrate over X to get the lemma
CONSTANT_SCOPE: c depends only on (s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.5#rn-density, lem:5.5#shifted-lower
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.5#rn-density | source/paper.txt#proof-lem-5.5@L2500-L2514 | lower bound on M_X on the event G^n(z;h~) which is inside E^n(z;h~)
EDGE: lem:5.5#shifted-lower | source/paper.txt#proof-lem-5.5@L2512-L2514 | (5.21) lower-bounds the right side
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. The printed proof says 'using (5.38)' for (5.21): typo (S3-16).

NODE: lem:5.6
KIND: lemma
TITLE: E_low^n(z) subset E^n(z; h + x phi_{z,1}) for all x in [0,R]
STATEMENT_SOURCE: source/paper.txt#lem-5.6@L2329-L2335
PROOF_SOURCE: source/paper.txt#proof-lem-5.6@L2337-L2358
CONTRACT_ID: D.lem.5.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R > 0; K sufficiently large depending only on (R,alpha,gamma); z in A_{1/4,1/3}(0); n in N
SOURCE_QUANTIFIERS: R; K; a.s.; for all x in [0,R] simultaneously
SOURCE_CONCLUSION: a.s. whenever E_low^n(z) occurs, E^n(z; h + x phi_{z,1}) occurs for each x in [0,R] (Notation 5.4); explicit sufficient thresholds K >= max{A, A e^{xi R}, A + R(1 or (phi,phi)_grad)}
CONSTANT_SCOPE: K depends only on (R, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:E-lower, notn:5.4, lem:5.6#unaffected, lem:5.6#weyl-comparison, lem:5.6#cond4, lem:5.6#cond6, lem:5.6#cond2-5
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.6@L2329-L2335 | a.s. statement about h, D
EDGE: def:E-lower | source/paper.txt#lem-5.6@L2329-L2335 | hypothesis event E_low^n(z)
EDGE: notn:5.4 | source/paper.txt#lem-5.6@L2329-L2335 | E^n(z; h + x phi_{z,1})
EDGE: lem:5.6#unaffected | source/paper.txt#proof-lem-5.6@L2337-L2346 | conditions other than 2, 4, 5, 6 and the events E_{z,0}, H_{z,0} are unaffected by the shift
EDGE: lem:5.6#weyl-comparison | source/paper.txt#proof-lem-5.6@L2347-L2350 | D_h <= D_{h + x phi} <= e^{xi R} D_h for x in [0,R]
EDGE: lem:5.6#cond4 | source/paper.txt#proof-lem-5.6@L2351-L2353 | condition 4 persists
EDGE: lem:5.6#cond6 | source/paper.txt#proof-lem-5.6@L2353-L2356 | condition 6 persists provided K >= A e^{xi R}
EDGE: lem:5.6#cond2-5 | source/paper.txt#proof-lem-5.6@L2355-L2358 | conditions 2 and 5 persist provided K >= A + R(1 or (phi,phi)_grad)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node; the proof is the five steps below. K is chosen after R (S3-01); R does not depend on K. Conditions 3, 7, 8, 9, 10 and E_{z,0}, H^in_{z,0}, H^out_{z,0} are unaffected by the shift (S3-04 G, see #unaffected). AUTO-4: condition 6 carries the weakened constant exp(xi A (log(eps_{j-1}/eps_j))^{3/4}); with it the threshold on K for condition 6 at j = 1 reads K >= A e^{xi R} times that factor of the Section 4 definition (log(eps_0/eps_1) = log(100/3) fixed), a constant dependent only on A, xi.

NODE: lem:5.6#unaffected
KIND: step
TITLE: Conditions unaffected by adding x phi_{z,1}: all but 2, 4, 5, 6, and E_{z,0}, H^out_{z,0}, H^in_{z,0}
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.6@L2337-L2346
PROOF_SOURCE: source/paper.txt#proof-lem-5.6@L2337-L2346
CONTRACT_ID: D.lem.5.6.unaffected
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi_{z,1} supported on A_{eps_1,4eps_1}(z), vanishing on the circles partial B_{eps_1}(z), partial B_{eps_0/3}(z), partial B_{eps_0}(z); x in R
SOURCE_QUANTIFIERS: z; x in [0,R] simultaneously
SOURCE_CONCLUSION: each of conditions 1, 3, 7, 8, 9, 10 of E_{z,1}, the events E_{z,0}, H^out_{z,0}, H^in_{z,0}, and the factor E_2^n(z) of E_low^n(z) = E_low^1(z) intersect E_2^n(z), occurs for h iff it occurs for h + x phi_{z,1}, for every x in R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj, def:H-zj, def:E-n, lem:4.4, lem:4.5, lem:4.6, eq:4.10
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#proof-lem-5.6@L2337-L2342 | conditions 1-10 of E_{z,1}: which depend on h only through circles or regions where phi_{z,1} = 0
EDGE: def:H-zj | source/paper.txt#proof-lem-5.6@L2342-L2346 | H^out_{z,0}, H^in_{z,0} are unaffected
EDGE: lem:4.4 | source/paper.txt#proof-lem-5.6@L2341-L2342 | for condition 7, the RN derivative is a.s. determined by the boundary trace (Lemma 4.4)
EDGE: lem:4.5 | source/paper.txt#proof-lem-5.6@L2337-L2346 | fields h^out, h^in and the conditional probability of condition 10 depend only on traces unchanged by phi_{z,1}
EDGE: lem:4.6 | source/paper.txt#proof-lem-5.6@L2337-L2346 | events H_{z,j} determined modulo constants by the annulus field
EDGE: def:E-n | source/paper.txt#proof-lem-5.6@L2337-L2346 | E_low^n(z) = E_low^1(z) intersect E_2^n(z): Lemma 5.6 concludes for the whole E^n(z; h + x phi)
EDGE: eq:4.10 | source/paper.txt#proof-lem-5.6@L2337-L2346 | E_2^n(z) is determined by h on A_{eps_n,eps_1}(z), where phi_{z,1} vanishes and h_{eps_1}(z) is unchanged
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-04 (G) for conditions 7 and 10, as before (the paper uses Lemma 4.4 for condition 7 and never mentions condition 10; fix everywhere-defined measurable versions, show invariance for all x simultaneously, Weyl scaling simultaneous in x; about 150-250 lines on top of S2). Additionally the source proof never states that E_2^n(z) is unaffected (the lemma concludes E^n(z; h + x phi) but the proof treats only E_{z,1}, E_{z,0}, H^out, H^in); this is supplied only by (4.10) and recorded here as part of the same gap.

NODE: lem:5.6#weyl-comparison
KIND: step
TITLE: Weyl comparison (5.9): D_h <= D_{h + x phi_{z,1}} <= e^{xi R} D_h
STATEMENT_SOURCE: source/paper.txt#eq-5.9@L2347-L2350
PROOF_SOURCE: source/paper.txt#eq-5.9@L2347-L2350
CONTRACT_ID: D.lem.5.6.weyl-comparison
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi_{z,1} takes values in [0,1]; x in [0,R]
SOURCE_QUANTIFIERS: a.s.; for all u, v and all x in [0,R] simultaneously
SOURCE_CONCLUSION: a.s., D_h(u,v) <= D_{h + x phi_{z,1}}(u,v) <= e^{xi R} D_h(u,v) for all u, v in C and x in [0,R]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-5.9@L2347-L2350 | Axiom III (Weyl scaling), used simultaneously in the shift function (S1-13.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step; deterministic consequence of Axiom III once the a.s. event is fixed. S3 conventions: Axiom III is simultaneous in the function f.

NODE: lem:5.6#cond4
KIND: step
TITLE: Condition 4 (annulus lower bound) persists under x phi_{z,1}
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.6@L2351-L2353
PROOF_SOURCE: source/paper.txt#proof-lem-5.6@L2351-L2353
CONTRACT_ID: D.lem.5.6.cond4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_low^n(z); x in [0,R]
SOURCE_QUANTIFIERS: x in [0,R]
SOURCE_CONCLUSION: condition 4 of E_low_{z,1} (a lower bound for D_h-distances) implies condition 4 of E_{z,1}(h + x phi_{z,1}); h_{eps_1}(z) unchanged since phi vanishes on partial B_{eps_1}(z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.6#weyl-comparison, def:E-zj
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.6#weyl-comparison | source/paper.txt#proof-lem-5.6@L2351-L2353 | D_{h+x phi} >= D_h
EDGE: def:E-zj | source/paper.txt#proof-lem-5.6@L2351-L2353 | condition 4 only involves a lower bound for D_h(partial B_{2eps_j}, partial B_{3eps_j}) in terms of eps_j^{xi Q} e^{xi h_{eps_j}(z)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. S3-04 verification: D_{h+x phi} >= D_h as phi, x >= 0 and h_{eps_1}(z) unchanged.

NODE: lem:5.6#cond6
KIND: step
TITLE: Condition 6 (diameter upper bound) persists under x phi_{z,1} when K >= A e^{xi R}
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.6@L2353-L2356
PROOF_SOURCE: source/paper.txt#proof-lem-5.6@L2353-L2356
CONTRACT_ID: D.lem.5.6.cond6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_low^n(z); x in [0,R]; K >= A e^{xi R}
SOURCE_QUANTIFIERS: x in [0,R]
SOURCE_CONCLUSION: condition 6 of E_low_{z,1} implies condition 6 of E_{z,1}(h + x phi_{z,1}) with constant K: sup over u, v in A_{eps_1,eps_0/3}(z) of D_{h+x phi}(u,v; A_{eps_1,eps_0/3}(z)) <= K eps_0^{xi Q} e^{xi h_{eps_0}(z)} (j = 1)
CONSTANT_SCOPE: K depends on R, A, xi
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.6#weyl-comparison, def:E-zj
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.6#weyl-comparison | source/paper.txt#proof-lem-5.6@L2353-L2356 | internal metric scales by at most e^{xi R} (internal-metric form of Weyl scaling)
EDGE: def:E-zj | source/paper.txt#proof-lem-5.6@L2353-L2356 | condition 6 of E_{z,1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-4: condition 6 is weakened by the factor exp(xi A (log(eps_{j-1}/eps_j))^{3/4}) (repair R-a of S2-F2); for j = 1 this is the fixed constant exp(xi A (log(100/3))^{3/4}), so the threshold on K reads K >= A e^{xi R} (times that constant, depending only on A, xi); the argument is unchanged. S3-04 item 6 verified with h_{eps_0}(z) unchanged.

NODE: lem:5.6#cond2-5
KIND: step
TITLE: Conditions 2 and 5 persist under x phi_{z,1} when K >= A + R(1 or (phi,phi)_grad)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.6@L2355-L2358
PROOF_SOURCE: source/paper.txt#proof-lem-5.6@L2355-L2358
CONTRACT_ID: D.lem.5.6.cond2-5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_low^n(z); x in [0,R]; K >= A + R max(1, (phi,phi)_grad); L = log(eps_0/eps_1) so that L^{3/4} > 1
SOURCE_QUANTIFIERS: x in [0,R]
SOURCE_CONCLUSION: condition 2 (circle averages h_r(z), r not among eps_j) and condition 5 (abs((h, phi_{z,1})_grad) <= K) of E_{z,1} persist: the circle averages move by x avg_r(phi) in [0,R], and (h + x phi, phi_{z,1})_grad changes by at most R (phi,phi)_grad
CONSTANT_SCOPE: K depends on R, A, (phi,phi)_grad
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj, lem:5.6#weyl-comparison
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#proof-lem-5.6@L2355-L2358 | conditions 2 and 5 of E_{z,1} with constant K
EDGE: lem:5.6#weyl-comparison | source/paper.txt#proof-lem-5.6@L2355-L2358 | phi_{z,1} takes values in [0,1] and conformal invariance (phi_{z,1}, phi_{z,1})_grad = (phi,phi)_grad
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. The printed proof says 'conditions 2 and 6 ... imply the corresponding conditions'; the second condition is 5 (the Dirichlet inner product), a misprint (S3-04 verification, tex ref label). S3-04: K L^{3/4} >= A L^{3/4} + R with L^{3/4} = 2.56 > 1, so K >= A + R suffices for condition 2 (check chk_elower_constants).

NODE: lem:5.7
KIND: lemma
TITLE: Conditional probability of G_{z,n}(h + X phi_{z,1}) given h on E_low^n(z)
STATEMENT_SOURCE: source/paper.txt#lem-5.7@L2360-L2364
PROOF_SOURCE: source/paper.txt#proof-lem-5.7@L2391-L2429
CONTRACT_ID: D.lem.5.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > S; there exists R = R(s,alpha,gamma) > 0; X uniform on [0,R] independent of h; z in A_{1/4,1/3}(0); n in N
SOURCE_QUANTIFIERS: s, alpha, gamma; R; X; z, n
SOURCE_CONCLUSION: on E_low^n(z), a.s. P[G_{z,n}(h + X phi_{z,1}) given h] >= c eps_n^beta with a deterministic constant c depending only on (s,alpha,gamma), and R independent of K
CONSTANT_SCOPE: R and c depend only on (s, alpha, gamma); R does not depend on K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:S-threshold, def:E-lower, lem:5.7#theta0-bound, lem:5.7#theta-upper, lem:5.7#measure-lower, lem:5.7#R-choice
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.7@L2360-L2364 | h, D of the standing setting; X independent
EDGE: def:S-threshold | source/paper.txt#lem-5.7@L2360-L2361 | s > S
EDGE: def:E-lower | source/paper.txt#lem-5.7@L2362-L2364 | truncation on E_low^n(z) (K = A), not E^n(z)
EDGE: lem:5.7#theta0-bound | source/paper.txt#proof-lem-5.7@L2391-L2397 | theta(0) in [S^{-1}, S]
EDGE: lem:5.7#theta-upper | source/paper.txt#proof-lem-5.7@L2397-L2405 | upper bound theta' <= xi S e^{xi x}
EDGE: lem:5.7#measure-lower | source/paper.txt#proof-lem-5.7@L2405-L2415 | conditional probability >= eps_n^beta/(xi S R e^{xi R}) for s in [theta(0), theta(R) - eps_n^beta]
EDGE: lem:5.7#R-choice | source/paper.txt#proof-lem-5.7@L2415-L2429 | choice of R with theta(R) >= s+1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. S3-05: the proof of 5.7 cites 'Lemma 5.14' / (eqn-dist-interval) for the lower derivative bound; it is Lemma 5.8 (mis-reference); the integral of e^{xi x} is (e^{xi R}-1)/xi, the printed (e^{xi R}-1) drops 1/xi (absorbed in c). Joint measurability of (omega,x) -> theta_omega(x) by Lipschitz-in-x (S1-22). AUTO-4 is absorbed in Lemma 4.15 (used for theta(0)).

NODE: lem:5.7#theta0-bound
KIND: step
TITLE: theta(0) = D_h(0, B_{eps_n}(z)) in [S^{-1}, S] on E_low^n(z) (5.14)
STATEMENT_SOURCE: source/paper.txt#eq-5.14@L2391-L2397
PROOF_SOURCE: source/paper.txt#eq-5.14@L2391-L2397
CONTRACT_ID: D.lem.5.7.theta0-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_low^n(z) occurs; theta(x) := D_{h + x phi_{z,1}}(0, B_{eps_n}(z))
SOURCE_QUANTIFIERS: z, n
SOURCE_CONCLUSION: theta(0) = D_h(0, B_{eps_n}(z)) in [S^{-1}, S]
CONSTANT_SCOPE: S = S_A(alpha,gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.15, def:S-threshold, def:E-lower
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.15 | source/paper.txt#eq-5.14@L2392-L2397 | (4.47) with K = A
EDGE: def:S-threshold | source/paper.txt#eq-5.14@L2392-L2397 | the constant S
EDGE: def:E-lower | source/paper.txt#eq-5.14@L2391-L2397 | the event E_low^n(z) is the K = A event
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (application of a cited lemma with premises discharged: K = A). Note 0 in A_{eps_n,eps_0}(z) requires abs(z) < 1/3 (open annulus; S3 conventions, chk_E_dist_geometry).

NODE: lem:5.7#theta-upper
KIND: step
TITLE: Upper derivative bound theta'(x) <= xi S e^{xi x} (5.15)
STATEMENT_SOURCE: source/paper.txt#eq-5.15@L2397-L2405
PROOF_SOURCE: source/paper.txt#eq-5.15@L2397-L2405
CONTRACT_ID: D.lem.5.7.theta-upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi_{z,1} <= 1; x < y
SOURCE_QUANTIFIERS: a.s.; Lebesgue-a.e. x >= 0
SOURCE_CONCLUSION: theta(y) <= e^{xi(y-x)} theta(x) for x < y, hence theta'(x) <= xi theta(x) <= xi e^{xi x} theta(0) <= xi S e^{xi x} for Lebesgue-a.e. x
CONSTANT_SCOPE: deterministic
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:5.7#theta0-bound, lem:5.8
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-5.15@L2397-L2405 | Weyl scaling Axiom III: D_{h+y phi} <= e^{xi(y-x)} D_{h+x phi} since phi <= 1
EDGE: lem:5.7#theta0-bound | source/paper.txt#eq-5.15@L2397-L2405 | theta(0) <= S
EDGE: lem:5.8 | source/paper.txt#eq-5.15@L2397-L2405 | theta is locally Lipschitz, so differentiable a.e.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. S3-05(a) re-derived.

NODE: lem:5.7#measure-lower
KIND: step
TITLE: Conditional probability >= eps_n^beta/(xi S R e^{xi R}) (5.16)
STATEMENT_SOURCE: source/paper.txt#eq-5.16@L2405-L2414
PROOF_SOURCE: source/paper.txt#eq-5.16@L2405-L2414
CONTRACT_ID: D.lem.5.7.measure-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R > 0; s in [theta(0), theta(R) - eps_n^beta]; X uniform on [0,R]
SOURCE_QUANTIFIERS: R; s; n
SOURCE_CONCLUSION: the Lebesgue measure of {x in [0,R]: theta(x) in [s, s + eps_n^beta]} is at least xi^{-1} S^{-1} e^{-xi R} eps_n^beta, so P[G_{z,n}(h + X phi_{z,1}) given h] = P[theta(X) in [s,s+eps_n^beta] given h] >= eps_n^beta / (xi S R e^{xi R})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.7#theta-upper, lem:5.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.7#theta-upper | source/paper.txt#eq-5.16@L2405-L2411 | FTC with theta' <= xi S e^{xi R} on [0,R]
EDGE: lem:5.8 | source/paper.txt#eq-5.16@L2405-L2411 | theta continuous strictly increasing, so the level sets of the window are intervals
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (Lebesgue-measure/FTC claim). S3-05(b),(c) re-derived and numerically checked (chk_theta_measure).

NODE: lem:5.7#R-choice
KIND: step
TITLE: Choice of R = R(s,alpha,gamma) with theta(R) >= s + 1
STATEMENT_SOURCE: source/paper.txt#eq-5.17@L2415-L2429
PROOF_SOURCE: source/paper.txt#eq-5.17@L2415-L2429
CONTRACT_ID: D.lem.5.7.R-choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > S; integration of (5.12) from 0 to R; c0 from Lemma 4.14
SOURCE_QUANTIFIERS: s, alpha, gamma; then R
SOURCE_CONCLUSION: theta(R) >= theta(0) + c eps_1^{xi Q} e^{xi h_{eps_1}(z)} (e^{xi R} - 1) >= S^{-1} + c c0 (e^{xi R} - 1); R := xi^{-1} log(1 + (s + 1 - S^{-1}) xi/(c c0)) gives theta(R) >= s + 1; since eps_n^beta <= 1, s in [theta(0), theta(R) - eps_n^beta]
CONSTANT_SCOPE: R depends only on (s, alpha, gamma), not on K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.8, lem:4.14, lem:5.7#theta0-bound, def:S-threshold
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.8 | source/paper.txt#eq-5.17@L2415-L2422 | (5.12) integrated from 0 to R
EDGE: lem:4.14 | source/paper.txt#eq-5.17@L2423-L2425 | eps_1^{xi Q} e^{xi h_{eps_1}(z)} >= c0(alpha,gamma) (a deterministic constant; eps_1 is a universal constant)
EDGE: lem:5.7#theta0-bound | source/paper.txt#eq-5.17@L2423-L2427 | theta(0) >= S^{-1}
EDGE: def:S-threshold | source/paper.txt#eq-5.17@L2425-L2429 | s > S ensures s >= theta(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter-choice step (R). S3-05(d). The proof says 'By integrating (5.12) from Lemma 5.14': it is Lemma 5.8. Uses s > S only for theta(0) <= S < s (S3-01).

NODE: lem:5.8
KIND: lemma
TITLE: Derivative of theta(x) = D_{h + x phi_{z,m}}(0, B_{eps_n}(z))
STATEMENT_SOURCE: source/paper.txt#lem-5.8@L2370-L2379
PROOF_SOURCE: source/paper.txt#proof-lem-5.8@L2380-L2389
CONTRACT_ID: D.lem.5.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in A_{1/4,1/3}(0); n, m in N with m <= n; theta(x) := D_{h + x phi_{z,m}}(0, B_{eps_n}(z)) for x >= 0
SOURCE_QUANTIFIERS: z, n, m; a.s.; Lebesgue-a.e. x >= 0
SOURCE_CONCLUSION: a.s. theta is strictly increasing and locally Lipschitz continuous and, on E^m(z) (K arbitrary), a.s. theta'(x) >= c e^{xi x} eps_m^{xi Q} e^{xi h_{eps_m}(z)} for Lebesgue-a.e. x >= 0, with c deterministic depending only on (alpha,gamma), not on K
CONSTANT_SCOPE: c depends only on (alpha, gamma), not on K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:5.8#apply-2.5, lem:5.8#cond4
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.8@L2370-L2379 | h, D of the standing setting
EDGE: lem:5.8#apply-2.5 | source/paper.txt#proof-lem-5.8@L2380-L2383 | strict monotonicity, Lipschitz, and theta' >= xi e^{xi x} D_h(partial B_{2eps_m}, partial B_{3eps_m})
EDGE: lem:5.8#cond4 | source/paper.txt#proof-lem-5.8@L2383-L2389 | condition 4 bounds the right side from below
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. S3-05(iv): c' in eps_1^{xi Q} e^{xi h_{eps_1}(z)} >= c' is trivially eps_1^{xi(Q-alpha+chi(1))} for the fixed eps_1. The proof of Lemma 5.7 cites this as 'Lemma 5.14'/(5.12) (mis-reference). Cross-slice: Lemma 2.5 is owned by slice B.

NODE: lem:5.8#apply-2.5
KIND: application
TITLE: Lemma 2.5 applied with K1 = closed B_{eps_n}(z), K2 = {0}, A = closed A_{2eps_m,3eps_m}(z)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.8@L2380-L2383
PROOF_SOURCE: source/paper.txt#proof-lem-5.8@L2380-L2383
CONTRACT_ID: D.lem.5.8.apply-2.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in A_{1/4,1/3}(0); m <= n; phi_{z,m} = 1 on the closed annulus A_{2eps_m,3eps_m}(z)
SOURCE_QUANTIFIERS: z, n, m
SOURCE_CONCLUSION: premises of Lemma 2.5 are discharged: K1 = cl B_{eps_n}(z) is compact in the bounded component of C minus A (since m <= n, cl B_{eps_n}(z) subset B_{2eps_m}(z)); K2 = {0} lies in the unbounded component (abs(z) > 1/4 > 3 eps_m); phi_{z,m} in [0,1] with phi_{z,m} = 1 on A. Conclusion (5.13): theta strictly increasing, locally Lipschitz and theta'(x) >= xi e^{xi x} D_h(partial B_{2eps_m}(z), partial B_{3eps_m}(z)) for Lebesgue-a.e. x >= 0
CONSTANT_SCOPE: deterministic given h
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.5, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.5 | source/paper.txt#proof-lem-5.8@L2380-L2383 | theta' >= xi e^{xi x} D_h(inner, outer boundary of A) (2.10)
EDGE: asm:setting | source/paper.txt#proof-lem-5.8@L2380-L2383 | D_h of the standing setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Application step (spec section 6). S3-05(iii): the paper takes the OPEN annulus A_{2eps_m,3eps_m}(z); Lemma 2.5 needs the closed annulus (phi_{z,m} = 1 on the closure by continuity), round-annulus case (S1-19), and the weighted-length route (S1-20, AUTO-5) avoids geodesics. theta is the infimum over curves from cl B_{eps_n}(z) to 0 (endpoints free).

NODE: lem:5.8#cond4
KIND: step
TITLE: Condition 4 gives D_h(partial B_{2eps_m}, partial B_{3eps_m}) >= A^{-1} eps_m^{xi Q} e^{xi h_{eps_m}(z)}
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.8@L2383-L2389
PROOF_SOURCE: source/paper.txt#proof-lem-5.8@L2383-L2389
CONTRACT_ID: D.lem.5.8.cond4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^m(z) occurs (so E_{z,m} occurs)
SOURCE_QUANTIFIERS: z, m
SOURCE_CONCLUSION: on E^m(z): xi e^{xi x} D_h(partial B_{2eps_m}(z), partial B_{3eps_m}(z)) >= xi A^{-1} e^{xi x} eps_m^{xi Q} e^{xi h_{eps_m}(z)}; so (5.12) with c = xi/A
CONSTANT_SCOPE: c depends only on (alpha, gamma) (A depends only on alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj, def:E-n, lem:5.8#apply-2.5
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#proof-lem-5.8@L2383-L2389 | condition 4 of E_{z,m}: D_h(partial B_{2eps_j}, partial B_{3eps_j}) >= A^{-1} eps_j^{xi Q} e^{xi h_{eps_j}(z)}
EDGE: def:E-n | source/paper.txt#proof-lem-5.8@L2383-L2389 | E^m(z) subset E_{z,m}
EDGE: lem:5.8#apply-2.5 | source/paper.txt#proof-lem-5.8@L2383-L2389 | (5.13) lower bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (key estimate (5.12)).

NODE: lem:5.9
KIND: lemma
TITLE: Comparison P[E_low^n(z) intersect F_C] >= c P[E^n(z)]
STATEMENT_SOURCE: source/paper.txt#lem-5.9@L2435-L2441
PROOF_SOURCE: source/paper.txt#proof-lem-5.9@L2463-L2471
CONTRACT_ID: D.lem.5.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C > 0; K = K(s,alpha,gamma); z in A_{1/4,1/3}(0); n in N
SOURCE_QUANTIFIERS: C, s, alpha, gamma; z, n
SOURCE_CONCLUSION: P[E_low^n(z) intersect F_C] >= c P[E^n(z)] with c depending only on (C, s, alpha, gamma)
CONSTANT_SCOPE: c depends only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:E-lower, def:F-C, lem:5.10, lem:5.9#determined, lem:5.9#conditional
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.9@L2435-L2441 | h, D of the standing setting
EDGE: def:E-lower | source/paper.txt#lem-5.9@L2435-L2441 | E_low^n(z)
EDGE: def:F-C | source/paper.txt#lem-5.9@L2435-L2441 | F_C of (5.6)
EDGE: lem:5.10 | source/paper.txt#proof-lem-5.9@L2468-L2471 | P[E_low^1(z) intersect F_C] >= c bounded below
EDGE: lem:5.9#determined | source/paper.txt#proof-lem-5.9@L2463-L2464 | E_low^1(z) intersect F_C is determined by h restricted to C minus B_{eps_1}(z)
EDGE: lem:5.9#conditional | source/paper.txt#proof-lem-5.9@L2464-L2468 | Lemma 4.11 with m = 1 gives the conditional probability bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. n = 1 is Lemma 5.10; general n follows from the product structure E_low^n = E_low^1 intersect E_2^n and E^n(z) subset E_2^n(z).

NODE: lem:5.9#determined
KIND: step
TITLE: E_low^1(z) intersect F_C is a.s. determined by h restricted to C minus B_{eps_1}(z), and is contained in E_{z,1}
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.9@L2463-L2464
PROOF_SOURCE: source/paper.txt#proof-lem-5.9@L2463-L2464
CONTRACT_ID: D.lem.5.9.determined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in A_{1/4,1/3}(0)
SOURCE_QUANTIFIERS: z, C
SOURCE_CONCLUSION: E_low^1(z) intersect F_C is an element of sigma(h restricted to C minus B_{eps_1}(z)) (a.s.), and is a subset of E_{z,1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3, def:F-C, def:E-lower
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#proof-lem-5.9@L2463-L2464 | E_{z,j} is determined by (h - h_{eps_{j-1}}(z)) on A_{eps_j,eps_{j-1}/3}(z)
EDGE: def:F-C | source/paper.txt#proof-lem-5.9@L2463-L2464 | F_C is determined by h on A_{5/6,7/8}(0), which is disjoint from B_{eps_1}(z)
EDGE: def:E-lower | source/paper.txt#proof-lem-5.9@L2463-L2464 | E_low^1(z) subset E_{z,1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (measurability / sigma-algebra determination claim). The printed proof cites Lemma 4.3 only; the F_C part is locality (Axiom II) as in the proof of Lemma 5.10 (S3-10(a) type conventions: events as functionals of the restricted field).

NODE: lem:5.9#conditional
KIND: step
TITLE: Conditional probability bound P[E_2^n(z) given h restricted to C minus B_{eps_1}(z)] 1_{E_low^1 cap F_C} >= c P[E_2^n(z)] 1_{E_low^1 cap F_C}
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.9@L2464-L2468
PROOF_SOURCE: source/paper.txt#proof-lem-5.9@L2464-L2471
CONTRACT_ID: D.lem.5.9.conditional
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Lemma 4.11 with m = 1
SOURCE_QUANTIFIERS: z, n
SOURCE_CONCLUSION: a.s. P[E_2^n(z) given h restricted to C minus B_{eps_1}(z)] 1_{E_low^1(z) cap F_C} >= c P[E_2^n(z)] 1_{E_low^1(z) cap F_C}; taking expectations and using Lemma 5.10: P[E_low^n(z) cap F_C] >= c P[E_2^n(z)] >= c P[E^n(z)]
CONSTANT_SCOPE: c depends only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.11, lem:5.9#determined, lem:5.10
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.11 | source/paper.txt#proof-lem-5.9@L2464-L2467 | (4.14) with m = 1: multiscale conditional lower bound
EDGE: lem:5.9#determined | source/paper.txt#proof-lem-5.9@L2463-L2468 | the conditioning sigma-algebra contains the event
EDGE: lem:5.10 | source/paper.txt#proof-lem-5.9@L2468-L2471 | P[E_low^1(z) cap F_C] >= c
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (reused intermediate claim). S3-07: the printed Lemma 4.11 conditions on h restricted to C minus B_{eps_{m-1}}(z) but its proof ends with C minus B_{eps_m}(z); the version needed here is the latter (cross-reference to S2: printed (4.14) lower is a typo, otherwise 1_{E_{z,m}} is not measurable w.r.t. the conditioning sigma-algebra).

NODE: lem:5.10
KIND: lemma
TITLE: P[E_low^1(z) intersect F_C] >= c uniformly in z in A_{1/4,1/3}(0)
STATEMENT_SOURCE: source/paper.txt#lem-5.10@L2442-L2447
PROOF_SOURCE: source/paper.txt#proof-lem-5.10@L2453-L2462
CONTRACT_ID: D.lem.5.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C > 0; K = A; z in A_{1/4,1/3}(0)
SOURCE_QUANTIFIERS: C, alpha, gamma; z
SOURCE_CONCLUSION: P[E_low^1(z) intersect F_C] >= c with c depending only on (C, alpha, gamma)
CONSTANT_SCOPE: c depends only on (C, alpha, gamma), uniform in z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:E-lower, def:F-C, lem:5.10#one-point, lem:5.10#FC-positive, lem:5.10#markov-ac
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.10@L2442-L2447 | h, D of the standing setting
EDGE: def:E-lower | source/paper.txt#lem-5.10@L2442-L2447 | E_low^1(z)
EDGE: def:F-C | source/paper.txt#lem-5.10@L2442-L2447 | F_C
EDGE: lem:5.10#one-point | source/paper.txt#proof-lem-5.10@L2453-L2455 | P[E_low^1(z)] >= c0(alpha,gamma) and E_low^1(z) determined by h on B_{1/3}(z)
EDGE: lem:5.10#FC-positive | source/paper.txt#proof-lem-5.10@L2455-L2458 | F_C locally determined and P[F_C] > 0
EDGE: lem:5.10#markov-ac | source/paper.txt#proof-lem-5.10@L2459-L2462 | conditional law of h on B_{2/3}(0) given h on A_{5/6,7/8}(0) is mutually absolutely continuous with the marginal
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-07 (G). The proof gives only P[E_low^1(z) cap F_C] > 0 for each z (via mutual absolute continuity), not a z-uniform constant, which Lemma 5.9/5.5 need for ALL z. Audit repair (unique shape, z-independent kernel; 300-500 lines): let M(h_A, .) be the RN density of the conditional law of h on B_{2/3}(0) given h on A w.r.t. its marginal (independent of z); choose delta, eta with eta = c0/2 and P[F_C cap {P[M < delta] < eta}] > 0; then for every z, P[E_low^1(z) cap F_C] >= delta (c0 - eta) P[F_C cap ...] > 0 uniformly. Not supplied here. The annulus A_{5/6,7/8} is OPEN: the trace on partial B_{5/6} is not sigma(h on A)-measurable; use the closed-annulus sigma-field.

NODE: lem:5.10#one-point
KIND: step
TITLE: P[E_low^1(z)] >= c0(alpha,gamma), E_low^1(z) determined by h on B_{1/3}(z)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.10@L2453-L2455
PROOF_SOURCE: source/paper.txt#proof-lem-5.10@L2453-L2455
CONTRACT_ID: D.lem.5.10.one-point
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K = A; z in A_{1/4,1/3}(0)
SOURCE_QUANTIFIERS: z
SOURCE_CONCLUSION: by (4.10) the event E_low^1(z) is a.s. determined by the restriction of h to B_{1/3}(z), which is contained in B_{2/3}(0); by Lemma 4.9 (K = A) P[E_low^1(z)] >= c0(alpha,gamma) > 0
CONSTANT_SCOPE: c0 depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.10, lem:4.9, def:E-lower
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.10 | source/paper.txt#proof-lem-5.10@L2453-L2454 | E^n(z) in sigma(h restricted to A_{eps_n,eps_0}(z)), in particular determined on B_{1/3}(z)
EDGE: lem:4.9 | source/paper.txt#proof-lem-5.10@L2454-L2455 | one-point lower bound with n = 1, K = A
EDGE: def:E-lower | source/paper.txt#proof-lem-5.10@L2453-L2455 | E_low^1(z) is the K = A event
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (application with K = A, plus a determination claim).

NODE: lem:5.10#FC-positive
KIND: step
TITLE: F_C is locally determined by h on A_{5/6,7/8}(0) and P[F_C] > 0
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.10@L2455-L2458
PROOF_SOURCE: source/paper.txt#proof-lem-5.10@L2455-L2458
CONTRACT_ID: D.lem.5.10.FC-positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C > 0
SOURCE_QUANTIFIERS: C
SOURCE_CONCLUSION: by locality of the metric (Axiom II), F_C is a.s. determined by h restricted to A_{5/6,7/8}(0); adding a large smooth bump supported in A_{5/6,7/8}(0) changes the law of h absolutely continuously and makes D_h(partial B_{5/6}, partial B_{7/8}) >= C; hence P[F_C] > 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:A.2, def:F-C
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-lem-5.10@L2455-L2458 | Axiom II (locality) and Axiom III (Weyl scaling) of the metric
EDGE: lem:A.2 | source/paper.txt#proof-lem-5.10@L2456-L2458 | adding a smooth bump is an absolutely continuous change of the law of h
EDGE: def:F-C | source/paper.txt#proof-lem-5.10@L2455-L2458 | the event F_C
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (measurability/locality claim and positivity). S3-07 [P, about 15 lines]: a bump supported in the OPEN annulus vanishes near the circles; use D_{h+f}(partial B_{5/6}, partial B_{7/8}) >= e^{xi f0} D_h(plateau shell circles) with f = f0 on a plateau shell, D_h(shell) > 0 a.s. Measurability of F_C itself is S3-03.

NODE: lem:5.10#markov-ac
KIND: step
TITLE: Conditional law of h on B_{2/3}(0) given h on A_{5/6,7/8}(0) is mutually absolutely continuous with the marginal
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.10@L2459-L2462
PROOF_SOURCE: source/paper.txt#proof-lem-5.10@L2459-L2462
CONTRACT_ID: D.lem.5.10.markov-ac
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h whole-plane GFF normalized at the unit circle
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: a.s. the conditional law of h restricted to B_{2/3}(0) given h restricted to A_{5/6,7/8}(0) is mutually absolutely continuous with respect to the marginal law of h restricted to B_{2/3}(0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1, lem:A.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1 | source/paper.txt#proof-lem-5.10@L2459-L2461 | Markov property of the GFF (restatement of [GMS19, Lemma 2.2])
EDGE: lem:A.2 | source/paper.txt#proof-lem-5.10@L2459-L2461 | Cameron-Martin: the conditional mean is a.s. a harmonic function of finite Dirichlet energy on B_{2/3}(0) (the gap A_{2/3,5/6} separates)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-07 (G). The paper states this in one line ('By the Markov property of the GFF'); the Lemma A.1 plus Cameron-Martin argument is about 300-500 lines in Lean (the RN lemma); see lem:5.10 for the z-uniformity repair that consumes this kernel.

NODE: lem:5.11
KIND: lemma
TITLE: Two-point estimate for P[G^n(z) intersect G^n(w)] against eps_n^{2 beta} P[E^n(z)] P[E^n(w)]
STATEMENT_SOURCE: source/paper.txt#lem-5.11@L2522-L2530
PROOF_SOURCE: source/paper.txt#proof-lem-5.11@L2719-L2796
CONTRACT_ID: D.lem.5.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w in A_{1/4,1/3}(0); m >= 3 [printed; AUTO-8 / S3-13: m >= 5] with abs(z-w) in [eps_{m+1}, eps_m]; n >= m+2; s > S, K = K(s,alpha,gamma)
SOURCE_QUANTIFIERS: s, alpha, gamma, beta; z, w, m, n
SOURCE_CONCLUSION: P[G^n(z) intersect G^n(w)] <= eps_m^{-alpha^2/2 - xi(Q-alpha) - o_m(1)} eps_n^{2 beta} P[E^n(z)] P[E^n(w)], with the rate of the o_m(1) depending only on (s,alpha,gamma), not on n, z, w
CONSTANT_SCOPE: o_m(1) rate depends only on (s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:K-choice, def:G-n, lem:5.11#product-bound, lem:5.11#support-inclusion, lem:5.11#rn-two, lem:5.11#transfer
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.11@L2522-L2530 | h, D of the standing setting
EDGE: def:K-choice | source/paper.txt#lem-5.11@L2522-L2523 | K as in Prop 5.1
EDGE: def:G-n | source/paper.txt#lem-5.11@L2522-L2530 | the events G^n(z), G^n(w)
EDGE: lem:5.11#product-bound | source/paper.txt#proof-lem-5.11@L2721-L2741 | (5.37): combination of Lemmas 5.12 and 5.13 for h~
EDGE: lem:5.11#support-inclusion | source/paper.txt#proof-lem-5.11@L2742-L2761 | (5.38): E^n(z;h~) cap E^n(w;h~) implies Ebar^{n,m}(z) cap Ebar^{n,m}(w)
EDGE: lem:5.11#rn-two | source/paper.txt#proof-lem-5.11@L2762-L2784 | RN derivative (5.39) bounded above and below
EDGE: lem:5.11#transfer | source/paper.txt#proof-lem-5.11@L2785-L2796 | integrate over (X_z, X_w) to pass from h~ to h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-8 / S3-13 (F): printed m >= 3; the geometric claim behind Lemma 5.13 holds iff m >= 5. Supports in S3-15 are checked for m >= 3, so nothing else changes. Rate depends on K and so on (s,alpha,gamma) (S3-15(iv)). S3-02(c): the sign of o_m(1) is immaterial.

NODE: lem:5.11#product-bound
KIND: step
TITLE: P[G_{z,n}(h~) cap E^{n,m}(z) cap G_{w,n}(h~) cap E^{n,m}(w)] <= eps_m^{-alpha^2/2-xi(Q-alpha)-o_m(1)} eps_n^{2 beta} P[E^n(z)] P[E^n(w)] (5.35)-(5.37)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.11@L2719-L2741
PROOF_SOURCE: source/paper.txt#proof-lem-5.11@L2719-L2741
CONTRACT_ID: D.lem.5.11.product-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X_z, X_w uniform on [0,1] independent of each other and of h; h~ = h + X_z phi_{z,1} + X_w phi_{w,m+2}; n >= m + 2
SOURCE_QUANTIFIERS: z, w, m, n
SOURCE_CONCLUSION: P[Ebar^{n,m}(z) cap Ebar^{n,m}(w)] <= eps_m^{-alpha^2/2+o_m(1)} P[E^n(z)] P[E^n(w)] (5.35); P[G_{z,n}(h~) cap G_{w,n}(h~) given Ebar^{n,m}(z) cap Ebar^{n,m}(w)] <= eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^{2 beta} (5.36); multiplying, P[G_{z,n}(h~) cap Ebar^{n,m}(z) cap G_{w,n}(h~) cap Ebar^{n,m}(w)] <= ... (5.37)
CONSTANT_SCOPE: rate depends only on (s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.12, lem:5.13, def:E-bar-nm#measurable-superset, notn:5.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.12 | source/paper.txt#proof-lem-5.11@L2721-L2727 | (5.35)
EDGE: lem:5.13 | source/paper.txt#proof-lem-5.11@L2728-L2736 | (5.36)
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#proof-lem-5.11@L2721-L2741 | the product of conditional and marginal probabilities needs Ebar^{n,m} measurable (S3-09)
EDGE: notn:5.4 | source/paper.txt#proof-lem-5.11@L2719-L2741 | h~
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. The printed proof writes (5.36) with the index order E^{m,n} (indices swapped, S3-15(ii)). Measurability of Ebar is the S3-09 gap.

NODE: lem:5.11#support-inclusion
KIND: step
TITLE: Support inclusion: E^n(z;h~) cap E^n(w;h~) implies Ebar^{n,m}(z) cap Ebar^{n,m}(w) (5.38)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.11@L2742-L2761
PROOF_SOURCE: source/paper.txt#proof-lem-5.11@L2742-L2761
CONTRACT_ID: D.lem.5.11.support-inclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= 3 [printed; m >= 5 by AUTO-8]; abs(z-w) in [eps_{m+1}, eps_m]; f := h~ - h = X_z phi_{z,1} + X_w phi_{w,m+2} with values in [0,1]
SOURCE_QUANTIFIERS: z, w, m
SOURCE_CONCLUSION: supp(phi_{z,1}) union supp(phi_{w,m+2}) is contained in ((C minus B_{eps_2}(z)) union A_{eps_{m+2},eps_{m-1}}(z)) intersect ((C minus B_{eps_2}(w)) union A_{eps_{m+2},eps_{m-1}}(w)); so if E^n(z;h~) cap E^n(w;h~) occurs then Ebar^{n,m}(z) cap Ebar^{n,m}(w) occurs; with (5.37) this gives (5.38): P[G^n(z;h~) cap G^n(w;h~)] <= eps_m^{-alpha^2/2-xi(Q-alpha)-o_m(1)} eps_n^{2 beta} P[E^n(z)] P[E^n(w)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-bar-nm, def:E-zj, lem:5.11#product-bound
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-bar-nm | source/paper.txt#proof-lem-5.11@L2751-L2761 | definition of Ebar^{n,m}: f continuous with values in [-1,1] supported on (5.24)
EDGE: def:E-zj | source/paper.txt#proof-lem-5.11@L2742-L2750 | supports of phi_{z,1} (A_{eps_1,4eps_1}(z)) and phi_{w,m+2} (A_{eps_{m+2},4eps_{m+2}}(w))
EDGE: lem:5.11#product-bound | source/paper.txt#proof-lem-5.11@L2759-L2761 | the bound (5.37) transferred to G^n(z;h~) cap G^n(w;h~)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (support/geometry claim). S3-15: verified for all m >= 3 (fails at m = 2): abs(u - z) >= eps_{m+1} - 4 eps_{m+2} = (m-2) eps_{m+2} >= eps_{m+2}; abs(u-z) <= eps_m + 4 eps_{m+2} <= eps_{m-1}; abs(u-w) >= eps_1 - eps_3 > eps_2 for supp phi_{z,1}. S3-15(i): the printed text writes 'h - h~ takes values in [-1,1] ... hence E^n(z;h~) => Ebar'; the f of the definition is h~ - h in [0,1], the sign is reversed (typo). With the S3-09 repair, Ebar is replaced by Hbar.

NODE: lem:5.11#rn-two
KIND: step
TITLE: Two-point Radon-Nikodym derivative (5.39) bounded above and below on E^n(z;h~) cap E^n(w;h~)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.11@L2762-L2784
PROOF_SOURCE: source/paper.txt#proof-lem-5.11@L2762-L2784
CONTRACT_ID: D.lem.5.11.rn-two
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (phi_{z,1}, phi_{w,m+2})_grad = 0 (disjoint supports); X_z, X_w in [0,1]; abs((h~, phi_{z,1})_grad) <= K and abs((h~, phi_{w,m+2})_grad) <= K on E^n(z;h~) cap E^n(w;h~)
SOURCE_QUANTIFIERS: z, w, m; X_z, X_w
SOURCE_CONCLUSION: conditionally on (X_z, X_w) law(h~) and law(h) are mutually absolutely continuous with RN density M = exp(-X_z (h~, phi_{z,1}) - X_w (h~, phi_{w,m+2}) + X_z^2/2 (phi_{z,1},phi_{z,1}) + X_w^2/2 (phi_{w,m+2},phi_{w,m+2})) (5.39), bounded above and below on the event by deterministic constants depending only on (s,alpha,gamma)
CONSTANT_SCOPE: bounds depend only on (s, alpha, gamma) via K
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2, def:E-zj, notn:5.4
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2 | source/paper.txt#proof-lem-5.11@L2762-L2770 | Cameron-Martin for the shift X_z phi_{z,1} + X_w phi_{w,m+2} (both bumps vanish on the unit circle)
EDGE: def:E-zj | source/paper.txt#proof-lem-5.11@L2771-L2784 | condition 5 for E_{z,1}(h~) and E_{w,m+2}(h~): abs((h~, phi)_grad) <= K (including A <= K for w)
EDGE: notn:5.4 | source/paper.txt#proof-lem-5.11@L2762-L2784 | E^n(z;h~) cap E^n(w;h~)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Change-of-measure step (spec section 6). S3-15(iii): both bounds are absolute values (the text writes one-sided inequalities); the cross term (phi_{z,1}, phi_{w,m+2})_grad = 0. (phi_{z,1},phi_{z,1}) = (phi_{w,m+2},phi_{w,m+2}) = (phi,phi) by conformal invariance. Measure bound for G^n(z;h~) cap G^n(w;h~) lies inside E^n(z;h~) cap E^n(w;h~).

NODE: lem:5.11#transfer
KIND: step
TITLE: Transfer from h~ to h: P[G^n(z) cap G^n(w)] <= c P[G^n(z;h~) cap G^n(w;h~) given X_z, X_w] and integrate (5.38)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.11@L2785-L2796
PROOF_SOURCE: source/paper.txt#proof-lem-5.11@L2785-L2796
CONTRACT_ID: D.lem.5.11.transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X_z, X_w, h independent
SOURCE_QUANTIFIERS: X_z, X_w, h
SOURCE_CONCLUSION: P[G^n(z) cap G^n(w)] = P[. given X_z, X_w] = E[M 1_{G^n(z;h~) cap G^n(w;h~)} given X_z, X_w] <= c P[G^n(z;h~) cap G^n(w;h~) given X_z, X_w]; taking expectations and using (5.38) gives (5.23)
CONSTANT_SCOPE: c depends only on (s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.11#rn-two, lem:5.11#support-inclusion
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.11#rn-two | source/paper.txt#proof-lem-5.11@L2785-L2790 | upper bound on M on E^n(z;h~) cap E^n(w;h~)
EDGE: lem:5.11#support-inclusion | source/paper.txt#proof-lem-5.11@L2790-L2796 | bound (5.38) for the h~ two-point probability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. Cites '(5.38)' consistently here (correct in this lemma). S3-15 notes the printed check of this step; the Fubini structure is as in Lemma 5.5.

NODE: lem:5.12
KIND: lemma
TITLE: Two-point bound for Ebar^{n,m}(z) cap Ebar^{n,m}(w)
STATEMENT_SOURCE: source/paper.txt#lem-5.12@L2539-L2546
PROOF_SOURCE: source/paper.txt#proof-lem-5.12@L2547-L2556
CONTRACT_ID: D.lem.5.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w in A_{1/4,1/3}(0); m in N with abs(z-w) in [eps_{m+1}, eps_m]; n >= m
SOURCE_QUANTIFIERS: alpha, gamma; z, w, m, n
SOURCE_CONCLUSION: P[Ebar^{n,m}(z) cap Ebar^{n,m}(w)] <= eps_m^{-alpha^2/2+o_m(1)} P[E^n(z)] P[E^n(w)], with the rate of the o_m(1) depending only on (alpha,gamma)
CONSTANT_SCOPE: o_m(1) rate depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:E-bar-nm, lem:5.12#inclusion, lem:4.10
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.12@L2539-L2546 | h of the standing setting
EDGE: def:E-bar-nm | source/paper.txt#lem-5.12@L2539-L2546 | the events Ebar^{n,m}
EDGE: lem:5.12#inclusion | source/paper.txt#proof-lem-5.12@L2547-L2554 | Ebar^{n,m}(z) subset E_3^{m-1}(z) cap E_{m+3}^n(z)
EDGE: lem:4.10 | source/paper.txt#proof-lem-5.12@L2555-L2556 | second inequality of Lemma 4.10 bounds the two-point probability of E_3^{m-1} cap E_{m+3}^n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. Sign convention: Lemma 5.12 prints +o_m(1) (S3-02(c)). Conclusion needs Ebar measurable (S3-09) or Hbar.

NODE: lem:5.12#inclusion
KIND: step
TITLE: Inclusion Ebar^{n,m}(z) subset E_3^{m-1}(z) cap E_{m+3}^n(z) (5.26)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.12@L2547-L2554
PROOF_SOURCE: source/paper.txt#proof-lem-5.12@L2547-L2554
CONTRACT_ID: D.lem.5.12.inclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f continuous with values in [-1,1] supported on (5.24); E_j^n(z) in sigma(h restricted to A_{eps_n,eps_{j-1}}(z))
SOURCE_QUANTIFIERS: z, m, n
SOURCE_CONCLUSION: Ebar^{n,m}(z) subset E_3^{m-1}(z) cap E_{m+3}^n(z) (the same for w)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.10, def:E-bar-nm, def:E-bar-nm#measurable-superset
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.10 | source/paper.txt#proof-lem-5.12@L2547-L2549 | E_{n1}^{n2}(z) in sigma((h - h_{eps_{n1-1}}(z)) on A_{eps_{n2},eps_{n1-1}}(z)): depends only on the field in that annulus
EDGE: def:E-bar-nm | source/paper.txt#proof-lem-5.12@L2549-L2554 | f vanishes on B_{eps_{m+2}}(z) and on A_{eps_{m-1},eps_2}(z)
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#proof-lem-5.12@L2547-L2554 | the inclusion is exactly what the measurable replacement Hbar encodes (S3-09)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. S3-10(a): f vanishes on the open balls B_{eps_{m+2}}(z) and on A_{eps_{m-1},eps_2}(z), hence by continuity on the circles; E_j^n depends on radii in (eps_n, eps_{j-1}) and on h_{eps_{j-1}}(z); valid only if the events E_j^n are literally functionals of the restricted field (S3-04(i)) and Weyl scaling holds simultaneously for the random f depending on h (Axiom III simultaneous, internal-metric form). For m = 1: Ebar^{n,1} subset E_3^0 cap E_4^n, NOT E_3^n (S3-10(b), see Lemma 5.16).

NODE: lem:5.13
KIND: lemma
TITLE: Conditional two-point bound P[G_{z,n}(h~) cap G_{w,n}(h~) given h] on Ebar^{n,m}(z) cap Ebar^{n,m}(w)
STATEMENT_SOURCE: source/paper.txt#lem-5.13@L2558-L2570
PROOF_SOURCE: source/paper.txt#proof-lem-5.13@L2683-L2715
CONTRACT_ID: D.lem.5.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w in A_{1/4,1/3}(0); m with abs(z-w) in [eps_{m+1}, eps_m] [printed; AUTO-8 / S3-13: m >= 5]; X_z, X_w uniform on [0,1] independent of each other and of h; h~ = h + X_z phi_{z,1} + X_w phi_{w,m+2}; n >= m + 2
SOURCE_QUANTIFIERS: alpha, gamma; z, w, m, n; a.s. on Ebar^{n,m}(z) cap Ebar^{n,m}(w)
SOURCE_CONCLUSION: on Ebar^{n,m}(z) cap Ebar^{n,m}(w), P[G_{z,n}(h~) cap G_{w,n}(h~) given h] <= c eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^{2 beta}, with c and the rate of the o_m(1) depending only on (alpha,gamma) [the statement prints s as well in Lemma 5.14, but only (alpha,gamma) enter, S3-08(c)]
CONSTANT_SCOPE: c and o_m(1) rate depend only on (alpha, gamma) (not on n, z, w)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:E-bar-nm, def:E-bar-nm#measurable-superset, lem:5.13#geometry, lem:5.13#remove-Xw, lem:5.13#first-factor, lem:5.13#second-factor, lem:5.13#product
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.13@L2558-L2570 | h, D of the standing setting
EDGE: def:E-bar-nm | source/paper.txt#lem-5.13@L2558-L2570 | hypothesis events
EDGE: lem:5.13#geometry | source/paper.txt#proof-lem-5.13@L2686-L2690 | B_{eps_n}(z) and 0 lie outside B_{6 eps_{m+2}}(w)
EDGE: lem:5.13#remove-Xw | source/paper.txt#proof-lem-5.13@L2686-L2695 | D_{h~}(0, B_{eps_n}(z)) depends on (h, X_z) only (5.32)
EDGE: lem:5.13#first-factor | source/paper.txt#proof-lem-5.13@L2696-L2702 | (5.33)
EDGE: lem:5.13#second-factor | source/paper.txt#proof-lem-5.13@L2703-L2709 | (5.34)
EDGE: lem:5.13#product | source/paper.txt#proof-lem-5.13@L2710-L2715 | combine to (5.27)
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#lem-5.13@L2558-L2570 | the conditional probability given h on the event Ebar^{n,m}(z) intersect Ebar^{n,m}(w) needs Ebar measurable (Hbar)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. S3-11: the printed hypothesis for the w-factor is Ebar^{n,m+2}(w) while the lemma assumes Ebar^{n,m}(w); since the support clause is irrelevant (S3-08(b)) the implication is immediate from n >= m + 2. m >= 5 by AUTO-8 / S3-13.

NODE: lem:5.13#geometry
KIND: step
TITLE: Geometry: closed ball cl B_{eps_n}(z) lies outside the open ball B_{6 eps_{m+2}}(w), and 0 lies outside B_{6 eps_{m+2}}(w)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.13@L2686-L2690
PROOF_SOURCE: source/paper.txt#proof-lem-5.13@L2686-L2690
CONTRACT_ID: D.lem.5.13.geometry
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= m + 2; abs(z-w) >= eps_{m+1}; w in A_{1/4,1/3}(0)
SOURCE_QUANTIFIERS: z, w, m, n
SOURCE_CONCLUSION: for every u in cl B_{eps_n}(z): abs(u-w) >= eps_{m+1} - eps_{m+2} = (m+1) eps_{m+2} >= 6 eps_{m+2} iff m >= 5; and 0 is not in B_{6 eps_{m+2}}(w) since abs(w) > 1/4
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#proof-lem-5.13@L2686-L2690 | eps_{m+1}/eps_{m+2} = m + 2 exactly
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-13 (F). Printed claim 'B_{eps_n}(z) cap B_{6 eps_{m+2}}(w) = empty since n >= m+2, abs(z-w) >= eps_{m+1}' is false for m = 3, 4, 5 as closed-closed disjointness (holds iff m >= 6) and the version actually needed (u outside the OPEN ball B_{6 eps_{m+2}}(w)) holds iff m >= 5, false for m = 3, 4. Repair (unique, minimal, AUTO-8): state Prop 5.2 / Lemma 5.11 / Lemma 5.13 for m >= 5 and take Z_n inside B_{eps_6}(z_0).

NODE: lem:5.13#remove-Xw
KIND: step
TITLE: D_{h~}(0, B_{eps_n}(z)) = D_{h + X_z phi_{z,1}}(0, B_{eps_n}(z)): removing the variable X_w (5.32)
STATEMENT_SOURCE: source/paper.txt#eq-5.32@L2686-L2695
PROOF_SOURCE: source/paper.txt#eq-5.32@L2686-L2695
CONTRACT_ID: D.lem.5.13.remove-Xw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= m + 2; Ebar^{n,m}(w) occurs; X_z phi_{z,1} + X_w phi_{w,m+2} and X_z phi_{z,1} take values in [-1,1] (after the S3-11 adjustment, [-2,1] with L0 = 2)
SOURCE_QUANTIFIERS: z, w, m, n; X_z, X_w
SOURCE_CONCLUSION: D_{h~}(0, B_{eps_n}(z)) = D_{h~}(0, B_{eps_n}(z); C minus B_{4 eps_{m+2}}(w)) = D_{h + X_z phi_{z,1}}(0, B_{eps_n}(z); C minus B_{4 eps_{m+2}}(w)) = D_{h + X_z phi_{z,1}}(0, B_{eps_n}(z)); equivalently, near-minimizing curves for both metrics avoid B_{4 eps_{m+2}}(w), where the weights of phi_{w,m+2} are 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.15, lem:5.13#geometry, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.15 | source/paper.txt#eq-5.32@L2686-L2693 | no near-minimizing path from 0 to B_{eps_n}(z) enters B_{4 eps_{m+2}}(w), applied with m+2 and w in place of m and z
EDGE: lem:5.13#geometry | source/paper.txt#eq-5.32@L2686-L2690 | hypothesis u, v outside B_{6 eps_{m+2}}(w)
EDGE: asm:setting | source/paper.txt#eq-5.32@L2690-L2695 | Weyl scaling: D-lengths of curves avoiding the support of phi_{w,m+2} coincide
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-12 (G). The identity uses D_{h~}-geodesics from 0 to B_{eps_n}(z) (existence not available for D_{h+random smooth}), the geodesic avoids the OPEN ball B_{4eps_{m+2}}(w) but may touch the circle so it need not lie in the open set C minus cl B, and the internal metric of an open set is the wrong object. Audit repair (no geodesics, no internal metrics, about 60 lines on top of the weighted-length API of S1-20): take eta < delta (Lemma 5.15's random positive delta) and a curve from 0 to cl B_{eps_n}(z) of D_{h~}-length < D_{h~}(0,B) + eta; by Lemma 5.15 it avoids B_{4eps_{m+2}}(w), so its D_{h'}-length (h' = h + X_z phi_{z,1}) is the same; hence D_{h'}(0,B) <= D_{h~}(0,B) + eta; symmetric.

NODE: lem:5.13#first-factor
KIND: step
TITLE: P[G_{z,n}(h~) given h] <= c eps_n^beta on Ebar^{n,m}(z) (5.33)
STATEMENT_SOURCE: source/paper.txt#eq-5.33@L2696-L2702
PROOF_SOURCE: source/paper.txt#eq-5.33@L2696-L2702
CONTRACT_ID: D.lem.5.13.first-factor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Ebar^{n,m}(z) occurs (so Ebar^{n,1}(z) holds since the support clause is immaterial); eps_1 a universal constant
SOURCE_QUANTIFIERS: z, n
SOURCE_CONCLUSION: by Lemma 5.14 with m = 1 and (5.32): on Ebar^{n,m}(z), P[G_{z,n}(h~) given h] = P[G_{z,n}(h + X_z phi_{z,1}) given h] <= c eps_1^{-xi(Q-alpha)-o(1)} eps_n^beta <= c eps_n^beta
CONSTANT_SCOPE: c depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.14, lem:5.13#remove-Xw, lem:5.14#hyp-monotone
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.14 | source/paper.txt#eq-5.33@L2696-L2701 | one-variable bound with m = 1
EDGE: lem:5.13#remove-Xw | source/paper.txt#eq-5.33@L2696-L2701 | G_{z,n}(h~) = G_{z,n}(h + X_z phi_{z,1}), independent of X_w
EDGE: lem:5.14#hyp-monotone | source/paper.txt#eq-5.33@L2696-L2701 | Lemma 5.14 with m = 1 needs Ebar^{1,1}(z), obtained from Ebar^{n,m}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. Printed text writes X_{z,1}; it is X_z (typo).

NODE: lem:5.13#second-factor
KIND: step
TITLE: P[G_{w,n}(h~) given h, X_z] <= c eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^beta (5.34)
STATEMENT_SOURCE: source/paper.txt#eq-5.34@L2703-L2709
PROOF_SOURCE: source/paper.txt#eq-5.34@L2703-L2709
CONTRACT_ID: D.lem.5.13.second-factor
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h' := h + X_z phi_{z,1}; Ebar^{n,m}(w) for h implies E_{w,m+2}(h' + f') and E^n(w; h' + f') for some continuous f' with values in [-2,1] (f' = f - X_z phi_{z,1}); supp phi_{z,1} disjoint from B_{eps_2}(w) for m >= 3
SOURCE_QUANTIFIERS: w, m, n; (h, X_z) fixed
SOURCE_CONCLUSION: applying Lemma 5.14 to the field h' with centre w and index m + 2: P[G_{w,n}(h~) given h, X_z] <= c eps_{m+2}^{-xi(Q-alpha)-o(1)} eps_n^beta <= c eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^beta since (m+1)(m+2) = eps_m^{-o_m(1)}
CONSTANT_SCOPE: c depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.14, def:E-bar-nm, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.14 | source/paper.txt#eq-5.34@L2703-L2706 | one-variable bound at (w, m+2) for the field h'
EDGE: def:E-bar-nm | source/paper.txt#eq-5.34@L2703-L2706 | Ebar^{n,m}(w) provides the existence of f
EDGE: def:eps-j | source/paper.txt#eq-5.34@L2707-L2709 | eps_{m+2} versus eps_m: (m+1)(m+2) = eps_m^{-o_m(1)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-11 and S3-08(b). Lemma 5.14 as printed (and as lem:5.14 records it) has f with values in [-1,1]; here it is applied to h' = h + X_z phi_{z,1} with f' = f - X_z phi_{z,1} in [-2,1], so the lemma is needed in the L0 = 2 form (constants change by e^{O(xi)}), which the source does not state. The printed hypothesis Ebar^{n,m+2}(w) is also replaced by Ebar^{n,m}(w) with n >= m+2 (the events are not nested). Checked numerically: log((m+1)(m+2))/log(1/eps_m) = 0.47, 0.25, 0.087, 0.025 at m = 3, 10, 30, 100.

NODE: lem:5.13#product
KIND: step
TITLE: Conditional product bound (5.27) from (5.33) and (5.34)
STATEMENT_SOURCE: source/paper.txt#eq-5.27@L2710-L2715
PROOF_SOURCE: source/paper.txt#eq-5.27@L2710-L2715
CONTRACT_ID: D.lem.5.13.product
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G_{z,n}(h~) is determined by (h, X_z) by (5.32)
SOURCE_QUANTIFIERS: z, w, m, n
SOURCE_CONCLUSION: P[G_{z,n}(h~) cap G_{w,n}(h~) given h] = E[1_{G_{z,n}(h~)} P[G_{w,n}(h~) given h, X_z] given h] <= c eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^{2 beta}
CONSTANT_SCOPE: c depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.13#first-factor, lem:5.13#second-factor, lem:5.13#remove-Xw
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.13#first-factor | source/paper.txt#eq-5.27@L2710-L2715 | bound for the z-factor
EDGE: lem:5.13#second-factor | source/paper.txt#eq-5.27@L2710-L2715 | bound for the w-factor given (h, X_z)
EDGE: lem:5.13#remove-Xw | source/paper.txt#eq-5.27@L2710-L2715 | G_{z,n}(h~) measurable with respect to (h, X_z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (conditional-independence/tower-property claim).

NODE: lem:5.14
KIND: lemma
TITLE: One-variable bound P[G_{z,n}(h + X phi_{z,m}) given h] <= c eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^beta on Ebar^{m,m}(z)
STATEMENT_SOURCE: source/paper.txt#lem-5.14@L2576-L2583
PROOF_SOURCE: source/paper.txt#proof-lem-5.14@L2584-L2622
CONTRACT_ID: D.lem.5.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in A_{1/4,1/3}(0); m, n in N with m <= n; X uniform on [0,1] independent of h; Ebar^{m,m}(z) occurs
SOURCE_QUANTIFIERS: alpha, gamma; z, m, n; a.s. on Ebar^{m,m}(z)
SOURCE_CONCLUSION: if Ebar^{m,m}(z) occurs, P[G_{z,n}(h + X phi_{z,m}) given h] <= c eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^beta, rate of o_m(1) depending only on (alpha,gamma) [printed: (s,alpha,gamma); S3-08(c): s does not enter]
CONSTANT_SCOPE: c and the o_m(1) rate depend only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:E-bar-nm, def:E-bar-nm#measurable-superset, lem:5.14#deriv-bound, lem:5.14#measure-upper, lem:5.14#circle-average
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.14@L2576-L2583 | h, D of the standing setting; X independent of h
EDGE: def:E-bar-nm | source/paper.txt#lem-5.14@L2576-L2583 | hypothesis event Ebar^{m,m}(z)
EDGE: lem:5.14#deriv-bound | source/paper.txt#proof-lem-5.14@L2584-L2599 | theta'(x) >= c eps_m^{xi Q} e^{xi h_{eps_m}(z)} on the event (5.29)
EDGE: lem:5.14#measure-upper | source/paper.txt#proof-lem-5.14@L2601-L2612 | Lebesgue-measure upper bound (5.30)
EDGE: lem:5.14#circle-average | source/paper.txt#proof-lem-5.14@L2613-L2622 | e^{xi h_{eps_m}(z)} = eps_m^{-xi alpha + o_m(1)}
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#lem-5.14@L2576-L2583 | the conditional probability given h on the event Ebar^{m,m}(z) needs Ebar measurable (Hbar)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. S3-08: (a) the constants e^{-2xi}A^{-1} (two factors e^{-xi}); (b) the support restriction in Ebar is never used; Lean states it with f of sup-norm <= L0 and no support clause, with L0 = 2 for the shifted field of Lemma 5.13 (S3-11); (c) the rate depends only on (alpha,gamma). Measurability of Ebar: S3-09.

NODE: lem:5.14#deriv-bound
KIND: step
TITLE: Lower derivative bound (5.29) on Ebar^{m,m}(z) (no factor e^{xi x})
STATEMENT_SOURCE: source/paper.txt#eq-5.29@L2584-L2599
PROOF_SOURCE: source/paper.txt#eq-5.29@L2584-L2599
CONTRACT_ID: D.lem.5.14.deriv-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: theta(x) = D_{h + x phi_{z,m}}(0, B_{eps_n}(z)); E_{z,m}(h + f) for some continuous f with values in [-1,1]
SOURCE_QUANTIFIERS: x >= 0; z, m, n
SOURCE_CONCLUSION: on Ebar^{m,m}(z): D_h(partial B_{2eps_m}(z), partial B_{3eps_m}(z)) >= e^{-2xi} A^{-1} eps_m^{xi Q} e^{xi h_{eps_m}(z)} (one factor e^{-xi} from D_{h+f} <= e^{xi} D_h and one from (h+f)_{eps_m}(z) >= h_{eps_m}(z) - 1); hence by the proof of Lemma 5.8 theta'(x) >= c eps_m^{xi Q} e^{xi h_{eps_m}(z)} for Lebesgue-a.e. x
CONSTANT_SCOPE: c depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.8#apply-2.5, def:E-zj, def:E-bar-nm, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.8#apply-2.5 | source/paper.txt#proof-lem-5.14@L2584-L2590 | theta' >= xi e^{xi x} D_h(partial B_{2eps_m}, partial B_{3eps_m}) (5.13) via Lemma 2.5
EDGE: def:E-zj | source/paper.txt#proof-lem-5.14@L2586-L2592 | condition 4 for E_{z,m}(h + f)
EDGE: def:E-bar-nm | source/paper.txt#proof-lem-5.14@L2584-L2592 | existence of f with values in [-1,1]
EDGE: asm:setting | source/paper.txt#proof-lem-5.14@L2586-L2592 | Weyl scaling D_{h+f} <= e^{xi} D_h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. S3-08(a): the printed bound A^{-1} e^{-xi} eps_j^{xi Q}... misses the second factor e^{-xi}; (b) support clause unused. Printed text says 'D_h(partial B_{2eps_j}...)', index j = m.

NODE: lem:5.14#measure-upper
KIND: step
TITLE: Lebesgue measure of {x in [0,1]: theta(x) in [s, s + eps_n^beta]} is at most c eps_n^beta/(eps_m^{xi Q} e^{xi h_{eps_m}(z)}) (5.30)
STATEMENT_SOURCE: source/paper.txt#eq-5.30@L2601-L2612
PROOF_SOURCE: source/paper.txt#eq-5.30@L2601-L2612
CONTRACT_ID: D.lem.5.14.measure-upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: theta' >= c eps_m^{xi Q} e^{xi h_{eps_m}(z)} a.e. on [0,1]; theta strictly increasing, locally Lipschitz
SOURCE_QUANTIFIERS: z, m, n
SOURCE_CONCLUSION: P[G_{z,n}(h + X phi_{z,m}) given h] = P[theta(X) in [s,s+eps_n^beta] given h] <= c eps_n^beta / (eps_m^{xi Q} e^{xi h_{eps_m}(z)})
CONSTANT_SCOPE: c depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.14#deriv-bound, lem:5.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.14#deriv-bound | source/paper.txt#proof-lem-5.14@L2601-L2612 | derivative lower bound (5.29)
EDGE: lem:5.8 | source/paper.txt#proof-lem-5.14@L2601-L2612 | theta strictly increasing, locally Lipschitz (inverse is Lipschitz with the constant 1/(derivative bound))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (Lebesgue-measure/FTC claim).

NODE: lem:5.14#circle-average
KIND: step
TITLE: e^{xi h_{eps_m}(z)} = eps_m^{-xi alpha + o_m(1)} on Ebar^{m,m}(z)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.14@L2613-L2622
PROOF_SOURCE: source/paper.txt#proof-lem-5.14@L2613-L2622
CONTRACT_ID: D.lem.5.14.circle-average
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E^m(z; h + f) occurs for some f with values in [-1,1]
SOURCE_QUANTIFIERS: z, m
SOURCE_CONCLUSION: Lemma 4.14 on E^m(z) gives h_{eps_m}(z) = (alpha + o_m(1)) log eps_m^{-1}; on Ebar^{m,m}(z) the same holds up to the bounded shift f (abs(f) <= 1), so e^{xi h_{eps_m}(z)} = eps_m^{-xi alpha + o_m(1)}; this converts (5.30) into (5.28) since eps_m^{-xi Q} e^{-xi h_{eps_m}(z)} <= eps_m^{-xi(Q-alpha) - xi chi(m)}
CONSTANT_SCOPE: o_m(1) depends only on (alpha, gamma) (chi, no K)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.14, def:E-bar-nm
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.14 | source/paper.txt#proof-lem-5.14@L2613-L2618 | (4.38): h_{eps_j}(z) in (alpha +- chi(j)) log eps_j^{-1}
EDGE: def:E-bar-nm | source/paper.txt#proof-lem-5.14@L2616-L2622 | f bounded by 1 so a bounded change of the circle average
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. S3-08(d): sign of the exponent checked. The rate chi(m) does not depend on K.

NODE: lem:5.15
KIND: lemma
TITLE: Geodesic avoidance: no near-minimal path between points outside B_{6eps_m}(z) enters B_{4eps_m}(z)
STATEMENT_SOURCE: source/paper.txt#lem-5.15@L2623-L2628
PROOF_SOURCE: source/paper.txt#proof-lem-5.15@L2629-L2682
CONTRACT_ID: D.lem.5.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in A_{1/4,1/3}(0); m in N; Ebar^{m,m}(z) occurs
SOURCE_QUANTIFIERS: z, m; a.s.; there exists a random delta > 0 such that for all u, v outside B_{6 eps_m}(z) and every continuous g: C -> [-1,1]
SOURCE_CONCLUSION: on Ebar^{m,m}(z) a.s. there exists a random delta > 0 such that for all u, v in C minus B_{6 eps_m}(z) and all continuous g: C -> [-1,1], no path of D_{h+g}-length smaller than D_{h+g}(u,v) + delta can enter B_{4 eps_m}(z)
CONSTANT_SCOPE: delta random, positive, not depending on g, u, v
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:E-bar-nm, lem:5.15#circle-path, lem:5.15#concatenation, lem:5.15#delta
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.15@L2623-L2628 | h, D of the standing setting; Axiom III simultaneous in g
EDGE: def:E-bar-nm | source/paper.txt#lem-5.15@L2623-L2628 | hypothesis event
EDGE: lem:5.15#circle-path | source/paper.txt#proof-lem-5.15@L2629-L2638 | condition 3 gives the short path P° in A_{5eps_m,6eps_m}(z)
EDGE: lem:5.15#concatenation | source/paper.txt#proof-lem-5.15@L2639-L2682 | surgery with P° shortens any path entering B_{4eps_m}(z)
EDGE: lem:5.15#delta | source/paper.txt#proof-lem-5.15@L2672-L2682 | explicit delta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. The paper states 'geodesics' only informally; the lemma is about near-minimal paths. Used with m + 2 and w in place of m and z in Lemma 5.13. Measurability of the hypothesis event: S3-09.

NODE: lem:5.15#circle-path
KIND: step
TITLE: Path P° in A_{5eps_m,6eps_m}(z) disconnecting the boundaries, with D_{h+g}-length <= (e^{4 xi}/100) D_{h+g}(partial B_{4eps_m}, partial B_{5eps_m}) (*)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.15@L2629-L2638
PROOF_SOURCE: source/paper.txt#proof-lem-5.15@L2629-L2638
CONTRACT_ID: D.lem.5.15.circle-path
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_{z,m}(h + f) occurs for some f with values in [-1,1]; g continuous with values in [-1,1]
SOURCE_QUANTIFIERS: z, m; g
SOURCE_CONCLUSION: e^{-2xi} D_{h+f} <= D_{h+g} <= e^{2xi} D_{h+f} (Axiom III); condition 3 of E_{z,m}(h+f) gives a path P° in A_{5eps_m,6eps_m}(z) disconnecting the inner and outer boundaries with D_{h+g}-length at most (e^{4xi}/100) D_{h+g}(partial B_{4eps_m}(z), partial B_{5eps_m}(z))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj, asm:setting, def:E-bar-nm, ext:dg-dgamma-gt-two
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#proof-lem-5.15@L2629-L2637 | condition 3 (the short disconnecting path in the annulus A_{5eps_j,6eps_j}(z))
EDGE: asm:setting | source/paper.txt#proof-lem-5.15@L2629-L2635 | Axiom III: comparison D_{h+f} versus D_{h+g}
EDGE: def:E-bar-nm | source/paper.txt#proof-lem-5.15@L2629-L2631 | the function f
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#proof-lem-5.15@L2638-L2638 | needed for e^{4 xi} < 100 (the printed 'xi < 1/2' is not available; S3-14b)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-14b (Q). Also S3-14(a): the printed proof says 'condition 4 ... implies (*)'; the path P° is condition 3 (item-onescale-around), condition 4 is the annulus lower bound used in Lemma 5.14 (typo). S3-14(b): parametrize by D_{h+g}-length throughout (the printed text mixes D_{h+f} and D_{h+g}). S3-14b [Q]: the printed 'Note xi < 1/2 so e^{4xi}/100 < 1' is not a known property of the base; only e^{4xi} < 100, i.e. xi < 1.151, is needed (follows from d_gamma > gamma/1.151, e.g. d_gamma >= 2 > gamma gives xi < 1); S1-41 records only d_gamma > 1 (xi < gamma < 2, e^{4xi} up to e^8, NOT enough). Orchestrator question: confirm which lower bound for d_gamma the base provides (ext:dg-dgamma-gt-two) or change the constant 1/100 in condition 3 (a project definition).

NODE: lem:5.15#concatenation
KIND: step
TITLE: Path surgery: concatenating P restricted to [0,t], a segment of P°, and P restricted to [s,T] shortens any path P entering B_{4eps_m}(z)
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.15@L2639-L2671
PROOF_SOURCE: source/paper.txt#proof-lem-5.15@L2639-L2671
CONTRACT_ID: D.lem.5.15.concatenation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P: [0,T] -> C a path from u to v (outside B_{6eps_m}(z)) parametrized by D_{h+g}-length, entering B_{4eps_m}(z); sigma first time in B_{4eps_m}(z); tau last time before sigma in B_{5eps_m}(z); P° from (*)
SOURCE_QUANTIFIERS: u, v; P
SOURCE_CONCLUSION: P([tau,sigma]) subset A_{4eps_m,5eps_m}(z), sigma - tau >= D_{h+g}(partial B_{4eps_m}, partial B_{5eps_m}) (5.31); P crosses A_{5eps_m,6eps_m}(z) before tau and after sigma, so there are t <= tau, s >= sigma with P(t), P(s) in the range of P°; the concatenation has D_{h+g}-length at most T - (1 - e^{4xi}/100) D_{h+g}(partial B_{4eps_m}, partial B_{5eps_m})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.15#circle-path, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.15#circle-path | source/paper.txt#proof-lem-5.15@L2639-L2671 | the short path P° with the (*) length bound
EDGE: asm:setting | source/paper.txt#proof-lem-5.15@L2639-L2650 | D_{h+g}-length of paths; length-space structure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (path surgery). S3-14(b): the inequality sigma - tau >= D_{h+g}(inner, outer) is a statement about D_{h+g}-length, so parametrize by D_{h+g}-length (printed text: D_{h+f}). Needs e^{4xi}/100 < 1 (S3-14b).

NODE: lem:5.15#delta
KIND: step
TITLE: Explicit delta = (1 - e^{4xi}/100) e^{-xi} D_h(partial B_{4eps_m}(z), partial B_{5eps_m}(z)), deterministic in h, uniform in g, u, v
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.15@L2672-L2682
PROOF_SOURCE: source/paper.txt#proof-lem-5.15@L2672-L2682
CONTRACT_ID: D.lem.5.15.delta
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_{h+g} >= e^{-xi} D_h; the surgered path has length <= T - (1 - e^{4xi}/100) D_{h+g}(inner, outer)
SOURCE_QUANTIFIERS: a.s.; g, u, v simultaneously
SOURCE_CONCLUSION: T >= D_{h+g}(u,v) + delta for delta := (1 - e^{4xi}/100) e^{-xi} D_h(partial B_{4eps_m}(z), partial B_{5eps_m}(z)) > 0
CONSTANT_SCOPE: delta depends on h, z, m only; not on g, u, v
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.15#concatenation, asm:setting, ext:dg-dgamma-gt-two
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.15#concatenation | source/paper.txt#proof-lem-5.15@L2672-L2682 | length of the surgered path
EDGE: asm:setting | source/paper.txt#proof-lem-5.15@L2672-L2682 | Axiom III simultaneous in g: D_{h+g} >= e^{-xi} D_h for all g with values in [-1,1] on one a.s. event
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#proof-lem-5.15@L2672-L2682 | delta = (1 - e^{4 xi}/100) e^{-xi} D_h(...) is positive only if e^{4 xi} < 100; the printed xi < 1/2 is replaced by xi < 1 from d_gamma > 2 (S3-14b)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (quantifier closure). S3-14(c): the 'for all g' is inside the a.s. via Axiom III simultaneous in the function (S1-13.4).

NODE: lem:5.16
KIND: lemma
TITLE: Upper bound P[G^n(z)] <= c eps_n^beta P[E^n(z)]
STATEMENT_SOURCE: source/paper.txt#lem-5.16@L2806-L2809
PROOF_SOURCE: source/paper.txt#proof-lem-5.16@L2810-L2824
CONTRACT_ID: D.lem.5.16
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > S; K = K(s,alpha,gamma); z in A_{1/4,1/3}(0); n in N
SOURCE_QUANTIFIERS: s, alpha, gamma, beta; z, n
SOURCE_CONCLUSION: P[G^n(z)] <= c eps_n^beta P[E^n(z)] with c depending only on (s,alpha,gamma)
CONSTANT_SCOPE: c depends only on (s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:K-choice, def:G-n, lem:5.16#one-point-upper, lem:5.16#rn-upper, lem:4.12
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.16@L2806-L2809 | h, D of the standing setting
EDGE: def:K-choice | source/paper.txt#lem-5.16@L2806-L2809 | K as in Prop 5.1
EDGE: def:G-n | source/paper.txt#lem-5.16@L2806-L2809 | the event G^n(z)
EDGE: lem:5.16#one-point-upper | source/paper.txt#proof-lem-5.16@L2810-L2817 | P[G^n(z;h~)] <= c eps_n^beta P[E_3^n(z)] (5.42)
EDGE: lem:5.16#rn-upper | source/paper.txt#proof-lem-5.16@L2820-L2824 | P[G^n(z)] <= c P[G^n(z;h~)] by an RN calculation
EDGE: lem:4.12 | source/paper.txt#proof-lem-5.16@L2818-L2820 | P[E_3^n(z)] <= c P[E^n(z)]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. The statement printed as 'We have' has no hypotheses displayed; they are those of Section 5.2 (fix s > S, K as in Prop 5.1). S3-10(b)/(c) apply.

NODE: lem:5.16#one-point-upper
KIND: step
TITLE: P[G^n(z;h~)] <= c eps_n^beta P[E_3^n(z)] for h~ = h + X phi_{z,1} (5.41)-(5.42)
STATEMENT_SOURCE: source/paper.txt#eq-5.41@L2810-L2817
PROOF_SOURCE: source/paper.txt#eq-5.41@L2810-L2817
CONTRACT_ID: D.lem.5.16.one-point-upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X uniform on [0,1] independent of h; E^n(z;h~) implies Ebar^{n,1}(z); Lemma 5.14 with m = 1
SOURCE_QUANTIFIERS: z, n
SOURCE_CONCLUSION: P[G_{z,n}(h~) given h] 1_{Ebar^{n,1}(z)} <= c eps_n^beta 1_{Ebar^{n,1}(z)} (5.41); if E^n(z;h~) occurs then Ebar^{n,1}(z) occurs; taking expectations P[G^n(z;h~)] <= c eps_n^beta P[Ebar^{n,1}(z)] <= c eps_n^beta P[E_3^n(z)] (5.42)
CONSTANT_SCOPE: c depends only on (alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.14, def:E-bar-nm, def:E-bar-nm#measurable-superset, lem:5.14#hyp-monotone, lem:5.12#inclusion
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.14 | source/paper.txt#eq-5.41@L2810-L2813 | (5.41) is Lemma 5.14 with m = 1
EDGE: def:E-bar-nm | source/paper.txt#eq-5.41@L2813-L2817 | E^n(z; h~) implies Ebar^{n,1}(z)
EDGE: lem:5.12#inclusion | source/paper.txt#eq-5.41@L2813-L2817 | Ebar^{n,1} is contained in E_3^0 intersect E_4^n (S3-10(b) repair of (5.42))
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#eq-5.41@L2810-L2817 | the bound is conditioned on 1_{Ebar^{n,1}(z)}, which must be measurable
EDGE: lem:5.14#hyp-monotone | source/paper.txt#eq-5.41@L2810-L2813 | Lemma 5.14 has hypothesis Ebar^{1,1}(z), here applied under Ebar^{n,1}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-10(b) (P, unique repair) / S3-09. The printed step 'P[Ebar^{n,1}(z)] <= P[E_3^n(z)]' (5.42) is NOT what the inclusion Ebar^{n,1} subset E_3^0 cap E_4^n gives (f may be nonzero on radii (eps_3, eps_2), where E_3^n lives; chk_eupper_inclusion). Repair: P[Ebar^{n,1}] <= P[E_4^n] <= c P[E^n] by Lemma 4.12 (multiscale-split lower form with m = 3, using P[E^3(z)] >= c(K,alpha,gamma) > 0); same constant-type result. The conditional-probability bound conditions on 1_{Ebar}, requiring measurability (S3-09).

NODE: lem:5.16#rn-upper
KIND: step
TITLE: P[G^n(z)] <= c P[G^n(z;h~)] by a Radon-Nikodym upper bound
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.16@L2820-L2824
PROOF_SOURCE: source/paper.txt#proof-lem-5.16@L2820-L2824
CONTRACT_ID: D.lem.5.16.rn-upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X in [0,1]; abs((h~, phi_{z,1})_grad) <= K on E^n(z;h~)
SOURCE_QUANTIFIERS: z, n; X
SOURCE_CONCLUSION: conditionally on X, law(h) has density M_X(h~) = exp(-X (h~,phi_{z,1}) + X^2/2 (phi,phi)) with respect to law(h~), bounded above by a constant depending only on (s,alpha,gamma) on E^n(z;h~); hence P[G^n(z)] <= c P[G^n(z;h~)]
CONSTANT_SCOPE: c depends only on (s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.5#rn-density, lem:A.2, def:E-zj
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.5#rn-density | source/paper.txt#proof-lem-5.16@L2820-L2822 | 'Radon-Nikodym derivative calculation as in the proof of Lemma 5.11' (the upper bound on M_X)
EDGE: lem:A.2 | source/paper.txt#proof-lem-5.16@L2820-L2822 | Cameron-Martin change of measure
EDGE: def:E-zj | source/paper.txt#proof-lem-5.16@L2820-L2822 | condition 5: abs((h~, phi_{z,1})_grad) <= K
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Change-of-measure step (spec section 6). S3-10(c): Lemma 5.16 needs the RN UPPER bound P[G^n(z)] <= c P[G^n(z;h~)], from abs((h~,phi)) <= K and X <= 1; Lemma 5.5 needed the lower bound.

NODE: rem:5.17
KIND: claim
TITLE: Lattice geometry of Z_n and the two-point kernel for distinct points (5.45)
STATEMENT_SOURCE: source/paper.txt#rem-5.17@L2843-L2862
PROOF_SOURCE: source/paper.txt#rem-5.17@L2843-L2862
CONTRACT_ID: D.rem.5.17
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z, w distinct points of Z_n (n large); Z_n inside B_{eps_4}(z_0) [printed; AUTO-8 / S3-13: inside B_{eps_6}(z_0)]
SOURCE_QUANTIFIERS: n; z != w in Z_n
SOURCE_CONCLUSION: for distinct z, w in Z_n: abs(z-w) >= eps_{n-3}/2 >= eps_{n-2} [printed], so abs(z-w) in [eps_{m+1}, eps_m] with m <= n-2, and abs(z-w) <= eps_3 [printed; AUTO-8: <= eps_5/3 < eps_5], so m >= 3 [AUTO-8: m >= 5]; consequently P[G^n(z) cap G^n(w)] <= eps_m^{-alpha^2/2-xi(Q-alpha)+o_m(1)} P[G^n(z)] P[G^n(w)] = abs(z-w)^{-alpha^2/2-xi(Q-alpha)+o_{abs(z-w)}(1)} P[G^n(z)] P[G^n(w)] (5.45), the o(1) tending to 0 as abs(z-w) -> 0 at a rate depending only on (s,alpha,gamma)
CONSTANT_SCOPE: o(1) rate depends only on (s, alpha, gamma), not on n, z, w
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Z-n, prop:5.2, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:Z-n | source/paper.txt#rem-5.17@L2843-L2856 | the lattice points and their mutual distances
EDGE: prop:5.2 | source/paper.txt#rem-5.17@L2850-L2862 | the two-point estimate applied for each distinct pair with m determined by abs(z-w)
EDGE: def:eps-j | source/paper.txt#rem-5.17@L2843-L2856 | the ratios eps_{m+1}/eps_{m+2} = m+2 and the bounds eps_{n-3} >= eps_{n-2}, 2 eps_6 < eps_5 decide the range of m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-13 (F) and S3-16(10). Spec section 7 pre-marks remark 5.17 as exposition; kept because Prop 5.19's proof uses the claims proved only here: the pair geometry (m <= n-2, m >= 3) and (5.45). Details: the printed statement abs(z-w) >= eps_{n-3}/2 should read: distinct lattice points have abs(z-w) >= eps_{n-3} (the stronger statement m <= n-3 holds, n = 3 degenerate since eps_0 = 1/3 is not 1/(100 0!)); m >= 3 pairs include m = 3, 4, 5 and the two-point bound for m = 3, 4 is not proved by the printed argument; repair: Z_n subset B_{eps_6}(z_0) (diameter 2 eps_6 = eps_5/3 < eps_5 so every pair has m >= 5, and Prop 5.2 for m >= 5).

NODE: eq:5.45
KIND: display
TITLE: Two-point kernel bound for distinct lattice pairs (5.45)
STATEMENT_SOURCE: source/paper.txt#eq-5.45@L2857-L2862
PROOF_SOURCE: -
CONTRACT_ID: D.eq.5.45
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z != w in Z_n
SOURCE_QUANTIFIERS: n large; z, w
SOURCE_CONCLUSION: P[G^n(z) cap G^n(w)] <= abs(z-w)^{-alpha^2/2-xi(Q-alpha)+o_{abs(z-w)}(1)} P[G^n(z)] P[G^n(w)]
CONSTANT_SCOPE: rate depends only on (s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: rem:5.17
ROUTES: -
ROUTE_FOR: -
EDGE: rem:5.17 | source/paper.txt#eq-5.45@L2857-L2862 | pair geometry and Prop 5.2 applied to each distinct pair
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display node used by the second-moment and energy computations (5.57)-(5.58). Same corrections as rem:5.17 (AUTO-8: m >= 5, Z_n inside B_{eps_6}(z_0)).

NODE: lem:5.18
KIND: lemma
TITLE: The perfect points lie in the sphere, T^alpha and T-hat^alpha
STATEMENT_SOURCE: source/paper.txt#lem-5.18@L2865-L2866
PROOF_SOURCE: source/paper.txt#proof-lem-5.18@L2868-L2925
CONTRACT_ID: D.lem.5.18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P as in (5.44); s > S; K = K(s,alpha,gamma); alpha with xi(Q-alpha) > 0
SOURCE_QUANTIFIERS: alpha, gamma, s, beta; a.s.
SOURCE_CONCLUSION: a.s. P subset partial B_s intersect T^alpha_h intersect T-hat^alpha_h
CONSTANT_SCOPE: none (a.s. event Omega_0 made explicit in Lean, S3 section 3)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:perfect-pts, def:ballBdy, def:metricThickPts, lem:5.18#in-sphere, lem:5.18#thick, lem:5.18#metric-thick
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-5.18@L2865-L2866 | h, D, B_s of the standing setting
EDGE: def:perfect-pts | source/paper.txt#lem-5.18@L2865-L2866 | the set P
EDGE: def:ballBdy | source/paper.txt#lem-5.18@L2865-L2866 | the boundary of the ball B_s
EDGE: def:metricThickPts | source/paper.txt#lem-5.18@L2865-L2866 | T-hat^alpha of (1.10)
EDGE: lem:5.18#in-sphere | source/paper.txt#proof-lem-5.18@L2868-L2870 | P subset partial B_s
EDGE: lem:5.18#thick | source/paper.txt#proof-lem-5.18@L2871-L2889 | P subset T^alpha
EDGE: lem:5.18#metric-thick | source/paper.txt#proof-lem-5.18@L2890-L2925 | P subset T-hat^alpha
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. Three parts; S3-18/19/21 record the repairs. T^alpha is KPZ thickPts of a continuous circle-average version (AUTO-2); version independence by aux:thickpts-version.

NODE: lem:5.18#in-sphere
KIND: step
TITLE: P subset partial B_s: D_h(0,w) = s for w in P and the sphere/frontier identity
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.18@L2868-L2870
PROOF_SOURCE: source/paper.txt#proof-lem-5.18@L2868-L2870
CONTRACT_ID: D.lem.5.18.in-sphere
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: w in P; n_j -> infinity, z_j in Z'_{n_j}, z_j -> w; on G^{n_j}(z_j): D_h(0, B_{eps_{n_j}}(z_j)) in [s, s + eps_{n_j}^beta]
SOURCE_QUANTIFIERS: a.s.; w in P
SOURCE_CONCLUSION: the D_h-diameter of B_{eps_{n_j}}(z_j) tends to 0 (uniform continuity of D_h on compacts), so D_h(0,z_j) -> s and D_h(0,w) = s; hence a.s. P subset {D_h(0,.) = s} = partial B_s
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:perfect-pts, eq:5.1, def:ballBdy, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: def:perfect-pts | source/paper.txt#proof-lem-5.18@L2868-L2870 | characterization of P by sequences
EDGE: eq:5.1 | source/paper.txt#proof-lem-5.18@L2868-L2870 | G_{z,n}: D_h(0, B_{eps_n}(z)) in [s, s + eps_n^beta]
EDGE: def:ballBdy | source/paper.txt#proof-lem-5.18@L2868-L2870 | boundary of B_s
EDGE: asm:setting | source/paper.txt#proof-lem-5.18@L2868-L2870 | D_h induces the Euclidean topology and is a length metric
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-18 (G). 'a.s. P subset partial B_s' needs the identity partial B_s = {D_h(0,.) = s} (S1-01(ii)): the step {D = s} subset frontier of the open ball is the a.s. consequence of the length-space axiom (every point at distance s is a limit of points at distance < s). Slice B's lem:2.1#bdy-point carries only the other direction (boundary subset sphere). Reuse S1's ballBdy_eq_sphere; not supplied here.

NODE: lem:5.18#circle-avg-modulus
KIND: step
TITLE: Circle-average modulus (5.47) for a continuous modification
STATEMENT_SOURCE: source/paper.txt#eq-5.47@L2871-L2876
PROOF_SOURCE: source/paper.txt#eq-5.47@L2871-L2876
CONTRACT_ID: D.lem.5.18.circle-avg-modulus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: zeta in (0,1); z, z' in D; r, r' in (0,1] with 1/2 <= r/r' <= 2
SOURCE_QUANTIFIERS: zeta; a.s. random C > 0
SOURCE_CONCLUSION: after possibly replacing the circle average process by a continuous modification, for each zeta in (0,1) there a.s. exists a random C with abs(h_r(z) - h_{r'}(z')) <= C r^{-1/2} abs((z,r) - (z',r'))^{(1-zeta)/2} for all such z, z', r, r'
CONSTANT_SCOPE: C random
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hmp10-prop2.1, lem:A.1, ext:base-circleavg-version
ROUTES: -
ROUTE_FOR: -
EDGE: ext:hmp10-prop2.1 | source/paper.txt#eq-5.47@L2871-L2876 | circle-average modulus of continuity for a zero-boundary GFF
EDGE: lem:A.1 | source/paper.txt#eq-5.47@L2871-L2876 | transfer from the zero-boundary GFF to the whole-plane GFF via the Markov property decomposition h = zero-boundary GFF on B_3(0) + harmonic function
EDGE: ext:base-circleavg-version | source/paper.txt#eq-5.47@L2871-L2876 | existence of a continuous circle-average version
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Application of a cited result (premises discharged). S3-20: [HMP10, Prop 2.1] reads: circle average process of a zero-boundary GFF on a bounded domain U has a modification F~ such that for every 0 < gamma < 1/2 and eps, zeta > 0 there is a random finite M with abs(F~(z,r) - F~(w,s)) <= M (log(1/r))^zeta abs((z,r)-(w,s))^gamma / r^{gamma+eps} for z,w in U, r,s in (0,1], 1/2 <= r/s <= 2; (5.47) follows with gamma = (1-zeta)/2, eps = zeta/4. Whole-plane transfer: the paper says 'local absolute continuity'; what is true and easier is h on B_3(0) = zero-boundary GFF on B_3(0) + harmonic f on B_3(0), f a.s. C^1 on B_2(0) so circle averages of f are Lipschitz in (z,r); U = B_3(0). Lean: use KPZ lem23_circleAvg_continuity (modulus 3 sqrt(10 rho) log r^{-1}): then abs(h_r(w) - h_r(z)) <= 6 sqrt(10 rho) log r^{-1} for rho -> 0, which is o(log r^{-1}) and needs only abs(w - z) <= 2r; no random constant needed.

NODE: lem:5.18#circle-avg-transfer
KIND: step
TITLE: From (5.47) to abs(h_r(w) - h_r(z)) = o_r(log r^{-1}) for r in [delta,1], abs(w-z) <= delta^100 (5.48)
STATEMENT_SOURCE: source/paper.txt#eq-5.48@L2877-L2881
PROOF_SOURCE: source/paper.txt#eq-5.48@L2877-L2881
CONTRACT_ID: D.lem.5.18.circle-avg-transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: w in P; delta in (0,1); n with eps_n < delta and z in Z_n with abs(w-z) <= delta^100; r in [delta, 1]
SOURCE_QUANTIFIERS: delta, r
SOURCE_CONCLUSION: abs(h_r(w) - h_r(z)) <= C r^{-1/2} abs(w-z)^{(1-zeta)/2} <= C r^{-1/2 + 50(1-zeta)} = o_r(log r^{-1}) [repaired exponent; printed: -1/2 + (1-zeta)/200]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.18#circle-avg-modulus
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.18#circle-avg-modulus | source/paper.txt#eq-5.48@L2877-L2881 | (5.47) applied to (w, r) and (z, r)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-19 (F). The printed exponent -1/2 + (1-zeta)/200 is negative (about -0.4975 at zeta = 1/2), so C r^{exp}/log(1/r) tends to infinity and the stated o_r(log r^{-1}) is false for the printed bound. Correct computation: abs(w-z)^{(1-zeta)/2} <= delta^{50(1-zeta)} <= r^{50(1-zeta)} (delta <= r), so abs(h_r(w)-h_r(z)) <= C r^{-1/2+50(1-zeta)}, exponent positive for every zeta < 0.99. Conclusion unaffected. Lean: any zeta in (0,1/2], e.g. 1/2 (exponent 24.5), or use the KPZ modulus (S3-20) which needs only abs(w-z) <= 2r.

NODE: lem:5.18#thick
KIND: step
TITLE: P subset T^alpha_h (5.49)
STATEMENT_SOURCE: source/paper.txt#eq-5.49@L2879-L2889
PROOF_SOURCE: source/paper.txt#eq-5.49@L2879-L2889
CONTRACT_ID: D.lem.5.18.thick
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: w in P; delta in (0,1); z in Z'_n with eps_n < delta, abs(w-z) <= delta^100; z in Z'_n so G^n(z) occurs and hence E^n(z) occurs
SOURCE_QUANTIFIERS: a.s.; w in P
SOURCE_CONCLUSION: by Lemma 4.14, h_r(z) = (alpha + o_r(1)) log r^{-1} for r in [eps_n, eps_0]; with (5.48), h_r(w) = (alpha + o_r(1)) log r^{-1} for all r in [delta, 1]; sending delta -> 0 gives w in T^alpha_h
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.14, lem:5.18#circle-avg-transfer, def:perfect-pts, aux:thickpts-version, def:G-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.14 | source/paper.txt#eq-5.49@L2884-L2887 | (4.39): h_r(z) = (alpha + o_r(1)) log r^{-1} on E^n(z)
EDGE: lem:5.18#circle-avg-transfer | source/paper.txt#eq-5.49@L2884-L2887 | abs(h_r(w) - h_r(z)) = o_r(log r^{-1})
EDGE: def:perfect-pts | source/paper.txt#eq-5.49@L2879-L2883 | every w in P is approximated by z in Z'_n
EDGE: aux:thickpts-version | source/paper.txt#eq-5.49@L2887-L2889 | the modification used in (5.47) gives the same thick-point set as any continuous version (S1-05)
EDGE: def:G-n | source/paper.txt#eq-5.49@L2879-L2883 | z in Z'_n means G^n(z) occurs, hence E^n(z), the event of Lemma 4.14
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step ('a limit delta -> 0'). The uniformity of the o_r(1) over z (Lemma 4.14's rate chi-tilde_K depends only on K, alpha, gamma) is used implicitly. Whether T^alpha is that of the chosen modification or of another version is AUTO-2 / aux:thickpts-version.

NODE: lem:5.18#N-choice
KIND: step
TITLE: Choice of N >= m + 103 with sup of D_h over B_{eps_N}(z) at most eps_m^{xi(Q-alpha)} for all z in A_{1/4,1/3}(0) (5.50)
STATEMENT_SOURCE: source/paper.txt#eq-5.50@L2890-L2900
PROOF_SOURCE: source/paper.txt#eq-5.50@L2890-L2900
CONTRACT_ID: D.lem.5.18.N-choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r in [eps_{m+1}, eps_m]; m in N; D_h induces the Euclidean topology
SOURCE_QUANTIFIERS: w in P, r in (0, eps_1], m, then N
SOURCE_CONCLUSION: N >= m + 3 [printed; S3-21(i): N >= m + 103 so that eps_N < eps_{m+2}/100] is chosen so that sup over u, v in B_{eps_N}(z) of D_h(u,v) <= eps_m^{xi(Q-alpha)} for all z in A_{1/4,1/3}(0) (uniform continuity of D_h on a compact set); then n >= N+1 and z in Z'_n with abs(z-w) <= eps_N/2 are chosen; B_{eps_{m+2}}(z) subset B_r(w) subset B_{eps_{m-1}}(z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:perfect-pts
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-5.50@L2890-L2900 | D_h induces the Euclidean topology; uniform continuity on compacts
EDGE: def:perfect-pts | source/paper.txt#eq-5.50@L2900-L2905 | existence of n >= N+1, z in Z'_n with abs(z-w) <= eps_N/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter-choice step. S3-21(i): the printed 'eps_N < eps_{m+2}/100' does not follow from N >= m + 3 for small m (eps_{m+3} = eps_{m+2}/(m+3)); take N >= m + 103 (only m -> infinity matters as r -> 0). S3-16(6): the printed 'D_h(z,w) <= eps_N/2' must be abs(z-w) (Euclidean, as the next line compares Euclidean balls). S3-21: B_{eps_{m+2}}(z) subset B_r(w) subset B_{eps_{m-1}}(z) verified (r >= eps_{m+1} = (m+2) eps_{m+2} >= 5 eps_{m+2} >= abs(z-w) + eps_{m+2}).

NODE: lem:5.18#metric-lower
KIND: step
TITLE: Lower bound on S_r(w) = sup of D_h over B_r(w): at least eps_m^{xi(Q-alpha)+o_m(1)} = r^{xi(Q-alpha)+o_r(1)} (5.51)
STATEMENT_SOURCE: source/paper.txt#eq-5.51@L2905-L2915
PROOF_SOURCE: source/paper.txt#eq-5.51@L2905-L2915
CONTRACT_ID: D.lem.5.18.metric-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: w in P; z in Z'_n with abs(z-w) <= eps_N/2; r in [eps_{m+1}, eps_m]; E^N(z) occurs (E^n(z) subset E^N(z) since n >= N+1)
SOURCE_QUANTIFIERS: w, r
SOURCE_CONCLUSION: sup over u, v in B_r(w) of D_h(u,v) >= sup over u, v in A_{eps_N,eps_{m+2}}(z) of D_h(u,v) >= eps_m^{xi(Q-alpha)+o_m(1)} = r^{xi(Q-alpha)+o_r(1)}
CONSTANT_SCOPE: o(1) rate depends only on (K, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.15, lem:5.18#N-choice, def:G-n
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.15 | source/paper.txt#eq-5.51@L2905-L2915 | (4.46) lower bound for the sup over the annulus A_{eps_N,eps_{m+2}}(z) on E^N(z)
EDGE: lem:5.18#N-choice | source/paper.txt#eq-5.51@L2905-L2915 | B_{eps_{m+2}}(z) subset B_r(w) so sup over the annulus is a lower bound
EDGE: def:G-n | source/paper.txt#eq-5.51@L2905-L2915 | z in Z'_n: G^n(z) occurs so E^n(z) subset E^N(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. AUTO-4: Lemma 4.15 carries the weakened condition 6 (the lower bound of (4.46) uses condition 4 only; the upper bound in #metric-upper uses condition 6 with the exp(xi A (log(eps_{j-1}/eps_j))^{3/4}) factor). S3-21(iii): o_m(1) rate depends on K (fixed); eps_{m-1} = eps_m^{1+o(1)}.

NODE: lem:5.18#metric-upper
KIND: step
TITLE: Upper bound on S_r(w): at most eps_m^{xi(Q-alpha)+o_m(1)} + eps_m^{xi(Q-alpha)} = r^{xi(Q-alpha)+o_r(1)} (5.52)
STATEMENT_SOURCE: source/paper.txt#eq-5.52@L2916-L2925
PROOF_SOURCE: source/paper.txt#eq-5.52@L2916-L2925
CONTRACT_ID: D.lem.5.18.metric-upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: same data; B_r(w) subset B_{eps_{m-1}}(z) = A_{eps_N,eps_{m-1}}(z) union closure of B_{eps_N}(z)
SOURCE_QUANTIFIERS: w, r
SOURCE_CONCLUSION: sup over u, v in B_r(w) of D_h(u,v) <= sup over A_{eps_N,eps_{m-1}}(z) of D_h + sup over B_{eps_N}(z) of D_h <= eps_m^{xi(Q-alpha)+o_m(1)} + eps_m^{xi(Q-alpha)} = r^{xi(Q-alpha)+o_r(1)}; with (5.51), log S_r(w)/log r -> xi(Q-alpha), i.e. w in T-hat^alpha
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.15, lem:5.18#N-choice, def:supDistBall
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.15 | source/paper.txt#eq-5.52@L2916-L2922 | (4.46) upper bound on E^N(z), with condition 6 (AUTO-4)
EDGE: lem:5.18#N-choice | source/paper.txt#eq-5.52@L2916-L2922 | (5.50) bound on sup over B_{eps_N}(z)
EDGE: def:supDistBall | source/paper.txt#eq-5.52@L2916-L2925 | S_r(w) as the sup of D_h over u, v in B_r(w)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. S3-21: the sup over the open annulus equals the sup over its closure by continuity, so u in B_{eps_N}(z), v in the annulus is covered by diam B_{eps_N}(z) + sup over the annulus. AUTO-4 noted at lem:5.18#metric-lower.

NODE: lem:5.18#metric-thick
KIND: step
TITLE: P subset T-hat^alpha_h: the limit along all r -> 0
STATEMENT_SOURCE: source/paper.txt#proof-lem-5.18@L2890-L2925
PROOF_SOURCE: source/paper.txt#proof-lem-5.18@L2890-L2925
CONTRACT_ID: D.lem.5.18.metric-thick
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: w in P; every r in (0, eps_1] treated
SOURCE_QUANTIFIERS: w; r -> 0
SOURCE_CONCLUSION: log S_r(w)/log r -> xi(Q-alpha) as r -> 0 along all r (not a sequence), i.e. w in T-hat^alpha_h
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.18#metric-lower, lem:5.18#metric-upper, def:metricThickPts
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.18#metric-lower | source/paper.txt#proof-lem-5.18@L2905-L2915 | (5.51)
EDGE: lem:5.18#metric-upper | source/paper.txt#proof-lem-5.18@L2916-L2925 | (5.52)
EDGE: def:metricThickPts | source/paper.txt#proof-lem-5.18@L2925-L2925 | definition (1.10) of T-hat^alpha
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (limit r -> 0 / definition check). S3-21(iv): the definition (1.10) requires the limit along all r -> 0; every r in (0, eps_1] is treated (m determined by r).

NODE: prop:5.19
KIND: proposition
TITLE: Frostman measure on the perfect points: dim_H P >= Delta with F_C, on a measurable event of positive probability
STATEMENT_SOURCE: source/paper.txt#prop-5.19@L2926-L2934
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L2935-L3075
CONTRACT_ID: D.prop.5.19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (xi - sqrt(4 - 2 xi Q + xi^2), xi + sqrt(4 - 2 xi Q + xi^2)); Delta < 2 - alpha^2/2 - xi(Q-alpha); C > 0; s > S; K = K(s,alpha,gamma); beta in (0, xi(Q-alpha))
SOURCE_QUANTIFIERS: alpha, gamma, s, beta, Delta, C
SOURCE_CONCLUSION: P[dim_H P >= Delta and D_h(partial B_{5/6}(0), partial B_{7/8}(0)) >= C] > 0; delivered in the measurable form: there is a measurable event Gamma = limsup Gamma_n with P[Gamma] >= 1/C' > 0 on which F_C holds, ofReal Delta <= dim_H P (on Gamma) [R2, S3-23]
CONSTANT_SCOPE: all constants depend only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:S-threshold, def:K-choice, def:perfect-pts, def:Gamma-n, prop:5.19#energy-method, prop:5.19#first-moment, prop:5.19#second-moment, prop:5.19#energy-moment, prop:5.19#paley-zygmund, prop:5.19#gamma-n, prop:5.19#limsup-event, prop:5.19#weak-limit, prop:5.19#finite-energy, prop:5.19#support, prop:5.19#dim-conclusion, thm:1.2#proof-lower-alpha-range
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#prop-5.19@L2926-L2934 | h, D, B_s of the standing setting
EDGE: def:S-threshold | source/paper.txt#prop-5.19@L2926-L2929 | s > S
EDGE: def:K-choice | source/paper.txt#prop-5.19@L2926-L2934 | K as in Prop 5.1
EDGE: def:perfect-pts | source/paper.txt#prop-5.19@L2926-L2934 | the set P
EDGE: def:Gamma-n | source/paper.txt#proof-prop-5.19@L3058-L3066 | the measurable event Gamma
EDGE: prop:5.19#energy-method | source/paper.txt#proof-prop-5.19@L2935-L2945 | reduction of dim_H P >= Delta to a nontrivial measure of finite Delta-energy on P
EDGE: prop:5.19#first-moment | source/paper.txt#proof-prop-5.19@L2956-L2962 | (5.56)
EDGE: prop:5.19#second-moment | source/paper.txt#proof-prop-5.19@L2963-L3003 | (5.57)
EDGE: prop:5.19#energy-moment | source/paper.txt#proof-prop-5.19@L3004-L3045 | (5.58)
EDGE: prop:5.19#paley-zygmund | source/paper.txt#proof-prop-5.19@L3050-L3057 | P[C^{-1} <= 1_{F_C} nu_n(B) <= C] >= 1/C
EDGE: prop:5.19#gamma-n | source/paper.txt#proof-prop-5.19@L3058-L3066 | P[Gamma_n] >= 1/C
EDGE: prop:5.19#limsup-event | source/paper.txt#proof-prop-5.19@L3063-L3066 | P[Gamma] > 0
EDGE: prop:5.19#weak-limit | source/paper.txt#proof-prop-5.19@L3064-L3070 | Prokhorov weak limit nu, nontrivial
EDGE: prop:5.19#finite-energy | source/paper.txt#proof-prop-5.19@L3066-L3071 | Portmanteau: I_Delta(nu) <= liminf < infinity
EDGE: prop:5.19#support | source/paper.txt#proof-prop-5.19@L3072-L3074 | supp nu subset P
EDGE: prop:5.19#dim-conclusion | source/paper.txt#proof-prop-5.19@L3072-L3075 | closing sentence: with positive probability dim_H P >= Delta and F_C occurs
EDGE: thm:1.2#proof-lower-alpha-range | source/paper.txt#prop-5.19@L2926-L2934 | hypothesis alpha in I implies alpha in (-2,2) and alpha < Q, i.e. xi(Q-alpha) > 0, which Prop 5.1 and Lemma 5.18 require
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. S3-23 [P] 'Measurable event (R2)': the event delivered is Gamma (a measurable limsup), and on Gamma intersect Omega_0 (the a.s. event of Lemma 5.18) one has F_C and ofReal Delta <= dim_H P <= dim^0_H(partial B_s cap T^alpha cap T-hat^alpha); P[Gamma] >= 1/C > 0; not 'P[dim P >= Delta, F_C] > 0' as an unmeasured statement. S3-28 [Q]: beta plays no role beyond beta < xi(Q-alpha) (the paper's 'close to xi(Q-alpha)' is unnecessary); Prop 5.19 can fix beta := xi(Q-alpha)/2. Source says alpha is in the open interval I, equivalently alpha^2/2 + xi(Q-alpha) < 2.

NODE: prop:5.19#exponent-ineq
KIND: step
TITLE: Exponent inequality alpha^2/2 + beta < alpha^2/2 + xi(Q-alpha) < 2 for alpha in I
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.19@L3000-L3003
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L3000-L3003
CONTRACT_ID: D.prop.5.19.exponent-ineq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (xi - sqrt(4 - 2 xi Q + xi^2), xi + sqrt(4 - 2 xi Q + xi^2)); beta < xi(Q-alpha)
SOURCE_QUANTIFIERS: alpha; beta
SOURCE_CONCLUSION: alpha^2/2 + xi(Q-alpha) < 2 iff (alpha - xi)^2 < 4 - 2 xi Q + xi^2 (alpha in I); with beta < xi(Q-alpha): alpha^2/2 + beta < alpha^2/2 + xi(Q-alpha) < 2; also alpha^2/2 + beta + Delta < alpha^2/2 + xi(Q-alpha) + Delta < 2 for Delta < 2 - alpha^2/2 - xi(Q-alpha)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter/arithmetic step (exponent bookkeeping; spec section 6 'parameter choice'). Pure real-number algebra; no dependencies. S3-23: 'alpha^2 - 2 xi alpha + 2 xi Q - 4 < 0 iff (alpha - xi)^2 < 4 - 2 xi Q + xi^2'; checked on a 39 x 40 (gamma,d) grid (chk_exponents).

NODE: prop:5.19#energy-method
KIND: step
TITLE: Energy method: a nontrivial Borel measure on P with finite Delta-energy gives dim_H P >= Delta
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.19@L2935-L2945
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L2935-L2945
CONTRACT_ID: D.prop.5.19.energy-method
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X subset C a set; nu a non-trivial finite Borel measure supported on X with I_Delta(nu) < infinity
SOURCE_QUANTIFIERS: X; nu; Delta > 0
SOURCE_CONCLUSION: dim_H X >= Delta (easy direction of the energy method / Frostman's lemma [MP10, Thm 4.27])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:mp10-thm4.27, eq:5.54
ROUTES: -
ROUTE_FOR: -
EDGE: ext:mp10-thm4.27 | source/paper.txt#proof-prop-5.19@L2940-L2942 | energy method for the lower bound dim_H X >= Delta
EDGE: eq:5.54 | source/paper.txt#proof-prop-5.19@L2935-L2939 | definition of I_Delta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Application of a cited result (energy bound to dimension bound, spec section 6). S3-23(v): only the easy direction is used; KPZ ofReal_le_dimH_of_energy_lt_top has no closedness hypothesis. The printed statement says 'X closed'; unused.

NODE: prop:5.19#first-moment
KIND: step
TITLE: First moment: E[nu_n(B_{eps_4}(z_0)) 1_{F_C}] >= c > 0 uniformly in n (5.56)
STATEMENT_SOURCE: source/paper.txt#eq-5.56@L2956-L2962
PROOF_SOURCE: source/paper.txt#eq-5.56@L2956-L2962
CONTRACT_ID: D.prop.5.19.first-moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: C > 0; Prop 5.3; number of points of Z_n comparable to eps_4^2/eps_{n-3}^2 (eps_6^2 by AUTO-8)
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: E[nu_n(B_{eps_4}(z_0)) 1_{F_C}] = sum over z in Z_n of (P[G^n(z) cap F_C]/P[G^n(z)]) x pi eps_{n-3}^2 >= c
CONSTANT_SCOPE: c depends only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.3, def:nu-n, def:Z-n
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.3 | source/paper.txt#eq-5.56@L2956-L2962 | P[G^n(z) cap F_C] >= c P[G^n(z)] for each z
EDGE: def:nu-n | source/paper.txt#eq-5.56@L2956-L2962 | the measures nu_n
EDGE: def:Z-n | source/paper.txt#eq-5.56@L2956-L2962 | number of lattice points
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (counting construction). S3-17(d): the count is #Z_n ~ eps_4^2/eps_{n-3}^2; B_{eps_{n-3}}(z) for z near partial B_{eps_4}(z_0) leaves B_{eps_4}(z_0): immaterial (restrict to z in B_{eps_4/2}(z_0)); cells are half-open squares in Lean (S3-17(b)).

NODE: prop:5.19#second-moment
KIND: step
TITLE: Second moment: E[nu_n(B_{eps_4}(z_0))^2] bounded above independently of n (5.57)
STATEMENT_SOURCE: source/paper.txt#eq-5.57@L2963-L3003
PROOF_SOURCE: source/paper.txt#eq-5.57@L2963-L3003
CONTRACT_ID: D.prop.5.19.second-moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Props 5.1 and 5.2 via (5.45); eps_{n-3} = eps_n^{1+o_n(1)}; alpha in I
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: E[nu_n(B_{eps_4}(z_0))^2] <= C1 eps_{n-3}^4 sum over z in Z_n of eps_n^{-alpha^2/2-beta+o_n(1)}... + double integral over D x D of abs(u-v)^{-alpha^2/2-xi(Q-alpha)-o_{abs(u-v)}(1)} du dv, bounded by a constant depending only on (s,alpha,gamma)
CONSTANT_SCOPE: constants depend only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.1, eq:5.45, def:nu-n, def:Z-n, prop:5.19#exponent-ineq
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.1 | source/paper.txt#eq-5.57@L2963-L2975 | diagonal terms: 1/P[G^n(z)] <= eps_n^{-alpha^2/2-beta-o_n(1)}
EDGE: eq:5.45 | source/paper.txt#eq-5.57@L2976-L2995 | off-diagonal terms via the two-point kernel (5.45) (Prop 5.2 for distinct pairs)
EDGE: def:nu-n | source/paper.txt#eq-5.57@L2963-L2975 | expansion of nu_n(B)^2 as a double sum over lattice cells
EDGE: prop:5.19#exponent-ineq | source/paper.txt#eq-5.57@L2998-L3003 | the exponents are below 2, so the sum and the double integral are finite
EDGE: def:Z-n | source/paper.txt#eq-5.57@L2963-L2975 | the sums run over the lattice points z, w in Z_n, counted against the integral over D x D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (second-moment estimate; Riemann-sum to integral comparison). S3-23(i)-(ii): off-diagonal sum <= eps_{n-3}^4 sum abs(z-w)^{-kappa-o} <~ integral of abs(u-v)^{-kappa-o} over D x D with kappa = alpha^2/2 + xi(Q-alpha) < 2, where o is a deterministic rate and m = m(abs(z-w)) >= 5; diagonal: #Z_n eps_{n-3}^4 P[G^n]^{-1} ~ eps_n^{2-alpha^2/2-beta+o(1)} bounded since alpha^2/2 + beta < 2. No separated case (S2-P4, abs(z-w) >= eps_1) occurs: Z_n is inside B_{eps_6}(z_0), so every distinct pair has abs(z-w) <= 2 eps_6 < eps_5, and no far-pair estimate is needed or supplied. This display (5.57) is not in the mechanical inventory.

NODE: prop:5.19#energy-moment
KIND: step
TITLE: Expected Delta-energy: E[I_Delta(nu_n)] bounded above independently of n (5.58)
STATEMENT_SOURCE: source/paper.txt#eq-5.58@L3004-L3045
PROOF_SOURCE: source/paper.txt#eq-5.58@L3004-L3045
CONTRACT_ID: D.prop.5.19.energy-moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Delta < 2 - alpha^2/2 - xi(Q-alpha); Props 5.1, 5.2
SOURCE_QUANTIFIERS: n; Delta
SOURCE_CONCLUSION: E[I_Delta(nu_n)] <= C1 (eps_n^{2-alpha^2/2-beta-Delta-o_n(1)} + double integral over D x D of abs(u-v)^{-Delta-alpha^2/2-xi(Q-alpha)-o_{abs(u-v)}(1)} du dv), bounded by a constant depending only on (s,alpha,gamma) since alpha^2/2 + beta + Delta < alpha^2/2 + xi(Q-alpha) + Delta < 2
CONSTANT_SCOPE: constants depend only on (C, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.1, eq:5.45, eq:5.54, def:nu-n, def:Z-n, prop:5.19#exponent-ineq
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.1 | source/paper.txt#eq-5.58@L3004-L3030 | diagonal term: P[G^n(z)]^{-1} lower bound
EDGE: eq:5.45 | source/paper.txt#eq-5.58@L3030-L3041 | off-diagonal terms via the two-point kernel
EDGE: eq:5.54 | source/paper.txt#eq-5.58@L3004-L3010 | the energy I_Delta(nu_n) integrated against nu_n x nu_n
EDGE: def:nu-n | source/paper.txt#eq-5.58@L3004-L3010 | nu_n expanded over lattice cells
EDGE: prop:5.19#exponent-ineq | source/paper.txt#eq-5.58@L3040-L3045 | exponent sums below 2
EDGE: def:Z-n | source/paper.txt#eq-5.58@L3004-L3010 | the energy sum runs over lattice points z, w in Z_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. S3-23(ii): energy diagonal eps_n^{2-alpha^2/2-beta-Delta-o(1)} bounded since Delta < 2 - alpha^2/2 - xi(Q-alpha) < 2 - alpha^2/2 - beta; S3-17(b): for lattice cells the factor |u-v| <= (1 + 2 sqrt 2)|z-w| replaces <= 3|z-w| (balls). The source's displayed first line writes the diagonal integral as eps_{n-3}^{4-Delta}.

NODE: prop:5.19#paley-zygmund
KIND: step
TITLE: Chebyshev and Paley-Zygmund: P[C^{-1} <= 1_{F_C} nu_n(B_{eps_4}(z_0)) <= C] >= 1/C
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.19@L3050-L3057
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L3050-L3057
CONTRACT_ID: D.prop.5.19.paley-zygmund
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: mean of 1_{F_C} nu_n(B) bounded below (5.56); variance bounded above (5.57)
SOURCE_QUANTIFIERS: n; C > 1 a deterministic constant
SOURCE_CONCLUSION: there is a deterministic C > 1 such that for every n, P[C^{-1} <= 1_{F_C} nu_n(B_{eps_4}(z_0)) <= C] >= 1/C
CONSTANT_SCOPE: C depends only on (C_F, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.19#first-moment, prop:5.19#second-moment, ext:standard-paley-zygmund
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.19#first-moment | source/paper.txt#proof-prop-5.19@L3050-L3051 | mean bounded below independently of n
EDGE: prop:5.19#second-moment | source/paper.txt#proof-prop-5.19@L3050-L3052 | variance bounded above independently of n
EDGE: ext:standard-paley-zygmund | source/paper.txt#proof-prop-5.19@L3051-L3053 | Paley-Zygmund inequality for the lower bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (named standard inequality with premises discharged). Symbol clash: C is both the F_C parameter and this constant (tex:L2584); rename. Chebyshev is routine.

NODE: prop:5.19#gamma-n
KIND: step
TITLE: P[Gamma_n] >= 1/C with Gamma_n = {C^{-1} <= 1_{F_C} nu_n(B) <= C, I_Delta(nu_n) <= C} (5.59)
STATEMENT_SOURCE: source/paper.txt#eq-5.59@L3058-L3062
PROOF_SOURCE: source/paper.txt#eq-5.59@L3058-L3062
CONTRACT_ID: D.prop.5.19.gamma-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E[I_Delta(nu_n)] <= C2 for all n (5.58); Markov inequality; C increased
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: after possibly increasing C, P[Gamma_n] >= 1/C for every n
CONSTANT_SCOPE: C depends only on (C_F, s, alpha, gamma)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.19#paley-zygmund, prop:5.19#energy-moment, def:Gamma-n
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.19#paley-zygmund | source/paper.txt#eq-5.59@L3058-L3062 | P[C^{-1} <= 1_{F_C} nu_n(B) <= C] >= 1/C
EDGE: prop:5.19#energy-moment | source/paper.txt#eq-5.59@L3058-L3062 | E[I_Delta(nu_n)] <~ 1, Markov inequality
EDGE: def:Gamma-n | source/paper.txt#eq-5.59@L3058-L3062 | the event Gamma_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (union of two events, Markov inequality). Measurability of Gamma_n: S3-23(iii).

NODE: prop:5.19#limsup-event
KIND: step
TITLE: P[Gamma] > 0 for Gamma = limsup Gamma_n, and F_C holds on Gamma
STATEMENT_SOURCE: source/paper.txt#eq-5.59@L3063-L3066
PROOF_SOURCE: source/paper.txt#eq-5.59@L3063-L3066
CONTRACT_ID: D.prop.5.19.limsup-event
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P[Gamma_n] >= 1/C for all n; Gamma_n measurable
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: P[Gamma] = P[limsup Gamma_n] >= limsup P[Gamma_n] >= 1/C > 0 (reverse Fatou); on Gamma, F_C necessarily occurs since 1_{F_C} nu_n(B) >= C^{-1} > 0 infinitely often
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.19#gamma-n, def:Gamma-n
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.19#gamma-n | source/paper.txt#eq-5.59@L3063-L3066 | P[Gamma_n] >= 1/C
EDGE: def:Gamma-n | source/paper.txt#eq-5.59@L3063-L3066 | Gamma = limsup Gamma_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (limit n -> infinity; limsup closure). The source says 'Hence with positive probability, Gamma_n occurs for infinitely many n'; S3-23(iii) supplies reverse Fatou.

NODE: prop:5.19#weak-limit
KIND: step
TITLE: Frostman measure construction: weak subsequential limit nu of the nu_n on Gamma, nontrivial
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.19@L3064-L3070
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L3064-L3070
CONTRACT_ID: D.prop.5.19.weak-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: on Gamma, nu_{n_k} with total mass in [C^{-1}, C] on a compact set; total mass bounded by the energy bound on a compact support of diameter <= 4 eps_4
SOURCE_QUANTIFIERS: omega in Gamma; subsequence n_k (random)
SOURCE_CONCLUSION: on Gamma there is a (random) subsequence nu_{n_k} converging weakly to a nontrivial finite Borel measure nu on the compact closure of B_{eps_4}(z_0) with nu(C) = lim nu_{n_k}(C) >= C^{-1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:Gamma-n, ext:standard-prokhorov, ext:mww16-prop4.8, def:nu-n, def:Z-n, eq:5.54
ROUTES: -
ROUTE_FOR: -
EDGE: def:Gamma-n | source/paper.txt#proof-prop-5.19@L3064-L3066 | on Gamma the nu_n satisfy the bounds along a subsequence
EDGE: ext:standard-prokhorov | source/paper.txt#proof-prop-5.19@L3064-L3066 | Prokhorov: tightness/weak compactness of measures on a fixed compact set
EDGE: ext:mww16-prop4.8 | source/paper.txt#proof-prop-5.19@L3046-L3049 | the paper constructs the Frostman measure 'as in the proof of [MWW16, Prop 4.8]'
EDGE: def:nu-n | source/paper.txt#proof-prop-5.19@L3064-L3070 | nu_n supported on cells inside a fixed compact set, so Prokhorov applies
EDGE: def:Z-n | source/paper.txt#proof-prop-5.19@L3064-L3070 | the cells lie in a ball of diameter <= 4 eps_4 (indeed inside B_{eps_6}(z_0) plus a cell)
EDGE: eq:5.54 | source/paper.txt#proof-prop-5.19@L3064-L3070 | total mass nu_n(C)^2 <= diam^Delta I_Delta(nu_n) <= C (S3-17(c)) bounds the mass uniformly
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-22 (G). The paper refers to 'the proof of [MWW16, Proposition 4.8]' and does not apply it as a black box (its hypotheses are not verified here: the sets are not nested and not pointwise events, the F_C event is carried, measures live on cells at scale eps_{n-3}). MWW16 Prop 4.8 (source/secondary/1401.0217/src/aop995.tex L2319-L2336, transcribed in the audit): P_1 supset P_2 supset ... random nested closed sets, s_n -> 0, 0 < a < 2, f(s) = s^{a+o(1)}; if P[z in P_n] > 0 and P[z,w in P_n] f(max(s_n,abs(z-w))) <= P[z in P_n] P[w in P_n] then P[dim_H(cap P_n) >= alpha] > 0 for alpha < 2 - a. Differences: (i) not nested, P is limsup type (supp nu subset P is via the sequence characterization, replacing nestedness); (ii) cells at scale eps_{n-3}; (iii) an extra event F_C carried through; (iv) eps_{n-3} = eps_n^{1+o_n(1)} (slow: log eps_{n-3}/log eps_n = 0.57, 0.67, 0.87, 0.96 at n = 6, 10, 30, 100). Lean: KPZ layers A and B (nuMeasure, lintegral_nuMeasure_double_le, exists_event_weak_limit, ofReal_le_dimH_of_energy_lt_top) exist; a generic Layer C with (a) abstract closed-set family, (b) mean >= c instead of 1, (c) an extra event F carried to the limit event is missing (about 150-250 lines per K3.2). S3-17(c): total mass bound nu_n(C)^2 <= diam^Delta I_Delta(nu_n) on a compact support of diameter <= 4 eps_4 (one line omitted by the paper).

NODE: prop:5.19#finite-energy
KIND: step
TITLE: The limit nu has finite Delta-energy: I_Delta(nu) <= liminf I_Delta(nu_{n_k}) <= C
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.19@L3066-L3071
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L3066-L3071
CONTRACT_ID: D.prop.5.19.finite-energy
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: nu_{n_k} -> nu weakly; f(z,w) = abs(z-w)^{-Delta} is lower semicontinuous and bounded below on D x D; nu_{n_k} tensor nu_{n_k} -> nu tensor nu weakly
SOURCE_QUANTIFIERS: omega in Gamma
SOURCE_CONCLUSION: I_Delta(nu) <= liminf_k I_Delta(nu_{n_k}) <= C < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.19#weak-limit, ext:standard-portmanteau, eq:5.54
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.19#weak-limit | source/paper.txt#proof-prop-5.19@L3066-L3068 | the weak limit nu
EDGE: ext:standard-portmanteau | source/paper.txt#proof-prop-5.19@L3066-L3070 | Portmanteau: integral of a lower semicontinuous function bounded below is lsc under weak convergence
EDGE: eq:5.54 | source/paper.txt#proof-prop-5.19@L3068-L3071 | I_Delta(nu_{n_k}) <= C on Gamma_{n_k}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (application of a cited standard result with lsc premise discharged). S3-23(iv).

NODE: prop:5.19#support
KIND: step
TITLE: supp nu subset P: each point of the support is a limit of points z_{n_k} in Z'_{n_k}
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.19@L3072-L3075
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L3072-L3075
CONTRACT_ID: D.prop.5.19.support
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: each nu_n is supported on the union over z in Z'_n of B_{eps_{n-3}}(z); nu_{n_k} -> nu weakly
SOURCE_QUANTIFIERS: omega in Gamma
SOURCE_CONCLUSION: every point of supp nu is a limit of points z_{n_k} in Z'_{n_k}; by the sequence characterization (5.44), supp nu subset P
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:nu-n, def:perfect-pts, prop:5.19#weak-limit
ROUTES: -
ROUTE_FOR: -
EDGE: def:nu-n | source/paper.txt#proof-prop-5.19@L3072-L3074 | support of nu_n is in the union of cells of Z'_n
EDGE: def:perfect-pts | source/paper.txt#proof-prop-5.19@L3072-L3075 | the 'Equivalently' characterization of P by sequences
EDGE: prop:5.19#weak-limit | source/paper.txt#proof-prop-5.19@L3072-L3075 | nu is a weak limit
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (support claim). S3-22(i): this replaces the nestedness / closedness argument of MWW16 (mu_*(C minus P_n) <= liminf = 0); S3-17(b) cell diameters tend to 0, so the characterization is unchanged for half-open squares.

NODE: prop:5.20
KIND: proposition
TITLE: Positive probability of large dimension and B_s inside B_{7/8}(0), for every s > 0
STATEMENT_SOURCE: source/paper.txt#prop-5.20@L3076-L3079
PROOF_SOURCE: source/paper.txt#proof-prop-5.20@L3080-L3104
CONTRACT_ID: D.prop.5.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; Delta < 2 - xi(Q-alpha) - alpha^2/2; [S3-26: alpha in the open interval I, as in Prop 5.19]
SOURCE_QUANTIFIERS: alpha, gamma, s, Delta
SOURCE_CONCLUSION: with positive probability dim^0_H(partial B_s cap T^alpha_h cap T-hat^alpha_h) >= Delta and B_s subset B_{7/8}(0); delivered in the measurable form: a measurable event A_s of positive probability on which both hold [R2, S3-23/S3-25]
CONSTANT_SCOPE: event depends on (s, alpha, gamma, Delta, D, P, H)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, prop:5.20#large-s, prop:5.20#weyl-reduction, prop:5.20#abs-cont
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#prop-5.20@L3076-L3079 | h, D, B_s of the standing setting
EDGE: prop:5.20#large-s | source/paper.txt#proof-prop-5.20@L3080-L3086 | case s > S via Lemma 5.18 and Prop 5.19 with C = s
EDGE: prop:5.20#weyl-reduction | source/paper.txt#proof-prop-5.20@L3087-L3094 | reduction of s in (0,S] to the level 2S
EDGE: prop:5.20#abs-cont | source/paper.txt#proof-prop-5.20@L3095-L3104 | locality plus absolute continuity of law(h) and law(h~) on B_{7/8}(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement node. AUTO-8: the reduction to large s uses h~ = h + xi^{-1} log(2S/s) (S3-24, sign repaired); the two-point estimates behind Prop 5.19 are for m >= 5 with Z_n inside B_{eps_6}(z_0). S3-26 [P]: as printed Prop 5.20 has no assumption on alpha but the proof uses Prop 5.19 (alpha in I); c(alpha) = 2 - xi(Q-alpha) - alpha^2/2 > 0 exactly on I and <= 0 outside the closed interval; for alpha not in I the statement reduces to P[B_s subset B_{7/8}(0)] > 0 (true by P[F_s] > 0) but is not covered by the printed proof; Lean statement for alpha in I (the only case Thm 1.2 uses). S3-24: 's in [0,S]' must be (0,S] (division by s).

NODE: prop:5.20#large-s
KIND: step
TITLE: Case s > S: Prop 5.19 with C = s, Lemma 5.18, and D_h(partial B_{5/6}, partial B_{7/8}) >= s implies B_s subset B_{7/8}(0)
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.20@L3080-L3086
PROOF_SOURCE: source/paper.txt#proof-prop-5.20@L3080-L3086
CONTRACT_ID: D.prop.5.20.large-s
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > S; alpha in I; Delta < 2 - xi(Q-alpha) - alpha^2/2
SOURCE_QUANTIFIERS: s; Delta
SOURCE_CONCLUSION: with positive probability dim^0_H(partial B_s cap T^alpha_h cap T-hat^alpha_h) >= Delta and D_h(partial B_{5/6}(0), partial B_{7/8}(0)) >= s; on F_s also D_h(0, partial B_{7/8}(0)) >= s (every path from 0 to partial B_{7/8} crosses the annulus) so B_s subset B_{7/8}(0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.19, lem:5.18, def:F-C, asm:setting, thm:1.2#proof-lower-alpha-range
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.19 | source/paper.txt#proof-prop-5.20@L3080-L3084 | Prop 5.19 with C = s
EDGE: lem:5.18 | source/paper.txt#proof-prop-5.20@L3080-L3084 | P subset partial B_s cap T^alpha cap T-hat^alpha, so dim^0_H of the latter is at least dim_H P
EDGE: def:F-C | source/paper.txt#proof-prop-5.20@L3084-L3086 | F_s: D_h(partial B_{5/6}, partial B_{7/8}) >= s
EDGE: asm:setting | source/paper.txt#proof-prop-5.20@L3084-L3086 | D_h length metric: a path from 0 to partial B_{7/8}(0) crosses the annulus A_{5/6,7/8}(0)
EDGE: thm:1.2#proof-lower-alpha-range | source/paper.txt#proof-prop-5.20@L3080-L3084 | alpha in I implies alpha < 2 < Q, i.e. xi(Q-alpha) > 0, the premise of Lemma 5.18 and Prop 5.19 (taken tacitly in the source)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (monotonicity of dim_H under inclusion plus a deterministic ball containment). S3-23: the event delivered is Gamma intersect Omega_0 (Omega_0 the a.s. event of Lemma 5.18), measurable. The printed 'S as in Lemma 4.15' is S_A.

NODE: prop:5.20#weyl-reduction
KIND: step
TITLE: Weyl-scaling reduction for s in (0,S]: h~ = h + xi^{-1} log(2S/s) gives B_{2S}(0; D_{h~}) = B_s
STATEMENT_SOURCE: source/paper.txt#eq-5.61@L3087-L3094
PROOF_SOURCE: source/paper.txt#eq-5.61@L3087-L3094
CONTRACT_ID: D.prop.5.20.weyl-reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,S]; c := xi^{-1} log(2S/s) > 0; h~ := h + c; Axiom III: D_{h~} = e^{xi c} D_h = (2S/s) D_h
SOURCE_QUANTIFIERS: s in (0,S]
SOURCE_CONCLUSION: B_{2S}(0; D_{h~}) = {D_h(0,.) < s} = B_s exactly, hence partial B_{2S}(0;D_{h~}) = partial B_s; T^alpha_{h~} = T^alpha_h and T-hat^alpha_{h~} = T-hat^alpha_h (adding a constant changes circle averages by a constant, and T-hat^alpha is invariant under D -> lambda D); so (5.61) holds
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, def:metricThickPts, aux:thickpts-version
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-5.61@L3087-L3094 | Axiom III Weyl scaling for the added constant
EDGE: def:metricThickPts | source/paper.txt#eq-5.61@L3090-L3092 | T-hat^alpha unaffected by D -> lambda D
EDGE: aux:thickpts-version | source/paper.txt#eq-5.61@L3090-L3092 | T^alpha for h~ = h + c: the circle-average version of h + c is H + c, the thick-point set is unchanged
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-24 (F), AUTO-8. The printed shift h~ = h + xi^{-1} log(s/(2S)) has the sign reversed: D_{h~} = (s/(2S)) D_h so B_{2S}(0;D_{h~}) = {D_h(0,.) < 4S^2/s} which is not B_s (witness S = 3, s = 1: radius 36 versus 1). Unique repair: h~ := h + xi^{-1} log(2S/s) so D_{h~} = (2S/s) D_h and B_{2S}(0;D_{h~}) = B_s(0;D_h) exactly. Also 's in [0,S]' must be (0,S]. 2S > S is the level at which the s > S case is invoked. This step records the repaired reduction (recorded here, not supplied as proof of the printed sign).

NODE: prop:5.20#abs-cont
KIND: step
TITLE: Locality and absolute continuity: transfer positivity from level 2S for h~ to level s for h
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.20@L3095-L3104
PROOF_SOURCE: source/paper.txt#proof-prop-5.20@L3095-L3104
CONTRACT_ID: D.prop.5.20.abs-cont
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,S]; Psi_{2S}: the measurable event delivered at level 2S (Gamma cap Omega_0 as a function of the field); c = xi^{-1} log(2S/s); psi in C_c^infty with psi = c on B_{7/8}(0), 0 <= psi <= c, psi = 0 near partial D and outside D
SOURCE_QUANTIFIERS: s in (0,S]; Delta
SOURCE_CONCLUSION: the event A_s := {Psi_{2S}(h + psi) = 1} is measurable with P[A_s] > 0 (law(h + psi) and law(h) are mutually absolutely continuous on the whole field, psi vanishes on partial D so the normalization is preserved); on A_s: F_{2S}(h + psi) holds, D_{h+psi} = (2S/s) D_h internally on B_{7/8}, every D_{h+psi}-path of length < 2S from 0 stays in B_{7/8}, so B_{2S}(0;D_{h+psi}) = B_s(0;D_h) subset B_{7/8}(0), the boundaries agree, T^alpha and T-hat^alpha agree for h and h + psi on B_{7/8}, hence dim^0_H(partial B_s cap T^alpha cap T-hat^alpha) >= Delta and B_s subset B_{7/8}(0)
CONSTANT_SCOPE: event depends on (s, alpha, Delta, psi)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2, prop:5.20#weyl-reduction, prop:5.20#large-s, asm:setting, def:F-C, def:metricThickPts, aux:thickpts-version
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2 | source/paper.txt#proof-prop-5.20@L3095-L3104 | Cameron-Martin with the bump psi: mutual absolute continuity of law(h) and law(h + psi)
EDGE: prop:5.20#weyl-reduction | source/paper.txt#proof-prop-5.20@L3095-L3104 | the level-2S statement for h~ = h + c
EDGE: prop:5.20#large-s | source/paper.txt#proof-prop-5.20@L3095-L3104 | the event at level 2S > S
EDGE: asm:setting | source/paper.txt#proof-prop-5.20@L3095-L3104 | locality (Axiom II) and Weyl scaling (Axiom III) of the internal metric
EDGE: def:F-C | source/paper.txt#proof-prop-5.20@L3095-L3104 | F_{2S}(h + psi) holds on A_s, which gives the ball containment
EDGE: def:metricThickPts | source/paper.txt#proof-prop-5.20@L3095-L3104 | T-hat^alpha agrees for h and h + psi on B_{7/8}(0) (invariance under D -> lambda D, locality)
EDGE: aux:thickpts-version | source/paper.txt#proof-prop-5.20@L3095-L3104 | the circle-average version of h + psi is H + circleAvg psi; T^alpha is version independent
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-25 (G). The paper argues that {dim^0_H(partial B_{2S} cap T^alpha cap T-hat^alpha) >= Delta} cap {B_{2S} subset B_{7/8}(0)} is a.s. determined by h restricted to B_{7/8}(0) (locality, Axiom III) and that law(h~ restricted to B_{7/8}) and law(h restricted to B_{7/8}) are mutually absolutely continuous (Lemma A.2 with a bump = c on B_{7/8}, 0 outside D). Gaps: (i) the event {dim >= Delta} is not known measurable (R2), so 'same positive probability under an a.c. change of law' is not available; (ii) the locality claim is unproved (on {D_h(0,partial B_{7/8}) >= 2S} the ball and its boundary are determined by D_h(.,.;B_{7/8}); thick points are local; constants do not change T-hat^alpha). Audit repair (measurable and without (i)-(ii), about 150-250 lines): A_s as in the conclusion, pulled back by the measurable map h -> h + psi (and the version H + circleAvg psi). The paper's note that it is important to work with B_{7/8}(0) rather than D (circle averages over partial D differ) is subsumed since psi vanishes near partial D.

NODE: thm:1.2#proof-lower-event
KIND: step
TITLE: Measurable event of positive probability for the lower bound (R2) on which dim^0_H(partial B_s cap T^alpha cap T-hat^alpha) >= Delta
STATEMENT_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3108
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3108
CONTRACT_ID: D.thm.1.2.proof-lower-event
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; alpha in I; Delta < 2 - xi(Q-alpha) - alpha^2/2; H any continuous circle-average version
SOURCE_QUANTIFIERS: s, alpha, Delta; then H
SOURCE_CONCLUSION: there is a measurable event E (depending on s, alpha, Delta, H) with P[E] > 0 on which ofReal Delta <= dim^0_H(partial B_s cap thickPts H alpha cap T-hat^alpha); E is the event A_s (s <= S) or Gamma intersect Omega_0 (s > S) of Prop 5.20, intersected with the a.s. event that the version used in Lemma 5.18 agrees with H
CONSTANT_SCOPE: E depends on all data (gamma, D, P, h, s, alpha, H, Delta)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.20, aux:thickpts-version
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.20 | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | the Euclidean lower bound on an event of positive probability
EDGE: aux:thickpts-version | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | Prop 5.20 and Lemma 5.18 are about T^alpha for one continuous modification; the anchors quantify over every continuous version H (AUTO-2), related by version independence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-23/S3-25/S3-27(d) (measurability, R2). The source says only 'with positive probability' and the event {dim^0_H(...) >= Delta} is not known to be measurable (the dimension of a random set depending on omega). The audit supplies the measurable event: Gamma intersect Omega_0 for s > S (a measurable limsup; Omega_0 the a.s. event of Lemma 5.18) and the pull-back A_s = {Psi_{2S}(h + psi) = 1} for s <= S (S3-25), intersected with the version-independence event for T^alpha (S1-05). The frozen .lower companions require exactly such a measurable event E; the source does not address it. Recorded as an assembly NOTE; the Prop 5.20 conclusion is delivered in this measurable form by the nodes prop:5.19, prop:5.20#abs-cont.

NODE: thm:1.2#proof-lower-euclid
KIND: step
TITLE: Thm 1.2 lower bound, Euclidean, for T^alpha cap T-hat^alpha: immediate from Prop 5.20
STATEMENT_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3108
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3108
CONTRACT_ID: D.thm.1.2.proof-lower-euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; alpha in I; Delta < 2 - xi(Q-alpha) - alpha^2/2
SOURCE_QUANTIFIERS: s, alpha, Delta
SOURCE_CONCLUSION: the lower bound ess sup dim^0_H(partial B_s cap T^alpha cap T-hat^alpha) >= 2 - xi(Q-alpha) - alpha^2/2 follows from Prop 5.20, 'a strictly stronger statement'; in the R2 form: a measurable event of positive probability with dim^0_H >= Delta
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.20, thm:1.2#proof-lower-event
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.20 | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | Prop 5.20 gives positive probability for each Delta below the value
EDGE: thm:1.2#proof-lower-event | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | measurable form of the event
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step. Holds for alpha in the open interval I (S3-26); the passage to the closed interval and the ae-le upper bounds are not part of the lower bound. The deduction for T-hat^alpha alone and for T^alpha cap T-hat^alpha is monotonicity (aux:thick-mono, slice A).

NODE: thm:1.2#proof-lower-alpha-range
KIND: step
TITLE: I subset (-2,2): alpha in I satisfies alpha in [-2,2], the range of [GP19b, Prop 2.5]
STATEMENT_SOURCE: source/paper.txt#thm1.2-proof-lower@L3109-L3117
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3109-L3117
CONTRACT_ID: D.thm.1.2.proof-lower-alpha-range
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in (xi - sqrt(4 - 2 xi Q + xi^2), xi + sqrt(4 - 2 xi Q + xi^2)); Q = 2/gamma + gamma/2 > 2 for gamma in (0,2); xi = gamma/d_gamma in (0,2) (d_gamma > 2)
SOURCE_QUANTIFIERS: alpha in I
SOURCE_CONCLUSION: alpha_max = xi + sqrt(4 - 2 xi Q + xi^2) < 2 iff Q > 2 and alpha_min > -2; hence alpha in [-2,2]
CONSTANT_SCOPE: none (gamma-only arithmetic)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dg-dgamma-gt-two
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | alpha_max < 2 iff Q > 2 only when 0 < xi < 2, i.e. d_gamma > gamma/2, supplied by d_gamma > 2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-27(b). The source applies [GP19b, Prop 2.5] without checking its range hypothesis alpha in [-2,2]; the check is gamma-only arithmetic (I subset (-2,2)). Not supplied beyond the audit's statement of it.

NODE: thm:1.2#proof-lower-quantum
KIND: step
TITLE: Thm 1.2 lower bound, quantum: [GP19b, Prop 2.5] applied pathwise with X = partial B_s cap T-hat^alpha
STATEMENT_SOURCE: source/paper.txt#thm1.2-proof-lower@L3109-L3117
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3109-L3117
CONTRACT_ID: D.thm.1.2.proof-lower-quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; alpha in I; [GP19b, Prop 2.5]: a.s. for every Borel X subset C simultaneously dim^gamma_H(X cap T^alpha_h) >= dim^0_H(X cap T^alpha_h)/(xi(Q-alpha)), for alpha in [-2,2]
SOURCE_QUANTIFIERS: s, alpha, Delta; omega (X depends on omega)
SOURCE_CONCLUSION: on the measurable event E of positive probability of thm:1.2#proof-lower-event, apply [GP19b, Prop 2.5] pathwise with X = partial B_s cap T-hat^alpha (X cap T^alpha = partial B_s cap T^alpha cap T-hat^alpha): (i) dim^gamma_H(partial B_s cap T^alpha cap T-hat^alpha) >= dim^0_H(partial B_s cap T^alpha cap T-hat^alpha)/(xi(Q-alpha)) >= Delta/(xi(Q-alpha)) for each Delta < 2 - xi(Q-alpha) - alpha^2/2, the both-set bound; (ii) dim^gamma_H(partial B_s cap T-hat^alpha) >= the same quantity by inclusion (the metric-set bound, aux:thick-mono). Value: ess sup dim^gamma_H >= (2 - alpha^2/2)/(xi(Q-alpha)) - 1; in the R2 form, a measurable event of positive probability on which dim^gamma_H >= Delta'
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:gp19b-prop2.5, thm:1.2#proof-lower-euclid, thm:1.2#proof-lower-alpha-range, def:metricThickPts, thm:1.2#proof-lower-event
ROUTES: -
ROUTE_FOR: -
EDGE: ext:gp19b-prop2.5 | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | dim^gamma_H(X cap T^alpha) >= dim^0_H(X cap T^alpha)/(xi(Q-alpha)) simultaneously for all Borel X (here X = partial B_s cap T-hat^alpha)
EDGE: thm:1.2#proof-lower-euclid | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | the Euclidean lower bound for X cap T^alpha
EDGE: thm:1.2#proof-lower-alpha-range | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | premise alpha in [-2,2]
EDGE: def:metricThickPts | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | T-hat^alpha is the set whose intersection with the sphere is X
EDGE: thm:1.2#proof-lower-event | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | the same measurable event, intersected with the a.s. event of Prop 2.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Application step (carrier change Euclidean to quantum, a premise-discharge of a cited result). S3-27(b): X = partial B_s cap T-hat^alpha is random (depends on omega); the proposition is quantified over deterministic Borel X inside the a.s., so it applies pathwise to X(omega) (KPZ prop25_normalized holds for ALL X, no Borel hypothesis). S3-27(d): intersect the Euclidean event with the a.s. event of Prop 2.5 and the version-independence event; value arithmetic c(alpha)/(xi(Q-alpha)) = (2 - alpha^2/2)/(xi(Q-alpha)) - 1.

NODE: thm:1.1#proof-lower-monotone
KIND: step
TITLE: Monotonicity of Hausdorff dimension under inclusion: partial B_s cap T^alpha cap T-hat^alpha subset partial B_s
STATEMENT_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
PROOF_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
CONTRACT_ID: D.thm.1.1.proof-lower-monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A subset B subset C; dim^0_H and dim^gamma_H defined for all subsets
SOURCE_QUANTIFIERS: A, B
SOURCE_CONCLUSION: dim(A) <= dim(B) for both the Euclidean and the quantum Hausdorff dimension (applied with A = partial B_s cap T^alpha cap T-hat^alpha, B = partial B_s)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:ballBdy
ROUTES: -
ROUTE_FOR: -
EDGE: def:ballBdy | source/paper.txt#thm1.1-proof-lower@L3118-L3121 | B = the boundary of the D_h-ball B_s
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (monotonicity claim used in a reduction, spec section 6). S3-27(a). Elementary; no dependency on dimension theory beyond the definition.

NODE: thm:1.1#proof-lower-euclid
KIND: step
TITLE: Thm 1.1 lower bound, Euclidean: alpha = xi in Thm 1.2 gives ess sup dim^0_H(partial B_s) >= 2 - xi Q + xi^2/2
STATEMENT_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
PROOF_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
CONTRACT_ID: D.thm.1.1.proof-lower-euclid
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; alpha = xi lies in the open interval I (aux:xi-mem-interval)
SOURCE_QUANTIFIERS: s, Delta
SOURCE_CONCLUSION: for every Delta < 2 - xi Q + xi^2/2 there is a measurable event of positive probability on which dim^0_H(partial B_s) >= Delta; the value of Thm 1.2 at alpha = xi is 2 - xi(Q-xi) - xi^2/2 = 2 - xi Q + xi^2/2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-lower-euclid, aux:xi-mem-interval, thm:1.1#proof-lower-monotone
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-lower-euclid | source/paper.txt#thm1.1-proof-lower@L3118-L3120 | Thm 1.2 lower bound at alpha = xi
EDGE: aux:xi-mem-interval | source/paper.txt#thm1.1-proof-lower@L3118-L3120 | alpha = xi lies in the open interval I (r = 4 - 2 xi Q + xi^2 > 0 uses d_gamma > 1)
EDGE: thm:1.1#proof-lower-monotone | source/paper.txt#thm1.1-proof-lower@L3118-L3120 | partial B_s cap T^xi cap T-hat^xi subset partial B_s
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (parameter choice alpha = xi plus arithmetic). Value arithmetic: 2 - xi(Q-alpha) - alpha^2/2 at alpha = xi equals 2 - xi Q + xi^2/2 (S1-10). S3-27(c): xi in I for all gamma (radicand 4 - 2 xi Q + xi^2 > 0 since xi Q < 2 for d_gamma > 1 + gamma^2/4).

NODE: thm:1.1#proof-lower-quantum
KIND: step
TITLE: Thm 1.1 lower bound, quantum: alpha = gamma in Thm 1.2 gives ess sup dim^gamma_H(partial B_s) >= d_gamma - 1
STATEMENT_SOURCE: source/paper.txt#thm1.1-proof-lower@L3119-L3121
PROOF_SOURCE: source/paper.txt#thm1.1-proof-lower@L3119-L3121
CONTRACT_ID: D.thm.1.1.proof-lower-quantum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; alpha = gamma lies in the open interval I (aux:xi-mem-interval); xi = gamma/d_gamma, Q = 2/gamma + gamma/2
SOURCE_QUANTIFIERS: s, Delta
SOURCE_CONCLUSION: for every Delta < d_gamma - 1 there is a measurable event of positive probability on which dim^gamma_H(partial B_s) >= Delta; the value of Thm 1.2 at alpha = gamma is (2 - gamma^2/2)/(xi(Q-gamma)) - 1 = d_gamma - 1, since xi(Q-gamma) = (gamma/d_gamma)(2/gamma - gamma/2) = (2 - gamma^2/2)/d_gamma
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-lower-quantum, aux:xi-mem-interval, thm:1.1#proof-lower-monotone
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-lower-quantum | source/paper.txt#thm1.1-proof-lower@L3119-L3121 | Thm 1.2 quantum lower bound at alpha = gamma
EDGE: aux:xi-mem-interval | source/paper.txt#thm1.1-proof-lower@L3119-L3121 | alpha = gamma lies in I iff d_gamma > 1 (S1-10b)
EDGE: thm:1.1#proof-lower-monotone | source/paper.txt#thm1.1-proof-lower@L3119-L3121 | partial B_s cap T-hat^gamma cap T^gamma subset partial B_s
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Step (parameter choice alpha = gamma plus arithmetic, S1-10b). S3-27(c): gamma in I iff d_gamma > 1; so Thm 1.1 quantum needs d_gamma > 1 (S1-41), supplied via aux:xi-mem-interval and ext:dg-dgamma-gt-two (inside slice A).

NODE: ext:hmp10-prop2.1
KIND: external
TITLE: [HMP10, Prop 2.1]: modulus of continuity of the circle-average process
STATEMENT_SOURCE: source/secondary/0902.3842/tex/aop498.tex#prop-2.1@L626-L638
PROOF_SOURCE: -
CONTRACT_ID: D.ext.hmp10-prop2.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F(z,r) the circle average process of a zero-boundary GFF on a bounded domain U
SOURCE_QUANTIFIERS: U; then gamma in (0,1/2), eps, zeta > 0
SOURCE_CONCLUSION: F has a modification F~ such that for every 0 < gamma < 1/2 and eps, zeta > 0 there is a random finite M = M(gamma,eps,zeta) with abs(F~(z,r) - F~(w,s)) <= M (log(1/r))^zeta abs((z,r)-(w,s))^gamma / r^{gamma+eps} for all z, w in U and r, s in (0,1] with 1/2 <= r/s <= 2
CONSTANT_SCOPE: M random
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L2871 as '[HMP10, Proposition 2.1]'. Transcription taken from the audit S3-20 (not re-read in the secondary source). S4-08: whole-plane transfer needed. Spec: ext:hmp10-prop2.1.

NODE: ext:mp10-thm4.27
KIND: external
TITLE: [MP10, Thm 4.27]: energy method (the paper's 'Frostman's lemma', easy direction)
STATEMENT_SOURCE: external:MP10#thm-4.27
PROOF_SOURCE: -
CONTRACT_ID: D.ext.mp10-thm4.27
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X subset R^d a set; nu a nonzero finite Borel measure with nu supported on X and finite Delta-energy
SOURCE_QUANTIFIERS: X, nu, Delta > 0
SOURCE_CONCLUSION: dim_H X >= Delta (the easy direction: finite Delta-energy of a nonzero finite measure on X implies dim_H X >= Delta)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L2940 as 'Frostman's lemma [MP10, Theorem 4.27]'; the paper states 'X closed' (not needed). S3-23(v): KPZ ofReal_le_dimH_of_energy_lt_top (no closedness hypothesis). No secondary copy pinned (book).

NODE: ext:mww16-prop4.8
KIND: external
TITLE: [MWW16, Prop 4.8]: second-moment Frostman construction for nested random closed sets
STATEMENT_SOURCE: source/secondary/1401.0217/src/aop995.tex#prop-4.8@L2319-L2336
PROOF_SOURCE: -
CONTRACT_ID: D.ext.mww16-prop4.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P_1 supset P_2 supset ... a random nested sequence of closed sets; s_n -> 0 positive; 0 < a < 2; f(s) = s^{a+o(1)} as s -> 0; for each z, w in D and n >= 1, P[z in P_n] > 0 and P[z,w in P_n] f(max(s_n,abs(z-w))) <= P[z in P_n] P[w in P_n]
SOURCE_QUANTIFIERS: (P_n), (s_n), a, f; then alpha < 2 - a
SOURCE_CONCLUSION: for any alpha < 2 - a, P[dim_H(P) >= alpha] > 0 where P = intersection of P_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only used as the reference for the construction in the proof of Prop 5.19 (L3047 'see, e.g., the proof of [MWW16, Prop 4.8]'); NOT applied as a black box: its hypotheses (nested closed sets, no extra event) are not those of Section 5.3 (S3-22). Transcription from audit S3-22; its proof uses mu_n = 1_{z in P_n cap D}/P[z in P_n] dz, Chebyshev/second moment, Prokhorov, closedness plus nestedness.

NODE: ext:gp19b-prop2.5
KIND: external
TITLE: [GP19b, Prop 2.5]: Euclidean-to-quantum Hausdorff dimension comparison on thick points
STATEMENT_SOURCE: source/secondary/1905.11790/metric-kpz-final.tex#prop-2.5@L796-L800
PROOF_SOURCE: -
CONTRACT_ID: D.ext.gp19b-prop2.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha in [-2,2]; h the whole-plane GFF (normalized) with continuous circle-average version; T^alpha_h its alpha-thick points
SOURCE_QUANTIFIERS: alpha; a.s. for every Borel X simultaneously
SOURCE_CONCLUSION: a.s., for every Borel X subset U: dim^gamma_H(X cap T^alpha_h) >= dim^0_H(X cap T^alpha_h)/(xi(Q-alpha))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L3112 as '[GP19b, Proposition 2.5]'. KPZ dependency: prop_2_5 / prop25_normalized (holds for ALL X, no Borel hypothesis; S3-27(b), K1.7). Transcription from audit S3-27. Spec canonical ID.

NODE: ext:standard-paley-zygmund
KIND: external
TITLE: Paley-Zygmund inequality
STATEMENT_SOURCE: external:standard#paley-zygmund
PROOF_SOURCE: -
CONTRACT_ID: D.ext.standard-paley-zygmund
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Y >= 0 a random variable with E[Y^2] < infinity
SOURCE_QUANTIFIERS: Y; theta in [0,1]
SOURCE_CONCLUSION: P[Y > theta E[Y]] >= (1 - theta)^2 E[Y]^2 / E[Y^2]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Named in the proof of Prop 5.19 ('the Paley-Zygmund inequality', L3052); applied to 1_{F_C} nu_n(B) with mean bounded below and second moment bounded above.

NODE: ext:standard-prokhorov
KIND: external
TITLE: Prokhorov's theorem (weak compactness of tight families of measures)
STATEMENT_SOURCE: external:standard#prokhorov
PROOF_SOURCE: -
CONTRACT_ID: D.ext.standard-prokhorov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a family of finite Borel measures on a fixed compact metric space with uniformly bounded total mass
SOURCE_QUANTIFIERS: family; sequence
SOURCE_CONCLUSION: every sequence has a weakly convergent subsequence
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Named at L3064 ('by Prokhorov's theorem'); applied to nu_n on the compact closure of B_{eps_4}(z_0) (total mass bounded by C on Gamma_n, S3-17(c)).

NODE: ext:standard-portmanteau
KIND: external
TITLE: Portmanteau theorem (lower semicontinuity under weak convergence)
STATEMENT_SOURCE: external:standard#portmanteau
PROOF_SOURCE: -
CONTRACT_ID: D.ext.standard-portmanteau
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: mu_k -> mu weakly; f lower semicontinuous and bounded below
SOURCE_QUANTIFIERS: mu_k, mu, f
SOURCE_CONCLUSION: integral of f dmu <= liminf integral of f dmu_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Named at L3066 ('By the Portmanteau theorem'); applied with f(z,w) = abs(z-w)^{-Delta} (lsc, bounded below on D x D) and mu_k = nu_{n_k} tensor nu_{n_k} -> nu tensor nu.

NODE: prop:5.19#dim-conclusion
KIND: step
TITLE: Frostman closure: on Gamma, nu is a nontrivial finite measure on P of finite Delta-energy, so dim_H P >= Delta and F_C holds
STATEMENT_SOURCE: source/paper.txt#proof-prop-5.19@L3072-L3075
PROOF_SOURCE: source/paper.txt#proof-prop-5.19@L3072-L3075
CONTRACT_ID: D.prop.5.19.dim-conclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: omega in Gamma; nu the weak subsequential limit: nontrivial, finite, I_Delta(nu) < infinity, supp nu subset P
SOURCE_QUANTIFIERS: omega in Gamma
SOURCE_CONCLUSION: ofReal Delta <= dim_H P and F_C holds on Gamma; since P[Gamma] >= 1/C > 0 this is the conclusion (5.53) in measurable form
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:5.19#energy-method, prop:5.19#weak-limit, prop:5.19#finite-energy, prop:5.19#support, prop:5.19#limsup-event, def:perfect-pts
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.19#energy-method | source/paper.txt#proof-prop-5.19@L3072-L3075 | Frostman's lemma applied with X = P and the measure nu
EDGE: prop:5.19#weak-limit | source/paper.txt#proof-prop-5.19@L3072-L3075 | nu is non-trivial and finite
EDGE: prop:5.19#finite-energy | source/paper.txt#proof-prop-5.19@L3072-L3075 | I_Delta(nu) is finite
EDGE: prop:5.19#support | source/paper.txt#proof-prop-5.19@L3072-L3075 | nu is supported on P
EDGE: prop:5.19#limsup-event | source/paper.txt#proof-prop-5.19@L3072-L3075 | Gamma has positive probability and F_C occurs on it
EDGE: def:perfect-pts | source/paper.txt#proof-prop-5.19@L3072-L3075 | the set P whose dimension is bounded
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-D/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Application step discharging the premises of prop:5.19#energy-method (nontrivial finite measure, finite energy, supported on X). P is the closed cluster-point set of def:perfect-pts, so the printed hypothesis "X closed" also holds.

NODE: lem:5.14#hyp-monotone
KIND: step
TITLE: Index monotonicity of the hypothesis event of Lemma 5.14 and 5.15
STATEMENT_SOURCE: source/paper.txt#eq-5.41@L2810-L2817
PROOF_SOURCE: source/paper.txt#eq-5.41@L2810-L2817
CONTRACT_ID: D.lem.5.14.hyp-monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in A_{1/4,1/3}(0); n >= m >= 1; 1 <= m' <= m
SOURCE_QUANTIFIERS: z, m, n, m'
SOURCE_CONCLUSION: Ebar^{n,m}(z) implies Ebar^{m',m'}(z) (the support clause of (5.24) being immaterial, S3-08(b)), because E^n(z; h+f) is contained in E^{m'}(z; h+f) for m' <= n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-bar-nm, def:E-n
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-bar-nm | source/paper.txt#eq-5.41@L2810-L2817 | definition of Ebar^{n,m} by a shift f
EDGE: def:E-n | source/paper.txt#eq-5.41@L2810-L2817 | E^n(z) is contained in E^{m'}(z) for m' <= n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-D/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotonicity claim used in a reduction (spec section 6). Lemmas 5.14 and 5.15 are stated under Ebar^{m,m}(z) but Lemma 5.16 (m = 1) and Lemma 5.13 (first factor, m = 1) apply them under Ebar^{n,1}(z) and Ebar^{n,m}(z); the source never says so. Unlabeled bridge, no audit finding.

NODE: ext:dfg19-lem3.20
KIND: external
TITLE: [DFG+19, Lemma 3.20]: Holder-type bounds for D_h on squares, polynomially high probability
STATEMENT_SOURCE: source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex#lem-holder-upper@L2317-L2332
PROOF_SOURCE: -
CONTRACT_ID: ext.dfg19_lem3.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: chi in (0, xi(Q-2)); K compact; r > 0 (strong LQG metric, normalised field)
SOURCE_QUANTIFIERS: K; chi; r; then eps -> 0
SOURCE_CONCLUSION: with polynomially high probability as eps -> 0, at a rate uniform in r: (3.66) c_r^{-1} e^{-xi h_r(0)} D_h(u,v;B_{2|u-v|}(u)) <= abs((u-v)/r)^chi for u,v in rK with |u-v| <= eps r; and (3.67) c_r^{-1} e^{-xi h_r(0)} sup_{u,v in S} D_h(u,v;S) <= (2^{-k} eps)^chi for every k in N_0 and every 2^{-k} eps r square S with corners in 2^{-k} eps r Z^2 meeting rK
CONSTANT_SCOPE: polynomial rate exponent depends on gamma, chi, K only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice E (Lemma 6.2, paper.txt L3176). Canonical ID from the spec. The pinned arXiv TeX numbers it lem-holder-upper (printed Lemma 3.20 / (3.66), (3.67) in the published text, S4 section 6). Paper's use: r = 1, K = closure of D, c_1 = 1 and h_1(0) = 0 (S4-03). Output is an outer-measure bound on the complement (S4-G3(a)). Base provider noted in S4: DFGPS.dfgpsLem3_20_cited (not read here).

NODE: ext:at07-borell-tis
KIND: external
TITLE: [AT07, Theorem 2.1.1] (Borell-TIS inequality; [Bor75, SCs74])
STATEMENT_SOURCE: external:AT07#thm-2.1.1
PROOF_SOURCE: -
CONTRACT_ID: ext.at07_borell_tis
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (f_t) a centred Gaussian process on an index set T, a.s. bounded (and separable so that sup f is measurable)
SOURCE_QUANTIFIERS: T; u > 0
SOURCE_CONCLUSION: E[sup f] < infinity and P[sup f - E[sup f] > u] <= exp(-u^2/(2 sigma_T^2)) with sigma_T^2 = sup_t E[f_t^2]; in particular sup f has a Gaussian tail and exp(sup f) is integrable
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice E (Lemma 6.5, paper.txt L3355-L3357). The book is not pinned in source/secondary (S4-Q2); the version stated is the one the paper uses (S4 section 6). The paper cites [Bor75, SCs74] together with it; both are covered by this node.

NODE: ext:dms14-lem4.9
KIND: external
TITLE: [DMS14, Lemma 4.9]: orthogonal decomposition of H(C) into radially symmetric and common-circle-mean subspaces
STATEMENT_SOURCE: source/secondary/1409.7055/src/wedges_final.tex#lem::c_spaces_orthogonal@L2187-L2190
PROOF_SOURCE: -
CONTRACT_ID: ext.dms14_lem4.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H(C) the Dirichlet-energy Hilbert space of functions modulo additive constants; H_1(C) radially symmetric functions about 0; H_2(C) functions with common mean on all circles centred at 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: H_1(C) and H_2(C) give an orthogonal decomposition of H(C) (w.r.t. the Dirichlet inner product)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice E (Lemma 6.7, paper.txt L3393). Statement is for H(C) modulo constants and 'common mean', vs the paper's 'mean zero' (S4-G9(a)). Base provider: MISSING (S4-G9).

NODE: ext:ms17-prop2.9
KIND: external
TITLE: [MS17, Proposition 2.9]: Cameron-Martin shift of the whole-plane GFF
STATEMENT_SOURCE: source/secondary/1302.4738/src/interiorflowlines_complete.tex#prop::gff_radon_nikodym@L1132-L1140
PROOF_SOURCE: -
CONTRACT_ID: ext.ms17_prop2.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF defined modulo an additive constant; g in the Dirichlet-energy space
SOURCE_QUANTIFIERS: g
SOURCE_CONCLUSION: the laws of h + g and h are mutually absolutely continuous; the Radon-Nikodym derivative of the law of h+g w.r.t. the law of h is Z^{-1} exp((h,g)_nabla) with Z = exp((g,g)_nabla / 2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice E (Lemma A.2, paper.txt L3886). The statement is for the field modulo constants; the normalised version in Lemma A.2 is derived in S4-G10 (see lem:A.2#normalised).

NODE: ext:gms19-lem2.2
KIND: external
TITLE: [GMS19, Lemma 2.2]: Markov property of the whole-plane GFF
STATEMENT_SOURCE: source/secondary/1807.07511/src/mated-crt-map-harmonic-final.tex#lem-whole-plane-markov@L603-L610
PROOF_SOURCE: -
CONTRACT_ID: ext.gms19_lem2.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF with the additive constant chosen so that h_1(0) = 0; U open with harmonically non-trivial boundary
SOURCE_QUANTIFIERS: U
SOURCE_CONCLUSION: h = frak h + ring h with frak h a random distribution harmonic on U and determined by h restricted to C minus U; ring h independent of frak h with the law of a zero-boundary GFF on U minus its average over the circle intersect U; if U is disjoint from the unit circle, ring h is a zero-boundary GFF independent of h restricted to C minus U
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited in slice E (Appendix A, paper.txt L3875). Lemma A.1 is its verbatim restatement. Wording of the average ('over the unit circle intersect U') is correct only for U disjoint from the unit circle, the only case used (S4-07). Base providers noted in S4: DFGPS.markov_normAt, MarkovFinal.lmLem2_1.

NODE: ext:standard-harmonic-gradient
KIND: external
TITLE: Standard gradient (Cauchy) estimate for harmonic functions in the plane
STATEMENT_SOURCE: external:standard#harmonic-gradient-estimate
PROOF_SOURCE: -
CONTRACT_ID: ext.standard_harmonic_gradient
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f harmonic on a neighbourhood of the closed ball B_rho(u) in R^2
SOURCE_QUANTIFIERS: rho > 0; u
SOURCE_CONCLUSION: abs(partial_i f(u)) <= (c/rho) sup over B_rho(u) of abs(f), with c an absolute constant (e.g. 2; the base has 8)
CONSTANT_SCOPE: absolute constant
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext ID (spec section 5 lists 'harmonic-function gradient estimates' as a standard external). Used by Lemma 6.6 ('standard estimate for harmonic functions, deduced from the mean value property', paper.txt L3283-L3284). Other slices may also cite a gradient estimate; the orchestrator deduplicates.

NODE: app:A#circleavg-def
KIND: claim
TITLE: Circle averages h_r(z) and their continuous modification
STATEMENT_SOURCE: source/paper.txt#app-A-circleavg@L3836-L3846
PROOF_SOURCE: source/paper.txt#app-A-circleavg@L3836-L3846
CONTRACT_ID: S4.app.A#circleavg-def
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a zero-boundary or whole-plane GFF on U; z in U, r > 0 with the circle dB_r(z) in U
SOURCE_QUANTIFIERS: z; r
SOURCE_CONCLUSION: h_r(z) := (h, f_{z,r})_nabla is the average over dB_r(z); the process (z,r) -> h_r(z) has a modification continuous in z and r (taken throughout), and is a centred Gaussian process with an explicit covariance
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ds11-circleavg
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ds11-circleavg | source/paper.txt#app-A-circleavg@L3842-L3846 | continuity of the circle-average process and its Gaussian law are quoted from [DS11, Section 3.1]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-06: the definition h_r(z) := (h, f_{z,r})_nabla is ill-posed for U = C as written (f_{z,r} has infinite Dirichlet energy and no mean-zero normalisation); repair: h_r(z) - h_1(0) is well defined and h_1(0) = 0 fixes the constant; the base circleAvg / DFGPS.IsCircleAvgVersion already do this. SOURCE_GAP: S4-G13: [DS11, Section 3.1] treats zero-boundary fields on bounded domains, the whole-plane continuity needs the whole-plane covariance or local absolute continuity. All other nodes use the continuous version.

NODE: app:A#invariance
KIND: claim
TITLE: Scale and translation invariance of the whole-plane GFF modulo constants
STATEMENT_SOURCE: source/paper.txt#app-A-facts@L3848-L3850
PROOF_SOURCE: source/paper.txt#app-A-facts@L3848-L3850
CONTRACT_ID: S4.app.A#invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF normalised so that h_1(0) = 0
SOURCE_QUANTIFIERS: z in C; r > 0
SOURCE_CONCLUSION: h(r . + z) - h_r(z) has the same law as h (the law of h is scale and translation invariant modulo additive constant)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#circleavg-def
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#circleavg-def | source/paper.txt#app-A-facts@L3848-L3850 | the centring term h_r(z) is the (continuous version of the) circle average
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used by Lemma 6.3 (scale/translation reduction), Lemmas 6.8-6.12 ('does not depend on z or j') and the rescaled field in the proof of Prop 4.8. S2-G13: the invariance holds as a law of a field (not modulo constants) for h - h_{abs(. - z)}(z) (tex:L2763). Pure GFF fact, stated in the source without proof or citation.

NODE: app:A#circleavg-bm
KIND: claim
TITLE: Circle averages are a two-sided standard Brownian motion in log-radius
STATEMENT_SOURCE: source/paper.txt#app-A-facts@L3853-L3855
PROOF_SOURCE: source/paper.txt#app-A-facts@L3853-L3855
CONTRACT_ID: S4.app.A#circleavg-bm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF normalised so that h_1(0) = 0; z in C fixed
SOURCE_QUANTIFIERS: z
SOURCE_CONCLUSION: t -> h_{e^{-t}}(z) - h_1(z) is a standard two-sided linear Brownian motion (t in R)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#circleavg-def, ext:ds11-circleavg
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#circleavg-def | source/paper.txt#app-A-facts@L3853-L3855 | the circle-average process (continuous version)
EDGE: ext:ds11-circleavg | source/paper.txt#app-A-facts@L3842-L3846 | Brownian motion in log-radius, [DS11, Section 3.1]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in Lemma 6.3 (moments of sup e^{-xi h_s(0)}), Lemma 6.7 (independent increments) and Lemma 6.13 (Brownian estimate). SOURCE_GAP: S4-G13: [DS11, Prop 3.3] is for zero-boundary fields (BM until the ball leaves the domain); the two-sided whole-plane statement is not in the cited source (base: CircleAvg.isPreBrownianReal_circleAvg gives one side).

NODE: app:A#circleavg-variance
KIND: claim
TITLE: Variance of circle averages: log r^{-1} + O(1)
STATEMENT_SOURCE: source/paper.txt#app-A-facts@L3856-L3858
PROOF_SOURCE: source/paper.txt#app-A-facts@L3856-L3858
CONTRACT_ID: S4.app.A#circleavg-variance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF normalised so that h_1(0) = 0; U subset C bounded
SOURCE_QUANTIFIERS: U; z in U; r in (0,1]
SOURCE_CONCLUSION: h_r(z) is centred Gaussian with variance log(1/r) + O(1), with the O(1) depending only on U
CONSTANT_SCOPE: O(1) depends only on U
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#circleavg-def
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#circleavg-def | source/paper.txt#app-A-facts@L3856-L3858 | circle averages of h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used only for the scale-0 event (z in D, h_{eps_0}(z) has variance bounded by a universal constant, paper.txt L3786-L3788). SOURCE_GAP: S4-G13: no proof given; re-derived in S4 (covariance of h_r(z) with the increment h_r(z)-h_1(z), bounded correction).

NODE: lem:A.1
KIND: lemma
TITLE: Lemma A.1: Markov property of the whole-plane GFF
STATEMENT_SOURCE: source/paper.txt#lem-A.1@L3876-L3882
PROOF_SOURCE: source/paper.txt#lem-A.1@L3876-L3882
CONTRACT_ID: S4.lem.A.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF with the additive constant chosen so that h_1(0) = 0; V subset C open with harmonically non-trivial boundary
SOURCE_QUANTIFIERS: V
SOURCE_CONCLUSION: h = ring h + frak h with frak h a random distribution harmonic on V and determined by h restricted to C minus V; ring h independent of frak h with the law of a zero-boundary GFF on V minus its average over the unit circle intersect V; if V is disjoint from the unit circle, ring h is a zero-boundary GFF independent of h restricted to C minus V
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:gms19-lem2.2, app:A#gff-def
ROUTES: -
ROUTE_FOR: -
EDGE: ext:gms19-lem2.2 | source/paper.txt#lem-A.1@L3875-L3876 | Lemma A.1 is [GMS19, Lemma 2.2] verbatim (the paper says it is proven there)
EDGE: app:A#gff-def | source/paper.txt#lem-A.1@L3876-L3881 | the whole-plane and zero-boundary GFF named in the statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure GFF statement (own hypotheses), no metric: does not depend on asm:setting. S4-07: 'average over the unit circle intersect V' is true only if the unit circle is inside V; recommended statement: V disjoint from the unit circle (all uses: Lemmas 4.4-4.6, 6.4, 6.5, 6.9-6.13). The 'determined by h restricted to C minus V' clause uses the closed-set sigma-algebra convention of L3862-L3864 (S4-09 for closed sets).

NODE: lem:A.2#normalised
KIND: step
TITLE: Normalised whole-plane Cameron-Martin: from [MS17, Prop 2.9] (modulo constants) to the field with h_1(0) = 0
STATEMENT_SOURCE: source/paper.txt#lem-A.2@L3887-L3893
PROOF_SOURCE: source/paper.txt#lem-A.2@L3886-L3887
CONTRACT_ID: S4.lem.A.2#normalised
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF with h_1(0) = 0; f: C -> R continuous, deterministic, (f,f)_nabla < infinity, average of f over the unit circle = 0
SOURCE_QUANTIFIERS: f
SOURCE_CONCLUSION: the normalised field of h+f equals (normalised h) + f because avg_{dD} f = 0; f lies in the Dirichlet space (continuous with finite energy); the second density is the reciprocal of the first evaluated at h + f
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ms17-prop2.9
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ms17-prop2.9 | source/paper.txt#lem-A.2@L3886-L3887 | the paper says Lemma A.2 'follows from [MS17, Proposition 2.9]'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G10: the paper gives no argument for passing from the field modulo constants (with g in the Hilbert space H) to the normalised field: (i) normalise(h+f) = normalise(h) + f iff avg_{dD} f = 0; (ii) a continuous f with (f,f)_nabla < infinity lies in H (log cut-offs have small energy in dimension 2); (iii) the second density exp(-(h+f,f)_nabla + (f,f)_nabla/2) = 1/(first density at h+f) = exp((h,-f)_nabla - (f,f)_nabla/2). Typo S4-T2: 'f: C -> C' should be 'f: C -> R'. Hypothesis 'mean zero over dD' is essential (S4-02, S4-01).

NODE: lem:A.2
KIND: lemma
TITLE: Lemma A.2: mutual absolute continuity of the laws of h and h + f with explicit Radon-Nikodym derivatives
STATEMENT_SOURCE: source/paper.txt#lem-A.2@L3887-L3895
PROOF_SOURCE: source/paper.txt#lem-A.2@L3887-L3895
CONTRACT_ID: S4.lem.A.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF normalised so that h_1(0) = 0; f a deterministic continuous function with (f,f)_nabla < infinity and average over the unit circle equal to zero (printed f: C -> C, typo for R)
SOURCE_QUANTIFIERS: f
SOURCE_CONCLUSION: the laws of h and h + f are mutually absolutely continuous; the RN derivative of law(h+f) w.r.t. law(h) is exp((h,f)_nabla - (f,f)_nabla/2) and that of law(h) w.r.t. law(h+f) is exp(-(h+f,f)_nabla + (f,f)_nabla/2) (A.3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ms17-prop2.9, lem:A.2#normalised, app:A#gff-def
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ms17-prop2.9 | source/paper.txt#lem-A.2@L3886-L3887 | the lemma follows from [MS17, Proposition 2.9]
EDGE: lem:A.2#normalised | source/paper.txt#lem-A.2@L3887-L3893 | passage to the normalised field and to the second density
EDGE: app:A#gff-def | source/paper.txt#lem-A.2@L3887-L3894 | the Dirichlet product (.,.)_nabla and the pairing (h,f)_nabla in (A.3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure GFF statement, no metric: does not depend on asm:setting. Uses: Prop 2.2 and 2.10 (slice B) and Lemma 6.1, with f = x phi (phi a bump vanishing near the unit circle). S4-02: for Lemma 6.1 the bump must have zero mean over dD. Covers the display (A.3).

NODE: lem:A.2#zero-boundary
KIND: step
TITLE: Zero-boundary analogue of Lemma A.2 (used in the proofs of Lemmas 6.4, 6.5)
STATEMENT_SOURCE: source/paper.txt#lem-6.5-proof@L3295-L3302
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3297-L3302
CONTRACT_ID: S4.lem.A.2#zero-boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a zero-boundary GFF on D; F in C_c^infty(D) (printed use: F = psi f, with psi f smooth compactly supported in D)
SOURCE_QUANTIFIERS: F
SOURCE_CONCLUSION: the law of h + F is absolutely continuous w.r.t. the law of h with RN derivative exp((h,F)_nabla - (F,F)_nabla/2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#gff-def
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#gff-def | source/paper.txt#lem-6.5-proof@L3297-L3302 | the zero-boundary GFF on D and the pairing (h,F)_nabla in the RN derivative
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G11: the paper invokes 'the zero-boundary GFF analog of Lemma A.2' (L3297, L3372) without stating or citing it; it is in no pinned source (MS17 Prop 2.9 is whole-plane only), so this is a leaf step with no source dependency. Standard Cameron-Martin for the zero-boundary GFF with F in C_c^infty(D) (base: MQ.map_tiltMeasure_cmSigma and restriction MQ.mqLem4_1Gen, S4-G11).

NODE: lem:6.1
KIND: lemma
TITLE: Lemma 6.1: with positive probability a separating path in A_{b,c}(0) of D_h-length at most delta times D_h(dB_a, dB_b)
STATEMENT_SOURCE: source/paper.txt#lem-6.1@L3132-L3134
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3136-L3151
CONTRACT_ID: S4.lem.6.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < a < b < c < infinity; delta > 0; h the whole-plane GFF with its metric D_h
SOURCE_QUANTIFIERS: a < b < c; delta > 0 (then the positive-probability event)
SOURCE_CONCLUSION: with positive probability there is a path in A_{b,c}(0) which disconnects the inner and outer boundaries of A_{b,c}(0) and whose D_h-length is at most delta D_h(dB_a(0), dB_b(0))
CONSTANT_SCOPE: none (the probability is positive; no uniform lower bound is claimed)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: lem:6.1#route-paper, lem:6.1#route-bump
ROUTE_FOR: -
EDGE: lem:6.1#route-paper | source/paper.txt#lem-6.1-proof@L3136-L3151 | the literal proof of the source (constant shift)
EDGE: lem:6.1#route-bump | source/paper.txt#lem-6.1-proof@L3139-L3151 | the adopted proof: shift by xi^{-1} log(delta/C^2) times the bump phi (AUTO-7)
EDGE: asm:setting | source/paper.txt#lem-6.1@L3132-L3134 | the metric D_h and its length structure (Axioms I-III) in the statement, consumed inside both routes
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: ROUTES only, no DEPS (spec section 9). AUTO-7 / S4-01: the printed shift (6.1) is a constant, for which the argument is false; the adopted route uses the bump phi. S4-Q1: recommended Lean form: there exists a measurable E with P(E) > 0 on which such a path exists. Only use: Lemma 6.8, with (a,b,c,delta) = (4,5,6,1/100) after scaling by eps_j (S4 section 10); the metric D_h is that of asm:setting, consumed inside the routes.

NODE: lem:6.1#route-paper
KIND: route
TITLE: Lemma 6.1, literal route: constant shift h + xi^{-1} log(delta/C^2)
STATEMENT_SOURCE: source/paper.txt#lem-6.1@L3132-L3134
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3136-L3151
CONTRACT_ID: S4.lem.6.1#route-paper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as lem:6.1
SOURCE_QUANTIFIERS: as lem:6.1
SOURCE_CONCLUSION: as lem:6.1
CONSTANT_SCOPE: as lem:6.1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1#EC-positive, lem:6.1#paper-shift, lem:6.1#paper-abscont
ROUTES: -
ROUTE_FOR: lem:6.1
EDGE: lem:6.1#EC-positive | source/paper.txt#lem-6.1-proof@L3136-L3139 | positivity of P[E_C] for some C
EDGE: lem:6.1#paper-shift | source/paper.txt#lem-6.1-proof@L3141-L3148 | the shifted field and the claimed length/distance comparison
EDGE: lem:6.1#paper-abscont | source/paper.txt#lem-6.1-proof@L3148-L3151 | the final absolute-continuity step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-01 (F-type, false as printed): h~ = h + c with c = xi^{-1} log(delta/C^2) a constant; D_{h~} = (delta/C^2) D_h so 'D_{h~}(dB_a,dB_b) = D_h(dB_a,dB_b)' is false, and the laws of h (with h_1(0) = 0) and h + c are mutually singular. This route is kept to record the source's own argument; the adopted route is lem:6.1#route-bump. S4-T9/S2-T9 repeat the finding.

NODE: lem:6.1#route-bump
KIND: route
TITLE: Lemma 6.1, adopted route: shift by xi^{-1} log(delta/C^2) times a bump phi
STATEMENT_SOURCE: source/paper.txt#lem-6.1@L3132-L3134
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3139-L3151
CONTRACT_ID: S4.lem.6.1#route-bump
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as lem:6.1
SOURCE_QUANTIFIERS: as lem:6.1
SOURCE_CONCLUSION: as lem:6.1
CONSTANT_SCOPE: as lem:6.1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1#EC-positive, lem:6.1#bump-choice, lem:6.1#bump-length, lem:6.1#bump-distance, lem:6.1#bump-abscont
ROUTES: -
ROUTE_FOR: lem:6.1
EDGE: lem:6.1#EC-positive | source/paper.txt#lem-6.1-proof@L3136-L3139 | positivity of P[E_C] for some C
EDGE: lem:6.1#bump-choice | source/paper.txt#lem-6.1-proof@L3139-L3142 | the bump phi, equal to 1 on A_{r1,r2}, supported in A_{b,c}, zero mean on dD
EDGE: lem:6.1#bump-length | source/paper.txt#lem-6.1-proof@L3145-L3146 | length of the separating path under the shifted metric
EDGE: lem:6.1#bump-distance | source/paper.txt#lem-6.1-proof@L3147-L3148 | D_{h~}(dB_a,dB_b) = D_h(dB_a,dB_b) because phi vanishes on A_{a,b}
EDGE: lem:6.1#bump-abscont | source/paper.txt#lem-6.1-proof@L3148-L3151 | transfer of the positive-probability event from h~ to h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-7 (S4-01, S4-02): h~ := h + xi^{-1} log(delta/C^2) phi with phi smooth, equal to 1 on A_{r1,r2}, supported in the open annulus A_{b,c}, and phi vanishing near dD with zero mean over dD (r1 < r2 chosen on one side of 1; S4-02; the only application (4,5,6) is safe).

NODE: lem:6.1#EC-positive
KIND: step
TITLE: Positive probability of E_C: separating path of D_h-length <= C and D_h(dB_a,dB_b) >= 1/C
STATEMENT_SOURCE: source/paper.txt#lem-6.1-proof@L3136-L3139
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3136-L3139
CONTRACT_ID: S4.lem.6.1#EC-positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r1 < r2 in (b,c); C > 1; E_C := {D_h(dB_a(0),dB_b(0)) >= C^{-1}} and {there is a path in A_{r1,r2}(0) disconnecting its inner and outer boundaries with D_h-length at most C}
SOURCE_QUANTIFIERS: r1, r2 fixed; exists C > 1
SOURCE_CONCLUSION: there is C > 1 with P[E_C] > 0
CONSTANT_SCOPE: C depends on a, b, c, r1, r2 and gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-6.1-proof@L3138-L3139 | D_h induces the Euclidean topology (so D_h(dB_a,dB_b) in (0,infinity)) and is a length metric (Axioms I, II)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G1: 'since D_h induces the Euclidean topology there is C with P[E_C] > 0' does not give a finite-length separating curve (the Euclidean circle itself has infinite D_h-length); the audit's repair uses Axioms I, II on four open wedge-annuli W_k (D_h(.,.;W_k) = D_{h restricted to W_k} is a length metric) and concatenates curves of length <= D_h(x_k,x_{k+1};W_k)+1; E_C increasing in C with union of probability 1. S4-Q1: E_C measurable through a finite chain (measurability of the existential event is not shown in the source; S2-G1(c)). S4-G1 estimate 200-350 Lean lines.

NODE: lem:6.1#paper-shift
KIND: step
TITLE: Literal shift h~ = h + xi^{-1} log(delta/C^2) (6.1) and its claimed properties
STATEMENT_SOURCE: source/paper.txt#eq-6.1@L3141-L3143
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3141-L3148
CONTRACT_ID: S4.lem.6.1#paper-shift
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_C occurs; h~ := h + xi^{-1} log(delta/C^2) as printed (constant)
SOURCE_QUANTIFIERS: on E_C
SOURCE_CONCLUSION: by Axiom III the separating path has D_{h~}-length <= delta C^{-1}; D_{h~}(dB_a,dB_b) = D_h(dB_a,dB_b) >= C^{-1} (claimed because 'phi vanishes on A_{a,b}'); hence the event of the lemma occurs for h~
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1#EC-positive, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-6.1-proof@L3145-L3147 | Weyl scaling (Axiom III) for the shifted metric
EDGE: lem:6.1#EC-positive | source/paper.txt#lem-6.1-proof@L3145-L3146 | 'if E_C occurs then there is a path ...': the event on which the shifted-field claims are made
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-01: with a constant shift the claim D_{h~}(dB_a,dB_b) = D_h(dB_a,dB_b) is false (D_{h~} = (delta/C^2) D_h); the bump phi is introduced in the text and never used in (6.1). Display (6.1).

NODE: lem:6.1#paper-abscont
KIND: step
TITLE: Literal conclusion: laws of h and h~ mutually absolutely continuous
STATEMENT_SOURCE: source/paper.txt#lem-6.1-proof@L3148-L3151
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3148-L3151
CONTRACT_ID: S4.lem.6.1#paper-abscont
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h~ = h + constant (literal)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the laws of h and h~ are mutually absolutely continuous, so the lemma's event has positive probability for h
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2, lem:6.1#paper-shift
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2 | source/paper.txt#lem-6.1-proof@L3149-L3150 | mutual absolute continuity of the laws of h and h + f (the source does not name the lemma here; Lemma A.2 is the relevant statement)
EDGE: lem:6.1#paper-shift | source/paper.txt#lem-6.1-proof@L3148-L3149 | positive probability for the shifted field
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-01(b): for the normalised field h_1(0) = 0, h~_1(0) = c != 0 a.s., so law(h) and law(h + c) are mutually singular and Lemma A.2 (which needs mean zero of f over dD) does not apply to a constant. Not used in the adopted route.

NODE: lem:6.1#bump-choice
KIND: step
TITLE: Choice of the bump phi: 1 on A_{r1,r2}, supported in A_{b,c}, mean zero on dD
STATEMENT_SOURCE: source/paper.txt#lem-6.1-proof@L3139-L3142
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3139-L3142
CONTRACT_ID: S4.lem.6.1#bump-choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < a < b < c; r1 < r2 in (b,c)
SOURCE_QUANTIFIERS: r1 < r2 chosen once; phi depending on them
SOURCE_CONCLUSION: a smooth phi: C -> [0,1] with phi = 1 on A_{r1,r2}(0), support in the open annulus A_{b,c}(0) (so phi = 0 on the closure of A_{a,b}), and vanishing near dD so that its average over dD is zero and (phi,phi)_nabla < infinity
CONSTANT_SCOPE: phi depends on a, b, c, r1, r2 only
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-7 repair (S4-01/S4-02): the printed bump 'supported on A_{b,c}' allows 1 in [r1,r2] when b < 1 < c, in which case the mean over dD is 1 and the laws of h and h + c phi are singular; repair: choose r1 < r2 in (b,c) minus {1}, on one side of 1, and phi supported in A_{b,1-eta} or A_{1+eta,c}. Parameter-choice node (step threshold: parameter choice).

NODE: lem:6.1#bump-length
KIND: step
TITLE: Under h~ = h + c phi (c = xi^{-1} log(delta/C^2)) the separating path has D_{h~}-length <= delta/C
STATEMENT_SOURCE: source/paper.txt#lem-6.1-proof@L3145-L3147
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3145-L3147
CONTRACT_ID: S4.lem.6.1#bump-length
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E_C occurs; phi = 1 on A_{r1,r2}; c = xi^{-1} log(delta/C^2)
SOURCE_QUANTIFIERS: on E_C
SOURCE_CONCLUSION: len(P; D_{h+c phi}) <= e^{xi c} len(P; D_h) <= (delta/C^2) C = delta/C for the separating path P in A_{r1,r2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1#EC-positive, lem:6.1#bump-choice, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.1#EC-positive | source/paper.txt#lem-6.1-proof@L3145-L3146 | the path in A_{r1,r2} of D_h-length <= C
EDGE: lem:6.1#bump-choice | source/paper.txt#lem-6.1-proof@L3145-L3146 | phi = 1 on A_{r1,r2}
EDGE: asm:setting | source/paper.txt#lem-6.1-proof@L3145-L3146 | Weyl scaling (Axiom III): D_{h+f} <= e^{xi sup_P f} along P
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G2(i): len(P; D_{h+f}) <= e^{xi sup_P f} len(P; D_h) follows from the definition of the Weyl-scaled metric by partition sums (60-100 Lean lines with the next node).

NODE: lem:6.1#bump-distance
KIND: step
TITLE: D_{h~}(dB_a,dB_b) = D_h(dB_a,dB_b) >= 1/C because phi vanishes on the closure of A_{a,b}
STATEMENT_SOURCE: source/paper.txt#lem-6.1-proof@L3147-L3148
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3147-L3148
CONTRACT_ID: S4.lem.6.1#bump-distance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi = 0 on the closed annulus {a <= abs(u) <= b}; E_C occurs
SOURCE_QUANTIFIERS: on E_C
SOURCE_CONCLUSION: D_{h~}(dB_a(0),dB_b(0)) = D_h(dB_a(0),dB_b(0)) >= C^{-1}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.1#bump-choice, lem:6.1#EC-positive, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.1#bump-choice | source/paper.txt#lem-6.1-proof@L3147-L3148 | phi = 0 on the closure of A_{a,b}
EDGE: asm:setting | source/paper.txt#lem-6.1-proof@L3147-L3148 | Weyl scaling with f = 0 on the closed annulus; locality
EDGE: lem:6.1#EC-positive | source/paper.txt#lem-6.1-proof@L3147-L3148 | the bound D_h(dB_a,dB_b) >= C^{-1} is part of the definition of E_C
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G2(ii): both distances are infima over curves; cut a curve at its last visit of dB_a before its first later visit of dB_b: the piece lies in the closed annulus {a <= abs <= b}, where phi = 0 (needs supp phi inside the open A_{b,c}) and D_{h~} = D_h on those paths (base weylScaleOn_eq_internal). The printed 'since phi vanishes on A_{a,b}' omits this reduction.

NODE: lem:6.1#bump-abscont
KIND: step
TITLE: Transfer of the positive-probability event from h~ to h by mutual absolute continuity (Lemma A.2)
STATEMENT_SOURCE: source/paper.txt#lem-6.1-proof@L3148-L3151
PROOF_SOURCE: source/paper.txt#lem-6.1-proof@L3148-L3151
CONTRACT_ID: S4.lem.6.1#bump-abscont
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi smooth, supported away from dD with zero mean over dD and finite Dirichlet energy; c constant
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the event of the lemma has positive probability for h~ (by the previous two steps), hence for h since law(h) and law(h~) are mutually absolutely continuous
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2, lem:6.1#bump-choice, lem:6.1#bump-length, lem:6.1#bump-distance
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2 | source/paper.txt#lem-6.1-proof@L3149-L3150 | mutual absolute continuity of the laws of h and h + c phi (Lemma A.2)
EDGE: lem:6.1#bump-length | source/paper.txt#lem-6.1-proof@L3148-L3149 | path length bound for h~
EDGE: lem:6.1#bump-distance | source/paper.txt#lem-6.1-proof@L3148-L3149 | distance lower bound for h~
EDGE: lem:6.1#bump-choice | source/paper.txt#lem-6.1-proof@L3148-L3150 | phi is continuous with finite Dirichlet energy and zero mean over dD: the hypotheses of Lemma A.2 for f = c phi
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G2(iii)/S4-G10. The statement 'the event of the lemma occurs with h~ in place of h' means: {exists a separating path in A_{b,c} of D_{h~}-length <= delta D_{h~}(dB_a,dB_b)}; since D_{h~} is a measurable function of h~ the event is a measurable subset of distribution space (S4-Q1).

NODE: lem:6.2
KIND: lemma
TITLE: Lemma 6.2: finite moment of the internal D_h-diameter of A_{a,1}(0)
STATEMENT_SOURCE: source/paper.txt#lem-6.2@L3164-L3168
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3174-L3211
CONTRACT_ID: S4.lem.6.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); a in (0,1); h the normalised whole-plane GFF with metric D_h
SOURCE_QUANTIFIERS: exists eta = eta(gamma) > 0, then for each a in (0,1)
SOURCE_CONCLUSION: E[(sup_{u,v in A_{a,1}(0)} D_h(u,v; A_{a,1}(0)))^eta] < infinity (6.2)
CONSTANT_SCOPE: eta depends only on gamma (not on a); the expectation bound depends on a and gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.2#moment, lem:6.2#measurable, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.2#moment | source/paper.txt#lem-6.2-proof@L3209-L3211 | the tail bound (6.6) gives the moment for eta < eta_0/2
EDGE: lem:6.2#measurable | source/paper.txt#lem-6.2@L3164-L3168 | measurability of the sup (so that the expectation makes sense)
EDGE: asm:setting | source/paper.txt#lem-6.2@L3164-L3168 | the metric D_h and its internal metrics on A_{a,1}(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-03: the constant in 'sup <= C eps^{-2}' is deterministic (absorb by eps -> eps/C'); eta_0 depends only on (gamma, chi, K = closure of D), so eta = eta(gamma) is a-independent. Exponent arithmetic verified in S4 section 7 (eta < (Q^2-4)/4). Covers the display (6.2). Used by Lemma 6.3 and, for a.s. finiteness only, by Lemma 6.9.

NODE: eq:6.3
KIND: display
TITLE: (6.3): with probability 1 - O(eps^{eta_0}), every square of S_k^eps has internal D_h-diameter <= (2^{-k} eps)^chi
STATEMENT_SOURCE: source/paper.txt#eq-6.3@L3174-L3181
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3174-L3181
CONTRACT_ID: S4.eq.6.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: chi in (0, xi(Q-2)) chosen depending only on gamma; S_k^eps = closed 2^{-k}eps squares with corners in 2^{-k}eps Z^2 contained in A_{a,1}(0)
SOURCE_QUANTIFIERS: chi; eps > 0 small; k in N_0 (all k, all S simultaneously)
SOURCE_CONCLUSION: with probability 1 - O_eps(eps^{eta_0}), sup_{u,v in S} D_h(u,v;S) <= (2^{-k} eps)^chi for all k in N_0 and all S in S_k^eps; eta_0 = eta_0(gamma) > 0
CONSTANT_SCOPE: eta_0 depends only on gamma (chi chosen depending on gamma); deterministic implicit constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dfg19-lem3.20, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dfg19-lem3.20 | source/paper.txt#lem-6.2-proof@L3176-L3178 | (3.67) with r = 1, K = closure of D: probability bound for all squares at all dyadic levels
EDGE: asm:setting | source/paper.txt#lem-6.2-proof@L3176-L3178 | normalisation h_1(0) = 0 and c_1 = 1 for the strong metric (S4-03)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-03: the printed form is the case r = 1, K = closure(D) of [DFG+19, (3.67)], which needs h_1(0) = 0 and c_1 = 1 (strong metric is a weak metric with c_r = r^{xi Q}); the squares contained in A_{a,1}(0) are among those meeting K. Application of a cited result whose premises are discharged here (step threshold).

NODE: lem:6.2#squares
KIND: step
TITLE: Maximal-square combinatorics: counting and covering in A_{a,1}(0)
STATEMENT_SOURCE: source/paper.txt#lem-6.2-proof@L3183-L3198
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3183-L3198
CONTRACT_ID: S4.lem.6.2#squares
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eps < (1-a)/4; S~_k^eps = maximal squares (no square of S_{k-1}^eps contains them), S~_0 = S_0
SOURCE_QUANTIFIERS: eps; k
SOURCE_CONCLUSION: the middle circle dB_{(a+1)/2}(0) is covered by O(eps^{-1}) squares of S~_0^eps; a radial segment from z to the middle circle meets O(1) squares of S~_k^eps for each k >= 1 and at most #S~_0^eps = O(eps^{-2}) squares of S~_0^eps; the maximal squares cover A_{a,1}(0)
CONSTANT_SCOPE: deterministic implicit constants independent of eps
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G3(b): the source asserts the counts without argument; repair (S4): a point lies in a square of minimal level, which is maximal; a maximal square of level k lies within 2 sqrt2 2^{-k} eps of dA and the radial segment (a compact subset of A) spends length <= 2 sqrt2 2^{-k} eps there; only finitely many levels occur; #S~_0 <= pi/eps^2. Numerically checked in S4 section 7. Covering/counting construction (step threshold).

NODE: lem:6.2#chain-triangle
KIND: step
TITLE: Chain inequality: D(z,w;A) <= sum of internal diameters over a finite chain of overlapping squares
STATEMENT_SOURCE: source/paper.txt#lem-6.2-proof@L3187-L3206
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3187-L3206
CONTRACT_ID: S4.lem.6.2#chain-triangle
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a finite sequence of squares S_i inside A, covering a connected segment, consecutive ones intersecting
SOURCE_QUANTIFIERS: finite chains
SOURCE_CONCLUSION: D_h(z,w;A) <= sum_i sup_{u,v in S_i} D_h(u,v;S_i) by the triangle inequality at points of S_i intersect S_{i+1}, using D_h(.,.;A) <= D_h(.,.;S_i)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.2#squares
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.2#squares | source/paper.txt#lem-6.2-proof@L3194-L3198 | the squares meeting the radial segment / middle circle
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G3(c): the source writes '(6.3) implies (6.4), (6.5)' without the chain inequality; it needs a finite chain covering a connected segment (the radial segment is a compact subset of A so only finitely many levels occur).

NODE: eq:6.4
KIND: display
TITLE: (6.4): sup of D_h(u,v;A_{a,1}(0)) over u,v on the middle circle is O(eps^{-1+chi})
STATEMENT_SOURCE: source/paper.txt#eq-6.4@L3187-L3191
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3187-L3191
CONTRACT_ID: S4.eq.6.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (6.3) holds; eps < (1-a)/4
SOURCE_QUANTIFIERS: eps
SOURCE_CONCLUSION: sup_{u,v in dB_{(a+1)/2}(0)} D_h(u,v;A_{a,1}(0)) <= C eps^{-1+chi} with a deterministic constant C independent of eps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.3, lem:6.2#squares, lem:6.2#chain-triangle
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.3 | source/paper.txt#lem-6.2-proof@L3187-L3191 | each of the O(eps^{-1}) level-0 squares has internal diameter <= eps^chi
EDGE: lem:6.2#squares | source/paper.txt#lem-6.2-proof@L3187-L3191 | the middle circle lies in at most O(eps^{-1}) level-0 squares
EDGE: lem:6.2#chain-triangle | source/paper.txt#lem-6.2-proof@L3187-L3191 | chaining along the circle
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.5
KIND: display
TITLE: (6.5): sup over z of D_h(z, dB_{(a+1)/2}(0); A_{a,1}(0)) is O(eps^{-2})
STATEMENT_SOURCE: source/paper.txt#eq-6.5@L3194-L3203
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3194-L3203
CONTRACT_ID: S4.eq.6.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (6.3) holds; eps < (1-a)/4
SOURCE_QUANTIFIERS: eps
SOURCE_CONCLUSION: sup_{z in A_{a,1}(0)} D_h(z, dB_{(a+1)/2}(0); A_{a,1}(0)) <= sum_{k>=1} C (2^{-k}eps)^chi + C eps^{-2} eps^chi <= C eps^{-2}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.3, lem:6.2#squares, lem:6.2#chain-triangle
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.3 | source/paper.txt#lem-6.2-proof@L3194-L3203 | diameters of the squares met by the radial segment
EDGE: lem:6.2#squares | source/paper.txt#lem-6.2-proof@L3194-L3198 | O(1) squares per level k >= 1, and at most O(eps^{-2}) at level 0
EDGE: lem:6.2#chain-triangle | source/paper.txt#lem-6.2-proof@L3194-L3203 | chaining along the radial segment
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:6.2#chain
KIND: step
TITLE: On (6.3), the internal diameter of A_{a,1}(0) is at most a deterministic constant times eps^{-2}
STATEMENT_SOURCE: source/paper.txt#lem-6.2-proof@L3206-L3208
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3206-L3208
CONTRACT_ID: S4.lem.6.2#chain
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (6.3) holds
SOURCE_QUANTIFIERS: eps
SOURCE_CONCLUSION: sup_{u,v in A_{a,1}(0)} D_h(u,v;A_{a,1}(0)) <= C eps^{-2} by routing u -> middle circle -> v
CONSTANT_SCOPE: C deterministic, independent of eps
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.4, eq:6.5
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.4 | source/paper.txt#lem-6.2-proof@L3206-L3208 | distance along the middle circle
EDGE: eq:6.5 | source/paper.txt#lem-6.2-proof@L3206-L3208 | distance from each point to the middle circle
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.6
KIND: display
TITLE: (6.6): P[sup D_h(u,v;A_{a,1}(0)) > eps^{-2}] = O(eps^{eta_0})
STATEMENT_SOURCE: source/paper.txt#eq-6.6@L3209-L3211
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3206-L3211
CONTRACT_ID: S4.eq.6.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: eps small
SOURCE_QUANTIFIERS: eps -> 0
SOURCE_CONCLUSION: P[sup_{u,v in A_{a,1}(0)} D_h(u,v;A_{a,1}(0)) > eps^{-2}] = O_eps(eps^{eta_0})
CONSTANT_SCOPE: implicit constant depends on a, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.2#chain, eq:6.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.2#chain | source/paper.txt#lem-6.2-proof@L3206-L3209 | the diameter bound holds on the event (6.3)
EDGE: eq:6.3 | source/paper.txt#lem-6.2-proof@L3206-L3209 | the complement of (6.3) has probability O(eps^{eta_0})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-03: the deterministic constant C in 'sup <= C eps^{-2}' is absorbed by eps -> eps/C' (the displayed event uses eps^{-2} without constant).

NODE: lem:6.2#moment
KIND: step
TITLE: Tail bound to moment: P[X > t] <= C t^{-eta_0/2} gives E[X^eta] < infinity for eta < eta_0/2
STATEMENT_SOURCE: source/paper.txt#lem-6.2-proof@L3209-L3211
PROOF_SOURCE: source/paper.txt#lem-6.2-proof@L3209-L3211
CONTRACT_ID: S4.lem.6.2#moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X := sup_{u,v in A_{a,1}(0)} D_h(u,v;A_{a,1}(0)); (6.6)
SOURCE_QUANTIFIERS: eta < eta_0/2
SOURCE_CONCLUSION: E[X^eta] < infinity for every eta < eta_0/2 (e.g. eta = eta_0/4, depending on gamma only)
CONSTANT_SCOPE: eta depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.6 | source/paper.txt#lem-6.2-proof@L3209-L3211 | (6.6) with t = eps^{-2} gives P[X > t] <= C t^{-eta_0/2} for large t
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G3(d): from P[X > C eps^{-2}] <= C' eps^{eta_0} for eps < min(eps_0,(1-a)/4) one gets P[X > t] <= C'' t^{-eta_0/2} for large t. Moment step (step threshold).

NODE: lem:6.2#measurable
KIND: step
TITLE: Measurability of X = sup_{u,v in A_{a,1}(0)} D_h(u,v; A_{a,1}(0))
STATEMENT_SOURCE: source/paper.txt#lem-6.2@L3164-L3168
PROOF_SOURCE: source/paper.txt#lem-6.2@L3164-L3168
CONTRACT_ID: S4.lem.6.2#measurable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A_{a,1}(0) open annulus
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: X is a measurable [0,infinity]-valued random variable (sup over a countable dense subset of the continuous function D_h(.,.;A) on A x A)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-6.2@L3164-L3168 | continuity of the internal metric D_h(.,.;A) on A x A and measurability of D_h(u,v;A) via locality
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G3(e): the source takes the expectation (6.2) without showing the supremum is measurable (base ContMetric.continuousOn_internal; locality kernel). Measurability claim (step threshold).

NODE: lem:6.3
KIND: lemma
TITLE: Lemma 6.3: moment bound for the internal diameter w.r.t. D_{h - h_{abs(. - z)}(z)} on A_{ar,r}(z)
STATEMENT_SOURCE: source/paper.txt#lem-6.3@L3215-L3222
PROOF_SOURCE: source/paper.txt#lem-6.3-proof@L3226-L3243
CONTRACT_ID: S4.lem.6.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma in (0,2); a in (0,1); z in C; r > 0; h the normalised whole-plane GFF
SOURCE_QUANTIFIERS: exists eta = eta(gamma) > 0, then for each a in (0,1), z in C, r > 0
SOURCE_CONCLUSION: E[(r^{-xi Q} sup_{u,v in A_{ar,r}(z)} D_{h - h_{abs(. - z)}(z)}(u,v; A_{ar,r}(z)))^eta] <= C with C depending only on a, gamma (6.7)
CONSTANT_SCOPE: eta depends only on gamma; C depends only on a, gamma; no dependence on z or r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3#invariance, lem:6.3#holder, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3#invariance | source/paper.txt#lem-6.3-proof@L3226-L3232 | reduction to z = 0, r = 1
EDGE: lem:6.3#holder | source/paper.txt#lem-6.3-proof@L3240-L3243 | Holder inequality closes the estimate
EDGE: asm:setting | source/paper.txt#lem-6.3@L3215-L3222 | the metric D_h and Weyl scaling used to define D_{h - h_{abs(. - z)}(z)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G4: D_{h - h_{abs(.-z)}(z)}(.,.;A) is not the metric of a GFF-plus-continuous field (log-singular radial part), so it is defined on the open annulus by Weyl scaling with the random continuous function f = -h_{abs(.-z)}(z) (allowed: 'a.s. for every continuous f'). S4-T3 (tex:L2763): the law of h(r . + z) - h_{r abs(.)}(z). Covers the display (6.7).

NODE: lem:6.3#invariance
KIND: step
TITLE: Scale/translation reduction: the law of the normalised quantity (6.8) depends only on a and gamma
STATEMENT_SOURCE: source/paper.txt#eq-6.8@L3226-L3232
PROOF_SOURCE: source/paper.txt#lem-6.3-proof@L3226-L3232
CONTRACT_ID: S4.lem.6.3#invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h normalised whole-plane GFF; z in C; r > 0
SOURCE_QUANTIFIERS: z; r
SOURCE_CONCLUSION: the law of r^{-xi Q} sup_{u,v in A_{ar,r}(z)} D_{h - h_{abs(. - z)}(z)}(u,v;A_{ar,r}(z)) (6.8) depends only on a and gamma, so it suffices to take z = 0, r = 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#invariance, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#invariance | source/paper.txt#lem-6.3-proof@L3226-L3229 | law of h(r . + z) - h_{abs(r . + z - z)}(z) does not depend on r, z (exact invariance of the field, not modulo constants)
EDGE: asm:setting | source/paper.txt#lem-6.3-proof@L3229-L3232 | LQG coordinate change formula (Axiom IV; the source writes Axiom III)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G4: the invariance of the law of D_g(.,.;A) for g = h - h_{abs(.-z)}(z) uses D_g(u,v;A) = r^{xi Q} D_{g~}(phi u, phi v; A_{a,1}) with g~ = h(r . + z) - (h(r . + z))_{abs(.)}(0), which the audit re-derived; the source states it in one sentence. Display (6.8). Invariance claim (step threshold).

NODE: eq:6.9
KIND: display
TITLE: (6.9): Weyl-scaling split of the diameter for z = 0, r = 1
STATEMENT_SOURCE: source/paper.txt#eq-6.9@L3233-L3239
PROOF_SOURCE: source/paper.txt#lem-6.3-proof@L3233-L3239
CONTRACT_ID: S4.eq.6.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z = 0, r = 1
SOURCE_QUANTIFIERS: a in (0,1)
SOURCE_CONCLUSION: sup_{u,v in A_{a,1}(0)} D_{h - h_{abs(.)}(0)}(u,v;A_{a,1}(0)) <= (sup_{s in [a,1]} e^{-xi h_s(0)}) (sup_{u,v in A_{a,1}(0)} D_h(u,v;A_{a,1}(0)))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, lem:6.3#invariance, app:A#circleavg-def
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#lem-6.3-proof@L3233-L3239 | Weyl scaling (Axiom III): D_{h+f} <= e^{xi sup f} D_h with f = -h_{abs(.)}(0)
EDGE: lem:6.3#invariance | source/paper.txt#lem-6.3-proof@L3232-L3233 | reduction to z = 0, r = 1
EDGE: app:A#circleavg-def | source/paper.txt#lem-6.3-proof@L3233-L3239 | f = -h_{abs(.)}(0) is continuous on A_{a,1}(0) (continuous version of the circle average), as Weyl scaling requires
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G4: D_{h+f}(u,v;A) <= e^{xi sup_A f} D_h(u,v;A) from the definition of the weighted metric (S4-G2(i)).

NODE: lem:6.3#bm-moment
KIND: step
TITLE: The first factor sup_{s in [a,1]} e^{-xi h_s(0)} has finite moments of all positive orders
STATEMENT_SOURCE: source/paper.txt#lem-6.3-proof@L3240-L3241
PROOF_SOURCE: source/paper.txt#lem-6.3-proof@L3240-L3241
CONTRACT_ID: S4.lem.6.3#bm-moment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t -> h_{e^{-t}}(0) a standard linear Brownian motion; a in (0,1)
SOURCE_QUANTIFIERS: moment order q > 0
SOURCE_CONCLUSION: E[(sup_{s in [a,1]} e^{-xi h_s(0)})^q] < infinity for all q > 0 (sup_{s in [a,1]} e^{-xi h_s(0)} = exp(xi sup_{t <= log(1/a)} (-B_t)))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#circleavg-bm
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.3-proof@L3240-L3241 | t -> h_{e^{-t}}(0) is standard Brownian motion
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G4: E exp(lambda sup(-B)) = E exp(lambda abs(B_T)) <= 2 e^{lambda^2 T/2} (reflection principle; checked numerically in S4 section 7). The moment of the running maximum is a Brownian estimate not stated in the source beyond 'has finite moments of all orders'.

NODE: lem:6.3#holder
KIND: step
TITLE: Holder's inequality: moment of the product with eta_{6.3} = eta_{6.2}/2
STATEMENT_SOURCE: source/paper.txt#lem-6.3-proof@L3241-L3243
PROOF_SOURCE: source/paper.txt#lem-6.3-proof@L3241-L3243
CONTRACT_ID: S4.lem.6.3#holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X, Y >= 0 random variables
SOURCE_QUANTIFIERS: eta
SOURCE_CONCLUSION: E[(XY)^eta] <= E[X^{2 eta}]^{1/2} E[Y^{2 eta}]^{1/2}; with Y = sup D_h(.,.;A_{a,1}(0)) (Lemma 6.2 moment of order eta_{6.2}) and X the Brownian factor, eta_{6.3} := eta_{6.2}/2 works
CONSTANT_SCOPE: eta depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.2, eq:6.9, lem:6.3#bm-moment
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.2 | source/paper.txt#lem-6.3-proof@L3241-L3243 | the second factor has a finite moment of some order
EDGE: eq:6.9 | source/paper.txt#lem-6.3-proof@L3241-L3243 | the diameter is bounded by the product (6.9)
EDGE: lem:6.3#bm-moment | source/paper.txt#lem-6.3-proof@L3240-L3243 | the first factor has finite moments of all orders
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Moment / Holder-inequality step (step threshold). Source: 'We now conclude by means of Holder's inequality'.

NODE: lem:6.6
KIND: lemma
TITLE: Lemma 6.6: sup bounds on all derivatives of a harmonic function in terms of its sup on a larger circle
STATEMENT_SOURCE: source/paper.txt#lem-6.6@L3277-L3282
PROOF_SOURCE: source/paper.txt#lem-6.6-proof@L3283-L3293
CONTRACT_ID: S4.lem.6.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < s < r; f harmonic on a neighbourhood of B_r(0) with f(0) = 0
SOURCE_QUANTIFIERS: s < r; m in N; multi-index k in {1,2}^m
SOURCE_CONCLUSION: there is C_m = C_m(s,r) > 0 such that sup_{u in B_s(0)} abs(partial_k f(u)) <= C_m sup_{u in dB_r(0)} abs(f(u)) (6.12)
CONSTANT_SCOPE: C_m depends only on s, r, m (not on f)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.6#cauchy-estimate, lem:6.6#induction
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.6#cauchy-estimate | source/paper.txt#lem-6.6-proof@L3283-L3285 | case m = 1
EDGE: lem:6.6#induction | source/paper.txt#lem-6.6-proof@L3285-L3293 | induction on m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Deterministic lemma with its own hypotheses (no asm:setting). S4-04(a): hypothesis f(0) = 0 is not needed for m >= 1 (derivatives kill constants) and is not preserved when the proof applies the case m-1 to partial_{k'} f; state without f(0) = 0. The m = 0 bound (maximum principle) is separate (S4-04(b)). Covers the display (6.12).

NODE: lem:6.6#cauchy-estimate
KIND: step
TITLE: Case m = 1: gradient estimate by the mean value property
STATEMENT_SOURCE: source/paper.txt#lem-6.6-proof@L3283-L3285
PROOF_SOURCE: source/paper.txt#lem-6.6-proof@L3283-L3285
CONTRACT_ID: S4.lem.6.6#cauchy-estimate
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < s < r; f harmonic on a neighbourhood of B_r(0)
SOURCE_QUANTIFIERS: s < r
SOURCE_CONCLUSION: sup_{u in B_s(0)} abs(partial_i f(u)) <= C_1(s,r) sup_{dB_r(0)} abs(f), i = 1,2
CONSTANT_SCOPE: C_1 depends only on s, r
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:standard-harmonic-gradient
ROUTES: -
ROUTE_FOR: -
EDGE: ext:standard-harmonic-gradient | source/paper.txt#lem-6.6-proof@L3283-L3285 | 'a standard estimate for harmonic functions, easily deduced from the mean value property'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-G8: Cauchy estimate in d = 2, abs(partial_i f(u)) <= (2/rho) sup_{B_rho(u)} abs(f) and the maximum principle between dB_{s'} and B_{s'}.

NODE: lem:6.6#induction
KIND: step
TITLE: Induction on m with s' = (r+s)/2: C_m(s,r) = C_1(s,s') C_{m-1}(s',r)
STATEMENT_SOURCE: source/paper.txt#eq-6.13@L3285-L3293
PROOF_SOURCE: source/paper.txt#lem-6.6-proof@L3285-L3293
CONTRACT_ID: S4.lem.6.6#induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m >= 2; the estimate known for m-1; partial_{k'} f harmonic
SOURCE_QUANTIFIERS: m
SOURCE_CONCLUSION: sup_{B_s} abs(partial_k f) <= C_1(s,s') sup_{dB_{s'}} abs(partial_{k'} f) <= C_1(s,s') C_{m-1}(s',r) sup_{dB_r} abs(f) (6.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.6#cauchy-estimate
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.6#cauchy-estimate | source/paper.txt#eq-6.13@L3290-L3293 | the case m = 1 with s' in place of r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-04(a): the induction applies the case m-1 to partial_{k'} f, which does not vanish at 0, contradicting the hypothesis f(0) = 0; repair: drop f(0) = 0 for m >= 1. Numerics: recursion constant (2m/(r-s))^m, never violated by Re(z^n)/r^n (S4 section 7). Display (6.13).

NODE: eq:6.14
KIND: display
TITLE: (6.14): RN derivative of law(h ring + psi f) w.r.t. law(h ring) for fixed f in F
STATEMENT_SOURCE: source/paper.txt#eq-6.14@L3295-L3306
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3295-L3306
CONTRACT_ID: S4.eq.6.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h ring a zero-boundary GFF on D; s0 in (0,r); psi smooth bump equal to 1 on B_{s0}(0), vanishing outside B_{(r+s0)/2}(0); f in F(A,r) fixed
SOURCE_QUANTIFIERS: psi (depending on r, s0 only); f in F
SOURCE_CONCLUSION: M~_f = exp((h ring, psi f)_nabla - (psi f, psi f)_nabla/2) is the RN derivative of the law of h ring + psi f w.r.t. the law of h ring
CONSTANT_SCOPE: psi depends only on r, s0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.2#zero-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.2#zero-boundary | source/paper.txt#lem-6.5-proof@L3297-L3302 | zero-boundary GFF analogue of Lemma A.2 with F = psi f in C_c^infty(D)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: psi f is smooth compactly supported in D (f harmonic on D, psi supported in B_{(r+s0)/2}(0)).

NODE: eq:6.15
KIND: display
TITLE: (6.15): M ring^s_f = E[M~_f | h ring restricted to B_s(0)] for s in (0, s0]
STATEMENT_SOURCE: source/paper.txt#eq-6.15@L3307-L3313
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3307-L3313
CONTRACT_ID: S4.eq.6.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s in (0,s0]; (h ring + f) and (h ring + psi f) agree on B_s(0) because psi = 1 on B_{s0}(0)
SOURCE_QUANTIFIERS: s in (0,s0]; f in F
SOURCE_CONCLUSION: M ring^s_f(h ring restricted to B_s) = E[M~_f | h ring restricted to B_s(0)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.14
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.14 | source/paper.txt#lem-6.5-proof@L3307-L3313 | the full RN derivative whose conditional expectation is taken
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G7: 'take the conditional expectation' needs: the RN derivative of the restriction to sigma(h ring restricted to B_s) is the conditional expectation of the full RN derivative (test on sigma(h ring restricted to B_s)-measurable sets). S4-05/S2-Q1: M ring^s_f is defined for each f only up to a null set depending on f, but inf and sup over the uncountable family F are taken; a simultaneous version is needed, e.g. M^s_f(x) := integral of M~_f(y) nu_x(dy) with nu_x a regular conditional law of h ring given h ring restricted to B_s = x (condExpKernel), for which the inequalities hold pointwise for all f.

NODE: eq:6.16
KIND: display
TITLE: (6.16)-(6.18): derivative bounds for psi f, f in F, and finiteness of sup_f (psi f, psi f)_nabla
STATEMENT_SOURCE: source/paper.txt#eq-6.16@L3315-L3331
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3315-L3331
CONTRACT_ID: S4.eq.6.16
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in F(A,r); psi as above; C_m = C_m(r,s0,psi)
SOURCE_QUANTIFIERS: m in N; k in {1,2}^m; f in F
SOURCE_CONCLUSION: sup_{u in B_s} abs(partial_k (psi f)(u)) <= C_m sup_{dB_r} abs(f) <= C_m A (6.16); hence sup_f sup_k sup_u abs(partial_k (psi f)(u)) < infinity for all m (6.17) and sup_f (psi f, psi f)_nabla < infinity (6.18)
CONSTANT_SCOPE: C_m depends only on r, s0, psi (not on f, A)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.6
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.6 | source/paper.txt#lem-6.5-proof@L3315-L3317 | Lemma 6.6 with s = (r+s0)/2 and the product rule (psi supported on B_{(r+s0)/2})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-04(b): the sup must be over supp psi (B_{(r+s0)/2}(0)), not B_s with s unbound; the m = 0 term (psi f itself) needs sup_{B_r} abs(f) <= A (maximum principle), not covered by Lemma 6.6 (m in N). S4-04(c): C_m(r,s0,psi) is fine. Covers displays (6.16), (6.17), (6.18).

NODE: eq:6.19
KIND: display
TITLE: (6.19): a.s. sup_{f in F} (h ring, psi f)_nabla < infinity
STATEMENT_SOURCE: source/paper.txt#eq-6.19@L3332-L3337
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3332-L3337
CONTRACT_ID: S4.eq.6.19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h ring a random distribution; (6.17)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: almost surely sup_{f in F} (h ring, psi f)_nabla < infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.16
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.16 | source/paper.txt#lem-6.5-proof@L3332-L3337 | (6.17): all derivatives of psi f are uniformly bounded over F, and a distribution is continuous for uniform convergence of derivatives
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G6(a),(b): the source says f -> (h ring, psi f)_nabla is continuous for uniform convergence of derivatives of all orders; but F(A,r) is not compact in C(D) (Re((z/r)^n) A in F with sup over rho of abs = A (rho/r)^n -> infinity): only F restricted to B_{r''}, r'' in ((r+s0)/2, r), is compact in C^infty (maximum principle, Lemma 6.6, Arzela-Ascoli, closedness); a distribution has finite order on supp psi; the process X_f is for every omega continuous in f, so sup_f X_f is a sup over a countable dense subset.

NODE: eq:6.20
KIND: display
TITLE: (6.20): a.s. inf_f M ring^s_f >= E[inf_f M~_f | h ring restricted to B_s], an a.s. positive random variable
STATEMENT_SOURCE: source/paper.txt#eq-6.20@L3339-L3353
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3339-L3353
CONTRACT_ID: S4.eq.6.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (6.14), (6.15), (6.18), (6.19)
SOURCE_QUANTIFIERS: s in (0,s0]
SOURCE_CONCLUSION: a.s. inf_{f in F} M~_f > 0 and inf_f M ring^s_f = inf_f E[M~_f | h ring restricted to B_s] >= E[inf_f M~_f | h ring restricted to B_s]; the right side is an a.s. positive random variable 'depending only on A, r, s0', giving the lower bound in (6.11)
CONSTANT_SCOPE: L = L(A,r,p,s0)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.14, eq:6.15, eq:6.16, eq:6.19
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.14 | source/paper.txt#lem-6.5-proof@L3339-L3341 | M~_f = exp((h ring, psi f) - (psi f, psi f)/2) with both terms uniformly controlled
EDGE: eq:6.15 | source/paper.txt#lem-6.5-proof@L3341-L3350 | conditional-expectation representation of M ring^s_f
EDGE: eq:6.16 | source/paper.txt#lem-6.5-proof@L3339-L3341 | (6.18): sup_f (psi f, psi f) < infinity
EDGE: eq:6.19 | source/paper.txt#lem-6.5-proof@L3339-L3341 | (6.19): sup_f (h ring, psi f) < infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G5(i), S4-05: the right-hand side E[X | F_s], X = inf_f M~_f, depends on s, not only on (A,r,s0); uniform repair: P[E[X|F_s] < d_0/2] <= 2 P[X < d_0] (since E[X|F_s] >= d_0 P[X >= d_0 | F_s] and Markov), for all s simultaneously. The inequality inf_f E >= E inf_f is only meaningful for a fixed simultaneous version of the densities (S4-05).

NODE: lem:6.5#borell-tis
KIND: application
TITLE: Borell-TIS applied to the Gaussian process f -> (h ring, psi f)_nabla, f in F
STATEMENT_SOURCE: source/paper.txt#lem-6.5-proof@L3354-L3358
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3354-L3358
CONTRACT_ID: S4.lem.6.5#borell-tis
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (h ring, psi f)_nabla, f in F, jointly centred Gaussian with variances (psi f, psi f)_nabla; (6.18), (6.19)
SOURCE_QUANTIFIERS: F
SOURCE_CONCLUSION: sup_{f in F} (h ring, psi f)_nabla has a Gaussian tail; in particular E[exp(sup_f (h ring, psi f)_nabla)] < infinity
CONSTANT_SCOPE: bound depends only on A, r, s0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:at07-borell-tis, eq:6.16, eq:6.19
ROUTES: -
ROUTE_FOR: -
EDGE: ext:at07-borell-tis | source/paper.txt#lem-6.5-proof@L3355-L3357 | Borell-TIS inequality
EDGE: eq:6.16 | source/paper.txt#lem-6.5-proof@L3354-L3357 | (6.18): bounded variances
EDGE: eq:6.19 | source/paper.txt#lem-6.5-proof@L3354-L3357 | (6.19): the sup is a.s. finite
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G6(c): Borell-TIS needs a Gaussian process with a compact index set and a.s. continuous paths (T = F restricted to B_{r''}, see eq:6.19) and E[sup] < infinity, which is part of [AT07, Thm 2.1.1] for an a.s. bounded process but must be proved (Fernique or finite-dimensional approximation) in Lean (S4-G6, 250-400 lines for G6 as a whole). Then E[sup_f M~_f] <= E exp(sup_f X_f) < infinity since M~_f <= exp(X_f). Application of a cited result whose premises must be discharged (step threshold).

NODE: eq:6.21
KIND: display
TITLE: (6.21): a.s. sup_f M ring^s_f <= E[sup_f M~_f | h ring restricted to B_s], an a.s. finite random variable
STATEMENT_SOURCE: source/paper.txt#eq-6.21@L3357-L3371
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3357-L3371
CONTRACT_ID: S4.eq.6.21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (6.14), (6.15), Borell-TIS
SOURCE_QUANTIFIERS: s in (0,s0]
SOURCE_CONCLUSION: a.s. sup_f M ring^s_f <= sup_f E[M~_f | h ring restricted to B_s] <= E[sup_f M~_f | h ring restricted to B_s], which is a.s. finite; this gives the upper bound in (6.11)
CONSTANT_SCOPE: L = L(A,r,p,s0)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.14, eq:6.15, lem:6.5#borell-tis
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.14 | source/paper.txt#lem-6.5-proof@L3357-L3358 | M~_f = exp((h ring, psi f) - (psi f, psi f)/2) <= exp((h ring, psi f))
EDGE: eq:6.15 | source/paper.txt#lem-6.5-proof@L3357-L3358 | M ring^s_f is the conditional expectation of M~_f
EDGE: lem:6.5#borell-tis | source/paper.txt#lem-6.5-proof@L3355-L3358 | E[exp(sup_f (h ring, psi f))] < infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G5(i), S4-05: the right side E[Y | F_s], Y = sup_f M~_f, depends on s; uniform repair P[E[Y|F_s] > L] <= E[Y]/L. sup_f E >= ... inequalities need the simultaneous version (S4-05).

NODE: lem:6.5#prob-from-as
KIND: step
TITLE: From the a.s. positive/finite random variables to a deterministic L(A,r,p,s0) uniform in s in (0,s0]
STATEMENT_SOURCE: source/paper.txt#eq-6.20@L3352-L3353
PROOF_SOURCE: source/paper.txt#eq-6.20@L3352-L3371
CONTRACT_ID: S4.lem.6.5#prob-from-as
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (6.20), (6.21); p in (0,1)
SOURCE_QUANTIFIERS: s in (0,s0]; p
SOURCE_CONCLUSION: there is L > 1 depending only on A, r, p, s0 such that P[inf_f M ring^s_f >= L^{-1} and sup_f M ring^s_f <= L] >= p for all s in (0,s0] (6.11)
CONSTANT_SCOPE: L depends only on A, r, p, s0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.20, eq:6.21
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.20 | source/paper.txt#eq-6.20@L3352-L3353 | lower bound with a positive random variable
EDGE: eq:6.21 | source/paper.txt#lem-6.5-proof@L3368-L3371 | upper bound with a finite random variable
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G5(i) and S4-Q3: the printed text calls the two right-hand sides 'a.s. positive/finite random variables depending only on A, r, s0' but they are conditional expectations given h ring restricted to B_s and depend on s; uniform-in-s repair via P[E[Y|F_s] > L] <= E[Y]/L and P[E[X|F_s] < d_0/2] <= 2 P[X < d_0]. The only use is r = 1/2, s = s0 = 1/3 (S4-Q3); the s-uniform statement is true but not needed (about +60 Lean lines).

NODE: lem:6.5
KIND: lemma
TITLE: Lemma 6.5: uniform RN bounds over F for zero-boundary GFF shifts
STATEMENT_SOURCE: source/paper.txt#lem-6.5@L3260-L3270
PROOF_SOURCE: source/paper.txt#lem-6.5-proof@L3295-L3371
CONTRACT_ID: S4.lem.6.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A > 0; 0 < r < 1; F = F(A,r) the harmonic f: D -> R with f(0) = 0 and sup_{dB_r(0)} abs(f) <= A; h ring a zero-boundary GFF on D; M ring^s_f the RN derivative of law((h ring + f) restricted to B_s(0)) w.r.t. law(h ring restricted to B_s(0))
SOURCE_QUANTIFIERS: A, r, then s0 in (0,r) and p in (0,1), then exists L = L(A,r,p,s0) > 1, then all s in (0,s0]
SOURCE_CONCLUSION: P[inf_{f in F} M ring^s_f >= L^{-1} and sup_{f in F} M ring^s_f <= L] >= p for all s in (0,s0] (6.11)
CONSTANT_SCOPE: L depends only on A, r, p, s0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.5#prob-from-as, app:A#gff-def
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.5#prob-from-as | source/paper.txt#lem-6.5-proof@L3352-L3371 | from the a.s. bounds (6.20), (6.21) to the probability statement (6.11)
EDGE: app:A#gff-def | source/paper.txt#lem-6.5@L3260-L3262 | the zero-boundary GFF on D in the statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure GFF statement (own hypotheses), no metric. S4-Q1: recommended Lean form: P[S_s] >= p for a measurable S_s of the restriction space, using the pointwise version of M^s_f (S4-05). S4-T5 (tex:L2793): the forward reference to 'Lemma 6.5 below' should be Lemma 6.6. Covers the display (6.11).

NODE: lem:6.4#plane-ac
KIND: step
TITLE: Law of h ring restricted to B_s(0) is mutually absolutely continuous with that of h restricted to B_s(0)
STATEMENT_SOURCE: source/paper.txt#lem-6.4-proof@L3372-L3374
PROOF_SOURCE: source/paper.txt#lem-6.4-proof@L3372-L3374
CONTRACT_ID: S4.lem.6.4#plane-ac
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h the normalised whole-plane GFF; h ring a zero-boundary GFF on D; s in (0,s0]
SOURCE_QUANTIFIERS: s
SOURCE_CONCLUSION: law(h ring restricted to B_s(0)) is absolutely continuous w.r.t. law(h restricted to B_s(0)) with an a.s. finite and positive density T^s
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:A.1, lem:A.2#zero-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: lem:A.1 | source/paper.txt#lem-6.4-proof@L3372-L3374 | Markov property of h with V = D (disjoint from the unit circle): h restricted to D = frak h + h~' with h~' a zero-boundary GFF independent of the smooth harmonic frak h
EDGE: lem:A.2#zero-boundary | source/paper.txt#lem-6.4-proof@L3372-L3374 | zero-boundary GFF analogue of Lemma A.2 to shift by psi times the random harmonic part
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G12: law(h restricted to B_s) = integral of law((h~' + g) restricted to B_s) d law(frak h)(g), each g shifting by psi g in C_c^infty(D); mutual absolute continuity follows. The source asserts the conclusion in one line. S4-G5: for the transfer one needs T^s = E_nu[T^{s0} | F_s], hence uniform integrability in s.

NODE: lem:6.4#rn-product
KIND: step
TITLE: Chain rule: RN derivative of law((h ring + f) restricted to B_s) w.r.t. law(h restricted to B_s) is M ring^s_f(h) times the density of law(h ring restricted to B_s) w.r.t. law(h restricted to B_s)
STATEMENT_SOURCE: source/paper.txt#lem-6.4-proof@L3374-L3378
PROOF_SOURCE: source/paper.txt#lem-6.4-proof@L3374-L3378
CONTRACT_ID: S4.lem.6.4#rn-product
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f in F; s in (0,s0]
SOURCE_QUANTIFIERS: f in F; s
SOURCE_CONCLUSION: M^s_f(h restricted to B_s) = M ring^s_f(h restricted to B_s) x (d law(h ring restricted to B_s) / d law(h restricted to B_s))(h restricted to B_s), that is, Lemma 6.5's M ring^s_f evaluated at h instead of h ring, times the density of law(h ring restricted to B_s) w.r.t. law(h restricted to B_s)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.4#plane-ac, lem:6.5
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.4#plane-ac | source/paper.txt#lem-6.4-proof@L3374-L3377 | the second factor
EDGE: lem:6.5 | source/paper.txt#lem-6.4-proof@L3375-L3378 | the first factor M ring^s_f from Lemma 6.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chain rule for Radon-Nikodym derivatives (step threshold: RN change of measure). The product is meaningful once M ring^s_f is a measurable function of the restriction (S4-05).

NODE: lem:6.4#transfer
KIND: step
TITLE: Transfer of the high-probability event from the zero-boundary law to the whole-plane law, with a uniform density factor
STATEMENT_SOURCE: source/paper.txt#lem-6.4-proof@L3377-L3378
PROOF_SOURCE: source/paper.txt#lem-6.4-proof@L3377-L3378
CONTRACT_ID: S4.lem.6.4#transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_s := {x: inf_f M ring^s_f(x) >= L_1^{-1}, sup_f <= L_1} has nu^s(S_s) >= p' (Lemma 6.5); mu^s = law(h restricted to B_s), nu^s = law(h ring restricted to B_s)
SOURCE_QUANTIFIERS: p; s in (0,s0]
SOURCE_CONCLUSION: for each p in (0,1) there is L = L(A,r,p,s0) > 1 with P[inf_f M^s_f >= L^{-1} and sup_f M^s_f <= L] >= p for all s in (0,s0]
CONSTANT_SCOPE: L depends only on A, r, p, s0
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.4#rn-product, lem:6.4#plane-ac, lem:6.5
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.4#rn-product | source/paper.txt#lem-6.4-proof@L3374-L3378 | the product formula for M^s_f
EDGE: lem:6.4#plane-ac | source/paper.txt#lem-6.4-proof@L3374-L3378 | bounds on the density factor and absolute continuity of the integral of one density
EDGE: lem:6.5 | source/paper.txt#lem-6.4-proof@L3377-L3378 | 'Combining this with Lemma 6.5'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G5(ii): the event S_s has nu^s-probability >= p' but the claim is about h ~ mu^s; 'a.s. finite and positive' alone does not transfer it (toy: nu(S_n) = 1 - 1/n, mu_n(S_n) = 0, S4 section 7). For fixed s: mu^s(S_s^c) = E_nu[T^s 1_{S_s^c}] -> 0 as p' -> 1 (absolute continuity of the integral of one density); uniformly in s: {T^s}_s is uniformly integrable under nu (conditional expectations of one L^1 variable), then multiply by the density factor N^s: P_mu[N^s >= d_0/2] >= 1 - 2 P[N^{s0} < d_0], P_mu[N^s <= L] >= 1 - 1/L. Only s = s0 = 1/3 is used (S4-Q3).

NODE: lem:6.4
KIND: lemma
TITLE: Lemma 6.4: uniform RN bounds over F for whole-plane GFF vs zero-boundary GFF plus harmonic function
STATEMENT_SOURCE: source/paper.txt#lem-6.4@L3249-L3258
PROOF_SOURCE: source/paper.txt#lem-6.4-proof@L3372-L3378
CONTRACT_ID: S4.lem.6.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A > 0; 0 < r < 1; F = F(A,r) the harmonic f: D -> R with f(0) = 0 and sup_{dB_r(0)} abs(f) <= A; h a whole-plane GFF normalised so that h_1(0) = 0; h ring a zero-boundary GFF on D; M^s_f the RN derivative of law((h ring + f) restricted to B_s(0)) w.r.t. law(h restricted to B_s(0))
SOURCE_QUANTIFIERS: A, r, then s0 in (0,r), p in (0,1), then exists L = L(A,r,p,s0) > 1, then all s in (0,s0]
SOURCE_CONCLUSION: P[inf_{f in F} M^s_f >= L^{-1} and sup_{f in F} M^s_f <= L] >= p for all s in (0,s0] (6.10)
CONSTANT_SCOPE: L depends only on A, r, p, s0 (not on s in (0,s0], not on f)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.4#transfer
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.4#transfer | source/paper.txt#lem-6.4-proof@L3372-L3378 | the proof of Lemma 6.4: absolute continuity, the product formula and Lemma 6.5 combined, with the transfer repair
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure GFF statement (own hypotheses), no metric. S2-T2: 'f(0) = 0' is right here after rescaling (printed f(0) in condition 7 should read f(z) = 0). S4-Q1/S4-Q3: only r = 1/2, s = s0 = 1/3 is used (Lemma 6.11). Used by Lemma 6.11 (condition 7), Lemma 4.4 (S2-F3/G4). Covers the display (6.10).

NODE: lem:6.7#orthogonal-independence
KIND: step
TITLE: Radial part h_{abs(.)}(0) and lateral part h - h_{abs(.)}(0) are independent (orthogonal projections)
STATEMENT_SOURCE: source/paper.txt#lem-6.7-proof@L3391-L3394
PROOF_SOURCE: source/paper.txt#lem-6.7-proof@L3391-L3394
CONTRACT_ID: S4.lem.6.7#orthogonal-independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF with h_1(0) = 0
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: h_{abs(.)}(0) and h - h_{abs(.)}(0) are the projections of h onto the radially symmetric functions and onto the functions with mean zero on every circle, which are orthogonal for the Dirichlet inner product; hence these two random distributions are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dms14-lem4.9
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dms14-lem4.9 | source/paper.txt#lem-6.7-proof@L3393-L3394 | orthogonality of the radial and mean-zero-on-circles subspaces
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G9(a),(b),(c): [DMS14, Lemma 4.9] is for H(C) modulo constants and 'common mean' vs the paper's 'mean zero'; identification of the two projections with h_{abs(.)}(0) and h - h_{abs(.)}(0) for h_1(0) = 0 (DMS Def 4.10 fixes constants by the average over dD); independence of jointly Gaussian pieces with zero cross-covariance at the path level (continuous version of circle averages). Independence claim (step threshold). Base: MISSING (S4-G9, 400-700 lines).

NODE: lem:6.7#bm-increments
KIND: step
TITLE: Independent increments of t -> h_{e^{-t}}(0): {h_r - h_b}_{[a,b]}, {h_r}_{r >= b}, {h_r - h_a}_{r <= a} are independent
STATEMENT_SOURCE: source/paper.txt#lem-6.7-proof@L3394-L3397
PROOF_SOURCE: source/paper.txt#lem-6.7-proof@L3394-L3397
CONTRACT_ID: S4.lem.6.7#bm-increments
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < a < b < 1; t -> h_{e^{-t}}(0) a standard linear Brownian motion
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the three processes {h_r(0) - h_b(0)}_{r in [a,b]}, {h_r(0)}_{r >= b}, {h_r(0) - h_a(0)}_{r <= a} are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#circleavg-bm
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.7-proof@L3393-L3397 | standard Brownian motion in log-radius, with independent increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-G9(d): two-sided BM t -> h_{e^{-t}}(0) (base CircleAvg.isPreBrownianReal_circleAvg gives one side; the two-sided one comes from radii >= 1). S4-09: b < 1 is essential: for b > 1, h_b(0) = h_b(0) - h_1(0) is a function of the middle increments and {h_r}_{r >= b} is not independent of them (the application has b = 1/3). Independence claim (step threshold).

NODE: lem:6.7#determination
KIND: step
TITLE: (h - h_a(0)) restricted to B_a(0) and h restricted to C minus B_b(0) are determined by the lateral part and the radial processes
STATEMENT_SOURCE: source/paper.txt#lem-6.7-proof@L3396-L3399
PROOF_SOURCE: source/paper.txt#lem-6.7-proof@L3396-L3399
CONTRACT_ID: S4.lem.6.7#determination
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < a < b < 1
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: (h - h_a(0)) restricted to B_a(0) is determined by h - h_{abs(.)}(0) and {h_r(0) - h_a(0)}_{r <= a}; h restricted to C minus B_b(0) is determined by h - h_{abs(.)}(0) and {h_r(0)}_{r >= b}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.7#bm-increments, lem:6.7#orthogonal-independence
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.7#bm-increments | source/paper.txt#lem-6.7-proof@L3396-L3399 | the radial processes whose functionals these are
EDGE: lem:6.7#orthogonal-independence | source/paper.txt#lem-6.7-proof@L3396-L3399 | the lateral part h - h_{abs(.)}(0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability / sigma-algebra determination claim (step threshold). SOURCE_GAP: S4-G9(e): u -> h_{abs(u)}(0) - h_a(0) is locally integrable (log-type singularity) and defines the distribution; true, short. S4-09: the printed 'h restricted to C minus B_b(0)' is a restriction to a closed set (sigma(h|_K) = intersection over eps of sigma(h|_{B_eps(K)}), tex:L3189), which needs the germ argument cap_eps(L v F_{t_b+eps}) = L v F_{t_b+} and Blumenthal; the applications only need the open set C minus the closed ball, state the lemma with h restricted to C minus closure of B_b(0).

NODE: lem:6.7
KIND: lemma
TITLE: Lemma 6.7: radial/lateral independence of the whole-plane GFF
STATEMENT_SOURCE: source/paper.txt#lem-6.7@L3387-L3389
PROOF_SOURCE: source/paper.txt#lem-6.7-proof@L3391-L3399
CONTRACT_ID: S4.lem.6.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h a whole-plane GFF normalised so that h_1(0) = 0; 0 < a < b < 1
SOURCE_QUANTIFIERS: a < b < 1
SOURCE_CONCLUSION: the circle-average process {h_r(0) - h_b(0)}_{r in [a,b]} is independent of the triple ((h - h_a(0)) restricted to B_a(0), h restricted to C minus B_b(0), h - h_{abs(.)}(0))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.7#orthogonal-independence, lem:6.7#bm-increments, lem:6.7#determination
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.7#orthogonal-independence | source/paper.txt#lem-6.7-proof@L3391-L3394 | independence of radial and lateral parts
EDGE: lem:6.7#bm-increments | source/paper.txt#lem-6.7-proof@L3394-L3397 | independent increments
EDGE: lem:6.7#determination | source/paper.txt#lem-6.7-proof@L3396-L3399 | the triple is a function of the lateral part and the two outer/inner radial pieces
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure GFF statement (own hypotheses), no metric. S4-09: use open sets (C minus the closed ball B_b) and b < 1 is essential. S2-P3: the sigma-algebras used in the application must be those of (h - h_{6 eps_j}(z)) restricted to B_{6 eps_j}(z) (field relative to the inner circle), since sigma((h - h_{eps_{j-1}}) restricted to B_{6 eps_j}) contains the offset h_{6 eps_j} - h_{eps_{j-1}}, which is not independent of E^circ. Application: Prop 4.8 with a = 6 eps_j/eps_{j-1} < b = 1/3 (needs the AUTO-3 scales, S2-F1).

NODE: prop:4.8#invariance-reduction
KIND: step
TITLE: Probabilities of the single-scale conditions do not depend on z or j (translation/scale invariance, Weyl scaling, coordinate change)
STATEMENT_SOURCE: source/paper.txt#reduction@L3436-L3439
PROOF_SOURCE: source/paper.txt#reduction@L3436-L3439
CONTRACT_ID: S2.prop.4.8#invariance-reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h the normalised whole-plane GFF with metric D_h; z in C; j in N; the event is a function of (h - h_{eps}(z)) rescaled by eps
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: P[E^*_{z,j}] does not depend on z or j for each of the events E^3, E^in, E^out (and for H^out_{z,j}, H^in_{z,j}), because h(eps . + z) - h_eps(z) has the law of h and D_h(eps u + z, eps v + z) = eps^{xi Q} e^{xi h_eps(z)} D_{h~}(u,v)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#invariance, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#invariance | source/paper.txt#reduction@L3436-L3438 | law of h(eps . + z) - h_eps(z) equals law of h
EDGE: asm:setting | source/paper.txt#reduction@L3436-L3438 | Weyl scaling and coordinate change (Axioms III, IV) transport the metric
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Shared reduction used in the proofs of Lemmas 6.8 (L3436-L3439), 6.9 (L3482-L3485), 6.10 (L3518-L3521) and 6.11 (L3576). Not used for E^dagger: Lemma 6.12 bounds it through Lemma 6.3, whose own scaling is lem:6.3#invariance. S2-G13: mechanical; the D_h transformation law is D_h(eps . + z) = eps^{xi Q} e^{xi h_eps(z)} D_{h~}. Reused intermediate claim (step threshold).

NODE: prop:4.8#zeta-choice
KIND: step
TITLE: Parameter choice: zeta in (0, xi(Q - alpha))
STATEMENT_SOURCE: source/paper.txt#zeta@L3612-L3614
PROOF_SOURCE: source/paper.txt#zeta@L3612-L3614
CONTRACT_ID: S2.prop.4.8#zeta-choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha with abs(alpha) < 2 < Q (standing hypothesis, S2-P5)
SOURCE_QUANTIFIERS: alpha, gamma; then zeta
SOURCE_CONCLUSION: fix zeta in (0, xi(Q - alpha)); zeta depends only on alpha, gamma
CONSTANT_SCOPE: zeta depends only on alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice (step threshold). The source says 'Since alpha <= 2 < Q, we can choose zeta < xi(Q - alpha)' (L3781). Section 4 never fixes alpha (S2-P5).

NODE: prop:4.8#apply-6.7
KIND: step
TITLE: Application of Lemma 6.7 to the rescaled field h(eps_{j-1} . + z) - h_{eps_{j-1}}(z) with a = 6 eps_j/eps_{j-1}, b = 1/3: the four parts of the field
STATEMENT_SOURCE: source/paper.txt#apply-6.7@L3400-L3419
PROOF_SOURCE: source/paper.txt#apply-6.7@L3400-L3419
CONTRACT_ID: S2.prop.4.8#apply-6.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: h~ := h(eps_{j-1} . + z) - h_{eps_{j-1}}(z) =_d h; a = 6 eps_j/eps_{j-1} < b = 1/3
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: Lemma 6.7 applies to h~ := h(eps_{j-1} . + z) - h_{eps_{j-1}}(z) =_d h with a = 6 eps_j/eps_{j-1} < b = 1/3: {h~_r(0) - h~_{1/3}(0)}_{r in [a,1/3]} is independent of the triple ((h~ - h~_a(0)) restricted to B_a(0), h~ restricted to C minus B_{1/3}(0), h~ - h~_{abs(.)}(0)); the four parts of the field are those of E^3 and E^in (inner), E^out (outer), E^dagger (lateral) and E^circ (middle radial increments), whose measurability statements are (6.22), (6.23), (6.25), (6.29), (6.33)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.7, app:A#invariance, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.7 | source/paper.txt#apply-6.7@L3400-L3402 | Lemma 6.7 applied to h~
EDGE: app:A#invariance | source/paper.txt#apply-6.7@L3400-L3401 | h~ has the law of h
EDGE: def:eps-j | source/paper.txt#apply-6.7@L3400-L3402 | a = 6 eps_j/eps_{j-1} < 1/3 needs eps_{j-1}/eps_j >= 19
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G6, S2-P3: requires a < b (j >= 19 with the printed scales; guaranteed by AUTO-3, ratio eps_{j-1}/eps_j = j+18 >= 19, S2-F1); the measurability statements must be stated for sigma((h - h_{6 eps_j}(z)) restricted to B_{6 eps_j}(z)), not sigma((h - h_{eps_{j-1}}(z)) restricted to B_{6 eps_j}(z)) which contains an offset not independent of E^circ; path-level identification of the circle-average events via a continuous version. Carrier change / reuse of Lemma 6.7 (step threshold).

NODE: prop:4.8#E-3
KIND: definition
TITLE: The sub-event E^3_{z,j}: condition 3 of E_{z,j} occurs
STATEMENT_SOURCE: source/paper.txt#E3@L3421-L3423
PROOF_SOURCE: -
CONTRACT_ID: S2.prop.4.8#E-3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N; A, L as in Prop 4.8
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E^3_{z,j} := the event that condition 3 in the definition of E_{z,j} occurs: a path in A_{5 eps_j,6 eps_j}(z) disconnecting its boundaries with D_h-length <= (1/100) D_h(dB_{4 eps_j}(z), dB_{5 eps_j}(z))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond3
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond3 | source/paper.txt#E3@L3421-L3423 | E^3 is exactly condition 3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Establishes condition 3 of E_{z,j} (def:E-zj#cond3). The source treats it separately because it is the only condition with uniformly positive probability but not close to 1 (L3427-L3429).

NODE: eq:6.22
KIND: display
TITLE: (6.22): E^3_{z,j} is determined by (h - h_{eps_{j-1}}(z)) restricted to B_{6 eps_j}(z)
STATEMENT_SOURCE: source/paper.txt#eq-6.22@L3424-L3427
PROOF_SOURCE: source/paper.txt#eq-6.22@L3421-L3427
CONTRACT_ID: S2.eq.6.22
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z; j
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E^3_{z,j} in sigma((h - h_{eps_{j-1}}(z)) restricted to B_{6 eps_j}(z))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-3, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-3 | source/paper.txt#eq-6.22@L3421-L3426 | the event whose measurability is claimed
EDGE: asm:setting | source/paper.txt#eq-6.22@L3424-L3426 | locality of the metric (Axiom II; the source writes 'Axiom III')
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability / sigma-algebra determination claim (step threshold). S4-T4/S2-T10: 'locality of the metric (Axiom III)' should refer to the locality axiom. S2-G1(c): the event 'there exists a path' needs an explicit sup/inf form to be measurable (the infimum of lengths of separating paths in an open annulus need not be attained); S2-P3: sigma-algebra relative to h_{6 eps_j} is what the independence needs.

NODE: lem:6.8
KIND: lemma
TITLE: Lemma 6.8: P[E^3_{z,j}] >= p_0(gamma)
STATEMENT_SOURCE: source/paper.txt#lem-6.8@L3431-L3434
PROOF_SOURCE: source/paper.txt#lem-6.8-proof@L3436-L3439
CONTRACT_ID: S2.lem.6.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N
SOURCE_QUANTIFIERS: exists p_0 = p_0(gamma) > 0; then all z in C, j in N
SOURCE_CONCLUSION: P[E^3_{z,j}] >= p_0
CONSTANT_SCOPE: p_0 depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-3, prop:4.8#invariance-reduction, lem:6.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-3 | source/paper.txt#lem-6.8@L3431-L3434 | the event
EDGE: prop:4.8#invariance-reduction | source/paper.txt#lem-6.8-proof@L3436-L3438 | P[E^3_{z,j}] does not depend on z or j
EDGE: lem:6.1 | source/paper.txt#lem-6.8-proof@L3438-L3439 | Lemma 6.1 with (a,b,c,delta) = (4,5,6,1/100) gives positive probability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lemma 6.1 is applied with (a,b,c,delta) = (4,5,6,1/100) after scaling by eps_j (S4 section 10); the adopted route lem:6.1#route-bump (AUTO-7) is what is used. p_0 is a positive probability; Lemma 6.1 gives positivity only, so p_0 := that probability. S4-02: dD subset B_4 after scaling, so the bump choice is safe.

NODE: prop:4.8#E-in
KIND: definition
TITLE: The sub-event E^in_{z,j} (inner part of the field), conditions a-d
STATEMENT_SOURCE: source/paper.txt#E-in@L3441-L3455
PROOF_SOURCE: -
CONTRACT_ID: S2.prop.4.8#E-in
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N; A > 0
SOURCE_QUANTIFIERS: z; j; A
SOURCE_CONCLUSION: E^in_{z,j} := (a) conditions 4, 5, 8 of E_{z,j} with K = A; (b) sup_{r in [eps_j,6 eps_j]} abs(h_r(z) - h_{eps_j}(z)) <= A; (c) sup_{u in A_{eps_j/3,eps_j/2}(z)} abs(frak h^out_{z,j}(u)) <= A; (d) P[H^in_{z,j} given (h - h_{eps_j}(z)) restricted to A_{eps_j,6 eps_j}(z)] >= 7/8
CONSTANT_SCOPE: A depends only on gamma (Lemma 6.10)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond4, def:E-zj#cond5, def:E-zj#cond8, def:H-zj, def:h-in-out, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond4 | source/paper.txt#E-in@L3444-L3445 | item a
EDGE: def:E-zj#cond5 | source/paper.txt#E-in@L3444-L3445 | item a, with K = A
EDGE: def:E-zj#cond8 | source/paper.txt#E-in@L3444-L3445 | item a
EDGE: def:H-zj | source/paper.txt#E-in@L3452-L3455 | H^in_{z,j} in item d
EDGE: def:h-in-out | source/paper.txt#E-in@L3448-L3450 | frak h^out_{z,j} in item c
EDGE: def:eps-j | source/paper.txt#E-in@L3446-L3447 | radii eps_j, 6 eps_j and the annulus A_{eps_j,6 eps_j}(z)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Establishes (together with E^out, E^3) conditions 4, 5, 8, 9, 10 and part of 1, 2 of E_{z,j}. S2-T3: item c printed with abs(frak h^out_{z,j}(z)) but u is in the annulus; should read frak h^out_{z,j}(u). Item d printed with sigma-algebra A_{eps_j,6 eps_j}(z) while condition 10 uses the annulus A_{eps_j,eps_{j-1}/3}(z) (see lem:6.10#markov-cond).

NODE: eq:6.23
KIND: display
TITLE: (6.23): E^in_{z,j} is determined by (h - h_{eps_{j-1}}(z)) restricted to A_{eps_j,6 eps_j}(z), hence by the field on B_{6 eps_j}(z)
STATEMENT_SOURCE: source/paper.txt#eq-6.23@L3456-L3463
PROOF_SOURCE: source/paper.txt#eq-6.23@L3456-L3463
CONTRACT_ID: S2.eq.6.23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z; j
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E^in_{z,j} in sigma((h - h_{eps_{j-1}}(z)) restricted to A_{eps_j,6 eps_j}(z)) subset sigma((h - h_{eps_{j-1}}(z)) restricted to B_{6 eps_j}(z))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-in, lem:4.6, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-in | source/paper.txt#eq-6.23@L3456-L3458 | the event
EDGE: lem:4.6 | source/paper.txt#eq-6.23@L3456-L3458 | H^in_{z,j} is determined by the field on the annulus modulo constants
EDGE: asm:setting | source/paper.txt#eq-6.23@L3456-L3458 | Weyl scaling and locality of the metric (Axioms II and III)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability / sigma-algebra determination claim (step threshold). SOURCE_GAP: S2-P3: the sigma-algebra written contains the additive offset h_{6 eps_j}(z) - h_{eps_{j-1}}(z), a function of the radial process on [6 eps_j, eps_{j-1}], not independent of E^circ; all conditions of E^in are in fact functions of (h - h_{6 eps_j}(z)) restricted to B_{6 eps_j}(z), so (6.23) must be stated for that sigma-algebra for Lemma 6.7.

NODE: lem:6.9#choose-A
KIND: step
TITLE: H^out_{z,j} and H^in_{z,j} have probability >= 1 - (1-p)^2 for A large (Lemma 6.2, Markov inequality, continuity of circle averages)
STATEMENT_SOURCE: source/paper.txt#lem-6.9-proof@L3482-L3498
PROOF_SOURCE: source/paper.txt#lem-6.9-proof@L3482-L3498
CONTRACT_ID: S2.lem.6.9#choose-A
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p in (0,1); H^out_{z,j}, H^in_{z,j} as in (4.6)
SOURCE_QUANTIFIERS: p; then A = A(p,gamma); all z, j
SOURCE_CONCLUSION: there is A = A(p,gamma) > 0 with P[H^out_{0,1}] >= 1 - (1-p)^2, hence P[H^out_{z,j}] >= 1 - (1-p)^2 for all z in C, j in N, and also with j - 1 in place of j
CONSTANT_SCOPE: A depends only on p, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.2, def:H-zj, def:h-in-out, prop:4.8#invariance-reduction, app:A#circleavg-def
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.2 | source/paper.txt#lem-6.9-proof@L3485-L3488 | a.s. finiteness (Markov inequality) of the internal diameter of an annulus
EDGE: def:H-zj | source/paper.txt#lem-6.9-proof@L3483-L3485 | the events (4.6)
EDGE: def:h-in-out | source/paper.txt#lem-6.9-proof@L3483-L3485 | the fields h^out, h^in
EDGE: prop:4.8#invariance-reduction | source/paper.txt#lem-6.9-proof@L3483-L3485 | P[H^out_{z,j}] does not depend on z or j
EDGE: app:A#circleavg-def | source/paper.txt#lem-6.9-proof@L3486-L3488 | continuity of the circle average process (finite sup over a compact radius range)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G3: D_{h^out}, D_{h^in} are metrics of non-GFF fields (GFF-like minus a random continuous function); defined via Weyl scaling with a random continuous f; Lemma 6.2 is for D_h(.,.;A_{a,1}) of the GFF, so 'by Lemma 6.2' needs this transport (S4-G4: only a.s. finiteness of sup D_h(.,.;A) is used here). The text writes 'H^out_{0,1}' for the base case. Parameter choice A = A(p,gamma) (step threshold).

NODE: lem:6.9#markov-conditional
KIND: step
TITLE: Conditional version: P[ P[H | (h - h_{eps_j}) restricted to A_{eps_j,eps_{j-1}/3}(z)] >= p ] >= p (Markov inequality applied to the conditional probability)
STATEMENT_SOURCE: source/paper.txt#lem-6.9-proof@L3498-L3511
PROOF_SOURCE: source/paper.txt#lem-6.9-proof@L3498-L3511
CONTRACT_ID: S2.lem.6.9#markov-conditional
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H^out_{z,j-1} (resp. H^in_{z,j}); sigma-algebra G = sigma((h - h_{eps_j}(z)) restricted to A_{eps_j,eps_{j-1}/3}(z))
SOURCE_QUANTIFIERS: p
SOURCE_CONCLUSION: E[P[(H^out_{z,j-1})^c | G]] <= (1-p)^2, hence P[P[(H^out_{z,j-1})^c | G] >= 1 - p] <= 1 - p, equivalently P[P[H^out_{z,j-1} | G] >= p] >= p; the same for H^in_{z,j}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.9#choose-A
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.9#choose-A | source/paper.txt#lem-6.9-proof@L3498-L3507 | P[(H^out_{z,j-1})^c] <= (1-p)^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Markov-inequality step on a conditional probability (step threshold: moment / Chebyshev-type step). The text writes 'the statement for H^in is proven similarly'.

NODE: lem:6.9
KIND: lemma
TITLE: Lemma 6.9: for each p in (0,1) there is A = A(p,gamma) with high probability for H^out, H^in and their conditional versions
STATEMENT_SOURCE: source/paper.txt#lem-6.9@L3467-L3476
PROOF_SOURCE: source/paper.txt#lem-6.9-proof@L3482-L3511
CONTRACT_ID: S2.lem.6.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p in (0,1); z in C; j in N
SOURCE_QUANTIFIERS: p; exists A = A(p,gamma) > 0; then all z, j
SOURCE_CONCLUSION: P[H^out_{z,j}] >= p, P[H^in_{z,j}] >= p, P[P[H^out_{z,j-1} | (h - h_{eps_j}) restricted to A_{eps_j,eps_{j-1}/3}(z)] >= p] >= p, and P[P[H^in_{z,j} | (h - h_{eps_j}) restricted to A_{eps_j,eps_{j-1}/3}(z)] >= p] >= p (6.24)
CONSTANT_SCOPE: A depends only on p, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.9#choose-A, lem:6.9#markov-conditional
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.9#choose-A | source/paper.txt#lem-6.9-proof@L3482-L3498 | first two inequalities
EDGE: lem:6.9#markov-conditional | source/paper.txt#lem-6.9-proof@L3498-L3511 | conditional versions
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covers the display (6.24). The conditional probabilities are given a fixed explicit version only as a design decision (S2-Q1, S2-G1(b)).

NODE: lem:6.10#abc
KIND: step
TITLE: Conditions a, b, c of E^in hold with probability >= 1 - p_0/200 for A large
STATEMENT_SOURCE: source/paper.txt#lem-6.10-proof@L3518-L3530
PROOF_SOURCE: source/paper.txt#lem-6.10-proof@L3518-L3530
CONTRACT_ID: S2.lem.6.10#abc
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: conditions 4, 5, 8 (with K = A), b, c of E^in each require an a.s. finite (resp. positive) random variable bounded above by A (resp. below by A^{-1})
SOURCE_QUANTIFIERS: A
SOURCE_CONCLUSION: if A is large depending only on gamma, P[conditions a, b, c of E^in_{z,j}] >= 1 - p_0/200
CONSTANT_SCOPE: A depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#invariance-reduction, prop:4.8#E-in, lem:6.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#invariance-reduction | source/paper.txt#lem-6.10-proof@L3518-L3522 | each condition has probability independent of z, j
EDGE: prop:4.8#E-in | source/paper.txt#lem-6.10-proof@L3522-L3526 | conditions a, b, c
EDGE: lem:6.8 | source/paper.txt#lem-6.10-proof@L3524-L3527 | p_0 = p_0(gamma) from Lemma 6.8
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice / tightness: each of conditions 4 (lower bound D_h(dB_{2eps},dB_{3eps}) >= A^{-1} eps^{xi Q} e^{xi h_eps}), 5 (abs((h, phi)_nabla) <= A), 8 (sup of the harmonic part on B_{eps/2} <= A), b, c bounds an a.s. finite/positive random variable; union bound over the finitely many conditions. Source: 'consequently, if A is chosen sufficiently large ...'.

NODE: lem:6.10#markov-cond
KIND: step
TITLE: Markov property: P[H^in_{z,j} | (h - h_{eps_j}) on A_{eps_j,6 eps_j}] = P[H^in_{z,j} | (h - h_{eps_j}) on A_{eps_j,eps_{j-1}/3}]
STATEMENT_SOURCE: source/paper.txt#lem-6.10-proof@L3530-L3538
PROOF_SOURCE: source/paper.txt#lem-6.10-proof@L3530-L3538
CONTRACT_ID: S2.lem.6.10#markov-cond
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: H^in_{z,j} determined by (h - h_{eps_j}(z)) restricted to A_{eps_j/3,eps_j}(z) (Lemma 4.6)
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: P[H^in_{z,j} | (h - h_{eps_j}(z)) restricted to A_{eps_j,6 eps_j}(z)] = P[H^in_{z,j} | (h - h_{eps_j}(z)) restricted to A_{eps_j,eps_{j-1}/3}(z)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.6, lem:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.6 | source/paper.txt#lem-6.10-proof@L3530-L3534 | H^in_{z,j} is determined by the field on A_{eps_j/3,eps_j}(z)
EDGE: lem:A.1 | source/paper.txt#lem-6.10-proof@L3534-L3538 | Markov property of the field: the conditional law depends only on the boundary data
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G12, S2-G2: converting 'given circle data' into 'given the annulus field' needs the conditional independence of Lemma 4.5 (a circle-trace sigma-algebra and one-sided determination, S2-G2). Lemma A.1 applies with V a disk disjoint from the unit circle.

NODE: lem:6.10
KIND: lemma
TITLE: Lemma 6.10: P[E^in_{z,j}] >= 1 - p_0/100
STATEMENT_SOURCE: source/paper.txt#lem-6.10@L3513-L3516
PROOF_SOURCE: source/paper.txt#lem-6.10-proof@L3518-L3540
CONTRACT_ID: S2.lem.6.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A sufficiently large depending only on gamma; z in C; j in N
SOURCE_QUANTIFIERS: A large; all z, j
SOURCE_CONCLUSION: P[E^in_{z,j}] >= 1 - p_0/100
CONSTANT_SCOPE: A depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-in, lem:6.10#abc, lem:6.10#markov-cond, lem:6.9
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-in | source/paper.txt#lem-6.10@L3513-L3516 | the event
EDGE: lem:6.10#abc | source/paper.txt#lem-6.10-proof@L3518-L3532 | conditions a, b, c
EDGE: lem:6.10#markov-cond | source/paper.txt#lem-6.10-proof@L3532-L3538 | reduction of condition d to the conditional probability of Lemma 6.9
EDGE: lem:6.9 | source/paper.txt#lem-6.10-proof@L3538-L3540 | condition d has probability >= 1 - p_0/200 after possibly increasing A (conditional version of Lemma 6.9)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The conditional version of Lemma 6.9 is used with p = 7/8 (threshold 7/8 in item d); the probability bound 1 - p_0/200 needs p large enough in P[P[.] >= p] >= p, i.e. p >= 1 - p_0/200 and then threshold 7/8 follows as p >= 7/8. Hypothesis order: p_0 (Lemma 6.8) before A.

NODE: prop:4.8#E-out
KIND: definition
TITLE: The sub-event E^out_{z,j} (outer part of the field), conditions a-e
STATEMENT_SOURCE: source/paper.txt#E-out@L3541-L3560
PROOF_SOURCE: -
CONTRACT_ID: S2.prop.4.8#E-out
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N; A > 0; L > 0
SOURCE_QUANTIFIERS: z; j; A; L
SOURCE_CONCLUSION: E^out_{z,j} := (a) condition 7 of E_{z,j} occurs; (b) abs(h_{eps_{j-1}/3}(z) - h_{eps_{j-1}}(z)) <= A; (c) sup_{u in A_{eps_{j-1}/2,eps_{j-1}}(z)} abs(frak h^in_{z,j-1}(u)) <= A; (d) P[H^out_{z,j-1} | (h - h_{eps_{j-1}}) restricted to dB_{eps_{j-1}/3}(z)] >= 7/8; (e) H^out_{z,j-1} and H^in_{z,j-1} occur
CONSTANT_SCOPE: A depends only on gamma; L depends only on A
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj#cond7, def:H-zj, def:h-in-out, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj#cond7 | source/paper.txt#E-out@L3545-L3545 | item a is condition 7
EDGE: def:H-zj | source/paper.txt#E-out@L3552-L3558 | items d, e: H^out_{z,j-1}, H^in_{z,j-1}
EDGE: def:h-in-out | source/paper.txt#E-out@L3549-L3550 | frak h^in_{z,j-1} in item c
EDGE: def:eps-j | source/paper.txt#E-out@L3547-L3554 | radii eps_{j-1}/3, eps_{j-1}/2, eps_{j-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Establishes conditions 7, 9, 10 and part of 1 of E_{z,j}, and the extra events H^out_{z,j-1} and H^in_{z,j-1} of Prop 4.8. S2-T3: item c is printed with abs(frak h^in_{z,j-1}(z)) (should be (u)). S2-T7: the printed target 'H^in_{z,j}(A)' at L3707 should be H^in_{z,j-1}(A). S2-P1: item a must use the family F(A') with A' = A'(A~,alpha,gamma), and L := L(A') (see prop:4.8#incl-cond7).

NODE: eq:6.25
KIND: display
TITLE: (6.25): E^out_{z,j} is determined by (h - h_{eps_{j-1}}(z)) restricted to A_{eps_{j-1}/3,eps_{j-1}}(z)
STATEMENT_SOURCE: source/paper.txt#eq-6.25@L3560-L3566
PROOF_SOURCE: source/paper.txt#eq-6.25@L3560-L3566
CONTRACT_ID: S2.eq.6.25
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z; j
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E^out_{z,j} in sigma((h - h_{eps_{j-1}}(z)) restricted to A_{eps_{j-1}/3,eps_{j-1}}(z))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-out, lem:4.4, lem:4.6, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-out | source/paper.txt#eq-6.25@L3560-L3562 | the event
EDGE: lem:4.4 | source/paper.txt#eq-6.25@L3560-L3562 | condition a (condition 7) is determined by the boundary trace: Lemma 4.4
EDGE: lem:4.6 | source/paper.txt#eq-6.25@L3560-L3562 | condition e: H^out, H^in are determined by the field on the annulus
EDGE: asm:setting | source/paper.txt#eq-6.25@L3560-L3562 | Weyl scaling and locality (Axioms II and III)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability / sigma-algebra determination claim (step threshold). Part of the sigma-algebra statement of Lemma 6.7's application: sigma(h~ restricted to C minus B_{1/3}) contains h_{1/3}(0) = h_{eps_{j-1}/3}(z) - h_{eps_{j-1}}(z) used in item b (S2-P3: fine).

NODE: lem:6.11#cond-a
KIND: step
TITLE: Condition 7 of E_{z,j} (item a of E^out) has probability >= 1 - p_0/500: Lemma 6.4 with r = 1/2, s = s_0 = 1/3, L chosen after A
STATEMENT_SOURCE: source/paper.txt#lem-6.11-proof@L3576-L3583
PROOF_SOURCE: source/paper.txt#lem-6.11-proof@L3576-L3583
CONTRACT_ID: S2.lem.6.11#cond-a
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A given; L chosen sufficiently large depending only on A; the field h(eps_{j-1} . + z) - h_{eps_{j-1}}(z) =_d h
SOURCE_QUANTIFIERS: A; then L = L(A)
SOURCE_CONCLUSION: P[condition 7 of E_{z,j}] >= 1 - p_0/500
CONSTANT_SCOPE: L depends only on A
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.4, def:E-zj#cond7, prop:4.8#invariance-reduction, app:A#invariance
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.4 | source/paper.txt#lem-6.11-proof@L3577-L3580 | Lemma 6.4 with r = 1/2, s = s_0 = 1/3 and p = 1 - p_0/500
EDGE: def:E-zj#cond7 | source/paper.txt#lem-6.11-proof@L3579-L3581 | the event whose probability is bounded
EDGE: prop:4.8#invariance-reduction | source/paper.txt#lem-6.11-proof@L3576-L3578 | P[E^out_{z,j}] does not depend on z or j
EDGE: app:A#invariance | source/paper.txt#lem-6.11-proof@L3577-L3578 | field rescaled to h
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter order p_0 -> A -> L (S2-G11). SOURCE_GAP: S2-P1: condition 7 is not monotone in A (the family F(A) grows with A): the proof must run with the family F(A') where A' = A'(A~,alpha,gamma) is the constant of the final inclusion, with L := L(A',p) from Lemma 6.4 (A' does not depend on L, no circularity); conditions 8 (scale j-1) and 7 (scale j) must use the same A' (Lemma 4.11).

NODE: lem:6.11#cond-bcde
KIND: step
TITLE: Conditions b, c have probability >= 1 - p_0/500 for A large; conditions d, e by the Markov property and Lemma 6.9 after increasing A
STATEMENT_SOURCE: source/paper.txt#lem-6.11-proof@L3583-L3589
PROOF_SOURCE: source/paper.txt#lem-6.11-proof@L3583-L3589
CONTRACT_ID: S2.lem.6.11#cond-bcde
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A large depending only on p_0 (hence gamma)
SOURCE_QUANTIFIERS: A
SOURCE_CONCLUSION: P[b] >= 1 - p_0/500, P[c] >= 1 - p_0/500, P[d] >= 1 - p_0/500, P[e] >= 1 - p_0/500
CONSTANT_SCOPE: A depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-out, lem:6.9, lem:A.1, lem:6.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.9 | source/paper.txt#lem-6.11-proof@L3585-L3589 | H^out_{z,j-1} and H^in_{z,j-1} with high probability; conditional version
EDGE: lem:A.1 | source/paper.txt#lem-6.11-proof@L3585-L3587 | Markov property of the GFF 'applied as in the proof of Lemma 6.10'
EDGE: lem:6.8 | source/paper.txt#lem-6.11-proof@L3583-L3585 | p_0 = p_0(gamma)
EDGE: prop:4.8#E-out | source/paper.txt#lem-6.11-proof@L3583-L3589 | the items b, c, d, e whose probabilities are bounded
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'Trivially': b, c bound a.s. finite random variables (as in Lemma 6.10).

NODE: lem:6.11
KIND: lemma
TITLE: Lemma 6.11: P[E^out_{z,j}] >= 1 - p_0/100
STATEMENT_SOURCE: source/paper.txt#lem-6.11@L3567-L3575
PROOF_SOURCE: source/paper.txt#lem-6.11-proof@L3576-L3589
CONTRACT_ID: S2.lem.6.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A sufficiently large depending only on gamma, then L sufficiently large depending only on A; z in C; j in N
SOURCE_QUANTIFIERS: A; then L = L(A); all z, j
SOURCE_CONCLUSION: P[E^out_{z,j}] >= 1 - p_0/100
CONSTANT_SCOPE: A depends only on gamma; L depends only on A
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-out, lem:6.11#cond-a, lem:6.11#cond-bcde, prop:4.8#invariance-reduction
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-out | source/paper.txt#lem-6.11@L3567-L3575 | the event
EDGE: lem:6.11#cond-a | source/paper.txt#lem-6.11-proof@L3576-L3583 | condition a
EDGE: lem:6.11#cond-bcde | source/paper.txt#lem-6.11-proof@L3583-L3589 | conditions b-e
EDGE: prop:4.8#invariance-reduction | source/paper.txt#lem-6.11-proof@L3576-L3577 | independence of z, j
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union bound over the five items, each failing with probability <= p_0/500. S2-P1: see lem:6.11#cond-a for the A -> A' -> L order.

NODE: eq:6.26
KIND: display
TITLE: (6.26)-(6.27): deterministic cover of A_{eps_j,eps_{j-1}/3}(z) by M_j annuli of aspect ratio e, enumerated from outside to inside
STATEMENT_SOURCE: source/paper.txt#eq-6.26@L3591-L3611
PROOF_SOURCE: source/paper.txt#eq-6.26@L3591-L3611
CONTRACT_ID: S2.eq.6.26
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N; M_j := floor(log(eps_{j-1}/(3 eps_j))) + 1
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: there are annuli A^m_{z,j}, m in [1,M_j] centred at z, each of aspect ratio e, with A_{eps_j,eps_{j-1}/3}(z) = union of A^m_{z,j} (6.26) (a small overlap), enumerated from outside to inside so that the radius of the outer boundary of A^m_{z,j} is comparable to e^{-m} eps_{j-1} with universal implicit constants (6.27)
CONSTANT_SCOPE: universal implicit constants
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#eq-6.26@L3591-L3595 | M_j and the radii eps_j, eps_{j-1}/3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covering construction (step threshold). S2-G9: the cover by annuli of log-length 1 with strict overlap needs log(j/3) >= 1 (j >= 9, covered by AUTO-3); 'radius of outer boundary comparable to e^{-m} eps_{j-1}' holds for evenly spaced centres with ratio <= e^2. Covers displays (6.26), (6.27).

NODE: prop:4.8#E-dagger
KIND: definition
TITLE: The sub-event E^dagger_{z,j}: internal diameters of the annuli A^m_{z,j} w.r.t. D_{h - h_{abs(.-z)}(z)}
STATEMENT_SOURCE: source/paper.txt#E-dagger@L3612-L3626
PROOF_SOURCE: -
CONTRACT_ID: S2.prop.4.8#E-dagger
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N; zeta in (0, xi(Q - alpha)); A > 0
SOURCE_QUANTIFIERS: z; j; zeta; A
SOURCE_CONCLUSION: E^dagger_{z,j} := {sup_{u,v in A^m_{z,j}} D_{h - h_{abs(. - z)}(z)}(u,v; A^m_{z,j}) <= A e^{-(xi Q - zeta) m} eps_{j-1}^{xi Q} for all m in [1,M_j]} (6.28)
CONSTANT_SCOPE: A depends only on gamma and zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.26, prop:4.8#zeta-choice, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.26 | source/paper.txt#E-dagger@L3612-L3626 | the annuli A^m_{z,j} and the index range
EDGE: prop:4.8#zeta-choice | source/paper.txt#E-dagger@L3612-L3614 | zeta in (0, xi(Q - alpha))
EDGE: asm:setting | source/paper.txt#E-dagger@L3620-L3626 | metric of the field h - h_{abs(.-z)}(z) defined through Weyl scaling
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Establishes (via eq:6.36, eq:6.37) condition 6 of E_{z,j}, in its AUTO-4 weakened form. SOURCE_GAP: S4-G4: D_{h - h_{abs(.-z)}(z)} on the open annulus A^m_{z,j} is defined by Weyl scaling with the random continuous f = -h_{abs(.-z)}(z).

NODE: eq:6.29
KIND: display
TITLE: (6.29): E^dagger_{z,j} is determined by h - h_{abs(.-z)}(z)
STATEMENT_SOURCE: source/paper.txt#eq-6.29@L3627-L3627
PROOF_SOURCE: source/paper.txt#eq-6.29@L3627-L3627
CONTRACT_ID: S2.eq.6.29
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z; j
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E^dagger_{z,j} in sigma(h - h_{abs(. - z)}(z))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-dagger, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-dagger | source/paper.txt#eq-6.29@L3612-L3627 | the event
EDGE: asm:setting | source/paper.txt#eq-6.29@L3627-L3627 | the metric of the lateral field is a function of the lateral field (Weyl scaling, locality)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability / sigma-algebra determination claim (step threshold). The source states (6.29) without a justification line; it depends on the definition of D_{h - h_{abs(.-z)}(z)} through Weyl scaling (S4-G4, S2-G3).

NODE: eq:6.30
KIND: display
TITLE: (6.30): P[sup D_{h - h_{abs(.-z)}(z)}(u,v;A^m_{z,j}) > A e^{-(xi Q - zeta) m} eps_{j-1}^{xi Q}] <= c_0 A^{-c_1} e^{-c_1 zeta m}
STATEMENT_SOURCE: source/paper.txt#eq-6.30@L3634-L3641
PROOF_SOURCE: source/paper.txt#eq-6.30@L3634-L3641
CONTRACT_ID: S2.eq.6.30
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in N; z in C; j in N; zeta in (0, xi(Q - alpha))
SOURCE_QUANTIFIERS: z; j; m
SOURCE_CONCLUSION: there are c_0, c_1 > 0 depending only on gamma such that P[sup_{u,v in A^m_{z,j}} D_{h - h_{abs(.-z)}(z)}(u,v;A^m_{z,j}) > A e^{-(xi Q - zeta) m} eps_{j-1}^{xi Q}] <= c_0 A^{-c_1} e^{-c_1 zeta m}
CONSTANT_SCOPE: c_0, c_1 depend only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.3, eq:6.26
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.3 | source/paper.txt#eq-6.30@L3634-L3636 | moment bound (6.7) for each annulus (aspect ratio e, outer radius comparable to e^{-m} eps_{j-1})
EDGE: eq:6.26 | source/paper.txt#eq-6.30@L3634-L3636 | (6.27): radius of the outer boundary comparable to e^{-m} eps_{j-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Chebyshev inequality applied to the eta-th moment from Lemma 6.3 with r comparable to e^{-m} eps_{j-1} and a = 1/e (moment step; step threshold). The source does not write out the exponent algebra: P[X > A e^{-(xi Q-zeta)m} eps^{xi Q}] <= E[X^eta] ... = O(A^{-eta} e^{...zeta eta m}); c_1 = eta.

NODE: eq:6.31
KIND: display
TITLE: (6.31): P[(E^dagger_{z,j})^c] <= c_0 A^{-c_1} sum_{m=1}^{M_j} e^{-c_1 zeta m}
STATEMENT_SOURCE: source/paper.txt#eq-6.31@L3645-L3656
PROOF_SOURCE: source/paper.txt#eq-6.31@L3645-L3656
CONTRACT_ID: S2.eq.6.31
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as eq:6.30
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: P[(E^dagger_{z,j})^c] <= c_0 A^{-c_1} sum_{m=1}^{M_j} e^{-c_1 zeta m}, smaller than p_0/100 for A large depending only on gamma and zeta
CONSTANT_SCOPE: A depends only on gamma and zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.30
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.30 | source/paper.txt#eq-6.31@L3645-L3651 | union bound over m in [1,M_j]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union-bound closure over the annuli (step threshold). The sum over m converges uniformly in j.

NODE: lem:6.12
KIND: lemma
TITLE: Lemma 6.12: P[E^dagger_{z,j}] >= 1 - p_0/100
STATEMENT_SOURCE: source/paper.txt#lem-6.12@L3628-L3633
PROOF_SOURCE: source/paper.txt#lem-6.12-proof@L3634-L3656
CONTRACT_ID: S2.lem.6.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A sufficiently large depending only on gamma and zeta; z in C; j in N
SOURCE_QUANTIFIERS: A; all z, j
SOURCE_CONCLUSION: P[E^dagger_{z,j}] >= 1 - p_0/100
CONSTANT_SCOPE: A depends only on gamma and zeta
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-dagger, eq:6.30, eq:6.31, lem:6.8
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-dagger | source/paper.txt#lem-6.12@L3628-L3633 | the event
EDGE: eq:6.30 | source/paper.txt#lem-6.12-proof@L3634-L3641 | per-annulus tail bound (Lemma 6.3 + Chebyshev + (6.27))
EDGE: eq:6.31 | source/paper.txt#lem-6.12-proof@L3641-L3656 | union bound over m
EDGE: lem:6.8 | source/paper.txt#lem-6.12-proof@L3653-L3656 | p_0 = p_0(gamma)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The statement label of Lemma 6.12 is split over L3628-L3629 by pdftotext.

NODE: prop:4.8#E-circ
KIND: definition
TITLE: The sub-event E^circ_{z,j}: circle-average corridor on [6 eps_j, eps_{j-1}/3]
STATEMENT_SOURCE: source/paper.txt#E-circ@L3657-L3664
PROOF_SOURCE: -
CONTRACT_ID: S2.prop.4.8#E-circ
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N; A > 0
SOURCE_QUANTIFIERS: z; j; A
SOURCE_CONCLUSION: E^circ_{z,j} := {abs(h_r(z) - h_{eps_{j-1}/3}(z) - alpha log(eps_{j-1}/r)) <= A (log(eps_{j-1}/eps_j))^{3/4} for all r in [6 eps_j, eps_{j-1}/3]} (6.32)
CONSTANT_SCOPE: A depends only on alpha, gamma (Lemma 6.13)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:eps-j, app:A#circleavg-def
ROUTES: -
ROUTE_FOR: -
EDGE: def:eps-j | source/paper.txt#E-circ@L3657-L3664 | scales eps_j, eps_{j-1}
EDGE: app:A#circleavg-def | source/paper.txt#E-circ@L3657-L3661 | h_r(z) for r in [6 eps_j, eps_{j-1}/3] is the continuous version of the circle average
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Establishes (with E^in b and E^out b) conditions 1 and 2 of E_{z,j}. The centre is h_{eps_{j-1}/3} with the factor log(eps_{j-1}/r) not log((eps_{j-1}/3)/r): the offset alpha log 3 is absorbed in A log(eps_{j-1}/eps_j)^{3/4} since T_j >= log 19 (S2-F1; S2-T8).

NODE: eq:6.33
KIND: display
TITLE: (6.33): E^circ_{z,j} is determined by {h_r(z) - h_{eps_{j-1}/3}(z)}_{r in [6 eps_j, eps_{j-1}/3]}
STATEMENT_SOURCE: source/paper.txt#eq-6.33@L3665-L3667
PROOF_SOURCE: source/paper.txt#eq-6.33@L3665-L3667
CONTRACT_ID: S2.eq.6.33
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z; j
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E^circ_{z,j} in sigma({h_r(z) - h_{eps_{j-1}/3}(z)}_{r in [6 eps_j, eps_{j-1}/3]})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-circ, app:A#circleavg-def
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-circ | source/paper.txt#eq-6.33@L3665-L3667 | the event
EDGE: app:A#circleavg-def | source/paper.txt#eq-6.33@L3665-L3667 | continuous version of the circle-average process (so the sup over r is a countable sup)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability / sigma-algebra determination claim (step threshold). Path-level determination via the continuous circle-average version (S2-G6).

NODE: lem:6.13#gaussian-window
KIND: step
TITLE: Gaussian window: with probability >= (eps_j/eps_{j-1})^{alpha^2/2+o_j(1)}, abs(h_{6 eps_j}(z) - h_{eps_{j-1}/3}(z) - alpha log(eps_j/eps_{j-1})) <= 1
STATEMENT_SOURCE: source/paper.txt#lem-6.13-proof@L3675-L3680
PROOF_SOURCE: source/paper.txt#lem-6.13-proof@L3675-L3680
CONTRACT_ID: S2.lem.6.13#gaussian-window
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t -> h_{(eps_{j-1}/3) e^{-t}}(z) - h_{eps_{j-1}/3}(z) a standard linear Brownian motion; t_f := log((eps_{j-1}/3)/(6 eps_j))
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: P[abs(h_{6 eps_j}(z) - h_{eps_{j-1}/3}(z) - alpha log(eps_j/eps_{j-1})) <= 1] >= (eps_j/eps_{j-1})^{alpha^2/2 + o_j(1)}, rate uniform over z
CONSTANT_SCOPE: rate of o_j(1) depends only on alpha, gamma; uniform in z
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: app:A#circleavg-bm, ext:ds11-circleavg, ext:standard-gaussian-tail, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.13-proof@L3675-L3678 | standard Brownian motion in log-radius
EDGE: ext:ds11-circleavg | source/paper.txt#lem-6.13-proof@L3675-L3677 | [DS11, Section 3.1]
EDGE: ext:standard-gaussian-tail | source/paper.txt#lem-6.13-proof@L3678-L3680 | explicit Gaussian density estimate
EDGE: def:eps-j | source/paper.txt#lem-6.13-proof@L3678-L3680 | eps_{j-1}/eps_j = j+18 (AUTO-3); the o_j(1) is as j -> infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G10(a), S2-T8: 'the explicit formula for the Gaussian density shows' needs the Gaussian window estimate P[abs(N(0,t_f) - (alpha t_f + delta)) <= 1] >= e^{-alpha^2 t_f/2 - alpha delta - O(1)}/sqrt(t_f) with the correct target (the printed target has the wrong sign: the increment is about alpha log((eps_{j-1}/eps_j)) - alpha log 18, t_f = log((eps_{j-1}/3)/(6 eps_j))).

NODE: lem:6.13#bridge
KIND: step
TITLE: Brownian bridge excursion bound: conditional probability of E^circ given the endpoint is bounded below by a deterministic constant (A large)
STATEMENT_SOURCE: source/paper.txt#lem-6.13-proof@L3680-L3684
PROOF_SOURCE: source/paper.txt#lem-6.13-proof@L3680-L3684
CONTRACT_ID: S2.lem.6.13#bridge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: conditionally on h_{6 eps_j}(z) - h_{eps_{j-1}/3}(z) in the window, t -> h_{(eps_{j-1}/3)e^{-t}}(z) - h_{eps_{j-1}/3}(z) is a Brownian bridge
SOURCE_QUANTIFIERS: z; j; A large depending only on alpha, gamma
SOURCE_CONCLUSION: the conditional probability of E^circ_{z,j} is bounded below by a deterministic constant c(alpha,gamma) > 0 for A large
CONSTANT_SCOPE: constant depends only on alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.13#gaussian-window, app:A#circleavg-bm, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.13#gaussian-window | source/paper.txt#lem-6.13-proof@L3680-L3682 | conditioning on the endpoint event
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.13-proof@L3680-L3684 | Markov property / Brownian bridge decomposition
EDGE: def:eps-j | source/paper.txt#lem-6.13-proof@L3681-L3684 | T_j = log(eps_{j-1}/eps_j) >= log 19: A T_j^{3/4} dominates the bridge fluctuation and the offset abs(alpha) log 3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-G10(b),(c): 'it is easily seen' is a bridge excursion bound with t_f = log(j/18)-type duration and A T_j^{3/4} >= sqrt(t_f); also the initial offset abs(alpha) log 3 <= A T_j^{3/4}; explicit but needs the reflection principle for BM with drift (no ready lemma in the base, survey G6).

NODE: lem:6.13
KIND: lemma
TITLE: Lemma 6.13: P[E^circ_{z,j}] >= (eps_j/eps_{j-1})^{alpha^2/2 + o_j(1)}
STATEMENT_SOURCE: source/paper.txt#lem-6.13@L3668-L3673
PROOF_SOURCE: source/paper.txt#lem-6.13-proof@L3675-L3684
CONTRACT_ID: S2.lem.6.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A sufficiently large depending only on alpha, gamma; z in C; j in N
SOURCE_QUANTIFIERS: A; all z; j -> infinity for the o_j(1)
SOURCE_CONCLUSION: P[E^circ_{z,j}] >= (eps_j/eps_{j-1})^{alpha^2/2 + o_j(1)}, with the rate of o_j(1) uniform over z in C
CONSTANT_SCOPE: A depends only on alpha, gamma; the rate of o_j(1) depends only on alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-circ, lem:6.13#gaussian-window, lem:6.13#bridge, app:A#circleavg-bm
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-circ | source/paper.txt#lem-6.13@L3668-L3673 | the event
EDGE: lem:6.13#gaussian-window | source/paper.txt#lem-6.13-proof@L3675-L3680 | probability of the window for the endpoint
EDGE: lem:6.13#bridge | source/paper.txt#lem-6.13-proof@L3680-L3684 | conditional probability of the corridor given the window
EDGE: app:A#circleavg-bm | source/paper.txt#lem-6.13-proof@L3675-L3677 | standard Brownian motion in log-radius
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit o_j(1) is as j -> infinity (limit step inside the Gaussian window). The standing hypothesis abs(alpha) < 2 < Q is needed (S2-P5).

NODE: prop:4.8#reduce-K
KIND: step
TITLE: Reduction to K = A: P[E_{z,1}] is increasing in K, E_{z,j} (j >= 2) does not depend on K
STATEMENT_SOURCE: source/paper.txt#reduce-K@L3381-L3384
PROOF_SOURCE: source/paper.txt#reduce-K@L3686-L3688
CONTRACT_ID: S2.prop.4.8#reduce-K
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: K >= A; E_{z,1}(A,K,L) with K entering only conditions 2, 5, 6 at j = 1
SOURCE_QUANTIFIERS: K
SOURCE_CONCLUSION: it suffices to prove Prop 4.8 with K = A; for j >= 2, E_{z,j} does not depend on K
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-zj
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-zj | source/paper.txt#reduce-K@L3381-L3384 | K appears only in the j = 1 versions of conditions 2, 5, 6 and increases the probability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotonicity claim used in a reduction (step threshold). Stated twice: L3381-L3384 and L3686-L3688. S2-P9: K only at j = 1.

NODE: eq:6.34
KIND: display
TITLE: (6.34): P[E^3 intersect E^in intersect E^out intersect E^dagger] >= p_0/2
STATEMENT_SOURCE: source/paper.txt#eq-6.34@L3688-L3695
PROOF_SOURCE: source/paper.txt#eq-6.34@L3688-L3695
CONTRACT_ID: S2.eq.6.34
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in C; j in N
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: P[E^3_{z,j} intersect E^in_{z,j} intersect E^out_{z,j} intersect E^dagger_{z,j}] >= p_0/2
CONSTANT_SCOPE: p_0 depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.8, lem:6.10, lem:6.11, lem:6.12
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.8 | source/paper.txt#eq-6.34@L3688-L3690 | P[E^3] >= p_0
EDGE: lem:6.10 | source/paper.txt#eq-6.34@L3688-L3690 | P[E^in] >= 1 - p_0/100
EDGE: lem:6.11 | source/paper.txt#eq-6.34@L3688-L3690 | P[E^out] >= 1 - p_0/100
EDGE: lem:6.12 | source/paper.txt#eq-6.34@L3688-L3690 | P[E^dagger] >= 1 - p_0/100
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Union bound: P[intersection] >= p_0 - 3 p_0/100 >= p_0/2 (S2-G11: no independence needed).

NODE: prop:4.8#independence
KIND: step
TITLE: Independence of E^circ_{z,j} from E^3 intersect E^in intersect E^out intersect E^dagger
STATEMENT_SOURCE: source/paper.txt#indep@L3696-L3700
PROOF_SOURCE: source/paper.txt#indep@L3696-L3700
CONTRACT_ID: S2.prop.4.8#independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: measurability (6.23), (6.25), (6.29), (6.33), (6.22); Lemma 6.7 for h~ = h(eps_{j-1} . + z) - h_{eps_{j-1}}(z)
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E^3_{z,j} intersect E^in_{z,j} intersect E^out_{z,j} intersect E^dagger_{z,j} is independent of E^circ_{z,j}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#apply-6.7, eq:6.22, eq:6.23, eq:6.25, eq:6.29, eq:6.33
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#apply-6.7 | source/paper.txt#indep@L3696-L3699 | the four-part decomposition of h~ and Lemma 6.7
EDGE: eq:6.22 | source/paper.txt#indep@L3696-L3697 | E^3 determined by the inner field
EDGE: eq:6.23 | source/paper.txt#indep@L3696-L3697 | E^in determined by the inner field
EDGE: eq:6.25 | source/paper.txt#indep@L3696-L3697 | E^out determined by the outer field
EDGE: eq:6.29 | source/paper.txt#indep@L3696-L3697 | E^dagger determined by the lateral part
EDGE: eq:6.33 | source/paper.txt#indep@L3696-L3698 | E^circ determined by the middle radial increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Independence claim (step threshold). S2-P3: the inner events must be measurable w.r.t. the field relative to h_{6 eps_j}(z), see eq:6.23 and prop:4.8#apply-6.7.

NODE: prop:4.8#param-order
KIND: step
TITLE: Parameter choice for Prop 4.8: A, L depending only on alpha, gamma, chosen in the order p_0 -> A -> L(A)
STATEMENT_SOURCE: source/paper.txt#param-order@L3700-L3705
PROOF_SOURCE: source/paper.txt#param-order@L3700-L3705
CONTRACT_ID: S2.prop.4.8#param-order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha, gamma fixed; zeta from prop:4.8#zeta-choice
SOURCE_QUANTIFIERS: p_0 = p_0(gamma) (Lemma 6.8); then A (large for Lemmas 6.9, 6.10, 6.12, 6.13), as printed; then A~ (condition 2) and A' = A'(A~,alpha,gamma) >= A (S2-P1 repair); then L := L(A') (Lemma 6.11 run with the family F(A'))
SOURCE_CONCLUSION: there are A, L depending only on alpha, gamma such that Lemmas 6.8-6.13 hold simultaneously, with item a of E^out (condition 7) taken for the family F(A') and L = L(A') (printed: L = L(A) chosen after A)
CONSTANT_SCOPE: A, L depend only on alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:6.8, lem:6.9, lem:6.10, lem:6.11, lem:6.12, lem:6.13
ROUTES: -
ROUTE_FOR: -
EDGE: lem:6.8 | source/paper.txt#param-order@L3700-L3703 | p_0 = p_0(gamma) first
EDGE: lem:6.9 | source/paper.txt#param-order@L3700-L3703 | A = A(p,gamma)
EDGE: lem:6.10 | source/paper.txt#param-order@L3700-L3703 | A large depending only on gamma
EDGE: lem:6.11 | source/paper.txt#param-order@L3700-L3703 | A, then L = L(A)
EDGE: lem:6.12 | source/paper.txt#param-order@L3700-L3703 | A depending on gamma, zeta
EDGE: lem:6.13 | source/paper.txt#param-order@L3700-L3703 | A depending on alpha, gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice (step threshold). SOURCE_GAP: S2-P1, S2-G11: the source says 'for an appropriate choice of A and L (depending only on alpha, gamma)'; the consistent order is p_0(gamma) -> A (Lemmas 6.9, 6.10, 6.12, 6.13) -> A~ -> A'(A~,alpha,gamma) -> L := L(A') (Lemma 6.11), and conditions 7 (scale j) and 8 (scale j-1) use the same A'. The printed order 'A then L(A)' makes the inclusion into E_{z,j}(A',L) false for condition 7. This node feeds prop:4.8#param-AKL (slice C).

NODE: eq:6.35
KIND: display
TITLE: (6.35): P[E~_{z,j}(A,L)] >= (eps_j/eps_{j-1})^{alpha^2/2 + o_j(1)}, E~_{z,j} := E^3 intersect E^in intersect E^out intersect E^dagger intersect E^circ
STATEMENT_SOURCE: source/paper.txt#eq-6.35@L3700-L3706
PROOF_SOURCE: source/paper.txt#eq-6.35@L3700-L3706
CONTRACT_ID: S2.eq.6.35
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: A, L as in prop:4.8#param-order
SOURCE_QUANTIFIERS: z; j -> infinity
SOURCE_CONCLUSION: P[E~_{z,j}] = P[E^3 intersect E^in intersect E^out intersect E^dagger] P[E^circ] >= (p_0/2) (eps_j/eps_{j-1})^{alpha^2/2 + o_j(1)} = (eps_j/eps_{j-1})^{alpha^2/2 + o_j(1)}
CONSTANT_SCOPE: rate of o_j(1) depends on A, L, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#independence, eq:6.34, lem:6.13, prop:4.8#param-order, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#independence | source/paper.txt#eq-6.35@L3696-L3702 | multiplicativity of the probabilities
EDGE: eq:6.34 | source/paper.txt#eq-6.35@L3700-L3702 | constant-order factor
EDGE: lem:6.13 | source/paper.txt#eq-6.35@L3700-L3702 | P[E^circ] lower bound
EDGE: prop:4.8#param-order | source/paper.txt#eq-6.35@L3700-L3702 | choice of A and L
EDGE: def:eps-j | source/paper.txt#eq-6.35@L3703-L3705 | absorbing the constant p_0/2 into (eps_j/eps_{j-1})^{o_j(1)} uses eps_{j-1}/eps_j -> infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The display (6.35) has no equation number in the printed text (the inventory has no label for it). The constant p_0/2 is absorbed in the o_j(1) (since (eps_j/eps_{j-1})^{o_j(1)} dominates any constant as eps_{j-1}/eps_j -> infinity).

NODE: prop:4.8#incl-cond1
KIND: step
TITLE: Condition 1 of E_{z,j} holds with 3A on E~_{z,j}(A,L)
STATEMENT_SOURCE: source/paper.txt#incl@L3709-L3713
PROOF_SOURCE: source/paper.txt#incl@L3709-L3713
CONTRACT_ID: S2.prop.4.8#incl-cond1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E~_{z,j}(A,L) occurs
SOURCE_QUANTIFIERS: on E~
SOURCE_CONCLUSION: abs(h_{eps_j}(z) - h_{eps_{j-1}}(z) - alpha log(eps_{j-1}/eps_j)) <= 3A log(eps_{j-1}/eps_j)^{3/4} (condition 1 with 3A in place of A)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-circ, prop:4.8#E-in, prop:4.8#E-out, def:E-zj#cond1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-circ | source/paper.txt#incl@L3709-L3711 | E^circ controls h_{6 eps_j} - h_{eps_{j-1}/3}
EDGE: prop:4.8#E-in | source/paper.txt#incl@L3711-L3712 | item b controls h_{eps_j} - h_{6 eps_j}
EDGE: prop:4.8#E-out | source/paper.txt#incl@L3711-L3712 | item b controls h_{eps_{j-1}/3} - h_{eps_{j-1}}
EDGE: def:E-zj#cond1 | source/paper.txt#incl@L3711-L3713 | the condition established
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Triangle inequality over the three radial segments. Small arithmetic: the offsets alpha log 6 and alpha log 3 (centre h_{eps_{j-1}/3} with log(eps_{j-1}/r)) are absorbed in A T_j^{3/4} since T_j >= log 19 (S2-F1); '3A' is stated by the source.

NODE: prop:4.8#incl-direct
KIND: step
TITLE: Conditions 3, 4, 5, 8, 9, 10 of E_{z,j} and the events H^out_{z,j-1}, H^in_{z,j-1} hold on E~_{z,j}(A,L)
STATEMENT_SOURCE: source/paper.txt#incl@L3713-L3724
PROOF_SOURCE: source/paper.txt#incl@L3713-L3724
CONTRACT_ID: S2.prop.4.8#incl-direct
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E~_{z,j}(A,L) occurs
SOURCE_QUANTIFIERS: on E~
SOURCE_CONCLUSION: condition 3 by E^3; conditions 4, 5, 8 by item a of E^in; conditions 9, 10 by items c, d of E^in and E^out; H^out_{z,j-1} intersect H^in_{z,j-1} by item e of E^out
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-3, prop:4.8#E-in, prop:4.8#E-out, def:E-zj#cond3, def:E-zj#cond4, def:E-zj#cond5, def:E-zj#cond8, def:E-zj#cond9, def:E-zj#cond10, def:H-zj
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-3 | source/paper.txt#incl@L3713-L3715 | condition 3
EDGE: prop:4.8#E-in | source/paper.txt#incl@L3715-L3721 | conditions 4, 5, 8 (item a); conditions 9, 10 (items c, d)
EDGE: prop:4.8#E-out | source/paper.txt#incl@L3721-L3724 | conditions 9, 10 (items c, d); item e gives H^out_{z,j-1} and H^in_{z,j-1}
EDGE: def:E-zj#cond3 | source/paper.txt#incl@L3713-L3715 | condition established
EDGE: def:E-zj#cond4 | source/paper.txt#incl@L3715-L3717 | condition established
EDGE: def:E-zj#cond5 | source/paper.txt#incl@L3715-L3717 | condition established (K = A)
EDGE: def:E-zj#cond8 | source/paper.txt#incl@L3715-L3717 | condition established
EDGE: def:E-zj#cond9 | source/paper.txt#incl@L3719-L3721 | condition established
EDGE: def:E-zj#cond10 | source/paper.txt#incl@L3719-L3721 | condition established
EDGE: def:H-zj | source/paper.txt#incl@L3721-L3724 | H^out_{z,j-1}, H^in_{z,j-1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T7: the source's target 'H^in_{z,j}(A)' at L3707 is a typo for H^in_{z,j-1}(A) (item e gives H^out_{z,j-1} and H^in_{z,j-1}; also A' >= A). Condition 10: E^in d and E^out d give conditional probabilities >= 7/8 given circle data/annulus data; the union bound to 3/4 and the conversion 'given circle data' to 'given the annulus field' need Lemma 4.5 (S2-G12, S2-G2).

NODE: prop:4.8#incl-cond7
KIND: step
TITLE: Condition 7 of E_{z,j}(A',L) holds on E~_{z,j}(A,L) (item a of E^out), with A -> A' and L = L(A')
STATEMENT_SOURCE: source/paper.txt#incl@L3717-L3719
PROOF_SOURCE: source/paper.txt#incl@L3717-L3719
CONTRACT_ID: S2.prop.4.8#incl-cond7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E~_{z,j}(A,L) occurs; A' = A'(A~,alpha,gamma) >= A
SOURCE_QUANTIFIERS: on E~
SOURCE_CONCLUSION: condition 7 of E_{z,j}(A',L) occurs
CONSTANT_SCOPE: A' depends only on A~, alpha, gamma; L = L(A')
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-out, lem:6.11, def:E-zj#cond7
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-out | source/paper.txt#incl@L3717-L3719 | item a of E^out is condition 7
EDGE: lem:6.11 | source/paper.txt#incl@L3717-L3719 | the probability bound uses L = L(A, ...)
EDGE: def:E-zj#cond7 | source/paper.txt#incl@L3717-L3719 | condition established
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P1: the printed inclusion E~(A,L) subset E(A',L) with A' >= A is false in general for condition 7: the family F(A') strictly contains F(A) and L is not re-chosen. Repair: define item a of E^out with the family F(A'), A' = A'(A~,alpha,gamma), L := L(A',p) from Lemma 6.4 (no circularity: A' does not depend on L); conditions 7 (scale j) and 8 (scale j-1) use the same A' (Lemma 4.11).

NODE: prop:4.8#incl-cond2
KIND: step
TITLE: Condition 2 of E_{z,j} holds on E~_{z,j}(A,L) with a larger constant A~ > A
STATEMENT_SOURCE: source/paper.txt#incl@L3724-L3733
PROOF_SOURCE: source/paper.txt#incl@L3724-L3733
CONTRACT_ID: S2.prop.4.8#incl-cond2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E~_{z,j}(A,L) occurs
SOURCE_QUANTIFIERS: on E~
SOURCE_CONCLUSION: sup_{r in [eps_j, eps_{j-1}/3]} abs(h_r(z) - h_{eps_{j-1}}(z) - alpha log(eps_{j-1}/r)) <= A~ log(eps_{j-1}/eps_j)^{3/4} for an A~ = A~(A,alpha,gamma) > A
CONSTANT_SCOPE: A~ depends only on A, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#E-circ, prop:4.8#E-in, prop:4.8#E-out, def:E-zj#cond2
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#E-circ | source/paper.txt#incl@L3727-L3731 | bounds h_r - h_{eps_{j-1}/3} for r in [6 eps_j, eps_{j-1}/3]
EDGE: prop:4.8#E-in | source/paper.txt#incl@L3729-L3731 | item b bounds h_r - h_{6 eps_j} for r in [eps_j, 6 eps_j]
EDGE: prop:4.8#E-out | source/paper.txt#incl@L3729-L3731 | item b bounds h_{eps_{j-1}/3} - h_{eps_{j-1}}
EDGE: def:E-zj#cond2 | source/paper.txt#incl@L3731-L3733 | condition established
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Combination of three range pieces by the triangle inequality; the source says 'for an appropriate choice of A~ > A'. This A~ is the constant of eq:6.37 (condition 2 with A~ in place of A).

NODE: eq:6.36
KIND: display
TITLE: (6.36): sup of D_h on A^m_{z,j} is at most (sup_r e^{xi h_r(z)}) times the D_{h - h_{abs(.-z)}(z)}-diameter
STATEMENT_SOURCE: source/paper.txt#eq-6.36@L3734-L3756
PROOF_SOURCE: source/paper.txt#eq-6.36@L3734-L3756
CONTRACT_ID: S2.eq.6.36
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: annuli A^m_{z,j} = A_{a^m_{z,j}, b^m_{z,j}}(z) with a^m = b^m/e comparable to e^{-m} eps_{j-1}; m in [1,M_j]
SOURCE_QUANTIFIERS: z; j; m
SOURCE_CONCLUSION: sup_{u,v in A^m_{z,j}} D_h(u,v;A^m_{z,j}) <= (sup_{r in [a^m,b^m]} e^{xi h_r(z)}) (sup_{u,v in A^m_{z,j}} D_{h - h_{abs(.-z)}(z)}(u,v;A^m_{z,j}))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, eq:6.26, app:A#circleavg-def
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#eq-6.36@L3734-L3756 | Weyl scaling (Axiom III): D_h = D_{(h - h_{abs(.-z)}(z)) + h_{abs(.-z)}(z)} <= e^{xi sup f} D_{h - ...} with f = h_{abs(.-z)}(z)
EDGE: eq:6.26 | source/paper.txt#eq-6.36@L3734-L3745 | the annuli A^m_{z,j} and their radii a^m, b^m
EDGE: app:A#circleavg-def | source/paper.txt#eq-6.36@L3745-L3756 | f = h_{abs(.-z)}(z) is continuous on the annulus (continuous version), and sup over r in [a^m,b^m] of e^{xi h_r(z)}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change between D_h and the metric of the lateral field h - h_{abs(.-z)}(z) (step threshold); same Weyl inequality as eq:6.9 (S4-G2(i), S4-G4).

NODE: eq:6.37
KIND: display
TITLE: (6.37): sum over m of the diameter bounds gives sup_{A_{eps_j,eps_{j-1}/3}(z)} D_h(u,v;.) <= A' eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)} (condition 6)
STATEMENT_SOURCE: source/paper.txt#eq-6.37@L3757-L3785
PROOF_SOURCE: source/paper.txt#eq-6.37@L3757-L3785
CONTRACT_ID: S2.eq.6.37
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E~_{z,j}(A,L) occurs; condition 2 with A~ (prop:4.8#incl-cond2); E^dagger (6.28); zeta < xi(Q - alpha)
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: sup_{u,v in A_{eps_j,eps_{j-1}/3}(z)} D_h(u,v;A_{eps_j,eps_{j-1}/3}(z)) <= sum_{m=1}^{M_j} sup_{u,v in A^m} D_h(u,v;A^m) <= A eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)} sum_{m=1}^{M_j} e^{-(xi Q - xi alpha - zeta - o_j(1)) m} <= A' eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)}, A' = A'(A~,alpha,gamma) > A~
CONSTANT_SCOPE: A' depends only on A~, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.36, prop:4.8#incl-cond2, prop:4.8#E-dagger, prop:4.8#zeta-choice
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.36 | source/paper.txt#eq-6.37@L3757-L3765 | the factorised bound on each annulus
EDGE: prop:4.8#incl-cond2 | source/paper.txt#eq-6.37@L3757-L3762 | condition 2 with A~ bounds the first factor
EDGE: prop:4.8#E-dagger | source/paper.txt#eq-6.37@L3762-L3765 | E^dagger bounds the second factor by A e^{-(xi Q - zeta) m} eps_{j-1}^{xi Q}
EDGE: prop:4.8#zeta-choice | source/paper.txt#eq-6.37@L3781-L3784 | zeta < xi(Q - alpha) makes the sum over m converge
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F2 (F-type): the step 'by condition 2 ... the first factor is bounded by e^{xi h_{eps_{j-1}}(z)} e^{(xi alpha + o_j(1)) m}' is false: condition 2 only gives the additive error A~ T_j^{3/4} with T_j = log(eps_{j-1}/eps_j) = log(j+18), which is not o_j(1) m for small m; the resulting constant is of order exp(xi A~ T_j^{3/4}), not j-independent. AUTO-4 repair R-a (S2-Q3): condition 6 is weakened to A exp(xi A T_j^{3/4}) eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)}; with A' := max(A~, A'') the displayed sum is bounded by A'' e^{xi A~ T_j^{3/4}} eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)} <= A' exp(xi A' T_j^{3/4}) eps_{j-1}^{xi Q} e^{xi h}, which is exactly the weakened condition 6 (see prop:4.8#incl-cond6). Display (6.37).

NODE: prop:4.8#incl-cond6
KIND: step
TITLE: Condition 6 (AUTO-4 weakened form) holds on E~_{z,j}(A,L) with A' in place of A
STATEMENT_SOURCE: source/paper.txt#incl@L3734-L3785
PROOF_SOURCE: source/paper.txt#incl@L3734-L3785
CONTRACT_ID: S2.prop.4.8#incl-cond6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E~_{z,j}(A,L) occurs; j in N (j >= 2 with the AUTO-4 factor; for j = 1 the constant is K)
SOURCE_QUANTIFIERS: on E~
SOURCE_CONCLUSION: sup_{u,v in A_{eps_j,eps_{j-1}/3}(z)} D_h(u,v;A_{eps_j,eps_{j-1}/3}(z)) <= A' exp(xi A' (log(eps_{j-1}/eps_j))^{3/4}) eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)} for j >= 2; for j = 1 the same sum gives the bound with the constant A'' exp(xi A~ (log(eps_0/eps_1))^{3/4}) (log(eps_0/eps_1) = log 19), to be compared with K
CONSTANT_SCOPE: A' depends only on A~, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.37, def:E-zj#cond6, def:eps-j
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.37 | source/paper.txt#incl@L3781-L3785 | summed diameter bound
EDGE: def:E-zj#cond6 | source/paper.txt#incl@L3781-L3785 | condition established (weakened, AUTO-4)
EDGE: def:eps-j | source/paper.txt#incl@L3781-L3785 | T_j = log(eps_{j-1}/eps_j) = log(j+18)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F2 / AUTO-4: as printed the source concludes condition 6 with a j-independent constant A' (L3781-L3784), which does not follow from E~; the conclusion yields only the weakened condition 6 with the factor exp(xi A' T_j^{3/4}) (repair R-a, S2-Q3). SOURCE_GAP: S2-P9: condition 6 at j = 1 (constant K) is not established by the printed text or by R-a as recorded: the sum (6.37) gives a constant A'' exp(xi A~ T_1^{3/4}) there; the statement of Prop 4.8 needs it to be <= K = A (reduce-K takes K = A), so the final A' must be chosen with A' >= A'' exp(xi A~ (log 19)^{3/4}) (A'' depends only on A~, alpha, gamma, not on A'), which the audit does not spell out; record this as the j = 1 clause of the A' choice. Downstream: Lemma 4.15 and Section 5 absorb exp(xi A T_j^{3/4}) = eps_j^{o_j(1)}.

NODE: prop:4.8#inclusion
KIND: step
TITLE: Inclusion E~_{z,j}(A,L) subset E_{z,j}(A',L) intersect H^out_{z,j-1}(A) intersect H^in_{z,j-1}(A) for a constant A' = A'(A,alpha,gamma) >= A
STATEMENT_SOURCE: source/paper.txt#incl@L3707-L3786
PROOF_SOURCE: source/paper.txt#incl@L3707-L3786
CONTRACT_ID: S2.prop.4.8#inclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E~_{z,j}(A,L) as in (6.35); j in N
SOURCE_QUANTIFIERS: z; j
SOURCE_CONCLUSION: E~_{z,j}(A,L) subset E_{z,j}(A',L) intersect H^out_{z,j-1}(A) intersect H^in_{z,j-1}(A)  (4.11), with condition 6 in the AUTO-4 weakened form
CONSTANT_SCOPE: A' depends only on A, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#incl-cond1, prop:4.8#incl-cond2, prop:4.8#incl-direct, prop:4.8#incl-cond7, prop:4.8#incl-cond6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#incl-cond1 | source/paper.txt#incl@L3709-L3713 | condition 1
EDGE: prop:4.8#incl-cond2 | source/paper.txt#incl@L3724-L3733 | condition 2
EDGE: prop:4.8#incl-direct | source/paper.txt#incl@L3713-L3724 | conditions 3, 4, 5, 8, 9, 10 and the H events
EDGE: prop:4.8#incl-cond7 | source/paper.txt#incl@L3717-L3719 | condition 7
EDGE: prop:4.8#incl-cond6 | source/paper.txt#incl@L3734-L3785 | condition 6
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Conjunction of the ten conditions and the two H events. AUTO-4 (condition 6) and S2-P1 (condition 7) deviate from the source's literal inclusion; S2-T7 for the H^in index.

NODE: prop:4.8#E-z0
KIND: step
TITLE: The scale-0 event: P[E_{z,0}] >= c > 0 for z in the disc (restricted to z in B_{1/3}(0), S2-P6)
STATEMENT_SOURCE: source/paper.txt#E-z0@L3786-L3790
PROOF_SOURCE: source/paper.txt#E-z0@L3786-L3790
CONTRACT_ID: S2.prop.4.8#E-z0
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: z in D; h_{eps_0}(z) centred Gaussian with variance bounded by a universal constant
SOURCE_QUANTIFIERS: z in D (every use: z in B_{1/3}(0))
SOURCE_CONCLUSION: P[E_{z,0}] >= c with c depending only on A, L, K, alpha, gamma (the implicit constant in the last sentence of Prop 4.8)
CONSTANT_SCOPE: c depends only on A, L, K, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:E-z0, app:A#circleavg-variance, lem:6.9, lem:A.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:E-z0 | source/paper.txt#E-z0@L3786-L3790 | the scale-0 event
EDGE: app:A#circleavg-variance | source/paper.txt#E-z0@L3786-L3788 | condition 1: h_{eps_0}(z), z in D, has variance bounded by a universal constant
EDGE: lem:6.9 | source/paper.txt#E-z0@L3788-L3790 | condition 10 (H^in_{z,0}) with high probability: 'by Lemma 6.9 we trivially obtain'
EDGE: lem:A.1 | source/paper.txt#E-z0@L3788-L3790 | Markov property of the normalised field for the conditional statements in conditions 7, 9, 10 (V = B_{eps_0}(z) disjoint from dD, S2-P6)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6: conditions 7, 9, 10 of E_{z,0} involve h - h_{eps_0}(z) and condition 10 conditions on h restricted to dB_{eps_0}(z) (not modulo constants); the Markov property of the normalised field (Lemma A.1) is the 'independent zero-boundary part' version only for V disjoint from the unit circle, i.e. B_{eps_0}(z) disjoint from dD, abs(z) < 2/3; the printed argument also uses a union bound (no independence between h_{eps_0}(z) and the rest). Repair: restrict the last sentence of Prop 4.8 to z in B_{1/3}(0). SOURCE_GAP: the source gives no argument for conditions 7 and 9 of E_{z,0} (sup of the harmonic function frak h_{z,0} on B_{eps_0/2}(z) and of frak h^out_{z,0} on A_{eps_0/3,eps_0/2}(z), each bounded by A with probability bounded below uniformly in z); Lemma 6.9 treats only H events, and 'trivially' is all that is said; the bound is a.s.-finiteness of these random variables plus uniformity in z in B_{1/3}(0).

NODE: prop:4.8#proof
KIND: step
TITLE: Assembly: proof of Proposition 4.8 (Section 6.4)
STATEMENT_SOURCE: source/paper.txt#prop-4.8@L1638-L1646
PROOF_SOURCE: source/paper.txt#prop-4.8-proof@L3379-L3790
CONTRACT_ID: S2.prop.4.8#proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha, gamma fixed (abs(alpha) < 2 < Q); K >= A; z in C; j in N (the E_{z,0} clause for z in the disc)
SOURCE_QUANTIFIERS: A, L depending only on alpha, gamma; K >= A; z; j; o_j(1) rate depending on A, L, K, alpha, gamma
SOURCE_CONCLUSION: P[E_{z,j} intersect H^out_{z,j-1} intersect H^in_{z,j-1}] >= (eps_j/eps_{j-1})^{alpha^2/2 + o_j(1)} (4.11), and P[E_{z,0}] >= c for z in the disc
CONSTANT_SCOPE: A, L depend only on alpha, gamma; the rate of o_j(1) and c depend on A, L, K, alpha, gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.8#reduce-K, eq:6.35, prop:4.8#inclusion, prop:4.8#E-z0, def:E-zj, def:H-zj
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.8#reduce-K | source/paper.txt#reduce-K@L3381-L3384 | reduction to K = A
EDGE: eq:6.35 | source/paper.txt#eq-6.35@L3700-L3706 | probability lower bound for E~_{z,j}
EDGE: prop:4.8#inclusion | source/paper.txt#incl@L3707-L3786 | E~ subset E(A',L) intersect H^out intersect H^in
EDGE: prop:4.8#E-z0 | source/paper.txt#E-z0@L3786-L3790 | the scale-0 clause
EDGE: def:E-zj | source/paper.txt#incl@L3707-L3709 | the event E_{z,j}(A',L)
EDGE: def:H-zj | source/paper.txt#incl@L3707-L3709 | the events H^out, H^in
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the proof of Prop 4.8 (PROOF_SOURCE of prop:4.8 is L3379-L3790). Condition 6 is established only in the weakened form (AUTO-4 / S2-F2 R-a): the conclusion yields condition 6 with the factor exp(xi A' T_j^{3/4}) (see prop:4.8#incl-cond6 and eq:6.37); condition 7 follows the S2-P1 repair (family F(A'), L = L(A')); scales are the AUTO-3 scales eps_j = 1/(100 (j+18)!). The final constant A' (of (4.11)) is the constant A of E_{z,j}(A,K,L) in the statement; the statement's A is A'(A~,alpha,gamma). S2-P6: z in B_{1/3}(0) in the E_{z,0} clause.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-E/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition node for the Appendix A objects used by lem:A.1, lem:A.2, lem:A.2#zero-boundary and lem:6.5 (the zero-boundary GFF on D, the pairing (h,F)_nabla, the Dirichlet norm). The normalised whole-plane field is also covered by asm:setting (base IsNormalizedWPGFF); the zero-boundary field is not (base: IsZeroBoundaryGFF per S4 section 8). S4-06: the circle averages of the whole-plane field are not (h, f_{z,r})_nabla as printed (see app:A#circleavg-def). The definition of the pairing (h,phi) := -2 pi (h, Delta^{-1} phi)_nabla (L3822-L3830) is part of this node.

## Append-only structural amendments

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **428**
* Frozen anchors: **31**
* Versioned statement contracts: **428**
* Total edges: **1241**
* Root-closure nodes: **428**
* Dependency leaves in root closure: **43**
* Assumption boundary leaves: **1**
* External boundary leaves: **24**
* Alternative routes: **4**
* Topology review queue: **0**
* Explicit source gaps: **98**
* Coverage items: **498**; excluded: **81**

### Roots

* `thm:1.1.euclid` [REVIEWED; frozen] — contract `paper.thm_1_1_euclid@1`
* `thm:1.1.euclid.ae-le` [REVIEWED; frozen] — contract `paper.thm_1_1_euclid_ae_le@1`
* `thm:1.1.euclid.lower` [REVIEWED; frozen] — contract `paper.thm_1_1_euclid_lower@1`
* `thm:1.1.quantum` [REVIEWED; frozen] — contract `paper.thm_1_1_quantum@1`
* `thm:1.1.quantum.ae-le` [REVIEWED; frozen] — contract `paper.thm_1_1_quantum_ae_le@1`
* `thm:1.1.quantum.lower` [REVIEWED; frozen] — contract `paper.thm_1_1_quantum_lower@1`
* `thm:1.1.sqrt83` [REVIEWED; frozen] — contract `paper.thm_1_1_sqrt83_of_dGamma@1`
* `thm:1.2.euclid.metric` [REVIEWED; frozen] — contract `paper.thm_1_2_euclid_metric@1`
* `thm:1.2.euclid.metric.ae-le` [REVIEWED; frozen] — contract `paper.thm_1_2_euclid_metric_ae_le@1`
* `thm:1.2.euclid.metric.lower` [REVIEWED; frozen] — contract `paper.thm_1_2_euclid_metric_lower@1`
* `thm:1.2.euclid.both` [REVIEWED; frozen] — contract `paper.thm_1_2_euclid_both@1`
* `thm:1.2.euclid.both.ae-le` [REVIEWED; frozen] — contract `paper.thm_1_2_euclid_both_ae_le@1`
* `thm:1.2.euclid.both.lower` [REVIEWED; frozen] — contract `paper.thm_1_2_euclid_both_lower@1`
* `thm:1.2.quantum.metric` [REVIEWED; frozen] — contract `paper.thm_1_2_quantum_metric@1`
* `thm:1.2.quantum.metric.ae-le` [REVIEWED; frozen] — contract `paper.thm_1_2_quantum_metric_ae_le@1`
* `thm:1.2.quantum.metric.lower` [REVIEWED; frozen] — contract `paper.thm_1_2_quantum_metric_lower@1`
* `thm:1.2.quantum.both` [REVIEWED; frozen] — contract `paper.thm_1_2_quantum_both@1`
* `thm:1.2.quantum.both.ae-le` [REVIEWED; frozen] — contract `paper.thm_1_2_quantum_both_ae_le@1`
* `thm:1.2.quantum.both.lower` [REVIEWED; frozen] — contract `paper.thm_1_2_quantum_both_lower@1`
* `thm:1.2.empty` [REVIEWED; frozen] — contract `paper.thm_1_2_empty@1`
* `thm:1.5` [REVIEWED; frozen] — contract `paper.thm_1_5@1`
* `aux:nonvacuity` [REVIEWED; frozen] — contract `paper.hypotheses_satisfiable@1`
* `aux:xi-mem-interval` [REVIEWED; frozen] — contract `paper.xi_gamma_mem_interval@1`
* `thm:2.9.alpha` [REVIEWED; frozen] — contract `paper.thm_2_9_alpha@1`
* `thm:2.9.full` [REVIEWED; frozen] — contract `paper.thm_2_9_full@1`
* `aux:thm2.9-nonvacuity` [REVIEWED; frozen] — contract `paper.thm_2_9_hyp_satisfiable@1`

### Topology review queue

* _(none)_

### Dependency leaves in root closure

* `app:A#gff-def` [REVIEWED] — The zero-boundary and whole-plane Gaussian free field: Hilbert space H(U), Dirichlet product (A.1), formal sum (A.2)
* `asm:setting` [REVIEWED] — Standing setting of the paper: gamma-LQG metric D_h, normalized whole-plane GFF h
* `aux:thick-mono` [REVIEWED] — Monotonicity of dimension: T^alpha ∩ T-hat^alpha is inside T-hat^alpha
* `aux:thm2.9-nonvacuity#h2-trivial` [REVIEWED] — Hypothesis (2) for F=univ is trivial
* `def:ballBdy` [REVIEWED] — Boundary of the D_h-ball B_s
* `def:eps-j` [REVIEWED] — The factorial scale sequence ε_j
* `def:esssupP` [REVIEWED] — Essential supremum (1.5), outer-measure form
* `def:supDistBall` [REVIEWED] — Supremum of D(u,v) over u,v in B_eps(z)
* `eq:5.54` [REVIEWED] — Delta-energy I_Delta(nu) (5.54)
* `ext:at07-borell-tis` [REVIEWED] — [AT07, Theorem 2.1.1] (Borell-TIS inequality; [Bor75, SCs74])
* `ext:base-circleavg-version` [REVIEWED] — Base/KPZ: existence of a continuous circle-average version of a distribution-valued random field
* `ext:base-normalized-wpgff` [REVIEWED] — Base library: existence of a normalized whole-plane GFF (unit-circle average 0)
* `ext:dfg19-lem3.20` [REVIEWED] — [DFG+19, Lemma 3.20]: Holder-type bounds for D_h on squares, polynomially high probability
* `ext:dfg19-prop3.1` [REVIEWED] — [DFG+19, Prop 3.1]: two-set distance and its negative moments
* `ext:dfg19-prop3.9` [REVIEWED] — [DFG+19, Prop 3.9]: moment bound for D_h-diameters
* `ext:dfg19-thm1.7` [REVIEWED] — [DFG+19, Thm 1.7]: optimal Holder exponents
* `ext:dg-dgamma-gt-two` [REVIEWED] — [DG18] the LQG dimension exponent satisfies d_gamma > 2
* `ext:dms14-lem4.9` [REVIEWED] — [DMS14, Lemma 4.9]: orthogonal decomposition of H(C) into radially symmetric and common-circle-mean subspaces
* `ext:ds11-circleavg` [REVIEWED] — [DS11] circle-average process: continuous modification; Brownian motion in log-radius
* `ext:gms19-lem2.2` [REVIEWED] — [GMS19, Lemma 2.2]: Markov property of the whole-plane GFF
* `ext:gp19b-prop2.5` [REVIEWED] — [GP19b, Prop 2.5]: Euclidean-to-quantum Hausdorff dimension comparison on thick points
* `ext:hmp10-prop2.1` [REVIEWED] — [HMP10, Prop 2.1]: modulus of continuity of the circle-average process
* `ext:kpz-thm1.3` [REVIEWED] — [GP19b] Thm 1.3 (KPZ dependency): existence and uniqueness of the whole-plane gamma-LQG metric
* `ext:mp10-thm4.27` [REVIEWED] — [MP10, Thm 4.27]: energy method (the paper's 'Frostman's lemma', easy direction)
* `ext:ms17-prop2.9` [REVIEWED] — [MS17, Proposition 2.9]: Cameron-Martin shift of the whole-plane GFF
* `ext:mww16-prop4.8` [REVIEWED] — [MWW16, Prop 4.8]: second-moment Frostman construction for nested random closed sets
* `ext:standard-gaussian-tail` [REVIEWED] — Standard Gaussian tail bound
* `ext:standard-harmonic-gradient` [REVIEWED] — Standard gradient (Cauchy) estimate for harmonic functions in the plane
* `ext:standard-hausdorff-covering` [REVIEWED] — Hausdorff dimension: countable stability and covers at a sequence of scales
* `ext:standard-lebesgue-differentiation` [REVIEWED] — Lebesgue differentiation: locally Lipschitz functions are differentiable a.e.
* `ext:standard-paley-zygmund` [REVIEWED] — Paley-Zygmund inequality
* `ext:standard-portmanteau` [REVIEWED] — Portmanteau theorem (lower semicontinuity under weak convergence)
* `ext:standard-prokhorov` [REVIEWED] — Prokhorov's theorem (weak compactness of tight families of measures)
* `lem:6.1#bump-choice` [REVIEWED] — Choice of the bump phi: 1 on A_{r1,r2}, supported in A_{b,c}, mean zero on dD
* `lem:6.2#squares` [REVIEWED] — Maximal-square combinatorics: counting and covering in A_{a,1}(0)
* `prop:2.7#exponent-min` [REVIEWED] — Minimum of the exponents over alpha (worst case)
* `prop:4.8#zeta-choice` [REVIEWED] — Parameter choice: zeta in (0, xi(Q - alpha))
* `prop:5.19#exponent-ineq` [REVIEWED] — Exponent inequality alpha^2/2 + beta < alpha^2/2 + xi(Q-alpha) < 2 for alpha in I
* `thm:1.1#proof-upper-cover-Z` [REVIEWED] — Covering set Z^eps of at most O(eps^{-2}) points
* `thm:1.1#proof-upper-subsequence` [REVIEWED] — Probability tending to 1 gives a.s. a random subsequence of scales
* `thm:1.1.sqrt83#arith` [REVIEWED] — Arithmetic at gamma = sqrt(8/3) with d_gamma = 4
* `thm:1.2#interval-in-range` [REVIEWED] — The closed interval lies in [-2,2] (Prop 2.2 applicable)
* `thm:1.2.empty#positive-exponent` [REVIEWED] — Positive exponent outside the closed interval

### Assumption boundary leaves

* `asm:setting` [REVIEWED] — Standing setting of the paper: gamma-LQG metric D_h, normalized whole-plane GFF h

### External boundary leaves

* `ext:at07-borell-tis` [REVIEWED] — [AT07, Theorem 2.1.1] (Borell-TIS inequality; [Bor75, SCs74])
* `ext:base-circleavg-version` [REVIEWED] — Base/KPZ: existence of a continuous circle-average version of a distribution-valued random field
* `ext:base-normalized-wpgff` [REVIEWED] — Base library: existence of a normalized whole-plane GFF (unit-circle average 0)
* `ext:dfg19-lem3.20` [REVIEWED] — [DFG+19, Lemma 3.20]: Holder-type bounds for D_h on squares, polynomially high probability
* `ext:dfg19-prop3.1` [REVIEWED] — [DFG+19, Prop 3.1]: two-set distance and its negative moments
* `ext:dfg19-prop3.9` [REVIEWED] — [DFG+19, Prop 3.9]: moment bound for D_h-diameters
* `ext:dfg19-thm1.7` [REVIEWED] — [DFG+19, Thm 1.7]: optimal Holder exponents
* `ext:dg-dgamma-gt-two` [REVIEWED] — [DG18] the LQG dimension exponent satisfies d_gamma > 2
* `ext:dms14-lem4.9` [REVIEWED] — [DMS14, Lemma 4.9]: orthogonal decomposition of H(C) into radially symmetric and common-circle-mean subspaces
* `ext:ds11-circleavg` [REVIEWED] — [DS11] circle-average process: continuous modification; Brownian motion in log-radius
* `ext:gms19-lem2.2` [REVIEWED] — [GMS19, Lemma 2.2]: Markov property of the whole-plane GFF
* `ext:gp19b-prop2.5` [REVIEWED] — [GP19b, Prop 2.5]: Euclidean-to-quantum Hausdorff dimension comparison on thick points
* `ext:hmp10-prop2.1` [REVIEWED] — [HMP10, Prop 2.1]: modulus of continuity of the circle-average process
* `ext:kpz-thm1.3` [REVIEWED] — [GP19b] Thm 1.3 (KPZ dependency): existence and uniqueness of the whole-plane gamma-LQG metric
* `ext:mp10-thm4.27` [REVIEWED] — [MP10, Thm 4.27]: energy method (the paper's 'Frostman's lemma', easy direction)
* `ext:ms17-prop2.9` [REVIEWED] — [MS17, Proposition 2.9]: Cameron-Martin shift of the whole-plane GFF
* `ext:mww16-prop4.8` [REVIEWED] — [MWW16, Prop 4.8]: second-moment Frostman construction for nested random closed sets
* `ext:standard-gaussian-tail` [REVIEWED] — Standard Gaussian tail bound
* `ext:standard-harmonic-gradient` [REVIEWED] — Standard gradient (Cauchy) estimate for harmonic functions in the plane
* `ext:standard-hausdorff-covering` [REVIEWED] — Hausdorff dimension: countable stability and covers at a sequence of scales
* `ext:standard-lebesgue-differentiation` [REVIEWED] — Lebesgue differentiation: locally Lipschitz functions are differentiable a.e.
* `ext:standard-paley-zygmund` [REVIEWED] — Paley-Zygmund inequality
* `ext:standard-portmanteau` [REVIEWED] — Portmanteau theorem (lower semicontinuity under weak convergence)
* `ext:standard-prokhorov` [REVIEWED] — Prokhorov's theorem (weak compactness of tight families of measures)

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `app:A#circleavg-bm` [REVIEWED] — Circle averages are a two-sided standard Brownian motion in log-radius
* `app:A#circleavg-def` [REVIEWED] — Circle averages h_r(z) and their continuous modification
* `app:A#circleavg-variance` [REVIEWED] — Variance of circle averages: log r^{-1} + O(1)
* `aux:thm2.9-nonvacuity#h1-from-lem2.3` [REVIEWED] — Hypothesis (1) for F=univ, q=0 from the short-range estimate (alpha-uniform rate)
* `def:E-bar-nm#measurable-superset` [REVIEWED] — Measurable replacement Hbar^{n,m}(z) for Ebar^{n,m}(z)
* `def:E-zj#cond10` [REVIEWED] — Condition 10 of E_{z,j}: conditional probability of H^out_{z,j−1} ∩ H^in_{z,j} given the annulus field
* `def:E-zj#cond3` [REVIEWED] — Condition 3 of E_{z,j}: a cheap separating path in A_{5ε_j,6ε_j}(z)
* `def:E-zj#cond7` [REVIEWED] — Condition 7 of E_{z,j}: Radon-Nikodym control over the family 𝔉_{z,j−1}
* `def:H-zj` [REVIEWED] — The intermediate-annulus events H^out_{z,j}, H^in_{z,j}
* `eq:2.23#prob-one` [REVIEWED] — P[H^eps] -> 1 from [DFG+19, Thm 1.7]
* `eq:6.15` [REVIEWED] — (6.15): M ring^s_f = E[M~_f | h ring restricted to B_s(0)] for s in (0, s0]
* `eq:6.19` [REVIEWED] — (6.19): a.s. sup_{f in F} (h ring, psi f)_nabla < infinity
* `eq:6.20` [REVIEWED] — (6.20): a.s. inf_f M ring^s_f >= E[inf_f M~_f | h ring restricted to B_s], an a.s. positive random variable
* `eq:6.21` [REVIEWED] — (6.21): a.s. sup_f M ring^s_f <= E[sup_f M~_f | h ring restricted to B_s], an a.s. finite random variable
* `eq:6.23` [REVIEWED] — (6.23): E^in_{z,j} is determined by (h - h_{eps_{j-1}}(z)) restricted to A_{eps_j,6 eps_j}(z), hence by the field on B_{6 eps_j}(z)
* `eq:6.37` [REVIEWED] — (6.37): sum over m of the diameter bounds gives sup_{A_{eps_j,eps_{j-1}/3}(z)} D_h(u,v;.) <= A' eps_{j-1}^{xi Q} e^{xi h_{eps_{j-1}}(z)} (condition 6)
* `lem:2.1#bdy-point` [REVIEWED] — Boundary points have D_h(0,w)=s
* `lem:2.3#independence` [REVIEWED] — Independence of h_{2eps}(z)-h_1(z) from the local internal metric
* `lem:2.3#moment-holder` [REVIEWED] — Removal of the h_1(z) weight by Holder: moment bound (2.7)
* `lem:2.5#paper-first-last` [REVIEWED] — First/last hitting times sigma, tau; (2.11)
* `lem:2.5#paper-geodesic` [REVIEWED] — Existence of a D_{h+y phi}-geodesic from K1 to K2
* `lem:2.5#paper-length-comparison` [REVIEWED] — Weyl length identities for the pieces of P_y
* `lem:2.6#G-bound` [REVIEWED] — Event G_alpha^eps(z), inclusion by Weyl scaling, and (2.16)
* `lem:2.8#recentre` [REVIEWED] — Re-centring of Euclidean covers on X^alpha(delta) with radii at most delta
* `lem:4.10#small-n` [REVIEWED] — Degenerate case n < m+5: follows from the one-point estimate
* `lem:4.11#H-cond` [REVIEWED] — (4.18)-(4.20): conditional probability of H^out_{z,m} and H^in_{z,m} given the field outside A_{ε_m/3,ε_m}(z)
* `lem:4.11#cond-comparison` [REVIEWED] — (4.17): P[𝓔_{m+2}^n ∩ E_{z,m+1} | outside] 1_{E_{z,m}} ≍ P[𝓔_{m+2}^n ∩ E_{z,m+1}] 1_{E_{z,m}}
* `lem:4.12#ratio` [REVIEWED] — (4.26): P[𝓔^n]/P[𝓔^m] = P[𝓔_{m+1}^n | 𝓔^m] and Lemma 4.11 applied
* `lem:4.13#combine` [REVIEWED] — (4.33)-(4.34): multiply, take expectations, and use 𝓔_{m+3}^n ⊂ 𝓔_{m+4}^n ∩ E_{z,m+3}
* `lem:4.13#cond-indep` [REVIEWED] — (4.30)-(4.31): conditional independence given the field outside the two small balls
* `lem:4.14#chi-sum` [REVIEWED] — (4.40)-(4.41): sum conditions 1 over j and E_{z,0} to get the χ(j) bound
* `lem:4.15#decomp` [REVIEWED] — (4.49): triangle-inequality decomposition of sup D_h over A_{ε_n,ε_m}(z) into three sums of internal diameters
* `lem:4.15#sum-in` [REVIEWED] — (4.51)-(4.52): second sum bounded via Weyl scaling, condition 9 and H^in
* `lem:4.3` [REVIEWED] — E_{z,j} is measurable w.r.t. the annulus field (h−h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)}
* `lem:4.3#circle-in-annulus` [REVIEWED] — Circle traces on dB_{ε_{j−1}/3}(z) and dB_{ε_j}(z) are determined by the annulus field
* `lem:4.3#inspection` [REVIEWED] — Conditions 1-6, 8-10 of E_{z,j} are functions of the annulus field
* `lem:4.4` [REVIEWED] — Radon-Nikodym derivative of (h̊+𝔣)|_U w.r.t. h|_U is determined by h|_{∂U}
* `lem:4.4#limit-eps` [REVIEWED] — ε → 0: the Radon-Nikodym derivative is determined by h|_{∂U}
* `lem:4.4#markov-strip` [REVIEWED] — Markov property of h and of h̊+𝔣 on U ∖ ∂^εU
* `lem:4.4#rn-strip` [REVIEWED] — Radon-Nikodym derivative on U equals that on the strip ∂^εU
* `lem:4.6#diam-locality` [REVIEWED] — Diameter condition of H^out is determined by the annulus field modulo constants
* `lem:4.9#zeta-bound` [REVIEWED] — Prop 4.8 with ζ: b_ζ > 0 such that P[E_{z,j} ∩ H ∩ H] ≥ b_ζ (ε_j/ε_{j−1})^{α²/2+ζ} for all j and P[E_{z,0}] ≥ b_ζ
* `lem:5.10` [REVIEWED] — P[E_low^1(z) intersect F_C] >= c uniformly in z in A_{1/4,1/3}(0)
* `lem:5.10#markov-ac` [REVIEWED] — Conditional law of h on B_{2/3}(0) given h on A_{5/6,7/8}(0) is mutually absolutely continuous with the marginal
* `lem:5.13#geometry` [REVIEWED] — Geometry: closed ball cl B_{eps_n}(z) lies outside the open ball B_{6 eps_{m+2}}(w), and 0 lies outside B_{6 eps_{m+2}}(w)
* `lem:5.13#remove-Xw` [REVIEWED] — D_{h~}(0, B_{eps_n}(z)) = D_{h + X_z phi_{z,1}}(0, B_{eps_n}(z)): removing the variable X_w (5.32)
* `lem:5.13#second-factor` [REVIEWED] — P[G_{w,n}(h~) given h, X_z] <= c eps_m^{-xi(Q-alpha)-o_m(1)} eps_n^beta (5.34)
* `lem:5.15#circle-path` [REVIEWED] — Path P° in A_{5eps_m,6eps_m}(z) disconnecting the boundaries, with D_{h+g}-length <= (e^{4 xi}/100) D_{h+g}(partial B_{4eps_m}, partial B_{5eps_m}) (*)
* `lem:5.16#one-point-upper` [REVIEWED] — P[G^n(z;h~)] <= c eps_n^beta P[E_3^n(z)] for h~ = h + X phi_{z,1} (5.41)-(5.42)
* `lem:5.18#circle-avg-transfer` [REVIEWED] — From (5.47) to abs(h_r(w) - h_r(z)) = o_r(log r^{-1}) for r in [delta,1], abs(w-z) <= delta^100 (5.48)
* `lem:5.18#in-sphere` [REVIEWED] — P subset partial B_s: D_h(0,w) = s for w in P and the sphere/frontier identity
* `lem:5.6#unaffected` [REVIEWED] — Conditions unaffected by adding x phi_{z,1}: all but 2, 4, 5, 6, and E_{z,0}, H^out_{z,0}, H^in_{z,0}
* `lem:6.1#EC-positive` [REVIEWED] — Positive probability of E_C: separating path of D_h-length <= C and D_h(dB_a,dB_b) >= 1/C
* `lem:6.1#paper-abscont` [REVIEWED] — Literal conclusion: laws of h and h~ mutually absolutely continuous
* `lem:6.1#paper-shift` [REVIEWED] — Literal shift h~ = h + xi^{-1} log(delta/C^2) (6.1) and its claimed properties
* `lem:6.1#route-paper` [REVIEWED] — Lemma 6.1, literal route: constant shift h + xi^{-1} log(delta/C^2)
* `lem:6.10#markov-cond` [REVIEWED] — Markov property: P[H^in_{z,j} | (h - h_{eps_j}) on A_{eps_j,6 eps_j}] = P[H^in_{z,j} | (h - h_{eps_j}) on A_{eps_j,eps_{j-1}/3}]
* `lem:6.11#cond-a` [REVIEWED] — Condition 7 of E_{z,j} (item a of E^out) has probability >= 1 - p_0/500: Lemma 6.4 with r = 1/2, s = s_0 = 1/3, L chosen after A
* `lem:6.13#bridge` [REVIEWED] — Brownian bridge excursion bound: conditional probability of E^circ given the endpoint is bounded below by a deterministic constant (A large)
* `lem:6.13#gaussian-window` [REVIEWED] — Gaussian window: with probability >= (eps_j/eps_{j-1})^{alpha^2/2+o_j(1)}, abs(h_{6 eps_j}(z) - h_{eps_{j-1}/3}(z) - alpha log(eps_j/eps_{j-1})) <= 1
* `lem:6.2#chain-triangle` [REVIEWED] — Chain inequality: D(z,w;A) <= sum of internal diameters over a finite chain of overlapping squares
* `lem:6.2#measurable` [REVIEWED] — Measurability of X = sup_{u,v in A_{a,1}(0)} D_h(u,v; A_{a,1}(0))
* `lem:6.2#squares` [REVIEWED] — Maximal-square combinatorics: counting and covering in A_{a,1}(0)
* `lem:6.3#invariance` [REVIEWED] — Scale/translation reduction: the law of the normalised quantity (6.8) depends only on a and gamma
* `lem:6.4#plane-ac` [REVIEWED] — Law of h ring restricted to B_s(0) is mutually absolutely continuous with that of h restricted to B_s(0)
* `lem:6.4#transfer` [REVIEWED] — Transfer of the high-probability event from the zero-boundary law to the whole-plane law, with a uniform density factor
* `lem:6.5#borell-tis` [REVIEWED] — Borell-TIS applied to the Gaussian process f -> (h ring, psi f)_nabla, f in F
* `lem:6.5#prob-from-as` [REVIEWED] — From the a.s. positive/finite random variables to a deterministic L(A,r,p,s0) uniform in s in (0,s0]
* `lem:6.6#induction` [REVIEWED] — Induction on m with s' = (r+s)/2: C_m(s,r) = C_1(s,s') C_{m-1}(s',r)
* `lem:6.7#bm-increments` [REVIEWED] — Independent increments of t -> h_{e^{-t}}(0): {h_r - h_b}_{[a,b]}, {h_r}_{r >= b}, {h_r - h_a}_{r <= a} are independent
* `lem:6.7#determination` [REVIEWED] — (h - h_a(0)) restricted to B_a(0) and h restricted to C minus B_b(0) are determined by the lateral part and the radial processes
* `lem:6.7#orthogonal-independence` [REVIEWED] — Radial part h_{abs(.)}(0) and lateral part h - h_{abs(.)}(0) are independent (orthogonal projections)
* `lem:6.9#choose-A` [REVIEWED] — H^out_{z,j} and H^in_{z,j} have probability >= 1 - (1-p)^2 for A large (Lemma 6.2, Markov inequality, continuity of circle averages)
* `lem:A.2#normalised` [REVIEWED] — Normalised whole-plane Cameron-Martin: from [MS17, Prop 2.9] (modulo constants) to the field with h_1(0) = 0
* `lem:A.2#zero-boundary` [REVIEWED] — Zero-boundary analogue of Lemma A.2 (used in the proofs of Lemmas 6.4, 6.5)
* `prop:2.2#rn-density` [REVIEWED] — Radon-Nikodym density of the law of h w.r.t. h+X phi given X (2.20)
* `prop:4.8#E-dagger` [REVIEWED] — The sub-event E^dagger_{z,j}: internal diameters of the annuli A^m_{z,j} w.r.t. D_{h - h_{abs(.-z)}(z)}
* `prop:4.8#E-z0` [REVIEWED] — The scale-0 event: P[E_{z,0}] >= c > 0 for z in the disc (restricted to z in B_{1/3}(0), S2-P6)
* `prop:4.8#apply-6.7` [REVIEWED] — Application of Lemma 6.7 to the rescaled field h(eps_{j-1} . + z) - h_{eps_{j-1}}(z) with a = 6 eps_j/eps_{j-1}, b = 1/3: the four parts of the field
* `prop:4.8#incl-cond6` [REVIEWED] — Condition 6 (AUTO-4 weakened form) holds on E~_{z,j}(A,L) with A' in place of A
* `prop:4.8#incl-cond7` [REVIEWED] — Condition 7 of E_{z,j}(A',L) holds on E~_{z,j}(A,L) (item a of E^out), with A -> A' and L = L(A')
* `prop:4.8#param-order` [REVIEWED] — Parameter choice for Prop 4.8: A, L depending only on alpha, gamma, chosen in the order p_0 -> A -> L(A)
* `prop:5.19#weak-limit` [REVIEWED] — Frostman measure construction: weak subsequential limit nu of the nu_n on Gamma, nontrivial
* `prop:5.20#abs-cont` [REVIEWED] — Locality and absolute continuity: transfer positivity from level 2S for h~ to level s for h
* `prop:5.20#weyl-reduction` [REVIEWED] — Weyl-scaling reduction for s in (0,S]: h~ = h + xi^{-1} log(2S/s) gives B_{2S}(0; D_{h~}) = B_s
* `prop:5.3#C-monotone` [REVIEWED] — Monotonicity F_C decreasing in C: from C > 1 to C > 0
* `rem:5.17` [REVIEWED] — Lattice geometry of Z_n and the two-point kernel for distinct points (5.45)
* `thm:1.2#interval-in-range` [REVIEWED] — The closed interval lies in [-2,2] (Prop 2.2 applicable)
* `thm:1.2#proof-lower-alpha-range` [REVIEWED] — I subset (-2,2): alpha in I satisfies alpha in [-2,2], the range of [GP19b, Prop 2.5]
* `thm:1.2#proof-lower-event` [REVIEWED] — Measurable event of positive probability for the lower bound (R2) on which dim^0_H(partial B_s cap T^alpha cap T-hat^alpha) >= Delta
* `thm:1.2.empty#large-alpha` [REVIEWED] — T-hat^alpha is empty a.s. for abs(alpha)>2
* `thm:2.9#alpha-large` [REVIEWED] — alpha outside [-2,2]: T-hat^alpha empty so the bounds hold trivially
* `thm:2.9#grid-containment` [REVIEWED] — Grid containment for Y_s^(k): on H^eps a ball meeting Y_s^(k) gives E_{alpha_j}^eps(z) intersect F^eps(z)
* `thm:2.9#quantum-moment-F` [REVIEWED] — Moment sum over the grid with F and q (analogue of (2.27) and (2.30)) and the choice of p
* `thm:2.9#reductions` [REVIEWED] — Reductions for Theorem 2.9: V exhaustion, rational construction of Y_s, thickness discretisation
* `thm:2.9#step2-rational` [REVIEWED] — Step 2 analogue: ball meets Y_s^{(k)} and T-hat^alpha(delta) implies E_alpha^{2 eps}(z) intersect F^{2 eps}(z)
* `thm:2.9#sup-grid-euclid` [REVIEWED] — Sup over alpha, Euclidean: dim^0_H(Y_s) <= max{0, sup_alpha (2-xi(Q-alpha)-alpha^2/2-q_alpha)} (grid argument)
* `thm:2.9#sup-grid-quantum` [REVIEWED] — Sup over alpha, quantum: dim^gamma_H(Y_s) <= max{0, sup_alpha ((2-alpha^2/2-q_alpha)/(xi(Q-alpha))-1)}
<!-- END PROOF DEPGRAPH GENERATED -->
