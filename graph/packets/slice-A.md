# Slice A packet (L169-L476), extractor-A/sonnet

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

## Coverage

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


## Report

**Slice A, extractor-A/sonnet.**

**Source ranges read.** `source/paper.txt` L160-L476 in full (slice), L853-L1017 and L3070-L3125 read-only (B/D proof passages feeding the roots); TeX `source/arxiv-src/lqg-ball-bdy-final.tex` L225-L335 and L395-L402 (formulas, Thm 1.1/1.2/1.5, (1.9), (1.10)); `graph/EXTRACTION_SPEC.md`, `EXTRACTOR_BRIEF.md`, `INVENTORY.md` (slice A rows), `anchor-table.md`, `ERRATA.md`, `review/source-audit/S1.md` (S1-01 to S1-13b, S1-41, S1-42, conventions and anchor sections); the statements (up to `:=`) of the 23 owned theorem anchor files and the four owned definition files under `LQGBallBdyDim/Frozen/`; skill schema files; secondary `1905.11790` L340-L352 and `1905.00380` (d_γ > 2) only to identify the cited statements.

**Nodes (37).** 1 assumption (`asm:setting`), 4 definition anchors (`def:ballBdy`, `def:esssupP`, `def:supDistBall`, `def:metricThickPts`), 23 theorem roots (all slice-A rows of `anchor-table.md`: 7 Thm 1.1 incl. `thm:1.1.sqrt83`, 12 Thm 1.2 variants plus `thm:1.2.empty`, `thm:1.5`, `aux:nonvacuity`, `aux:xi-mem-interval`), 4 steps (`aux:esssup-of-bounds`, `aux:thick-mono`, `aux:thickpts-version`, `thm:1.1.sqrt83#arith`), 5 externals. All 27 slice-A anchor identity fields (FROZEN_FILE/DECL/ANCHOR_ID/ABI, contract id/version) were copied programmatically from `anchor-table.md`. **Edges: 111** (one EDGE line per DEPS entry).

**Coverage.** 49 `ITEM` records: the 37 slice-A inventory items plus 12 added (`inv:L187:setting-normalization`, `inv:L190:dimension-definitions`, `inv:L195:ball`, `inv:L207:esssup-remark`, `inv:L282:sqrt83`, `inv:L294:kpz-remark`, `inv:L309:thick-heuristic`, `inv:L338:thm1.2-empty-clause`, `inv:L342:interval-remark`, `inv:L347:maximizers`, `inv:L361:expect-T-version`, `inv:L435:multiplicative-constant`). 23 mapped to nodes, 26 EXCLUDED. Mapped to `ext:kpz-thm1.3`: citations L422, L427 (x2), L428. Extra exclusions proposed beyond the pre-marked ones: (1.4) and the dimension definitions (realised by Mathlib `dimH` / KPZ `dimQ`, S1-02; no node), the attribution citations L186 and L299, [GM19c Rem 1.5] L431 and [GM19b Thm 1.1] L433 (not used, S1-13), the interval-positivity remark L342-L346 (S1-08), and several exposition remarks.

**Cross-slice edges (13, to canonical IDs I do not define).** `thm:1.1#proof-upper` (2: `thm:1.1.{euclid,quantum}.ae-le`), `thm:1.1#proof-lower` (2: the two `.lower`), `thm:1.2#proof-upper` (4: `thm:1.2.{euclid,quantum}.{metric,both}.ae-le`), `thm:1.2#proof-lower` (4: the four `.lower`), `thm:1.2.empty#proof` (1). No other-slice IDs are referenced. Proposed canonical IDs owned by me and used elsewhere: `aux:thickpts-version`, `aux:thick-mono`, `aux:esssup-of-bounds`, `asm:setting`, `def:*` (A), `ext:base-circleavg-version`, `ext:dg-dgamma-gt-two`, `ext:kpz-thm1.3`.

**Alternate routes.** None (no `KIND: route` nodes in slice A).

**SOURCE_GAP nodes.** None in slice A. Gaps noted in NOTE text without the marker: S1-11/S1-07 (emptiness for abs(α) > 2) belongs to B's `thm:1.2.empty#proof`; S1-10 (interval endpoints) is handled by the R2 closed-interval `.ae-le` companions; S1-05 is the step `aux:thickpts-version`.

**New `ext:` IDs (all in the spec's canonical list; none new).** Owned by A as first citer: `ext:kpz-thm1.3`, `ext:dg-dgamma-gt-two`, `ext:base-gff-existence`, `ext:base-normalized-wpgff`, `ext:base-circleavg-version`. Locators used: `external:GP19b#thm1.3`, `external:DG18#dgamma-gt-two`, `external:base-LQGMetric#...` (my choice of bib keys; adjust at merge).

**Wiring decisions for the merger.**
- esssup root X: `asm:setting`, its defs, `X.ae-le`, `X.lower`, `aux:esssup-of-bounds`.
- `.ae-le` -> `thm:{1.1,1.2}#proof-upper` (plus `aux:thick-mono` for the `both` variants).
- `.lower` -> `thm:{1.1,1.2}#proof-lower`; `both.lower` also -> `aux:thickpts-version`; `metric.lower` also -> `aux:thick-mono` and `ext:base-circleavg-version` (some H must exist to use the both-version lower bound).
- Every root lists the definition anchors its statement uses (so `def:*` feed roots). `aux:nonvacuity` and `aux:xi-mem-interval` have no `asm:setting`.
- `aux:xi-mem-interval` -> `ext:dg-dgamma-gt-two`.

**Uncertainties.**
1. **Expectations on slice D's `thm:1.1#proof-lower`.** It should depend on `aux:xi-mem-interval` (ξ, γ in the open interval) and carry the arithmetic q(γ) = d_γ − 1 (S1-10b), and consume Thm 1.2 at α = ξ / α = γ (via D's own lower-bound nodes). I did not add `aux:xi-mem-interval` to the Thm 1.1 `.lower` roots to avoid a transitive shortcut. If D omits it, an AMEND is needed.
2. **`aux:thickpts-version` use by B.** Spec §9 says B and D use it. I only connect it from `both.lower` (upper bounds for `both` follow by subset from `metric` without version independence). B's assembly may add it if it needs it.
3. **Hausdorff dimension (1.4) and the dimension definitions are EXCLUDED** (realised by `dimH`/`dimQ`). A reviewer may prefer a definition node; none is an anchor.
4. **Lower companions require a measurable event E**; the source only says "with positive probability" (Prop 5.20). Owned by D.
5. **STATEMENT_SOURCE `-` / PROOF_SOURCE** for non-source nodes: `aux:nonvacuity`, `aux:xi-mem-interval`, and `aux:esssup-of-bounds` use nearby source locators because the linter demands a source-level locator for steps and theorems; each NOTE says it is not a source statement. `aux:thick-mono` used the Thm 1.2 statement locator.
6. Single-range locator limit: root PROOF_SOURCE uses the upper-bound range for the `ess` roots (lower range is cited in the EDGE and NOTE).
7. `thm:1.5`: source is for all open U with full Axiom IV; the frozen anchor is whole-plane (S1-13b). Described in NOTE.
8. Interval/ranges: `thm:1.1-proof-upper@L853-L908`, `thm:1.2-proof-upper@L949-L1017` include page-number lines at the end.
9. The `ext:base-*` nodes mention Lean-library facts only by the names given in the S1 audit; I did not look at any Lean implementation.

**Checks.** I linted a scratch assembly (header + my nodes + stub nodes for the five foreign assembly IDs, roots restricted to slice A) with `proof_depgraph.py --check --require-all-reachable --require-initial-lean-status`; the only diagnostics were stub-related, the graph-version number, and a CORPUS mismatch in my scratch manifest. The frozen-manifest binding of the 27 anchors passed.

**Confirmations.** No Lean evidence was sought (only the statement parts of owned frozen anchor files were read; no `Internal/`, `Infrastructure/`, `.lake/`, `review/approvals/`, `tools/ref/`, `STATUS.md`). No anchor ABI was edited or inferred. No file other than `graph/packets/slice-A.md` was written; scratch files live only in the session scratchpad. No commit, no Lean run, no subagents.
