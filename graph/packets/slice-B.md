# Slice B packet: Section 2 (paper.txt L477-L1099)

EXTRACTOR: extractor-B/sonnet

## Nodes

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
NOTE: Uses Lemma 2.3 at shifted parameters alpha +- zeta/xi. SOURCE_GAP: the printed 'Lemma 2.3 (applied with alpha +- zeta/xi in place of alpha)' needs the upper tail at alpha+zeta/xi, which is outside Lemma 2.3's range [0,2] when alpha > 2-zeta/xi, while the lower tail (alpha - zeta/xi < 0) is available only for alpha < zeta/xi. For alpha in (2-zeta/xi, 2] neither tail of Lemma 2.3 is available as stated (the lemma is not stated for alpha>2). The source and S1 do not address this (S1-38 treats a different case). The shift (alpha +- zeta/xi)^2 - alpha^2 is O(zeta) uniformly in alpha in [-2,2] (S1-34). Event G is in sigma(h) (measurable via rational points).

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
DEPS: prop:2.7, thm:1.1#proof-upper-cover-Z
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.7 | source/paper.txt#proof-thm-1.1-upper@L862-L867 | (2.24) summed over the O(eps^{-2}) points of Z^eps
EDGE: thm:1.1#proof-upper-cover-Z | source/paper.txt#proof-thm-1.1-upper@L861-L867 | the covering set and its cardinality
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

NODE: thm:1.1#proof-upper
KIND: step
TITLE: Upper bounds of Theorem 1.1 (assembly: Euclidean and quantum)
STATEMENT_SOURCE: source/paper.txt#thm-1.1@L203-L207
PROOF_SOURCE: source/paper.txt#proof-thm-1.1-upper@L853-L908
CONTRACT_ID: B.thm.1.1.proof.upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0
SOURCE_CONCLUSION: a.s. dim^0_H(boundary of B_s) <= 2-xi Q+xi^2/2 and a.s. dim^gamma_H(boundary of B_s) <= d_gamma-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, thm:1.1#proof-upper-euclid, thm:1.1#proof-upper-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-1.1-upper@L853-L908 | standing setting
EDGE: thm:1.1#proof-upper-euclid | source/paper.txt#proof-thm-1.1-upper@L861-L880 | Euclidean upper bound
EDGE: thm:1.1#proof-upper-quantum | source/paper.txt#proof-thm-1.1-upper@L885-L908 | quantum upper bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumed by thm:1.1.euclid.ae-le and thm:1.1.quantum.ae-le (slice A); the sub-assemblies -euclid and -quantum exist so A may cite only the relevant half.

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

NODE: thm:1.2#proof-upper
KIND: step
TITLE: Upper bounds of Theorem 1.2 for alpha in the closed interval (assembly)
STATEMENT_SOURCE: source/paper.txt#thm-1.2@L327-L340
PROOF_SOURCE: source/paper.txt#proof-thm-1.2-upper@L949-L1011
CONTRACT_ID: B.thm.1.2.proof.upper
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: s>0, alpha in I-bar
SOURCE_CONCLUSION: a.s. dim^0_H(boundary of B_s intersect T-hat^alpha) <= 2-xi(Q-alpha)-alpha^2/2 and a.s. dim^gamma_H(boundary of B_s intersect T-hat^alpha) <= (2-alpha^2/2)/(xi(Q-alpha))-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: asm:setting, thm:1.2#proof-upper-euclid-total, thm:1.2#proof-upper-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: asm:setting | source/paper.txt#proof-thm-1.2-upper@L949-L1011 | standing setting
EDGE: thm:1.2#proof-upper-euclid-total | source/paper.txt#proof-thm-1.2-upper@L951-L1011 | Euclidean part
EDGE: thm:1.2#proof-upper-quantum | source/paper.txt#proof-thm-1.2-upper@L949-L950 | quantum part via Lemma 2.8
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Consumed by the ae-le companions of Thm 1.2 (slice A), through aux:thick-mono for the 'both' variants (slice A). The source proves the bound for T-hat^alpha only. The emptiness outside I-bar is thm:1.2.empty#proof, not part of this assembly.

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
NOTE: SOURCE_GAP: S1-34 (Q): the source's hypothesis lets the rate of o_zeta(1) depend on alpha, but the grid points alpha_j(zeta) move with zeta, so r_{alpha_j(zeta)}(zeta) need not tend to 0. R7: (2.44) is anchored with the o_zeta rate uniform in alpha (stronger hypothesis). The source writes no argument for (2.44) beyond 'follow exactly the same argument as in Section 2.2' (Prop 2.7 grid).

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
SOURCE_CONCLUSION: common part of (2.43) and (2.44): Prop 2.10, reductions, Step-2 containment, and Lemma 2.8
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
NOTE: SOURCE_GAP: S1-38 (P): not a source statement; Thm 2.9's package must be non-vacuous (CLAUDE.md rule 3). Argument per the audit: apply Lemma 2.3 at alpha -+ zeta/xi; (alpha +- zeta/xi)^2-alpha^2 is O(zeta) uniformly in alpha, hence an alpha-uniform r_zeta. Gap inherited from lem:2.6#G-bound (see its NOTE): Lemma 2.3 is stated for alpha in [0,2] (upper tail) and alpha<0 (lower tail), so for alpha in (2-zeta/xi, 2] neither tail applies as stated; the audit's 'trivial bound' case is a different one. For eps beyond the small range the rate r_eps is free (it only has to tend to 0 at 0). Prop 2.2 itself is not the right input (it carries the long-range factor); the short-range estimate (2.16) of Lemma 2.6 is.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-34. The source writes no argument for the quantum part of (2.44) beyond 'exactly the same argument as in Section 2.2'. The F-and-q version of (2.27)/(2.30) is not a consequence of prop:2.7#bound-2.25 (which carries neither F nor q and optimises at alpha=(p+1)xi); it is a re-run of that computation with (2.45).


## Coverage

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
DISPOSITION: NODE thm:1.1#proof-upper, thm:1.1#proof-upper-reduce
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
DISPOSITION: NODE thm:1.2#proof-upper, thm:1.2#proof-upper-reduce, thm:1.2#proof-upper-step2, thm:1.2#proof-upper-step3-count, thm:1.2#proof-upper-euclid, thm:1.2#proof-upper-euclid-total, thm:1.2#proof-upper-quantum, thm:1.2#interval-in-range, thm:1.2.empty#proof, thm:1.2.empty#positive-exponent, thm:1.2.empty#no-points, thm:1.2.empty#large-alpha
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
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -


## Report

**Source ranges read.** `source/paper.txt` L477-L1099 in full (plus L169-L476 only for Thm 1.1/1.2 statement context), the TeX `lqg-ball-bdy-final.tex` L466-L520 and L765-L790 for the displays (2.1), (2.23) and Prop 2.7, the full audit `review/source-audit/S1.md`, `ERRATA.md` (R1-R7, AUTO-1 to AUTO-8), `graph/EXTRACTION_SPEC.md`, `graph/EXTRACTOR_BRIEF.md`, `graph/INVENTORY.md`/`inventory.json` (slice B), `graph/anchor-table.md`, the four frozen files `thm_2_9_alpha`, `thm_2_9_full`, `thm_2_9_hyp_satisfiable`, `GenBdySet` (statements only) and `thm_1_2_empty` (statement only, to read the closed-interval form). For external identification only: `source/secondary/1905.00380/tex/lqg-metric-estimates-final.tex` L453-L457, L1414-L1421, L1747-L1754.

**Counts.** 95 nodes: 3 theorem roots (`thm:2.9.alpha`, `thm:2.9.full`, `aux:thm2.9-nonvacuity`) and 1 definition anchor (`def:genBdySet`), all with FROZEN_* fields copied from `graph/anchor-table.md`; 6 lemmas, 3 propositions, 2 displays (`eq:2.1`, `eq:2.23`), 2 definition nodes (`def:bump-phi`, `lem:2.8#X-alpha-delta`), 2 routes, 68 steps, 3 applications, 5 externals. 256 EDGE lines (DEPS plus ROUTES), one per entry. The dependency structure is acyclic and every node reaches one of my four roots or one of the three assemblies consumed by slice A (checked by script).

**Coverage.** 82 ITEM records: the 71 slice-B inventory items plus 11 added (`inv:L522:proof-idea`, `inv:L541:lem2.3-usage`, `inv:L583:eq-2.6`, `inv:L620:bump-choice`, `inv:L801:holder-prob-one`, `inv:L888:eq-2.30`, `inv:L893:quantum-p-choice`, `inv:L952:interval-range`, `inv:L1011:emptiness`, `inv:L1073:thm2.9-adaptation`, `inv:L1096:thm2.9-conclusion`). 76 are mapped to nodes and 6 are EXCLUDED: 4 headings (L477, L482, L796, L1018), Figure 2, and the proof-idea paragraph L522.

**Cross-slice edges (to IDs I do not own).** `asm:setting` (44 edges), `def:supDistBall` (8), `def:ballBdy` (5), `def:metricThickPts` (5), `lem:A.2` (2: from `prop:2.2#rn-density` and `prop:2.10#F-invariance`). I did not use `aux:thickpts-version`: Section 2 only touches T-hat^alpha, never T^alpha; the `both` upper bounds come from `aux:thick-mono` (slice A). The cross-slice list in the spec says Lemma A.1/A.2 are used by Lemma 2.6; the text of Lemma 2.6's proof does not cite A.2, the use is in the proof of Prop 2.2 (L764-L768) and Prop 2.10, so the edge sits there. Lemma A.1 is not used in slice B.

**Assembly IDs delivered.** `thm:1.1#proof-upper` (with `thm:1.1#proof-upper-euclid` and `thm:1.1#proof-upper-quantum`), `thm:1.2#proof-upper` (the closed interval; with `-euclid-total` and `-quantum`), `thm:1.2.empty#proof`, `thm:2.9#proof`. Refinement for the orchestrator: `thm:2.9#proof` carries only the structure shared by (2.43) and (2.44). The root `thm:2.9.alpha` also depends on `thm:2.9#fixed-alpha-euclid`, `-quantum`, `thm:2.9#alpha-large`, and `thm:2.9.full` on `thm:2.9#sup-grid-euclid`, `-quantum`; this keeps (2.43) from depending on the alpha-uniform argument (R6/R7). Slice A should record DEPS on `thm:1.1#proof-upper` / `thm:1.2#proof-upper` (or the sub-assemblies).

**Alternate routes.** `lem:2.5#route-nearmin` (adopted, AUTO-5; the audit S1-20 is its PROOF_SOURCE) and `lem:2.5#route-paper` (the source's geodesic argument), both ROUTE_FOR `lem:2.5`; `lem:2.5` has ROUTES and no DEPS. Shared steps: `lem:2.5#weyl-monotone`, `lem:2.5#limit-derivative`. Per the spec exception, `lem:2.5` itself lists no `asm:setting`; the route nodes do.

**SOURCE_GAP nodes (note starts `SOURCE_GAP:`).** `lem:2.1#bdy-point` (S1-01), `lem:2.3#independence` (S1-17), `lem:2.3#moment-holder` (S1-15), `lem:2.5#paper-geodesic` (S1-20(i)), `lem:2.5#paper-length-comparison` (S1-20(ii)), `prop:2.2#rn-density` (S1-24), `eq:2.23#prob-one` (S1-25), `thm:1.2#interval-in-range` (S1-10), `thm:1.2.empty#large-alpha` (S1-11, S1-07, S1-37), `thm:2.9#reductions` and `thm:2.9#step2-rational` (S1-36), `thm:2.9#alpha-large` (S1-37), `thm:2.9#sup-grid-euclid` and `-quantum` (S1-34), `aux:thm2.9-nonvacuity#h1-from-lem2.3` (S1-38). Emptiness (`thm:1.2.empty#proof`): the source proves it inside the Thm 1.2 upper-bound proof (L1011-L1015, via the count (2.40) and the positive exponent) only for alpha in [-2,2]; the |alpha|>2 case is the SOURCE_GAP carried by `thm:1.2.empty#large-alpha`.

**Statement repairs recorded in the fields (not new hypotheses).** Lemma 2.1 stated for the boundary of B_s (S1-12 class F); `eq:2.23` in sup form (AUTO-6, S1-25); Lemma 2.8's X^alpha(delta) defined inside X intersect T-hat^alpha (S1-30; the lemma then holds deterministically); O a disc (S1-19). Thm 2.9 roots: F as measurable sets of fields and (2) via the germ sigma-algebra (S1-32); `thm:2.9.full` carries the alpha-uniform rate (R7, S1-34).

**New `ext:` IDs defined here.** `ext:dfg19-prop3.1`, `ext:dfg19-prop3.9`, `ext:dfg19-thm1.7` (secondary-TeX locators), `ext:standard-hausdorff-covering` (countable stability; covers at a sequence of scales to dimension), `ext:standard-lebesgue-differentiation` (a.e. differentiability of locally Lipschitz functions). The last two are not in the spec's canonical list; the orchestrator should dedupe or rename against slice A/D.

**Uncertainties.**
1. `lem:2.3#independence` and the circle-average Gaussian facts: the source cites nothing there, so I created no external dependency; a reviewer may want `ext:ds11-circleavg` or `ext:dms14-lem4.9` (or an E-owned App. A node) as a dependency.
2. Prop 2.10 and Thm 2.9 steps depend on the generic nodes of Prop 2.2 (`prop:2.2#rn-density`, `-rn-holder`, `-jensen`), which are written for the event E, to model "exactly the same argument"; strictly they are re-runs with E intersect F. A reviewer may prefer duplicated nodes.
3. The hypotheses (1),(2) of Thm 2.9 are not DEPS of `prop:2.10#short-range`; they are recorded in SOURCE_HYPOTHESES of the two roots. Intermediate nodes carry only an `asm:setting` edge.
4. Line locators inside proofs are approximate to within a few lines in the multi-line display regions (checked against the transcript, but not re-verified edge by edge).
5. `thm:2.9#sup-grid-quantum` depends on `prop:2.7#bound-2.25` as the pattern for the moment version with F; the source gives no moment argument for (2.44) and the audit gives no explicit repair.
6. The quantum part of `thm:1.2#proof-upper-quantum` uses Lemma 2.8 with the random set X = boundary of B_s, so Lemma 2.8's simultaneous-in-X form (deterministic after S1-30) is essential.
7. Lemma 2.3 for `lem:2.6#G-bound` is applied at alpha plus or minus zeta/xi, possibly outside [0,2] or on the other tail; the source does not discuss the range (noted in the node, S1-38).

**Confirmations.** No Lean evidence was sought: I read only the five frozen anchor files named above (statements only), no `Internal/`, `Infrastructure/`, `.lake/`, `review/approvals/`, `tools/ref/`, `STATUS.md`. No anchor ABI was edited or inferred; the FROZEN_* values were machine-copied from `graph/anchor-table.md`. No file other than `graph/packets/slice-B.md` was written (scratch generator files lived in the session scratchpad); nothing was committed, no Lean was run and no subagent was spawned.
