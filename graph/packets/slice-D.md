# Slice D packet: Section 5 (paper.txt L2193-L3121)

EXTRACTOR: extractor-D/sonnet

## Nodes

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
DEPS: asm:setting, def:S-threshold, def:K-choice, def:perfect-pts, def:Gamma-n, prop:5.19#energy-method, prop:5.19#first-moment, prop:5.19#second-moment, prop:5.19#energy-moment, prop:5.19#paley-zygmund, prop:5.19#gamma-n, prop:5.19#limsup-event, prop:5.19#weak-limit, prop:5.19#finite-energy, prop:5.19#support, prop:5.19#dim-conclusion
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
DEPS: prop:5.19, lem:5.18, def:F-C, asm:setting
ROUTES: -
ROUTE_FOR: -
EDGE: prop:5.19 | source/paper.txt#proof-prop-5.20@L3080-L3084 | Prop 5.19 with C = s
EDGE: lem:5.18 | source/paper.txt#proof-prop-5.20@L3080-L3084 | P subset partial B_s cap T^alpha cap T-hat^alpha, so dim^0_H of the latter is at least dim_H P
EDGE: def:F-C | source/paper.txt#proof-prop-5.20@L3084-L3086 | F_s: D_h(partial B_{5/6}, partial B_{7/8}) >= s
EDGE: asm:setting | source/paper.txt#proof-prop-5.20@L3084-L3086 | D_h length metric: a path from 0 to partial B_{7/8}(0) crosses the annulus A_{5/6,7/8}(0)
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
SOURCE_CONCLUSION: ess sup dim^gamma_H(partial B_s cap T-hat^alpha) >= (2 - alpha^2/2)/(xi(Q-alpha)) - 1: apply the proposition with X = partial B_s cap T-hat^alpha; X cap T^alpha = partial B_s cap T^alpha cap T-hat^alpha, so dim^gamma_H(partial B_s cap T-hat^alpha) >= dim^gamma_H(partial B_s cap T^alpha cap T-hat^alpha) >= Delta/(xi(Q-alpha)) on the event of the Euclidean lower bound, for each Delta < 2 - xi(Q-alpha) - alpha^2/2; in the R2 form: a measurable event of positive probability on which dim^gamma_H >= Delta'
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

NODE: thm:1.2#proof-lower
KIND: step
TITLE: Assembly: lower bound of Thm 1.2 (Euclidean and quantum, T^alpha cap T-hat^alpha), L3105-L3117
STATEMENT_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3117
PROOF_SOURCE: source/paper.txt#thm1.2-proof-lower@L3105-L3117
CONTRACT_ID: D.thm.1.2.proof-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0; alpha in I; Delta below the Thm 1.2 value
SOURCE_QUANTIFIERS: s, alpha, Delta
SOURCE_CONCLUSION: for every Delta < 2 - xi(Q-alpha) - alpha^2/2 there is a measurable event of positive probability on which dim^0_H(partial B_s cap T^alpha cap T-hat^alpha) >= Delta; for every Delta < (2 - alpha^2/2)/(xi(Q-alpha)) - 1 there is a measurable event of positive probability on which dim^gamma_H(partial B_s cap T^alpha cap T-hat^alpha) >= Delta (and the same for partial B_s cap T-hat^alpha by monotonicity)
CONSTANT_SCOPE: events depend on all data
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.2#proof-lower-euclid, thm:1.2#proof-lower-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.2#proof-lower-euclid | source/paper.txt#thm1.2-proof-lower@L3105-L3108 | Euclidean case
EDGE: thm:1.2#proof-lower-quantum | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | quantum case
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (the Thm 1.2 lower roots of slice A depend on it). The deduction to the metric-only variant is by aux:thick-mono (slice A). Measurable-event discussion: see thm:1.2#proof-lower-event (SOURCE_GAP S3-23/S3-25/S3-27(d)). The ess sup form of the root is assembled by slice A via aux:esssup-of-bounds with the ae-le companion from slice B.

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

NODE: thm:1.1#proof-lower
KIND: step
TITLE: Assembly: lower bound of Thm 1.1 (L3118-L3121)
STATEMENT_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
PROOF_SOURCE: source/paper.txt#thm1.1-proof-lower@L3118-L3121
CONTRACT_ID: D.thm.1.1.proof-lower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: s > 0
SOURCE_QUANTIFIERS: s, Delta
SOURCE_CONCLUSION: ess sup dim^0_H(partial B_s) >= 2 - xi Q + xi^2/2 and ess sup dim^gamma_H(partial B_s) >= d_gamma - 1, each in the form: for every Delta below the value, a measurable event of positive probability on which the dimension is at least Delta
CONSTANT_SCOPE: events depend on all data
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.1#proof-lower-euclid, thm:1.1#proof-lower-quantum
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.1#proof-lower-euclid | source/paper.txt#thm1.1-proof-lower@L3118-L3120 | alpha = xi
EDGE: thm:1.1#proof-lower-quantum | source/paper.txt#thm1.1-proof-lower@L3119-L3121 | alpha = gamma
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (the Thm 1.1 lower roots of slice A depend on it). The dependency on aux:xi-mem-interval and on the Thm 1.2 lower bound at alpha = xi and alpha = gamma is carried by the two step nodes (no transitive shortcut). The measurable event is that of thm:1.2#proof-lower-event.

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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-D/sonnet
REVIEWER: -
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotonicity claim used in a reduction (spec section 6). Lemmas 5.14 and 5.15 are stated under Ebar^{m,m}(z) but Lemma 5.16 (m = 1) and Lemma 5.13 (first factor, m = 1) apply them under Ebar^{n,1}(z) and Ebar^{n,m}(z); the source never says so. Unlabeled bridge, no audit finding.


## Coverage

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
DISPOSITION: NODE thm:1.2#proof-lower, thm:1.2#proof-lower-euclid, thm:1.2#proof-lower-quantum, thm:1.2#proof-lower-event, thm:1.2#proof-lower-alpha-range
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
DISPOSITION: NODE thm:1.1#proof-lower, thm:1.1#proof-lower-euclid, thm:1.1#proof-lower-quantum, thm:1.1#proof-lower-monotone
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

## Report

**Source ranges read.** `source/paper.txt` L2193-L3121 in full (slice D), L1330-L1440 and the statements of Lemmas 4.3-4.15 (L1441-L2125, statements and (4.10) only) as context; TeX `lqg-ball-bdy-final.tex` L1826-L1990 (Section 5 opening, Lemmas 5.5-5.8); `review/source-audit/S3.md` in full; `ERRATA.md`; `graph/EXTRACTION_SPEC.md`, `graph/EXTRACTOR_BRIEF.md`, `graph/INVENTORY.md` (slice D rows), `graph/anchor-table.md`; slice-A and slice-B packets (ID conventions, `asm:setting`, `lem:2.5`, the `.lower` roots' DEPS). The secondary sources (HMP10, MWW16, GP19b statements) were NOT re-read; their transcriptions are taken from audit S3-20, S3-22, S3-27 (recorded in the external nodes).

**Counts.** 111 nodes: 71 steps, 1 application, 13 lemmas, 5 propositions, 10 definitions (incl. Notation 5.4, `def:G-n`, `def:S-threshold`, `def:F-C`, `def:E-lower`, `def:E-bar-nm`, `def:K-choice`, `def:Z-n`, `def:perfect-pts`, `def:nu-n`, `def:Gamma-n`), 3 displays (`eq:5.1`, `eq:5.54`, `eq:5.45`), 1 claim (`rem:5.17`), 7 externals. 335 EDGE lines (one per DEPS entry, no ROUTES). No frozen anchors are owned by slice D (all `FROZEN_*: -`). The graph is acyclic and every node feeds `thm:1.2#proof-lower` or `thm:1.1#proof-lower` (checked mechanically).

**Coverage.** 127 `ITEM` records: the 110 slice-D inventory rows plus 17 added (`inv:L2201:parameter-recall`, `inv:L2232:frostman-remark`, `inv:L2244:prop53-motivation`, `inv:L2258:proof-outline`, `inv:L2365:K-independence`, `inv:L2430:K-choice`, `inv:L2686:geometry-claim`, `inv:L2837:perfect-point-char`, `inv:L2871:thick-part`, `inv:L2890:metric-thick-part`, `inv:L2996:eq-5.57` (the display (5.57), missing from the mechanical inventory), `inv:L3046:frostman-glue`, `inv:L3050:paley-zygmund`, `inv:L3063:gamma-limsup`, `inv:L3064:prokhorov-limit`, `inv:L3084:ball-containment`, `inv:L3095:abs-cont-paragraph`). 118 mapped to nodes, 9 EXCLUDED (4 headings, Figure 5, the Bef08/HMP10/MWW16 attribution citation `inv:cite:L2944:Bef08`, and three exposition items L2232, L2244, L2258). Remark 5.17 is mapped (not excluded) because Prop 5.19's proof uses the pair geometry and (5.45) proved only there.

**Cross-slice edges (to IDs I do not own).** `asm:setting` (39), `def:E-zj` (13), `lem:A.2` (6), `def:eps-j` (4), `def:E-n` (4), `lem:4.15` (4), `def:metricThickPts` (4), `lem:4.14` (3), `def:ballBdy` (3), `aux:thickpts-version` (3), `def:H-zj` (2), `lem:4.3` (2), `lem:4.9` (2), `eq:4.10` (2), `lem:A.1` (2), `aux:xi-mem-interval` (2), and one each of `prop:4.8`, `lem:4.4`, `lem:4.5`, `lem:4.6`, `lem:4.10`, `lem:4.11`, `lem:4.12`, `lem:2.5`, `def:supDistBall`, `ext:dg-dgamma-gt-two`, `ext:base-circleavg-version`. Not used: `lem:4.13`, `ext:dfg19-*`, `ext:standard-hausdorff-covering`.

**Assembly IDs delivered.** `thm:1.2#proof-lower` (sub-steps `-euclid`, `-quantum`, `-event`, `-alpha-range`) and `thm:1.1#proof-lower` (sub-steps `-euclid`, `-quantum`, `-monotone`). Slice A's roots depend on the two assembly IDs. `thm:1.1#proof-lower-euclid/-quantum` depend on `thm:1.2#proof-lower-euclid/-quantum`, `aux:xi-mem-interval` and the arithmetic (value at alpha = xi: 2 - xi Q + xi^2/2; at alpha = gamma: d_gamma - 1, with xi(Q-gamma) = (2 - gamma^2/2)/d_gamma). The measurable-event NOTE (R2) is on `thm:1.2#proof-lower-event`: the source says only "with positive probability" (SOURCE_GAP S3-23/S3-25/S3-27(d)); the event is Gamma intersect Omega_0 for s > S and the pull-back A_s for s <= S, intersected with the version-independence event.

**Alternate routes.** None (no `KIND: route` nodes); the one source alternative, the geodesic argument, appears as Lemma 2.5's two routes (slice B) and is replaced in Lemma 5.13 by the weighted-length repair of S3-12 (recorded as a gap node).

**SOURCE_GAP nodes (NOTE starts `SOURCE_GAP:`; 17).** `def:E-bar-nm#measurable-superset` (S3-09), `prop:5.3#C-monotone` (S3-02(b)), `lem:5.6#unaffected` (S3-04: conditions 7 and 10), `lem:5.10` and `lem:5.10#markov-ac` (S3-07: z-uniformity), `lem:5.13#geometry` (S3-13 F, m >= 5), `lem:5.13#remove-Xw` (S3-12), `lem:5.15#circle-path` (S3-14b Q: the printed xi < 1/2), `lem:5.16#one-point-upper` (S3-10(b)), `rem:5.17` (S3-13/S3-16(10)), `lem:5.18#in-sphere` (S3-18), `lem:5.18#circle-avg-transfer` (S3-19 F exponent), `prop:5.19#weak-limit` (S3-22, depends on `ext:mww16-prop4.8`), `prop:5.20#weyl-reduction` (S3-24 F, AUTO-8 sign), `prop:5.20#abs-cont` (S3-25), `thm:1.2#proof-lower-event` (R2 measurability), `thm:1.2#proof-lower-alpha-range` (S3-27(b)).

**AUTO notes recorded.** AUTO-8 on `prop:5.20`, `prop:5.20#weyl-reduction`, `prop:5.2`, `lem:5.11`, `lem:5.13` (+ `#geometry`), `rem:5.17`, `eq:5.45`, `def:Z-n`, `prop:5.19#first-moment`. AUTO-4 on `lem:5.6` and `lem:5.6#cond6` (condition 6 factor) and `lem:5.18#metric-lower/-upper` (through Lemma 4.15).

**New `ext:` IDs defined here.** `ext:hmp10-prop2.1`, `ext:mp10-thm4.27`, `ext:mww16-prop4.8`, `ext:gp19b-prop2.5`, plus `ext:standard-paley-zygmund`, `ext:standard-prokhorov`, `ext:standard-portmanteau`. Other new non-`ext` IDs for the orchestrator's dedup: `notn:5.4` (Notation 5.4), `def:S-threshold`, `def:F-C`, `def:E-lower`, `def:E-bar-nm`, `def:K-choice`, `def:Z-n`, `def:perfect-pts`, `def:nu-n`, `def:Gamma-n`, `eq:5.1`, `eq:5.45`, `eq:5.54`.

**Uncertainties.**
1. `eq:4.10` is used (slice C must define it; otherwise redirect to `lem:4.3` / `def:E-n`); same for `lem:4.4`, `lem:4.5`, `lem:4.6`, `def:H-zj`, which I assumed exist as canonical IDs.
2. `rem:5.17` and `eq:5.45` overlap (the display lives inside the remark); both kept, with the display depending on the remark.
3. Line locators inside multi-line regions (proofs, long displays) are approximate to within a few lines; the transcript garbles the underline E (E_low, K = A) and the overline E, which I read through the TeX for Lemmas 5.5-5.8 and the audit for the rest.
4. Lemma 5.6's printed proof says "conditions 2 and 6" for the Dirichlet-inner-product bound; I modelled it as conditions 2 and 5 (a misprint; S3-04 verifies condition 5); the weakened condition 6 (AUTO-4) is a separate step.
5. `thm:1.2#proof-lower-alpha-range` rests on S3-27(b) alone (I subset (-2,2) iff Q > 2, gamma-only arithmetic); the source never checks the range hypothesis of [GP19b, Prop 2.5].
6. For Prop 5.19 I recorded a measurable event Gamma but the Lean statement must carry the symbol clash fix (the constant C of Paley-Zygmund versus the F_C parameter).
7. `prop:5.19#second-moment`/`#energy-moment` model the Riemann-sum-to-integral comparison inside the step; a reviewer might want it split (S3-23(i)).
8. The positivity of `P[G^n(z)]` (needed to define nu_n) is attached to `def:nu-n` through `prop:5.1`; that edge is by NOTE, not DEPS.
9. `lem:5.15#circle-path` depends on `ext:dg-dgamma-gt-two` for e^{4 xi} < 100 although the source claims xi < 1/2; the orchestrator should confirm what the base provides (S3-14b).

**Confirmations.** No Lean evidence was sought: I did not read `LQGBallBdyDim/Internal/`, `Infrastructure/`, `.lake/`, `review/approvals/`, `tools/ref/` or `STATUS.md`, and read no Lean file at all (slice D owns no frozen anchor). No anchor ABI was edited or inferred (all `FROZEN_*` are `-`). The only file written in the repository is `graph/packets/slice-D.md`; scratch files are in `/tmp/claude-636356804/`. Nothing committed, no Lean run, no subagents.
