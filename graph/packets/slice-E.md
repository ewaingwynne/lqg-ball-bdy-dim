# Slice E packet (L3122-L3896), extractor-E/sonnet

## Nodes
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


## Coverage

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

## Report

**Source ranges read.** paper.txt L3122-L3896 in full (§6.1-§6.4, Appendix A); TeX tex:L2672-L2690, L2745-L2760, L2931-L2960, L3056-L3082 for formulas (the transcript was legible elsewhere); `EXTRACTION_SPEC.md`, `EXTRACTOR_BRIEF.md`, `ERRATA.md`, `graph/INVENTORY.md` (slice E rows), `graph/anchor-table.md` (slice E owns no frozen anchor, so every `FROZEN_*` field is `-`), `review/source-audit/S4.md` (full), `review/source-audit/S2.md` (summary, S2-F1/F2/F3, P1/P3/P6, Q1-Q3, G1-G13, T-list); packets A, B, C for exact IDs only (slice-C condition/def/lemma nodes). Secondary TeX: only locators for the statements of DFGPS (lem-holder-upper L2317-L2332), MS17 (prop::gff_radon_nikodym L1132-L1140), GMS19 (lem-whole-plane-markov L603-L610), DMS14 (lem::c_spaces_orthogonal L2187-L2190).

**Counts.** 104 nodes: 6 external, 15 lemma, 48 step, 23 display, 5 definition (event definitions), 4 claim (Appendix A facts), 2 route, 1 application. 256 EDGE lines (DEPS + ROUTES, one each). Coverage: 121 ITEM records, 104 mapped to nodes, 17 EXCLUDED (5 headings; the two [She07] citations; 10 added exposition/background items: the eta remark, section/subsection introductions, the Lemma 6.5 idea paragraph, the appendix introduction, the zero-boundary Markov paragraph, the restriction-convention paragraph, the absolute-continuity introduction); 70 of them are the mechanical slice-E inventory items (all present), 51 are added `inv:Lnnn:slug` items (including the missing citation `[DFG+19, Lemma 3.20]` at L3176 and the unnumbered display (6.35)).

**Cross-slice edges (to IDs I do not own).** `asm:setting` (17), `def:eps-j` (4), `def:E-zj` (2), `def:E-zj#cond1`..`#cond10` (cond1 x4, cond2 x2, cond3 x2, cond4 x2, cond5 x2, cond6 x2, cond7 x3, cond8 x2, cond9 x3, cond10 x3), `def:H-zj` (5), `def:h-in-out` (3), `def:E-z0` (1), `lem:4.4` (1), `lem:4.6` (3), `ext:ds11-circleavg` (4), `ext:standard-gaussian-tail` (1). All of these IDs exist in packet A or C. I define `prop:4.8#proof` (assembly), which slice C's `prop:4.8` already points at, and `lem:6.1`..`lem:6.13`, `lem:A.1`, `lem:A.2`, `eq:6.3`-`eq:6.37` (selected), `app:A#...` for slices B/C/D to cite. Pure-GFF lemmas (6.4-6.7, A.1, A.2) do not depend on `asm:setting` (own hypotheses); metric lemmas (6.1 steps, 6.2, 6.3, the §6.4 events) do.

**Alternate routes.** `lem:6.1` has `ROUTES: lem:6.1#route-paper` (literal constant shift; `SOURCE_GAP: S4-01`) and `lem:6.1#route-bump` (adopted, AUTO-7; shares `lem:6.1#EC-positive`); `lem:6.1` has no DEPS. `lem:6.1#route-bump` carries the S4-02 zero-mean-on-dD repair in `lem:6.1#bump-choice`.

**Condition 6 (AUTO-4).** Recorded in `eq:6.37`, `prop:4.8#incl-cond6` and `prop:4.8#proof`: the conclusion (6.37) yields condition 6 only with the factor exp(xi A' T_j^{3/4}) (repair R-a of S2-F2), A' = max(A~, A'') with A~ the constant of condition 2; at j = 1 (constant K) unchanged. Condition 7 follows the S2-P1 repair (family F(A'), L = L(A')) in `lem:6.11#cond-a`, `prop:4.8#incl-cond7`, `prop:4.8#param-order`.

**SOURCE_GAP nodes (38).** App A: `app:A#circleavg-def` (S4-06, S4-G13), `app:A#circleavg-bm`, `app:A#circleavg-variance` (S4-G13), `lem:A.2#normalised` (S4-G10), `lem:A.2#zero-boundary` (S4-G11). 6.1: `lem:6.1#route-paper`, `#paper-shift`, `#paper-abscont` (S4-01), `#EC-positive` (S4-G1). 6.2/6.3: `lem:6.2#squares` (S4-G3b), `#chain-triangle` (G3c), `#measurable` (G3e), `lem:6.3#invariance` (S4-G4). 6.5/6.6: `lem:6.6#induction` (S4-04a), `eq:6.15` (S4-G7/05), `eq:6.19` (S4-G6a,b), `lem:6.5#borell-tis` (S4-G6c), `eq:6.20`, `eq:6.21`, `lem:6.5#prob-from-as` (S4-G5i), `lem:6.4#plane-ac` (S4-G12), `lem:6.4#transfer` (S4-G5ii). 6.7: `lem:6.7#orthogonal-independence`, `#bm-increments`, `#determination` (S4-G9, S4-09). §6.4: `prop:4.8#apply-6.7` (S2-G6, S2-P3), `eq:6.23` (S2-P3), `lem:6.9#choose-A` (S2-G3), `lem:6.10#markov-cond` (S2-G12, G2), `lem:6.11#cond-a`, `prop:4.8#param-order`, `prop:4.8#incl-cond7` (S2-P1), `prop:4.8#E-dagger` (S4-G4), `lem:6.13#gaussian-window`, `#bridge` (S2-G10, T8), `eq:6.37`, `prop:4.8#incl-cond6` (S2-F2), `prop:4.8#E-z0` (S2-P6).

**New ext IDs.** `ext:dfg19-lem3.20`, `ext:at07-borell-tis`, `ext:dms14-lem4.9`, `ext:ms17-prop2.9`, `ext:gms19-lem2.2` (all canonical in the spec) and the new `ext:standard-harmonic-gradient` (Lemma 6.6 m = 1; other slices may define a similar gradient-estimate external, orchestrator to deduplicate). New non-ext IDs others may want: `app:A#circleavg-def`, `app:A#invariance`, `app:A#circleavg-bm`, `app:A#circleavg-variance`, `lem:A.2#zero-boundary` (zero-boundary Cameron-Martin analogue, used by 6.4/6.5), `prop:4.8#param-order` (A, L choice; feeds slice C's `prop:4.8#param-AKL`), `prop:4.8#invariance-reduction`, `prop:4.8#zeta-choice`. Display IDs used: `eq:6.3`-`eq:6.6`, `eq:6.9`, `eq:6.14`-`eq:6.16` (covers 6.17, 6.18), `eq:6.19`-`eq:6.21`, `eq:6.22`, `eq:6.23`, `eq:6.25`, `eq:6.26` (covers 6.27), `eq:6.29`-`eq:6.31`, `eq:6.33`-`eq:6.37`; the statement displays (6.2), (6.7), (6.10)-(6.12), (6.24), (A.3) are covered by their lemma nodes; (6.28), (6.32) by `prop:4.8#E-dagger`, `prop:4.8#E-circ`.

**Uncertainties.**
1. Appendix GFF facts: the GFF definitions (A.1, A.2, MS17 §2.2) are mapped to `asm:setting`; the zero-boundary GFF and the closed-set sigma-algebra convention are covered only by notes (She07 §2.6 background excluded as feeding no root separately). If a reviewer wants a zero-boundary Markov node, it can be added as an external leaf.
2. Pure-GFF lemmas (6.4-6.7, A.1, A.2) deliberately omit `asm:setting`, following the spec's "own hypotheses" exception; a reviewer may prefer to add it.
3. The `E^in`/`E^out`/`E^dagger`/`E^circ`/`E^3` event nodes are `definition` nodes depending on the C condition nodes; whether condition 3 (`E^3`) deserves a separate event node (it is literally condition 3) is a judgement call (kept for the measurability node `eq:6.22`).
4. Conditions 1 and 2 of E_{z,j} are established jointly by E^circ, E^in b and E^out b; the "3A" constant of `prop:4.8#incl-cond1` hides the additive log 3 / log 6 offsets (absorbed since T_j >= log 19); flagged in the NOTE, not as a SOURCE_GAP.
5. `lem:6.4`/`lem:6.5` are stated for all s in (0, s_0] as printed; S4-Q3 says only s = s_0 = 1/3, r = 1/2 is used (recorded in notes).
6. Line locators inside long proof regions (e.g. the incl* steps within L3707-L3785) are approximate to a few lines; the anchors name the paragraph.
7. `prop:4.8#E-z0` restricts nothing in the statement text; the restriction to B_{1/3}(0) (S2-P6) is a NOTE, because the statement is slice C's.

**Confirmations.** No Lean evidence was sought (no `LQGBallBdyDim/Internal`, `Infrastructure`, `.lake`, `review/approvals`, `tools/ref`, `STATUS.md` read; Lean status and proof bodies never touched); no anchor ABI was edited or inferred (slice E owns no frozen anchor; all `FROZEN_*` fields are `-`); no subagents; nothing committed; the only file written is `graph/packets/slice-E.md` (scratch generator files were under /tmp/claude-636356804/E/, outside the repo).
