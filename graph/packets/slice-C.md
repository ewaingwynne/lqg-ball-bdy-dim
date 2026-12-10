# Slice C packet (L1100-L2192), extractor-C/sonnet

## Nodes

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

## Coverage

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


## Report

**Slice C, extractor-C/sonnet.**

**Source ranges read.** `source/paper.txt` L1100-L2192 in full (slice); TeX `source/arxiv-src/lqg-ball-bdy-final.tex` L1036-L1830 (formulas, §3 outline, §4.1-§4.3); `graph/EXTRACTION_SPEC.md`, `EXTRACTOR_BRIEF.md`, `ERRATA.md` (AUTO-3, AUTO-4 lines only), `INVENTORY.md` (slice C rows), `anchor-table.md` (no slice-C anchors; confirmed), `review/source-audit/S2.md` (§§0-10); `graph/packets/slice-A.md` (style and A's ext IDs only); pinned secondary `0808.1560` (DS11) L970-L1090 to identify the circle-average citation. No Lean file was read.

**Nodes (79).** 17 definitions (`def:eps-j`, `def:frakh-zj`, `def:E-zj`, `def:E-zj#cond1`..`#cond10`, `def:h-in-out`, `def:H-zj`, `def:E-z0`, `def:E-n`), 2 displays (`eq:4.8`, `eq:4.10`), 11 lemmas (4.3-4.6, 4.9-4.15), 1 proposition (`prop:4.8`, statement node only), 46 steps (including `prop:4.8#param-AKL`), 2 externals. **Edges: 224** (one EDGE per DEPS entry). No `KIND: route` nodes, no frozen anchors owned (spec §9 lists none for C).

**Coverage.** 107 `ITEM` records: the 79 slice-C inventory items plus 28 added (`inv:L1118:outline-G-properties`, `inv:L1142:eq-3.2`, `inv:L1155:outline-short-range`, `inv:L1201:outline-long-range`, `inv:L1243:eps-discussion`, `inv:L1256:parameters`, `inv:L1266:harmonic-parts-def`, `inv:L1286:def-E-zj`, `inv:L1486:in-out-motivation`, `inv:L1590:def-E-z0`, `inv:L1647:prop-4.8-discussion`, `inv:L1692:lem4.10-degenerate`, `inv:L1696:lem4.10-second-only`, `inv:L1847:cite-brownian`, `inv:L1848:cite-gaussian-tail`, `inv:L2068:eq-4.42`, `inv:L2151:eq-4.50`, and 11 proof-region items `inv:L1441:proof-4.3` ... `inv:L2116:proof-4.15`). 83 mapped to nodes, 24 EXCLUDED. Exclusions: §3 outline items (3.1, 3.2, 3.3, 3.4, the outline citations L1109 and L1145, the §3 summaries, each with the node/slice where it is proved), headings and the garbled fragments `inv:heading:L1324` and `inv:heading:L2061`, Figures 3 and 4, Remarks 4.1, 4.2, 4.7 (spec §7; no claim used only there), the proof-idea discussion after Prop 4.8, the Lemma 4.5 motivation prose, and the remark that only the second inequality of (4.13) is used. The two mechanical-inventory gaps (4.42, 4.50) were added as items.

**Cross-slice edges (to canonical IDs I do not own).** `asm:setting` (A): 25 edges. `lem:A.1` (E): 4 edges (`lem:4.4#markov-strip`, `lem:4.5#decomp`, `lem:4.11#markov-harmonic`, `lem:4.13#cond-indep`). `prop:4.8#proof` (E): 1 edge (from `prop:4.8`). Lemma A.2, `lem:6.x`, and the `ext:dfg19-*` / `ext:gp19b-*` IDs are not referenced by any slice-C node. Slice D and E should consume these canonical IDs of mine: `prop:4.8`, `prop:4.8#param-AKL`, `lem:4.9`, `lem:4.10`, `lem:4.11`, `lem:4.12`, `lem:4.13`, `lem:4.14`, `lem:4.15`, `lem:4.3`..`lem:4.6`, `def:eps-j`, `def:E-zj` and `def:E-zj#cond1`..`#cond10` (E's §6.4 events and D's use of conditions 3-6 should cite the condition nodes), `def:H-zj`, `def:E-z0`, `def:E-n`, `def:frakh-zj`, `def:h-in-out`, `eq:4.10`.

**Alternate routes.** None.

**SOURCE_GAP nodes (NOTE carries `SOURCE_GAP: <audit ID>`).** `def:E-zj#cond3` (S2-G1c), `#cond7` (S2-G1a/Q1/T2/P1), `#cond10` (S2-G1b/Q1/G12), `def:H-zj` (S2-G3), `lem:4.3` (S2-F1/G1d), `lem:4.3#inspection`, `lem:4.3#circle-in-annulus` (S2-G2/P7), `lem:4.4` (S2-F3), `lem:4.4#markov-strip` (S2-P7/T11), `#rn-strip` (S2-G4i), `#limit-eps` (S2-G4ii/G2), `lem:4.6#diam-locality` (S2-G3), `lem:4.11#cond-comparison` (S2-F1/G1a), `lem:4.11#H-cond` (S2-G12/G2), `lem:4.9#zeta-bound` (S2-G7/F1), `lem:4.13#cond-indep` (S2-G8ii), `lem:4.13#combine` (S2-G8i/iii), `lem:4.14#chi-sum` (S2-P2), `lem:4.15#decomp` (S2-G9), `lem:4.15#sum-in` (S2-T6/G3).

**New `ext:` IDs.** `ext:ds11-circleavg` (canonical per spec §5; locator `source/secondary/0808.1560/src/ldpkpzrevclean.tex#p.browniancircleaverages@L1077-L1082`, bib key chosen by me) and `ext:standard-gaussian-tail` (canonical form `ext:standard-<name>`; locator `external:standard#gaussian-tail`). No ID outside spec §5 was introduced.

**Where the spec rulings were recorded.** AUTO-3: `def:eps-j` (NOTE), plus mentions in `lem:4.3`, `lem:4.9#*`, `lem:4.13#geometry`, `prop:4.8`, `def:E-zj`. AUTO-4: `def:E-zj#cond6` (NOTE, adopted weakening; the SOURCE_CONCLUSION transcribes the printed condition), `def:E-zj`, `prop:4.8`, `lem:4.15#sum-main`, `lem:4.15#S_K`, `lem:4.15`. S2-F3 (closure of U in the unit disk): `lem:4.4` (statement fields transcribe the printed hypothesis; NOTE records the adopted `Ū ⊂ 𝔻`).

**Uncertainties.**
1. Statement fields of `lem:4.4`, `def:eps-j`, `def:E-zj#cond6` and `lem:4.14#chi-sum` transcribe the printed source, while NOTE records the adopted repair (AUTO-3/4, S2-F3, S2-P2). The orchestrator may prefer the repaired text in SOURCE_CONCLUSION.
2. Per-condition nodes `def:E-zj#condN` are `KIND: definition` (not `step`), each consumed by `def:E-zj`; `lem:4.3#inspection` bundles conditions 1-6, 8-10 because the source says only "by inspection".
3. The separated two-point case (`|z−w| ≥ ε_1`, S2-P4) is not in the source and is NOT a node; it is recorded in the NOTEs of `lem:4.10` and `lem:4.13`. Slice D's two-point consumers need it and should either request an AMEND or add a node.
4. `prop:4.8#param-AKL` is a step with DEPS `prop:4.8` for the convention "A, L as in Prop 4.8; K ≥ A free" (S2-P8). The S2-P8 remark about K's actual choice is in its NOTE (a §5 lemma label is for S3/D to confirm).
5. `prop:4.8` PROOF_SOURCE is the §6.4 conclusion range L3379-L3790 (the assembly's range, owned by E); E should check this range and the dependency `prop:4.8 -> prop:4.8#proof`.
6. Lemma 4.9's lower bound needs positivity of `P[E_{z,j} ∩ H ∩ H]` for all j, not only `o_j(1)` (S2-G7); this is on `lem:4.9#zeta-bound` as a SOURCE_GAP and depends on the repaired Prop 4.8 holding for every j ≥ 1.
7. Locators use my own stable anchors (e.g. `#lem-4.11-proof`) with line ranges from the transcript; line ranges inside long proofs (Lemmas 4.11, 4.13, 4.14, 4.15) are approximate to a few lines.
8. A scratch lint (`proof_depgraph.py --require-all-reachable --require-complete-coverage --require-initial-lean-status`, with stub nodes for `asm:setting`, `lem:A.1`, `prop:4.8#proof` and a stub root over `prop:4.8`, `lem:4.9`, `lem:4.10`, `lem:4.14`, `lem:4.15`) produced no diagnostics on slice-C nodes or on the coverage manifest, other than stub-related ones.

**Confirmations.** No Lean evidence was sought (no Lean file, `Internal/`, `Infrastructure/`, `.lake/`, `review/approvals/`, `tools/ref/` or `STATUS.md` was read; no proof body or axiom output). No anchor ABI was edited or inferred (slice C owns none). No file other than `graph/packets/slice-C.md` was written; scratch files are under `/tmp/claude-636356804/`. No commit, no Lean run, no subagents.
