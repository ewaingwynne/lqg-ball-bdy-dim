# Slice D topology review (reviewer-D/sonnet)

REVIEWER: reviewer-D/sonnet
SCOPE: slice D = section 5 of the paper (paper.txt L2193-L3121); node and coverage records of `graph/packets/slice-D.md` with `EXTRACTOR: extractor-D/sonnet` (111 nodes, 127 coverage items). Context only: packets slice-A/B/C/E (cross-slice IDs resolved: all 26 external IDs exist with the right kind; no duplicate IDs; no cycle in the slice-D DEPS graph; every DEPS entry has exactly one EDGE; every EDGE locator lies inside the consumer's own STATEMENT/PROOF range).
SPANS RE-READ: source/paper.txt L2193-L2260, L2300-L2335, L2336-L2360, L2360-L2392, L2435-L2447, L2512-L2600, L2623-L2682, L2795-L2870, L2926-L2945, L3040-L3121 (raw statements and proofs; formulas cross-checked against the audit's TeX readings); review/source-audit/S3.md (whole), S2.md (S2-P4); ERRATA.md; graph/EXTRACTION_SPEC.md; graph/anchor-table.md; the frozen statements of thm_1_1_quantum_lower, thm_1_2_euclid_metric_lower, thm_1_2_quantum_both_lower, xi_gamma_mem_interval; slice-A records for the `.lower` roots, aux:thickpts-version, aux:xi-mem-interval.
TALLY: nodes 111 = 93 PASS + 18 FAIL (plus 2 new nodes proposed, F1b and F9); coverage items 127 = 127 PASS + 0 FAIL.

Points checked and found sound (no fix needed):
- AUTO-8 two-point chain: prop:5.2, lem:5.11, lem:5.13 (+#geometry), rem:5.17, eq:5.45 carry m >= 5 and Z_n in B_{eps_6}(z_0); the only node whose statement fields lack it is def:Z-n (F3). Separated case S2-P4 (|z-w| >= eps_1): NOT needed, since all distinct pairs in Z_n have |z-w| <= 2 eps_6 < eps_5 and |z-w| >= eps_{n-3}, i.e. 5 <= m <= n-3; it is neither supplied nor required (note to be recorded in F14).
- Prop 5.19 Frostman route: weak limit modelled as a SOURCE_GAP step (S3-22) beside ext:mww16-prop4.8; non-nestedness is modelled (prop:5.19#support uses the sequence characterization of def:perfect-pts); R2 measurable event Gamma = limsup Gamma_n with reverse Fatou and F_C carried (prop:5.19#limsup-event) is faithful. P is the closed cluster-point set, so the "closed X" hypothesis of the printed Frostman lemma is satisfied (ext:mp10-thm4.27 is stated without it; harmless).
- Prop 5.20: AUTO-8 sign (h + xi^{-1} log(2S/s)) recorded in #weyl-reduction; abs-cont repaired in measurable form (S3-25); the added hypothesis alpha in I is the audit's S3-26 repair and is bracketed.
- Thick parts: lem:5.18#thick uses ext:hmp10-prop2.1 via #circle-avg-modulus and the repaired exponent (S3-19); metric part via lem:4.15 (premises K, E^N(z) discharged in #N-choice, #metric-lower, #metric-upper).
- Quantum part: premise alpha in [-2,2] of ext:gp19b-prop2.5 is a separate step (#alpha-range, but see F2); X random handled pathwise (S3-27(b)).
- Frozen `.lower` companions: the assemblies thm:1.1#proof-lower and thm:1.2#proof-lower are consumed by the slice-A roots as the spec requires; the measurable event E (thm:1.2#proof-lower-event) is a SOURCE_GAP step built from Gamma intersect Omega_0 (s > S) and A_s (s <= S), intersected with the version-independence event. Thm 1.1 lower is obtained from Thm 1.2 at alpha = xi (euclid) and alpha = gamma (quantum) via aux:xi-mem-interval; the values 2 - xi Q + xi^2/2 and d_gamma - 1 are correct.
- Observation, no fix: because the slice-A `.lower` roots of the Euclidean thm 1.1 consume the combined assembly thm:1.1#proof-lower, they inherit the quantum sub-step (over-approximation required by the spec's assembly-ID convention).

## 1. Node verdicts

PASS eq:5.1
PASS def:G-n
PASS def:S-threshold
PASS def:F-C
PASS def:E-lower
PASS notn:5.4
PASS def:E-bar-nm
FAIL def:E-bar-nm#measurable-superset: SOURCE_CONCLUSION contains an ellipsis placeholder; DEPS omit def:E-zj, def:E-n and lem:4.14 although the event is built from conditions of E_{z,m}, E_3^{m-1}, E_{m+3}^n and chi(m) (Fix F4)
PASS def:K-choice
FAIL def:Z-n: SOURCE_CONCLUSION still carries the printed B_{eps_4}(z_0); AUTO-8 requires Z_n inside B_{eps_6}(z_0), and every downstream node assumes it (Fix F3)
PASS def:perfect-pts
PASS eq:5.54
PASS def:nu-n
PASS def:Gamma-n
PASS prop:5.1
PASS prop:5.2
PASS prop:5.3
PASS prop:5.3#C-monotone
PASS lem:5.5
PASS lem:5.5#FC-invariance
FAIL lem:5.5#shifted-lower: K and R discharge the premises of Lemma 5.6 (K large depending on R) and 5.7 only through def:K-choice, which is not a dependency; also omits def:E-lower, def:G-n (Fix F13)
PASS lem:5.5#rn-density
PASS lem:5.5#transfer
PASS lem:5.6
FAIL lem:5.6#unaffected: Lemma 5.6 concludes E_low^n(z; h + x phi) which includes the factor E_2^n(z) (E_low^n = E_low^1 and E_2^n); invariance of E_2^n is never claimed and eq:4.10 / def:E-n are not dependencies (Fix F12)
PASS lem:5.6#weyl-comparison
PASS lem:5.6#cond4
PASS lem:5.6#cond6
PASS lem:5.6#cond2-5
PASS lem:5.7
PASS lem:5.7#theta0-bound
PASS lem:5.7#theta-upper
PASS lem:5.7#measure-lower
PASS lem:5.7#R-choice
PASS lem:5.8
PASS lem:5.8#apply-2.5
PASS lem:5.8#cond4
PASS lem:5.9
PASS lem:5.9#determined
PASS lem:5.9#conditional
PASS lem:5.10
PASS lem:5.10#one-point
PASS lem:5.10#FC-positive
PASS lem:5.10#markov-ac
PASS lem:5.11
PASS lem:5.11#product-bound
PASS lem:5.11#support-inclusion
PASS lem:5.11#rn-two
PASS lem:5.11#transfer
PASS lem:5.12
PASS lem:5.12#inclusion
FAIL lem:5.13: statement conditions on 1_{Ebar}; the measurable superset (S3-09 gap node) is not a dependency (Fix F5)
PASS lem:5.13#geometry
PASS lem:5.13#remove-Xw
FAIL lem:5.13#first-factor: applies Lemma 5.14 with m = 1 (hypothesis Ebar^{1,1}) under Ebar^{n,m}(z); the monotone index bridge is missing (new node F9) (Fix F8)
FAIL lem:5.13#second-factor: Lemma 5.14 is applied to f in [-2,1] but the printed lemma (and lem:5.14 here) has |f| <= 1; the mismatch is only a NOTE, not a SOURCE_GAP (Fix F10)
PASS lem:5.13#product
FAIL lem:5.14: statement conditions on the hypothesis event; the measurable superset (S3-09 gap node) is not a dependency (Fix F6)
PASS lem:5.14#deriv-bound
PASS lem:5.14#measure-upper
PASS lem:5.14#circle-average
PASS lem:5.15
PASS lem:5.15#circle-path
PASS lem:5.15#concatenation
FAIL lem:5.15#delta: delta is positive only if e^{4 xi} < 100; the premise (ext:dg-dgamma-gt-two, S3-14b) is attached to circle-path, not to the step that consumes it (Fix F11)
PASS lem:5.16
FAIL lem:5.16#one-point-upper: conditions on 1_{Ebar^{n,1}} without the S3-09 superset edge; applies Lemma 5.14 (hypothesis Ebar^{1,1}) under Ebar^{n,1} with no node for the index-monotonicity bridge (Fix F7)
PASS lem:5.16#rn-upper
FAIL rem:5.17: pair geometry (m <= n-3, |z-w| <= 2 eps_6 < eps_5) is computed from the scales; def:eps-j is not a dependency (Fix F19)
PASS eq:5.45
PASS lem:5.18
PASS lem:5.18#in-sphere
PASS lem:5.18#circle-avg-modulus
PASS lem:5.18#circle-avg-transfer
FAIL lem:5.18#thick: uses G^n(z) implies E^n(z) to apply Lemma 4.14 but def:G-n is not a dependency (Fix F18)
PASS lem:5.18#N-choice
PASS lem:5.18#metric-lower
PASS lem:5.18#metric-upper
PASS lem:5.18#metric-thick
FAIL prop:5.19: no node discharges the premises of the Frostman application (nontrivial finite measure, finite energy, supported on P) and delivers dim_H P >= Delta together with F_C; the closing paragraph L3072-L3075 is absent (Fix F1)
PASS prop:5.19#exponent-ineq
PASS prop:5.19#energy-method
PASS prop:5.19#first-moment
FAIL prop:5.19#second-moment: sums over the lattice Z_n (counting/Riemann sum) without def:Z-n; NOTE implies a far-pair case (S2-P4) that is neither needed (all pairs have m >= 5 once Z_n is in B_{eps_6}) nor supplied (Fix F14)
FAIL prop:5.19#energy-moment: sums over the lattice Z_n without def:Z-n (Fix F15)
PASS prop:5.19#paley-zygmund
PASS prop:5.19#gamma-n
PASS prop:5.19#limsup-event
FAIL prop:5.19#weak-limit: the total mass bound (S3-17(c)) uses I_Delta(nu_n) <= C and the compact support of nu_n (def:nu-n, def:Z-n) and the energy (eq:5.54), none of which are dependencies (Fix F16)
PASS prop:5.19#finite-energy
PASS prop:5.19#support
PASS prop:5.20
PASS prop:5.20#large-s
PASS prop:5.20#weyl-reduction
FAIL prop:5.20#abs-cont: uses F_{2S}(h+psi), thick-point locality/version of h+psi and the metric thick points, but omits def:F-C, def:metricThickPts and aux:thickpts-version (Fix F17)
PASS thm:1.2#proof-lower-event
PASS thm:1.2#proof-lower-euclid
FAIL thm:1.2#proof-lower-alpha-range: the [GP19b, Prop 2.5] range check alpha_max < 2 needs xi in (0,2), i.e. d_gamma > gamma/2; DEPS is empty although ext:dg-dgamma-gt-two supplies it (Fix F2)
PASS thm:1.2#proof-lower-quantum
PASS thm:1.2#proof-lower
PASS thm:1.1#proof-lower-monotone
PASS thm:1.1#proof-lower-euclid
PASS thm:1.1#proof-lower-quantum
PASS thm:1.1#proof-lower
PASS ext:hmp10-prop2.1
PASS ext:mp10-thm4.27
PASS ext:mww16-prop4.8
PASS ext:gp19b-prop2.5
PASS ext:standard-paley-zygmund
PASS ext:standard-prokhorov
PASS ext:standard-portmanteau

## 2. Coverage verdicts

PASS inv:heading:L2193
PASS inv:heading:L2307
PASS inv:heading:L2518
PASS inv:heading:L2827
PASS inv:eq:5.1
PASS inv:eq:5.2
PASS inv:proposition:5.1
PASS inv:eq:5.3
PASS inv:proposition:5.2
PASS inv:eq:5.4
PASS inv:proposition:5.3
PASS inv:eq:5.5
PASS inv:notation:5.4
PASS inv:eq:5.6
PASS inv:lemma:5.5
PASS inv:eq:5.7
PASS inv:eq:5.8
PASS inv:lemma:5.6
PASS inv:proof:L2337
PASS inv:eq:5.9
PASS inv:lemma:5.7
PASS inv:eq:5.10
PASS inv:lemma:5.8
PASS inv:eq:5.11
PASS inv:eq:5.12
PASS inv:proof:L2380
PASS inv:eq:5.13
PASS inv:proof:L2391
PASS inv:eq:5.14
PASS inv:eq:5.15
PASS inv:eq:5.16
PASS inv:eq:5.17
PASS inv:lemma:5.9
PASS inv:eq:5.18
PASS inv:lemma:5.10
PASS inv:eq:5.19
PASS inv:proof:L2453
PASS inv:proof:L2463
PASS inv:proof:L2472
PASS inv:eq:5.20
PASS inv:eq:5.21
PASS inv:eq:5.22
PASS inv:proof:L2515
PASS inv:lemma:5.11
PASS inv:eq:5.23
PASS inv:eq:5.24
PASS inv:lemma:5.12
PASS inv:eq:5.25
PASS inv:proof:L2547
PASS inv:eq:5.26
PASS inv:lemma:5.13
PASS inv:eq:5.27
PASS inv:lemma:5.14
PASS inv:eq:5.28
PASS inv:proof:L2584
PASS inv:eq:5.29
PASS inv:eq:5.30
PASS inv:lemma:5.15
PASS inv:proof:L2629
PASS inv:eq:5.31
PASS inv:figure:5
PASS inv:proof:L2683
PASS inv:eq:5.32
PASS inv:eq:5.33
PASS inv:eq:5.34
PASS inv:proof:L2719
PASS inv:eq:5.35
PASS inv:eq:5.36
PASS inv:eq:5.37
PASS inv:eq:5.38
PASS inv:eq:5.39
PASS inv:proof:L2797
PASS inv:lemma:5.16
PASS inv:eq:5.40
PASS inv:proof:L2810
PASS inv:eq:5.41
PASS inv:eq:5.42
PASS inv:proof:L2825
PASS inv:eq:5.43
PASS inv:eq:5.44
PASS inv:remark:5.17
PASS inv:eq:5.45
PASS inv:lemma:5.18
PASS inv:eq:5.46
PASS inv:proof:L2868
PASS inv:cite:L2871:HMP10
PASS inv:eq:5.47
PASS inv:eq:5.48
PASS inv:eq:5.49
PASS inv:eq:5.50
PASS inv:eq:5.51
PASS inv:eq:5.52
PASS inv:proposition:5.19
PASS inv:eq:5.53
PASS inv:proof:L2935
PASS inv:eq:5.54
PASS inv:cite:L2940:MP10
PASS inv:cite:L2944:Bef08
PASS inv:eq:5.55
PASS inv:eq:5.56
PASS inv:eq:5.58
PASS inv:cite:L3047:MWW16
PASS inv:eq:5.59
PASS inv:proposition:5.20
PASS inv:eq:5.60
PASS inv:proof:L3080
PASS inv:eq:5.61
PASS inv:proof:L3105
PASS inv:cite:L3112:GP19b
PASS inv:proof:L3118
PASS inv:L2201:parameter-recall
PASS inv:L2232:frostman-remark
PASS inv:L2244:prop53-motivation
PASS inv:L2258:proof-outline
PASS inv:L2365:K-independence
PASS inv:L2430:K-choice
PASS inv:L2837:perfect-point-char
PASS inv:L2871:thick-part
PASS inv:L2890:metric-thick-part
PASS inv:L2996:eq-5.57
PASS inv:L3046:frostman-glue
PASS inv:L3050:paley-zygmund
PASS inv:L3063:gamma-limsup
PASS inv:L3064:prokhorov-limit
PASS inv:L3084:ball-containment
PASS inv:L3095:abs-cont-paragraph
PASS inv:L2686:geometry-claim

## 3. Fixes

Existing EDGE lines of a node are retained unless stated; below, only changed fields and the new/changed EDGE lines are given (a complete DEPS list is always given when DEPS changes).

### F1 prop:5.19
Add one dependency on the new node F1b. The other DEPS and their EDGE lines are unchanged.

```
DEPS: asm:setting, def:S-threshold, def:K-choice, def:perfect-pts, def:Gamma-n, prop:5.19#energy-method, prop:5.19#first-moment, prop:5.19#second-moment, prop:5.19#energy-moment, prop:5.19#paley-zygmund, prop:5.19#gamma-n, prop:5.19#limsup-event, prop:5.19#weak-limit, prop:5.19#finite-energy, prop:5.19#support, prop:5.19#exponent-ineq, prop:5.19#dim-conclusion
EDGE: prop:5.19#dim-conclusion | source/paper.txt#proof-prop-5.19@L3072-L3075 | closing sentence: with positive probability dim_H P >= Delta and F_C occurs
```

### F1b new prop:5.19#dim-conclusion
```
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
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Application step discharging the premises of prop:5.19#energy-method (nontrivial finite measure, finite energy, supported on X). P is the closed cluster-point set of def:perfect-pts, so the printed hypothesis "X closed" also holds.
```

### F2 thm:1.2#proof-lower-alpha-range
```
SOURCE_HYPOTHESES: alpha in (xi - sqrt(4 - 2 xi Q + xi^2), xi + sqrt(4 - 2 xi Q + xi^2)); Q = 2/gamma + gamma/2 > 2 for gamma in (0,2); xi = gamma/d_gamma in (0,2) (d_gamma > 2)
DEPS: ext:dg-dgamma-gt-two
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#thm1.2-proof-lower@L3109-L3117 | alpha_max < 2 iff Q > 2 only when 0 < xi < 2, i.e. d_gamma > gamma/2, supplied by d_gamma > 2
```

### F3 def:Z-n
```
SOURCE_CONCLUSION: Z_n := (eps_{n-3} Z^2) intersect B_{eps_6}(z_0) [AUTO-8, S3-13; printed B_{eps_4}(z_0)]; Z'_n := { z in Z_n : G^n(z) occurs }; consequently every pair of distinct points of Z_n has |z-w| <= 2 eps_6 < eps_5 and |z-w| >= eps_{n-3}
```

### F4 def:E-bar-nm#measurable-superset
```
SOURCE_CONCLUSION: a measurable event Hbar^{n,m}(z) := E_3^{m-1}(z) intersect E_{m+3}^n(z) intersect C4 intersect CIRC, where C4 is condition 4 of E_{z,m} with constant e^{-2 xi} A^{-1} in place of A^{-1} (S3-08(a)) and CIRC is the bound abs(h_{eps_m}(z) - alpha log eps_m^{-1}) <= (chi(m)+1) log eps_m^{-1} (chi from Lemma 4.14), together with the path of condition 3 of E_{z,m} in the constant form used by Lemma 5.15 (S3-09, S3-14(c)); such that (i) E^n(z; h~) implies Hbar^{n,m}(z) whenever h~ - h is the shift of Lemma 5.11, (ii) Hbar^{n,m}(z) is contained in E_3^{m-1}(z) intersect E_{m+3}^n(z), (iii) Hbar carries every consequence of Ebar^{n,m}(z) used in Lemmas 5.12-5.15
DEPS: def:E-bar-nm, lem:4.3, def:E-zj, def:E-n, lem:4.14
EDGE: def:E-bar-nm | source/paper.txt#eq-5.24@L2531-L2537 | Hbar replaces Ebar
EDGE: lem:4.3 | source/paper.txt#eq-5.24@L2531-L2537 | measurability of E_j^n(z) and of conditions of E_{z,m}
EDGE: def:E-zj | source/paper.txt#eq-5.24@L2531-L2537 | conditions 3 and 4 of E_{z,m} enter the definition of Hbar
EDGE: def:E-n | source/paper.txt#eq-5.24@L2531-L2537 | E_3^{m-1}(z) and E_{m+3}^n(z) are partial multiscale events
EDGE: lem:4.14 | source/paper.txt#eq-5.24@L2531-L2537 | the circle-average bound with chi(m)
```

### F5 lem:5.13
```
DEPS: asm:setting, def:E-bar-nm, def:E-bar-nm#measurable-superset, lem:5.13#geometry, lem:5.13#remove-Xw, lem:5.13#first-factor, lem:5.13#second-factor, lem:5.13#product
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#lem-5.13@L2558-L2570 | the conditional probability given h on the event Ebar^{n,m}(z) intersect Ebar^{n,m}(w) needs Ebar measurable (Hbar)
```

### F6 lem:5.14
```
DEPS: asm:setting, def:E-bar-nm, def:E-bar-nm#measurable-superset, lem:5.14#deriv-bound, lem:5.14#measure-upper, lem:5.14#circle-average
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#lem-5.14@L2576-L2583 | the conditional probability given h on the event Ebar^{m,m}(z) needs Ebar measurable (Hbar)
```

### F7 lem:5.16#one-point-upper
```
DEPS: lem:5.14, def:E-bar-nm, def:E-bar-nm#measurable-superset, lem:5.14#hyp-monotone, lem:5.12#inclusion
EDGE: lem:5.14 | source/paper.txt#eq-5.41@L2810-L2813 | (5.41) is Lemma 5.14 with m = 1
EDGE: def:E-bar-nm | source/paper.txt#eq-5.41@L2813-L2817 | E^n(z; h~) implies Ebar^{n,1}(z)
EDGE: def:E-bar-nm#measurable-superset | source/paper.txt#eq-5.41@L2810-L2817 | the bound is conditioned on 1_{Ebar^{n,1}(z)}, which must be measurable
EDGE: lem:5.14#hyp-monotone | source/paper.txt#eq-5.41@L2810-L2813 | Lemma 5.14 has hypothesis Ebar^{1,1}(z), here applied under Ebar^{n,1}(z)
EDGE: lem:5.12#inclusion | source/paper.txt#eq-5.41@L2813-L2817 | Ebar^{n,1} is contained in E_3^0 intersect E_4^n (S3-10(b) repair of (5.42))
```

### F8 lem:5.13#first-factor
```
DEPS: lem:5.14, lem:5.13#remove-Xw, lem:5.14#hyp-monotone
EDGE: lem:5.14#hyp-monotone | source/paper.txt#eq-5.33@L2696-L2701 | Lemma 5.14 with m = 1 needs Ebar^{1,1}(z), obtained from Ebar^{n,m}(z)
```

### F9 new lem:5.14#hyp-monotone
```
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
EXTRACTOR: extractor-D/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotonicity claim used in a reduction (spec section 6). Lemmas 5.14 and 5.15 are stated under Ebar^{m,m}(z) but Lemma 5.16 (m = 1) and Lemma 5.13 (first factor, m = 1) apply them under Ebar^{n,1}(z) and Ebar^{n,m}(z); the source never says so. Unlabeled bridge, no audit finding.
```

### F10 lem:5.13#second-factor
```
NOTE: SOURCE_GAP: S3-11 and S3-08(b). Lemma 5.14 as printed (and as lem:5.14 records it) has f with values in [-1,1]; here it is applied to h' = h + X_z phi_{z,1} with f' = f - X_z phi_{z,1} in [-2,1], so the lemma is needed in the L0 = 2 form (constants change by e^{O(xi)}), which the source does not state. The printed hypothesis Ebar^{n,m+2}(w) is also replaced by Ebar^{n,m}(w) with n >= m+2 (the events are not nested). Checked numerically: log((m+1)(m+2))/log(1/eps_m) = 0.47, 0.25, 0.087, 0.025 at m = 3, 10, 30, 100.
```

### F11 lem:5.15#delta
```
DEPS: lem:5.15#concatenation, asm:setting, ext:dg-dgamma-gt-two
EDGE: ext:dg-dgamma-gt-two | source/paper.txt#proof-lem-5.15@L2672-L2682 | delta = (1 - e^{4 xi}/100) e^{-xi} D_h(...) is positive only if e^{4 xi} < 100; the printed xi < 1/2 is replaced by xi < 1 from d_gamma > 2 (S3-14b)
```

### F12 lem:5.6#unaffected
```
SOURCE_CONCLUSION: each of conditions 1, 3, 7, 8, 9, 10 of E_{z,1}, the events E_{z,0}, H^out_{z,0}, H^in_{z,0}, and the factor E_2^n(z) of E_low^n(z) = E_low^1(z) intersect E_2^n(z), occurs for h iff it occurs for h + x phi_{z,1}, for every x in R
DEPS: def:E-zj, def:H-zj, def:E-n, lem:4.4, lem:4.5, lem:4.6, eq:4.10
EDGE: def:E-n | source/paper.txt#proof-lem-5.6@L2337-L2346 | E_low^n(z) = E_low^1(z) intersect E_2^n(z): Lemma 5.6 concludes for the whole E^n(z; h + x phi)
EDGE: eq:4.10 | source/paper.txt#proof-lem-5.6@L2337-L2346 | E_2^n(z) is determined by h on A_{eps_n,eps_1}(z), where phi_{z,1} vanishes and h_{eps_1}(z) is unchanged
NOTE: SOURCE_GAP: S3-04 (G) for conditions 7 and 10, as before (the paper uses Lemma 4.4 for condition 7 and never mentions condition 10; fix everywhere-defined measurable versions, show invariance for all x simultaneously, Weyl scaling simultaneous in x; about 150-250 lines on top of S2). Additionally the source proof never states that E_2^n(z) is unaffected (the lemma concludes E^n(z; h + x phi) but the proof treats only E_{z,1}, E_{z,0}, H^out, H^in); this is supplied only by (4.10) and recorded here as part of the same gap.
```

### F13 lem:5.5#shifted-lower
```
DEPS: lem:5.7, lem:5.6, lem:5.9, lem:5.5#FC-invariance, notn:5.4, asm:setting, def:K-choice, def:E-lower, def:G-n
EDGE: def:K-choice | source/paper.txt#proof-lem-5.5@L2473-L2476 | K = K(R, alpha, gamma) with R from Lemma 5.7 discharges the premise of Lemma 5.6 (K large depending on R)
EDGE: def:E-lower | source/paper.txt#proof-lem-5.5@L2472-L2484 | the truncation event E_low^n(z) on which Lemmas 5.6 and 5.7 apply
EDGE: def:G-n | source/paper.txt#proof-lem-5.5@L2481-L2484 | G^n(z; h~) contains G_{z,n}(h~) intersect E_low^n(z)
```

### F14 prop:5.19#second-moment
```
DEPS: prop:5.1, eq:5.45, def:nu-n, def:Z-n, prop:5.19#exponent-ineq
EDGE: def:Z-n | source/paper.txt#eq-5.57@L2963-L2975 | the sums run over the lattice points z, w in Z_n, counted against the integral over D x D
NOTE: Step (second-moment estimate; Riemann-sum to integral comparison). S3-23(i)-(ii): off-diagonal sum <= eps_{n-3}^4 sum abs(z-w)^{-kappa-o} <~ integral of abs(u-v)^{-kappa-o} over D x D with kappa = alpha^2/2 + xi(Q-alpha) < 2, where o is a deterministic rate and m = m(abs(z-w)) >= 5; diagonal: #Z_n eps_{n-3}^4 P[G^n]^{-1} ~ eps_n^{2-alpha^2/2-beta+o(1)} bounded since alpha^2/2 + beta < 2. No separated case (S2-P4, abs(z-w) >= eps_1) occurs: Z_n is inside B_{eps_6}(z_0), so every distinct pair has abs(z-w) <= 2 eps_6 < eps_5, and no far-pair estimate is needed or supplied. This display (5.57) is not in the mechanical inventory.
```

### F15 prop:5.19#energy-moment
```
DEPS: prop:5.1, eq:5.45, eq:5.54, def:nu-n, def:Z-n, prop:5.19#exponent-ineq
EDGE: def:Z-n | source/paper.txt#eq-5.58@L3004-L3010 | the energy sum runs over lattice points z, w in Z_n
```

### F16 prop:5.19#weak-limit
```
DEPS: def:Gamma-n, ext:standard-prokhorov, ext:mww16-prop4.8, def:nu-n, def:Z-n, eq:5.54
EDGE: def:nu-n | source/paper.txt#proof-prop-5.19@L3064-L3070 | nu_n supported on cells inside a fixed compact set, so Prokhorov applies
EDGE: def:Z-n | source/paper.txt#proof-prop-5.19@L3064-L3070 | the cells lie in a ball of diameter <= 4 eps_4 (indeed inside B_{eps_6}(z_0) plus a cell)
EDGE: eq:5.54 | source/paper.txt#proof-prop-5.19@L3064-L3070 | total mass nu_n(C)^2 <= diam^Delta I_Delta(nu_n) <= C (S3-17(c)) bounds the mass uniformly
```

### F17 prop:5.20#abs-cont
```
DEPS: lem:A.2, prop:5.20#weyl-reduction, prop:5.20#large-s, asm:setting, def:F-C, def:metricThickPts, aux:thickpts-version
EDGE: def:F-C | source/paper.txt#proof-prop-5.20@L3095-L3104 | F_{2S}(h + psi) holds on A_s, which gives the ball containment
EDGE: def:metricThickPts | source/paper.txt#proof-prop-5.20@L3095-L3104 | T-hat^alpha agrees for h and h + psi on B_{7/8}(0) (invariance under D -> lambda D, locality)
EDGE: aux:thickpts-version | source/paper.txt#proof-prop-5.20@L3095-L3104 | the circle-average version of h + psi is H + circleAvg psi; T^alpha is version independent
```

### F18 lem:5.18#thick
```
DEPS: lem:4.14, lem:5.18#circle-avg-transfer, def:perfect-pts, aux:thickpts-version, def:G-n
EDGE: def:G-n | source/paper.txt#eq-5.49@L2879-L2883 | z in Z'_n means G^n(z) occurs, hence E^n(z), the event of Lemma 4.14
```

### F19 rem:5.17
```
DEPS: def:Z-n, prop:5.2, def:eps-j
EDGE: def:eps-j | source/paper.txt#rem-5.17@L2843-L2856 | the ratios eps_{m+1}/eps_{m+2} = m+2 and the bounds eps_{n-3} >= eps_{n-2}, 2 eps_6 < eps_5 decide the range of m
```
