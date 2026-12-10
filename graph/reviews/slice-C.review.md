# Slice C topology review (reviewer-C/sonnet)

REVIEWER: reviewer-C/sonnet

Scope: slice C, nodes and coverage records with `EXTRACTOR: extractor-C/sonnet` in `graph/packets/slice-C.md` (paper.txt L1100-L2192, section 3 outline and section 4). Context only: slice-A/B/D/E packets, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md`/`inventory.json`, `review/source-audit/S2.md`, `ERRATA.md` (AUTO-3, AUTO-4 lines).

Spans re-read: source/paper.txt L1100-L2192 in full; paper.txt L3100-L3125 (thm 1.1/1.2 lower-bound proofs, to check the section 3 exclusions); TeX L1336, L1359 (Lemma 4.5/4.6 proofs); S2 sections 1-5 and 8; slice D `prop:5.2`, `prop:5.3`, `rem:5.17`, `thm:1.1#proof-lower` and the AUTO-8 notes, slice E `prop:4.8#proof`, `lem:A.1`.

Tally: nodes 79 reviewed: 64 PASS, 15 FAIL (F1-F15). Coverage items 107 reviewed: 96 PASS, 11 FAIL (F16-F26, all one defect: the 11 proof-region inventory ids are missing and replaced by invented ids).

## 0. Cross-cutting findings

1. AUTO-3 / AUTO-4 convention. `def:eps-j`, `def:E-zj#cond6`, `lem:4.4` (S2-F3) and `lem:4.14#chi-sum` (S2-P2) transcribe the printed statement in the SOURCE_* fields and put the adopted repair in NOTE, labelled "as printed". This is consistent across all four nodes and matches EXTRACTION_SPEC section 3 ("record it ... as a NOTE"). AUTO-3 appears in `def:eps-j`, `def:E-zj`, `lem:4.3`, the 4.9 steps, `lem:4.13#geometry` and `prop:4.8`; AUTO-4 appears in `def:E-zj`, `cond6`, `prop:4.8`, `lem:4.15#sum-main`, `#S_K` and `lem:4.15` (every node whose proof uses condition 6). No node states the repaired text as if printed. Verdict: consistent; no field change required. A Lean consumer must read NOTE, which is the extractor's stated convention.
2. Separated two-point case (S2-P4). The source states Lemma 4.10 and 4.13 only for |z-w| in [eps_{m+1}, eps_m], m in N. Slice D (AUTO-8) takes Z_n inside B_{eps_6}(z_0), so every pair has m >= 5 and `prop:5.2`/`lem:5.12` consume only `lem:4.10` (second inequality). No D or E node needs a case |z-w| >= eps_1, and a node for it would feed no root (spec section 1). So no node is missing; the NOTEs of `lem:4.10`/`lem:4.13` that say it is "needed by section 5 (slice D)" are stale (F7, F13). One loose end for slice D, not C: the NOTE of D's `eq:5.57` mentions "far pairs bounded by a constant", which is vacuous under AUTO-8; D's reviewer should confirm.
3. Section 3 exclusions. (3.1), (3.2), (3.3), (3.4), the outline citations and the G^n(z) outline are all mapped to D nodes that exist (`thm:1.2#proof-lower`, `prop:5.1`, `prop:5.2`, `lem:5.18`, `ext:gp19b-prop2.5`, `ext:mp10-thm4.27`). The deduction "Thm 1.1 lower bound from Thm 1.2 with alpha = xi, gamma" (L1109-L1112) is proved again at paper.txt L3118-L3121 and is carried by D's `thm:1.1#proof-lower`. No claim is proved only in section 3.
4. Measurability/conditioning. Lemma 4.3 is bundled ("by inspection") into one step for conditions 1-6, 8-10, which is source-faithful; the three non-measurable-as-printed conditions (3, 7, 10) carry SOURCE_GAP notes on their definition nodes and condition 7 has its own step. Accepted, except the trace-determination edge (F1, F2). Lemmas 4.4-4.6 are adequately decomposed; the Markov property for the zero-boundary GFF is folded into `lem:A.1` (slice E excludes it as background), accepted.
5. C/E split of Prop 4.8: `prop:4.8` (C) -> `prop:4.8#proof` (E) with identical PROOF_SOURCE L3379-L3790; E consumes `def:E-zj#condN`, `def:H-zj`, `def:h-in-out`, `lem:4.4`, `lem:4.6`, `def:eps-j` with existing ids; no cycle (lem:4.4, lem:4.6 do not reach `prop:4.8`). `prop:4.8#param-AKL` -> `prop:4.8` is the only route from lemmas 4.9-4.15 to Prop 4.8. D consumers (`lem:4.3`, `lem:4.9`-`lem:4.15`, `eq:4.10`, `def:E-n`, ...) resolve to existing C ids.

## 1. Node verdicts

PASS def:eps-j
PASS def:frakh-zj
PASS def:E-zj#cond1
PASS def:E-zj#cond2
PASS def:E-zj#cond3
PASS def:E-zj#cond4
PASS def:E-zj#cond5
PASS def:E-zj#cond6
FAIL def:E-zj#cond7: unnecessary edge to def:frakh-zj: condition 7 as printed never mentions the harmonic part; the edge locator cites Lemma 4.11, not the consumer use site (F3)
FAIL def:E-zj#cond8: missing direct dep def:eps-j (B_{eps_j/2}, eps_j in the statement), inconsistent with the other condition nodes (F4)
PASS def:E-zj#cond9
PASS def:E-zj#cond10
PASS def:E-zj
PASS def:h-in-out
PASS def:H-zj
PASS def:E-z0
PASS eq:4.8
PASS def:E-n
PASS eq:4.10
PASS lem:4.4
PASS lem:4.4#markov-strip
PASS lem:4.4#rn-strip
PASS lem:4.4#limit-eps
PASS lem:4.3
FAIL lem:4.3#inspection: missing direct dep lem:4.3#circle-in-annulus: conditions 8 and 9 need the trace on the inner circle dB_{eps_j}(z) and on dB_{eps_{j-1}/3}(z) to be determined by the annulus field, which the source asserts only inside the "by inspection" sentence (F1)
PASS lem:4.3#cond7
FAIL lem:4.3#circle-in-annulus: covers only the outer circle dB_{eps_{j-1}/3}(z); the inner circle dB_{eps_j}(z) (conditions 8, 9) is not exposed and carries no SOURCE_GAP (F2)
PASS lem:4.5
FAIL lem:4.5#decomp: NOTE falsely claims the printed proof swaps h^in/h^out; the printed text (tex L1336, txt L1514) already pairs h^out with frak h^in as the node does (F5)
PASS lem:4.6
PASS lem:4.6#diam-locality
PASS prop:4.8
PASS prop:4.8#param-AKL
PASS lem:4.11#sigma-eq
PASS lem:4.11#markov-harmonic
PASS lem:4.11#rn-bound
PASS lem:4.11#cond-comparison
FAIL lem:4.11#upper: missing direct dep def:E-n: the proof uses the inclusions E_{m+1}^n subset E_{m+2}^n cap E_{z,m+1} subset E_{m+2}^n (L1747-L1749) (F8)
FAIL lem:4.11#H-cond: missing direct dep def:H-zj: the argument that H^out_{z,m}, H^in_{z,m} are functions of h^out, h^in (L1755-L1757) uses the definition (4.6) (F9)
PASS lem:4.11#H-union
PASS lem:4.11#lower
PASS lem:4.11
PASS lem:4.12#inclusions
FAIL lem:4.12#ratio: SOURCE_HYPOTHESES adds "P[E^m(z)] > 0", which is not in the source statement and is not needed for (4.24)/(4.25) (both sides vanish if P[E^m]=0); the positivity issue belongs in a SOURCE_GAP NOTE (F10)
PASS lem:4.12
PASS lem:4.9#cond1-prob
PASS lem:4.9#cond1-indep
PASS lem:4.9#upper
PASS lem:4.9#iterate-split
PASS lem:4.9#zeta-bound
PASS lem:4.9#lower-zeta
PASS lem:4.9#zeta-limit
PASS lem:4.9
PASS lem:4.13#geometry
FAIL lem:4.13#msrble: SOURCE_HYPOTHESES restates the conclusion (the five events lie in the stated sigma-algebras); real hypotheses z,w in B_{1/3}(0), |z-w| in [eps_{m+1},eps_m] are missing (F11)
PASS lem:4.13#cond-indep
PASS lem:4.13#apply-4.11
FAIL lem:4.13#combine: missing direct dep def:E-n for the final inclusion E_{m+3}^n subset E_{m+4}^n cap E_{z,m+3} (L1994-L1996) (F12)
FAIL lem:4.13: transitive edge to lem:4.13#geometry (reached via combine -> cond-indep/msrble -> geometry); NOTE also claims the separated case is needed by slice D (see F7) (F13)
PASS lem:4.10#inclusion
FAIL lem:4.10#small-n: "easy consequence of Lemma 4.9" hides a bridge: the middle term of (4.13) for n<m+5 still needs P[E_3^{m-1}] <~ P[E^{m-1}]/P[E^2] (Lemma 4.12 / (4.36)) and the eps_{m+4} = eps_m^{1+o(1)} comparison; missing deps lem:4.12, def:eps-j and SOURCE_GAP (F6)
PASS lem:4.10#chain
PASS lem:4.10#ratios
PASS lem:4.10#exponent
FAIL lem:4.10: NOTE says the separated case |z-w| >= eps_1 is needed by slice D; after AUTO-8 (Z_n inside B_{eps_6}(z_0), every pair has m >= 5) no D node consumes it, so no node is to be added; NOTE must say so (F7)
PASS lem:4.14#chi-sum
PASS lem:4.14#cond2-range
FAIL lem:4.14#intermediate-annuli: missing dep def:E-z0: for j = 0 the bound on frak h^out_{z,0} comes from condition 9 of E_{z,0}, not of E_{z,j} (F14)
PASS lem:4.14#combine-sup
PASS lem:4.14
PASS lem:4.15#lower
PASS lem:4.15#decomp
PASS lem:4.15#sum-main
PASS lem:4.15#sum-in
FAIL lem:4.15#sum-out: missing dep def:E-z0: for j = m = 0 (used by lem:4.15#S_K) the bound on frak h^out_{z,0} is condition 9 of E_{z,0} (F15)
PASS lem:4.15#S_K
PASS lem:4.15
PASS ext:ds11-circleavg
PASS ext:standard-gaussian-tail

## 2. Coverage verdicts

PASS inv:heading:L1100
PASS inv:eq:3.1
PASS inv:cite:L1109:GP19b
PASS inv:cite:L1145:MP10
PASS inv:eq:3.3
PASS inv:eq:3.4
PASS inv:heading:L1238
PASS inv:heading:L1239
PASS inv:eq:4.1
PASS inv:remark:4.1
PASS inv:eq:4.2
PASS inv:heading:L1324
PASS inv:figure:3
PASS inv:eq:4.3
PASS inv:eq:4.4
PASS inv:remark:4.2
PASS inv:lemma:4.3
PASS inv:lemma:4.4
PASS inv:eq:4.5
PASS inv:lemma:4.5
PASS inv:eq:4.6
PASS inv:lemma:4.6
PASS inv:remark:4.7
PASS inv:eq:4.7
PASS inv:eq:4.8
PASS inv:eq:4.9
PASS inv:eq:4.10
PASS inv:proposition:4.8
PASS inv:eq:4.11
PASS inv:heading:L1664
PASS inv:lemma:4.9
PASS inv:eq:4.12
PASS inv:lemma:4.10
PASS inv:eq:4.13
PASS inv:lemma:4.11
PASS inv:eq:4.14
PASS inv:eq:4.15
PASS inv:eq:4.16
PASS inv:eq:4.17
PASS inv:eq:4.18
PASS inv:eq:4.19
PASS inv:eq:4.20
PASS inv:eq:4.21
PASS inv:eq:4.22
PASS inv:eq:4.23
PASS inv:lemma:4.12
PASS inv:eq:4.24
PASS inv:eq:4.25
PASS inv:eq:4.26
PASS inv:eq:4.27
PASS inv:lemma:4.13
PASS inv:eq:4.28
PASS inv:eq:4.29
PASS inv:eq:4.30
PASS inv:figure:4
PASS inv:eq:4.31
PASS inv:eq:4.32
PASS inv:eq:4.33
PASS inv:eq:4.34
PASS inv:eq:4.35
PASS inv:eq:4.36
PASS inv:eq:4.37
PASS inv:heading:L2035
PASS inv:lemma:4.14
PASS inv:eq:4.38
PASS inv:eq:4.39
PASS inv:eq:4.40
PASS inv:heading:L2061
PASS inv:eq:4.41
PASS inv:eq:4.43
PASS inv:eq:4.44
PASS inv:eq:4.45
PASS inv:lemma:4.15
PASS inv:eq:4.46
PASS inv:eq:4.47
PASS inv:eq:4.48
PASS inv:eq:4.49
PASS inv:eq:4.51
PASS inv:eq:4.52
PASS inv:L1118:outline-G-properties
PASS inv:L1142:eq-3.2
PASS inv:L1155:outline-short-range
PASS inv:L1201:outline-long-range
PASS inv:L1243:eps-discussion
PASS inv:L1256:parameters
PASS inv:L1266:harmonic-parts-def
PASS inv:L1286:def-E-zj
FAIL inv:L1441:proof-4.3: inventory id is `inv:proof:L1447` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F16)
FAIL inv:L1462:proof-4.4: inventory id is `inv:proof:L1462` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F17)
PASS inv:L1486:in-out-motivation
FAIL inv:L1514:proof-4.5: inventory id is `inv:proof:L1514` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F18)
FAIL inv:L1557:proof-4.6: inventory id is `inv:proof:L1557` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F19)
PASS inv:L1590:def-E-z0
PASS inv:L1647:prop-4.8-discussion
PASS inv:L1692:lem4.10-degenerate
PASS inv:L1696:lem4.10-second-only
FAIL inv:L1722:proof-4.11: inventory id is `inv:proof:L1722` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F20)
FAIL inv:L1830:proof-4.12: inventory id is `inv:proof:L1830` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F21)
FAIL inv:L1847:proof-4.9: inventory id is `inv:proof:L1847` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F22)
FAIL inv:L1890:proof-4.13: inventory id is `inv:proof:L1890` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F23)
FAIL inv:L1997:proof-4.10: inventory id is `inv:proof:L1997` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F24)
FAIL inv:L2053:proof-4.14: inventory id is `inv:proof:L2053` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F25)
PASS inv:L2068:eq-4.42
FAIL inv:L2116:proof-4.15: inventory id is `inv:proof:L2116` (graph/inventory.json, kind proof-region); the invented id leaves that inventory item without a disposition (F26)
PASS inv:L1847:cite-brownian
PASS inv:L1848:cite-gaussian-tail
PASS inv:L2151:eq-4.50

Note: `inv:L1118:...`, `inv:L1142:...` and the other extractor-added `inv:Lnnn:slug` items are acceptable additions; the kind mismatches remark->claim and figure->heading stay within the allowed KIND set.

## 3. Fixes

### F1 lem:4.3#inspection

```
DEPS: def:E-zj#cond1, def:E-zj#cond2, def:E-zj#cond3, def:E-zj#cond4, def:E-zj#cond5, def:E-zj#cond6, def:E-zj#cond8, def:E-zj#cond9, def:E-zj#cond10, lem:4.3#circle-in-annulus, asm:setting
EDGE: lem:4.3#circle-in-annulus | source/paper.txt#lem-4.3-proof@L1447-L1450 | conditions 8, 9 are functions of the circle traces on dB_{eps_j}(z) and dB_{eps_{j-1}/3}(z), which are determined by the annulus field only via the trace step
```

### F2 lem:4.3#circle-in-annulus

```
TITLE: Circle traces on dB_{ε_{j−1}/3}(z) and dB_{ε_j}(z) are determined by the annulus field
SOURCE_HYPOTHESES: the circles lie in the closure of A_{ε_j,ε_{j−1}/3}(z); ε_j < ε_{j−1}/3
SOURCE_CONCLUSION: (h−h_{ε_{j−1}}(z))|_{∂B_{ε_{j−1}/3}(z)} and (h−h_{ε_{j−1}}(z))|_{∂B_{ε_j}(z)} are determined by (h−h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)}
NOTE: SOURCE_GAP: S2-G2: the source states only the outer circle (L1453-L1456, used for condition 7); the inner circle dB_{ε_j}(z) (conditions 8, 9, harmonic extension from dB_{ε_j}(z)) is covered by the "by inspection" sentence and S2 §6 ("circle data in the closure of the annulus, a.s. determined by the collar"). Needs the circle-trace sigma-algebra (Fourier-mode traces) with one-sided determination; the paper's two-sided sigma(h|_K) := ∩_ε sigma(h|_{B_ε(K)}) does not give it directly (S2-P7).
```

### F3 def:E-zj#cond7

delete the EDGE line(s) to `def:frakh-zj`

```
DEPS: def:eps-j, asm:setting
```

### F4 def:E-zj#cond8

```
DEPS: def:frakh-zj, def:E-zj#cond7, def:eps-j
EDGE: def:eps-j | source/paper.txt#E-zj-cond8@L1373-L1375 | radius eps_j/2 of the ball in (4.3)
```

### F5 lem:4.5#decomp

```
NOTE: Independence claim of the §6 threshold. The printed proof (tex L1336, paper.txt L1514) already pairs h^out with 𝔥^in and h^in with 𝔥^out, exactly as in SOURCE_CONCLUSION; no swap is printed.
```

### F6 lem:4.10#small-n

```
DEPS: lem:4.9, lem:4.12, def:eps-j
EDGE: lem:4.9 | source/paper.txt#lem-4.10-proof@L1997-L1999 | one-point estimate for E^n(z), E^n(w), the only input the source names
EDGE: lem:4.12 | source/paper.txt#lem-4.10-proof@L1997-L1999 | not named in the source: bounding the middle term of (4.13) when n < m+5 still needs P[E_3^{m-1}] <~ P[E^{m-1}]/P[E^2] as in (4.36)
EDGE: def:eps-j | source/paper.txt#lem-4.10-proof@L1997-L1999 | the multiplicative eps_m^{o_m(1)} error absorbs eps_{m+4} = eps_m^{1+o(1)}
NOTE: SOURCE_GAP: the source says only "an easy consequence of Lemma 4.9 since we allow a multiplicative ε_m^{o_m(1)} error"; the middle term E_3^{m-1}(z) ∩ E_{m+3}^n(z) ∩ ... for n < m+5 is not a one-point probability of Lemma 4.9 and needs the ratio bounds of Lemma 4.12 (and m ≥ 4, S2-T5). S2-§8 degenerate cases: n = m, n < m+3 (E_{m+3}^n whole space), m ≤ 3 (E_3^{m-1} whole space).
```

### F7 lem:4.10

```
NOTE: S2-P4: the source states (4.13) only for |z−w| ∈ [ε_{m+1}, ε_m], m ∈ ℕ (so |z−w| ≤ ε_1). The separated case |z−w| ≥ ε_1 (constant C(K,α,γ); the proof of Lemma 4.13 works with m = 1 for |z−w| ≥ ε_2) is not in the source. Under AUTO-8 slice D takes Z_n ⊂ B_{ε_6}(z_0), so every pair has m ≥ 5 and no graph node consumes the separated case; hence no node is created for it (it would feed no root). A Lean statement that needs all pairs must add it as an AMEND. S2-T5: the proof applies Lemma 4.12 with (m−1, 2), not (m−1, 1). Only the second inequality of (4.13) is used in the paper (L1696-L1699).
```

### F8 lem:4.11#upper

```
DEPS: lem:4.11#cond-comparison, def:E-n
EDGE: def:E-n | source/paper.txt#lem-4.11-proof@L1747-L1749 | the inclusions E_{m+1}^n subset E_{m+2}^n cap E_{z,m+1} subset E_{m+2}^n follow from (4.9)
```

### F9 lem:4.11#H-cond

```
DEPS: def:E-zj#cond10, def:H-zj, lem:4.5, eq:4.10, lem:4.3
EDGE: def:H-zj | source/paper.txt#lem-4.11-proof@L1755-L1757 | H^out_{z,m}, H^in_{z,m} of (4.6) are functions of h^out_{z,m}, h^in_{z,m}
```

### F10 lem:4.12#ratio

```
SOURCE_HYPOTHESES: n ≥ m+1; z ∈ B_{1/3}(0); (4.26) read as a conditional probability
NOTE: SOURCE_GAP: S2-G7/G11: the source writes (4.26) as P[E_{m+1}^n | E^m] without noting that it needs P[E^m(z)] > 0 (not a hypothesis of Lemma 4.12). Positivity follows from the repaired Prop 4.8 iterated through (4.25) (all scales under AUTO-3) but the source does not argue it. Lemma 4.11's lower bound uses the larger sigma-algebra B_{ε_{m−1}}; the version with B_{ε_m} (S2-T4) suffices since E^m ∈ sigma(h|_{C∖B_{ε_m}}).
```

### F11 lem:4.13#msrble

```
SOURCE_HYPOTHESES: z, w ∈ B_{1/3}(0); m ∈ ℕ with |z−w| ∈ [ε_{m+1}, ε_m]; n ≥ m+5 (so that all five events are non-degenerate)
SOURCE_CONCLUSION: E_3^{m−1}(z), E_3^{m−1}(w), E_{z,m+3}, E_{w,m+3} ∈ σ(h|_{ℂ∖(B_{ε_{m+3}}(z)∪B_{ε_{m+3}}(w))}), E_{m+4}^n(z) ∈ σ(h|_{B_{ε_{m+3}}(z)}) and E_{m+4}^n(w) ∈ σ(h|_{B_{ε_{m+3}}(w)}) (4.29)
```

### F12 lem:4.13#combine

```
DEPS: lem:4.13#cond-indep, lem:4.13#apply-4.11, lem:4.13#msrble, def:E-n
EDGE: def:E-n | source/paper.txt#lem-4.13-proof@L1994-L1996 | E_{m+3}^n(z) subset E_{m+4}^n(z) cap E_{z,m+3} by (4.9), giving (4.28) from (4.34)
```

### F13 lem:4.13

delete the EDGE line(s) to `lem:4.13#geometry`

```
DEPS: asm:setting, prop:4.8#param-AKL, lem:4.13#combine
NOTE: S2-P4: the lemma is stated only for |z−w| ≤ ε_1 (m ∈ ℕ). The proof works verbatim with m = 1 for |z−w| ≥ ε_2, but under AUTO-8 no slice-D node consumes the separated case (see lem:4.10). Figure 4 (L1941) is an illustration. The geometry step is reached through lem:4.13#combine.
```

### F14 lem:4.14#intermediate-annuli

```
DEPS: def:h-in-out, def:E-zj#cond9, def:E-z0, def:H-zj, def:E-n
EDGE: def:E-z0 | source/paper.txt#lem-4.14-proof@L2079-L2082 | for j = 0 the bound sup abs(frak h^out_{z,0}) <= A is condition 9 of E_{z,0}
```

### F15 lem:4.15#sum-out

```
DEPS: lem:4.15#sum-in, def:H-zj, def:E-zj#cond9, def:E-z0
EDGE: def:E-z0 | source/paper.txt#lem-4.15-proof@L2184-L2187 | at j = m = 0 (used for (4.47)) the bound on frak h^out_{z,0} is condition 9 of E_{z,0}
```


### F16 inv:L1441:proof-4.3

rename the record `inv:L1441:proof-4.3` to the inventory id.

```
ITEM: inv:proof:L1447
KIND: proof-region
SOURCE: source/paper.txt#proof-4.3@L1447-L1456
DISPOSITION: NODE lem:4.3#inspection, lem:4.3#cond7, lem:4.3#circle-in-annulus
REASON: proof paragraph of Lemma 4.3
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F17 inv:L1462:proof-4.4

rename the record `inv:L1462:proof-4.4` to the inventory id.

```
ITEM: inv:proof:L1462
KIND: proof-region
SOURCE: source/paper.txt#proof-4.4@L1462-L1470
DISPOSITION: NODE lem:4.4#markov-strip, lem:4.4#rn-strip, lem:4.4#limit-eps
REASON: proof paragraph of Lemma 4.4
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F18 inv:L1514:proof-4.5

rename the record `inv:L1514:proof-4.5` to the inventory id.

```
ITEM: inv:proof:L1514
KIND: proof-region
SOURCE: source/paper.txt#proof-4.5@L1514-L1520
DISPOSITION: NODE lem:4.5#decomp
REASON: proof paragraph of Lemma 4.5
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F19 inv:L1557:proof-4.6

rename the record `inv:L1557:proof-4.6` to the inventory id.

```
ITEM: inv:proof:L1557
KIND: proof-region
SOURCE: source/paper.txt#proof-4.6@L1557-L1572
DISPOSITION: NODE lem:4.6#diam-locality
REASON: proof paragraph of Lemma 4.6
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F20 inv:L1722:proof-4.11

rename the record `inv:L1722:proof-4.11` to the inventory id.

```
ITEM: inv:proof:L1722
KIND: proof-region
SOURCE: source/paper.txt#proof-4.11@L1722-L1816
DISPOSITION: NODE lem:4.11#sigma-eq, lem:4.11#markov-harmonic, lem:4.11#rn-bound, lem:4.11#cond-comparison, lem:4.11#upper, lem:4.11#H-cond, lem:4.11#H-union, lem:4.11#lower
REASON: proof of Lemma 4.11
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F21 inv:L1830:proof-4.12

rename the record `inv:L1830:proof-4.12` to the inventory id.

```
ITEM: inv:proof:L1830
KIND: proof-region
SOURCE: source/paper.txt#proof-4.12@L1830-L1846
DISPOSITION: NODE lem:4.12#inclusions, lem:4.12#ratio
REASON: proof of Lemma 4.12
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F22 inv:L1847:proof-4.9

rename the record `inv:L1847:proof-4.9` to the inventory id.

```
ITEM: inv:proof:L1847
KIND: proof-region
SOURCE: source/paper.txt#proof-4.9@L1847-L1877
DISPOSITION: NODE lem:4.9#cond1-prob, lem:4.9#cond1-indep, lem:4.9#upper, lem:4.9#iterate-split, lem:4.9#zeta-bound, lem:4.9#lower-zeta, lem:4.9#zeta-limit
REASON: proof of Lemma 4.9
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F23 inv:L1890:proof-4.13

rename the record `inv:L1890:proof-4.13` to the inventory id.

```
ITEM: inv:proof:L1890
KIND: proof-region
SOURCE: source/paper.txt#proof-4.13@L1890-L1996
DISPOSITION: NODE lem:4.13#geometry, lem:4.13#msrble, lem:4.13#cond-indep, lem:4.13#apply-4.11, lem:4.13#combine
REASON: proof of Lemma 4.13
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F24 inv:L1997:proof-4.10

rename the record `inv:L1997:proof-4.10` to the inventory id.

```
ITEM: inv:proof:L1997
KIND: proof-region
SOURCE: source/paper.txt#proof-4.10@L1997-L2034
DISPOSITION: NODE lem:4.10#small-n, lem:4.10#chain, lem:4.10#ratios, lem:4.10#exponent
REASON: proof of Lemma 4.10
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F25 inv:L2053:proof-4.14

rename the record `inv:L2053:proof-4.14` to the inventory id.

```
ITEM: inv:proof:L2053
KIND: proof-region
SOURCE: source/paper.txt#proof-4.14@L2053-L2100
DISPOSITION: NODE lem:4.14#chi-sum, lem:4.14#cond2-range, lem:4.14#intermediate-annuli, lem:4.14#combine-sup
REASON: proof of Lemma 4.14
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```

### F26 inv:L2116:proof-4.15

rename the record `inv:L2116:proof-4.15` to the inventory id.

```
ITEM: inv:proof:L2116
KIND: proof-region
SOURCE: source/paper.txt#proof-4.15@L2116-L2192
DISPOSITION: NODE lem:4.15#lower, lem:4.15#decomp, lem:4.15#sum-main, lem:4.15#sum-in, lem:4.15#sum-out, lem:4.15#S_K
REASON: proof of Lemma 4.15
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-C/sonnet
REVIEWER: -
```
