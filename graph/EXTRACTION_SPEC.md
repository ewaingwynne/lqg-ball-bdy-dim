# Dependency-graph extraction specification (frozen before extraction)

- Writer (the single merger and adjudicator): `orchestrator/opus-5.5/session-b1a3465a`.
- Workflow: `~/.claude/skills/build-proof-dependency-graph/SKILL.md` and `references/agent-packets.md`.
- Node schema: `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.
- Coverage schema: `…/assets/DEPGRAPH_COVERAGE.template.md`.

STATUS: FROZEN 2026-12-09. This follows the M2 freeze (commit 51ecee0, tag `surface-v1`, manifest
`frozen-anchor-manifest.json` sha256 `813cf17d536cbd431ce87b2d7018bd472d71476cf824fb584783b0705bb12966`).

## 1. Roots

The roots are the 26 theorem anchors of `graph/anchor-table.md` (kind `theorem`). The table also lists five definition
anchors (`def:ballBdy`, `def:esssupP`, `def:supDistBall`, `def:metricThickPts`, `def:genBdySet`), which are
`KIND: definition` nodes.

Every other node must feed at least one root. A source result that feeds no root is `EXCLUDED` in coverage with the reason
"feeds no current root".

**Shape of the Thm 1.1 / 1.2 roots (R2).** Each esssup root `X` depends on its two companions `X.ae-le` and `X.lower`
and on the step `aux:esssup-of-bounds` (slice A: "if a.s. Y ≤ c and for every Δ < c, P[Y ≥ Δ] > 0, then
ess sup Y = c", for the outer-measure `esssupP`). The `.ae-le` companions depend on the upper-bound assemblies, the
`.lower` companions on the lower-bound assemblies (§9). The `metric` and `both` variants are related by the monotonicity
step `aux:thick-mono` (slice A: T^α ∩ T̂^α ⊂ T̂^α, so the lower bound for `both` gives the lower bound for `metric` and
the upper bound for `metric` gives the upper bound for `both`). The quantum Thm 1.2 values are obtained from the
Euclidean ones as in the source (upper: §2.2; lower: [GP19b, Prop 2.5], L3105–L3117).

**Non-source roots.**
- `aux:nonvacuity` (`hypotheses_satisfiable`): depends on `thm:1.5` (existence), `ext:base-gff-existence`,
  `ext:base-normalized-wpgff` and `ext:base-circleavg-version`.
- `aux:xi-mem-interval`: γ-only arithmetic (paper.txt L342–L352); its own hypotheses, no `asm:setting`; it uses
  `ext:dg-dgamma-gt-two` (d_γ > 2, so 2 − ξQ + ξ²/2 > 0).
- `aux:thm2.9-nonvacuity` (slice B): F = univ, q = 0 satisfy the uniform hypothesis (h1) of Thm 2.9 and (h2); it rests
  on the one-point estimate the §2.1 proof gives (Prop 2.2 / the α-uniform form of R7), which slice B identifies.
- `thm:1.1.sqrt83`: arithmetic from `thm:1.1.euclid`, `thm:1.1.quantum` and the hypothesis d_{√(8/3)} = 4 (R3).
- `thm:1.5`: re-export of the KPZ sealed anchor (`ext:kpz-thm1.3`).

## 2. Corpus

**Primary.** `source/paper.txt` (sha256 `9c4c30d2dedd2f849ee449e7d19159265b8c940ace2ed89ff45921d5effd3490`), lines L169–L3896.
- §1.1 (L72–L168) is overview, and the references start at L3897.
- It is the `pdftotext -layout` transcript of `source/paper.pdf`, and it garbles formulas. **Read formulas in the TeX**
  `source/arxiv-src/lqg-ball-bdy-final.tex` (sha256 `9607871ee7434f60325ea75d43e90c829138c53310d1df4ab3a41e0a1ba39f75`);
  the TeX line numbers are cited as `tex:Lx` in the audits.
- Locators use the form `source/paper.txt#<stable-anchor>@Lx-Ly`.
- PDF result and equation numbers are used (they follow the TeX labels; the audits record the correspondence). Thm 1.2's
  label is split by pdftotext over L327–L329.

**Secondary.** Line-addressable TeX in `source/secondary/<id>/` (hashes in `source/SHA256SUMS`). Cite them only to identify a
cited item: `source/secondary/<id>/<file>.tex#<anchor>@Lx-Ly`. Cited inputs are external leaves (§5); nothing in a
secondary source is modeled below its statement.

**Source audits** are not sources, but they are binding for SOURCE_GAP notes and repairs:
- `review/source-audit/S1.md` (sha256 `a5c43802…`): §1 and §2 (findings `S1-nn`);
- `S2.md` (`5773169b…`): §4 and §6.4 (findings `S2-Fn/Gn/Pn/Qn/Tn`);
- `S3.md` (`d7f67cd4…`): §5 (findings `S3-nn`);
- `S4.md` (`d5d44404…`): §6.1–6.3, Lemma 6.7, App. A and the cited inputs (findings `S4-nn`, `S4-Gn`, …).

## 3. Conventions and rulings to track (`ERRATA.md`)

**Rulings.**
- R1: the KPZ formalization is a Lake dependency; its sealed anchors are external leaves `ext:kpz-*` / `ext:gp19b-*`.
- R2: Thm 1.1/1.2 are the literal esssup statements (outer-measure `esssupP`) plus the `ae_le` and `lower` companions.
- R3: the √(8/3) values are conditional on d_{√(8/3)} = 4.
- R4: Thm 2.9 is in scope.
- R5: the frozen surface is approved.
- R6: Thm 2.9 (2.43): for each α, a.s. (`thm:2.9.alpha`).
- R7: Thm 2.9 (2.44): sup over α under an α-uniform o_ζ rate (`thm:2.9.full`).

**AUTO-1…AUTO-8.** Read them all. Those that change the topology:
- AUTO-2: T^α = KPZ `thickPts` of a continuous circle-average version H; version independence (S1-05) is a step node
  owned by slice A (`aux:thickpts-version`), used wherever a `both` statement is proved.
- AUTO-3: the scales are ε₀ = 1/3, ε_j = 1/(100 (j+18)!) (S2-F1). Record it in `def:eps-j` (slice C) as a NOTE.
- AUTO-4: condition 6 of E_{z,j} is weakened by exp(ξA(log(ε_{j−1}/ε_j))^{3/4}) (S2-F2, repair R-a). Record it in
  `def:E-zj` and in every node whose proof uses condition 6 (Lemma 4.15, §5).
- AUTO-5: Lemma 2.5 via near-minimizing paths and weighted lengths, round closed annulus A. This is an adopted re-route
  `lem:2.5#route-nearmin` beside the source's geodesic route `lem:2.5#route-paper` (both `KIND: route`, owned by B).
- AUTO-6: the Hölder event 𝓗^ε (2.23) in sup form (S1-25). NOTE on the node of (2.23).
- AUTO-7: Lemma 6.1's shift uses the bump φ (S4-01, S4-02). The literal route `lem:6.1#route-paper` carries
  `SOURCE_GAP: S4-01`; the adopted route `lem:6.1#route-bump` is beside it (both owned by E).
- AUTO-8: Prop 5.20's reduction to large s uses h + ξ⁻¹ log(2S/s); the two-point estimates are for m ≥ 5 with
  𝒵_n ⊂ B_{ε_6}(z₀). NOTE on `prop:5.20` and the affected two-point nodes (slice D).

**Source findings.** Where the source asserts a bridge without proof, or an audit records a gap (`G`-type) or a false
statement (`F`-type), model it as a `step`/`application` node with `NOTE: SOURCE_GAP: <audit ID> …`. Do not supply an
argument the source does not give; cite the audit's repair in the NOTE.

**Lean files.** The only Lean files you may read are the frozen anchor files listed in `graph/anchor-table.md`, and only
their statements.

## 4. Standing assumptions

`STANDING_ASSUMPTIONS: asm:setting`.

`asm:setting` is: γ ∈ (0,2); D is the γ-LQG metric of Definition 1.4 for U = ℂ (base `IsStrongLQGMetric`; Theorem 1.5);
h is a whole-plane GFF normalized so that h_1(0) = 0 (paper.txt L187–L189; base `IsNormalizedWPGFF`); ξ, Q as in (1.3),
d_γ the dimension (base `dGamma`); B_s = B_s(0; D_h), s > 0.
- It has `KIND: assumption` and `LEAN_STATUS: ASSUMED`, owned by slice A.
- Every root and every source result consuming it lists it in DEPS. Exception: the γ-only parameter facts and the
  deterministic lemmas (Lemma 2.5, Lemma 6.6, ...) use their own hypotheses.
- Definitions 1.3 and 1.4 and the internal metric (1.13) are covered by `asm:setting` (coverage: MAPPED to it).

## 5. External-input policy

Cited results and named standard theorems that a proof explicitly invokes are `KIND: external` leaves with
`LEAN_STATUS: EXTERNAL`.

Canonical IDs (use these; report any new one):
- [DFG+19] (formalized in the base, or in the KPZ dependency): `ext:dfg19-prop3.1` (two-set distance and negative
  moments; S1-16/S1-42: singletons need the closed-ball repair), `ext:dfg19-prop3.9` (diameter moments; S1-18 normalization
  r = 2ε), `ext:dfg19-lem3.20` ((3.66)/(3.67)), `ext:dfg19-thm1.7` (Hölder continuity, a.s. local; S1-25).
- [GP19b] (KPZ dependency): `ext:gp19b-prop2.5` (dim^γ(X ∩ T^α) ≥ dim^0(X ∩ T^α)/(ξ(Q−α)) for all Borel X, α ∈ [−2,2]);
  `ext:kpz-thm1.3` (existence and uniqueness, for `thm:1.5`).
- `ext:hmp10-prop2.1` (circle-average modulus of continuity; S4-08).
- `ext:mp10-thm4.27` (energy method: a finite measure of finite Δ-energy on X gives dim_H X ≥ Δ; the paper's
  "Frostman's lemma", easy direction).
- `ext:mww16-prop4.8`: only if a proof invokes it; the paper refers to "the proof of [MWW16, Prop 4.8]" (L3047). Model
  the weak-limit Frostman construction as a step with `SOURCE_GAP: S3-22` (see S3.md) depending on it.
- `ext:gms19-lem2.2` (Markov property of the whole-plane GFF; Lemma A.1 is its restatement), `ext:ms17-prop2.9`
  (Cameron–Martin; Lemma A.2 follows from it), `ext:dms14-lem4.9` (radial/lateral orthogonal decomposition),
  `ext:ds11-circleavg` (circle-average process: continuous modification, Brownian motion in log-radius),
  `ext:at07-borell-tis` (Borell–TIS).
- `ext:dg-dgamma-gt-two` (d_γ > 2), `ext:base-gff-existence`, `ext:base-normalized-wpgff`, `ext:base-circleavg-version`.
- `ext:standard-<name>`: Borel–Cantelli, Hausdorff-measure basics and covering → dimension, Gaussian tail,
  Hölder/Jensen inequality only if substantive, Chebyshev only if substantive, Prokhorov/weak compactness, Portmanteau,
  harmonic-function gradient estimates, Brownian-motion ball/tube estimates, mass distribution principle.

External nodes are owned by the first slice (alphabetically) that cites them; others refer to the canonical ID and do not
redefine it. The orchestrator deduplicates. Routine algebra, union bounds and elementary calculus below the step
threshold are not nodes.

## 6. Step threshold

Create a `step` / `application` node when omitting it would hide a plausible independent Lean lemma or an independently
failing obligation. This includes:
- every numbered lemma's key estimate, and every numbered display that a later proof cites;
- each condition of a multi-condition event whose probability or measurability is proved separately (conditions 1–10 of
  E_{z,j}; H^in, H^out; the §6.4 sub-events);
- a covering or counting construction (the point sets Z^ε, the cells of §5.3, the sets 𝒵_n);
- a Borel–Cantelli or union-bound closure over scales;
- a parameter choice (ζ, A, L, K, R, S, C, the choice of α = ξ or γ);
- an application of a cited result whose premises must be discharged (every "by [DFG+19, …]");
- a Radon–Nikodym / Cameron–Martin change of measure, and every uniform RN bound;
- a measurability or σ-algebra determination claim ("E is determined by h|_U");
- an independence claim (radial/lateral parts, inner/outer fields, circle-average increments);
- a moment / Hölder-inequality step;
- a limit ζ → 0, ε → 0, or n → ∞;
- the passage from a covering bound to a dimension bound, and from an energy bound to a dimension bound;
- the Frostman measure construction and its weak limit;
- a carrier change (Euclidean ↔ D_h metric; T^α ↔ T̂^α);
- a reused intermediate claim;
- a monotonicity claim used in a reduction.

Alternatives are separate `KIND: route` nodes.

## 7. Exclusions

Pre-marked in `graph/INVENTORY.md`. Extractors may propose more, with reasons.
- §1.1 overview (outside the corpus range); §1.5 outline; §1.6 notation (tracked here).
- Exposition passages L207–L217, L284–L295, L321–L324, L355–L363, L435–L439; Figure 1.
- Figures, citations used only for attribution, and results feeding no root.
- §3 (L1100–L1237) is an outline of the lower bound. Its content is proved in §4–§6; map an outline item to the node
  where it is proved, or exclude it as exposition. Remarks 4.1, 4.2, 4.7 and 5.17 explain purposes; exclude unless a
  proof uses a claim proved only there.

## 8. Frozen anchors (copy these fields exactly; never infer or edit)

See `graph/anchor-table.md`: 26 theorem roots and 5 definition anchors, each with an owning slice. Other source
definitions (the events E_{z,j}, H_{z,j}, 𝓔^n_m(z), G^n(z), the scales ε_j, the fields h^in/h^out, the Frostman
measures) are ordinary `definition` nodes with `-` in every `FROZEN_*` field.

## 9. Slices

Node ownership is exclusive; read-only context may overlap.

| Slice | Lines | Owns |
|---|---|---|
| A | L169–L476 | `asm:setting`; the definition anchors `def:ballBdy`, `def:esssupP`, `def:supDistBall`, `def:metricThickPts`; the 23 root statements whose anchor-table slice is A, with the root-level derivations (`aux:esssup-of-bounds`, `aux:thick-mono`, `aux:thickpts-version`, the √(8/3) arithmetic, `aux:xi-mem-interval`, `aux:nonvacuity`); `thm:1.5`; Definitions 1.3, 1.4 (coverage). The proofs of Thm 1.1/1.2 are assembly nodes owned where the proof text is (B, D). |
| B | L477–L1099 | §2: Lemma 2.1, Prop 2.2 (with its proof L764–L795), Lemmas 2.3–2.6 (Lemma 2.5 both routes, AUTO-5), Prop 2.7, Lemma 2.8, the displays (2.1)–(2.4x), the event 𝓗^ε (AUTO-6); the upper-bound assemblies `thm:1.1#proof-upper` (L853–L908, Euclidean and quantum), `thm:1.2#proof-upper` (L949–L1017), `thm:1.2.empty#proof`; §2.3: `def:genBdySet`, the roots `thm:2.9.alpha`, `thm:2.9.full`, `aux:thm2.9-nonvacuity`, Prop 2.10 and the Thm 2.9 proof. |
| C | L1100–L2192 | §3 (outline; mostly exclusions); §4: `def:eps-j` (AUTO-3), `def:E-zj` (conditions 1–10, AUTO-4), `def:H-zj` (H^in, H^out), the fields h^in/h^out, `def:E-n` (multi-scale event 𝓔^n_m(z)), Lemmas 4.3–4.6, the statement node `prop:4.8` (whose proof is the assembly `prop:4.8#proof`, owned by E), Lemmas 4.9–4.15 with proofs. |
| D | L2193–L3121 | §5: Props 5.1–5.3, Notation 5.4, Lemmas 5.5–5.16, 5.18, `def:G-n` and the other long-range events, the threshold S = S_A(α,γ), the events F_C, Props 5.19, 5.20 (AUTO-8), the Frostman measure and its weak limit, the lower-bound assemblies `thm:1.2#proof-lower` (L3105–L3117) and `thm:1.1#proof-lower` (L3118–L3121). |
| E | L3122–L3896 | §6: Lemmas 6.1 (both routes, AUTO-7), 6.2–6.13 with proofs, §6.4 sub-events and the assembly `prop:4.8#proof` (L3379–L3790, §6.4.6 conclusion); App. A: the GFF facts used, Lemma A.1, Lemma A.2; the cited-input externals not first cited by A–D. |

**Assembly IDs** (the root's or statement's owner records DEPS on the assembly ID; the slice owning the proof text owns
the assembly node and the step nodes inside it):
- `thm:1.1#proof-upper`, `thm:1.2#proof-upper`, `thm:1.2.empty#proof` (B); split Euclidean/quantum sub-steps as
  `<assembly>-euclid` / `<assembly>-quantum` if useful.
- `thm:1.1#proof-lower`, `thm:1.2#proof-lower` (D).
- `prop:4.8#proof` (E).
- `thm:2.9#proof` (B), consumed by `thm:2.9.alpha` and `thm:2.9.full`.

**Canonical cross-slice IDs.**
- Numbered results: `thm:N.M`, `lem:N.M`, `prop:N.M`, `rem:N.M`, `lem:A.1`, `lem:A.2`; for split roots, the anchor-table IDs.
- Displays: `eq:N.M` (PDF numbering).
- Definitions: `def:eps-j`, `def:E-zj`, `def:H-zj`, `def:E-n` (C); `def:G-n` (D); `def:<slug>` otherwise.
- Unlabeled steps: `<parent>#<slug>`.
- Known cross-slice uses: Lemma 2.5 (B) by Lemmas 5.8, 5.14 (D); Lemma A.1/A.2 (E) by B (Lemma 2.6), C (Lemmas 4.4–4.6)
  and D (Lemmas 5.5, 5.10, 5.11, 5.16, Prop 5.20); Prop 4.8 (C statement, E proof) by C (Lemma 4.9) and D; Lemmas 4.x (C)
  by D and E; `ext:gp19b-prop2.5` by D; `aux:thickpts-version` (A) by B and D.

## 10. Field rules (from the template)

Every node block uses exactly the schema fields, in template order.

Initial Lean fields:
- `LEAN_STATUS: NOT_STARTED` (`EXTERNAL` for external nodes, `ASSUMED` for `asm:setting`).
- `LEAN_REF: -`, `LEAN_NOTE: -`.
- `TOPOLOGY_STATUS: PROPOSED`, `REVIEWER: -`.

Edges:
- One `EDGE:` line per DEPS/ROUTES entry, citing where the **consumer's** proof uses it.
- The EDGE text must not contain `|` except as the field separator (write `abs()` / `norm()`).
- `DEPS` direction is `NODE -> prerequisite`.
