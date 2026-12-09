# Launch plan: Lean formalization of *The dimension of the boundary of a Liouville quantum gravity metric ball*

Status: **ACCEPTED 2026-12-09.** The author took the recommended default on Q1–Q4 (§11): KPZ formalization as
a Lake dependency (R1), literal esssup plus companions (R2), conditional √(8/3) values (R3), Thm 2.9 in
scope (R4); recorded in `ERRATA.md`. Everything else is an orchestrator default under the approval policy
of §10.
Repository: private `https://github.com/ewaingwynne/lqg-ball-bdy-dim`, local `~/lqg-ball-bdy-dim`,
default branch `master`.

## 1. Goal and pinned sources

Formalize every numbered result of E. Gwynne, *The dimension of the boundary of a Liouville quantum
gravity metric ball* (arXiv:1909.08588v3, Comm. Math. Phys.; 63 pp.), together with the displayed claims
and cited inputs its proofs use. The release must compile with **no `sorry`, no `admit`, no custom
axioms**; `#print axioms` may show only `propext`, `Classical.choice`, `Quot.sound`. The only hypotheses
allowed are the definitions of the objects (the γ-LQG metric axioms, the whole-plane GFF), the stated
premises and author rulings.

| File (`source/`, hashes in `source/SHA256SUMS`) | Role |
|---|---|
| `paper.pdf` | compiled paper (arXiv v3). **Result numbers follow the PDF** (Thm 1.1 … Lemma A.2). |
| `arxiv-src/lqg-ball-bdy-final.tex` (3232 lines) | arXiv TeX source. Authoritative for formulas; cite `tex:Lx`. |
| `paper.txt` (`pdftotext -layout`, 4056 lines) | line locators `paper.txt:Lx-Ly`. |
| `secondary/1905.00380/` | [DFG+19] DFGPS, *Weak LQG metrics and LFPP*: Prop 3.1, Prop 3.9, Lemma 3.20, Thm 1.7. |
| `secondary/1905.11790/` | [GP19b] Gwynne–Pfeffer, *KPZ formulas for the LQG metric*: Prop 2.5 (and its lemmas). |
| `secondary/0902.3842/` | [HMP10] Hu–Miller–Peres, *Thick points of the GFF*: Prop 2.1 (circle-average continuity). |
| `secondary/1401.0217/` | [MWW16] Miller–Watson–Wilson, *Extreme nesting in CLE*: Prop 4.8 (Frostman measure from one- and two-point estimates). (The paper's bibliography gives 1401.0218 by mistake.) |
| `secondary/1807.07511/` | [GMS19] *Harmonic functions on mated-CRT maps*: Lemma 2.2 = our Lemma A.1 (whole-plane Markov property). |
| `secondary/1302.4738/` | [MS17] Imaginary geometry IV: Prop 2.9 (absolute continuity, our Lemma A.2), §2.2 (whole-plane GFF). |
| `secondary/1409.7055/` | [DMS14] *Mating of trees*: Lemma 4.9 (radial/lateral orthogonality, used in Lemma 6.7). |
| `secondary/0808.1560/` | [DS11] Duplantier–Sheffield, *LQG and KPZ*: §3.1 (circle-average process). (Bibliography gives 1206.0212 by mistake.) |
| books (not pinned) | [MP10, Thm 4.27] energy method / Frostman; [AT07, Thm 2.1.1] Borell–TIS; already proved in the dependencies (§3). |

## 2. Inventory (PDF numbering; `paper.txt` lines)

| § | Items | Disposition |
|---|---|---|
| 1.2 | ξ = γ/d_γ, Q (1.3); Hausdorff content/dimension; dim⁰, dim^γ; 𝓑_s = 𝓑_s(0; D_h); esssup (1.4); **Thm 1.1** (esssup dim⁰ ∂𝓑_s = 2 − ξQ + ξ²/2, esssup dim^γ ∂𝓑_s = d_γ − 1) L203; γ = √(8/3) values 5/4 and 3; numerical bounds 1.2584, 1.2343 (from other papers' d_γ bounds) | Thm 1.1: anchors. √(8/3) values: per Q3. Numerical bounds and the Watabiki/quadratic discussion: excluded (they rest on [DG18, GP19a, Ang19] bounds for d_γ, which are not formalized). |
| 1.3 | thick points T^α (1.9); metric thick points T̂^α (1.10); **Thm 1.2** (four esssup identities for ∂𝓑_s ∩ T̂^α and ∂𝓑_s ∩ T^α ∩ T̂^α, α in the open interval; a.s. ∂𝓑_s ∩ T̂^α = ∅ outside the closed interval) L297; the remark "a.s. dim^γ T̂^α = (2 − α²/2)/(ξ(Q − α))" (stated, "not hard", no proof) | Thm 1.2: anchors. The unproved remark: excluded (default; could be added later as an extra). |
| 1.4 | **Def 1.3** (length, length space, internal metric, continuous metric) L374; **Def 1.4** (γ-LQG metric, Axioms I–IV) L395; **Thm 1.5** (existence/uniqueness) L423 | Defs **reused** from the base (`IsStrongLQGMetric`). Thm 1.5: re-export anchor (as `thm_1_3` in the KPZ project). |
| 2.1 | events E_α^ε(z) (2.1); **Lemma 2.1** L496; **Prop 2.2** (one-point upper bound) L510; **Lemma 2.3** (diameter tails, [DFG+19 Prop 3.9]) L544; **Lemma 2.4** (bounded density of D_{h+Xφ}(0,z)) L628; **Lemma 2.5** (θ(x) = D_{h+xφ}(K₁,K₂) increasing, θ′ ≥ ξe^{ξx}D_h(∂_in A, ∂_out A)) L655; **Lemma 2.6** L715 | Graph nodes. |
| 2.2 | Hölder event 𝓗^ε (2.20) ([DFG+19 Thm 1.7]); **Prop 2.7** (boundary-hitting probability and moments) L804; **Lemma 2.8** (dim^γ(X ∩ T̂^α) ≤ dim⁰(X ∩ T̂^α)/(ξ(Q − α)) for all Borel X) L912; proofs of the upper bounds | Graph nodes. |
| 2.3 | **Thm 2.9** (generalized upper bound for subsets 𝓨_s of ∂𝓑_s defined by local events F^ε(z)) L1027; **Prop 2.10** | Thm 2.9: anchor (per Q4). Prop 2.10: graph node. |
| 3 | Outline of the lower bound | Exposition; excluded (its claims are the statements of §§4–5). |
| 4.1 | ε_n (factorial rate); events E_{z,j}, H^in_{z,j}, H^out_{z,j}, 𝓔^n(z); **Remarks 4.1, 4.2**; **Lemma 4.3** (measurability of E_{z,j}) L1441; **Lemma 4.4** (harmonic functions on Jordan domains) L1458; **Lemma 4.5** L1506; **Lemma 4.6** L1554; **Remark 4.7**; **Prop 4.8** (P[E_{z,j}] ≥ (ε_j/ε_{j−1})^{α²/2+o(1)}) L1638 | Graph nodes; events are project definitions (not source-facing anchors). Remarks: excluded unless they carry a proof step. |
| 4.2 | **Lemma 4.9** (one-point estimate for 𝓔^n(z)) L1668; **Lemma 4.10** (two-point) L1676; **Lemmas 4.11–4.13** (multiscale conditioning, splitting) L1705–1879 | Graph nodes. |
| 4.3 | **Lemma 4.14** (thickness on 𝓔^n(z)) L2041; **Lemma 4.15** (distances on 𝓔^n(z)) L2103 | Graph nodes. |
| 5 | G_{z,n}, 𝓖^n(z); **Props 5.1, 5.2, 5.3** (one-point, two-point, truncated one-point for 𝓖^n) L2211–2236 | Graph nodes. |
| 5.1 | **Lemmas 5.5–5.10** (θ derivative bounds, conditional densities, R-shifted parameters) L2314–2442 | Graph nodes. |
| 5.2 | **Lemmas 5.11–5.15** (two-point; geodesics avoid the second bump, Lemma 5.12/5.13 region) L2522–2623 | Graph nodes. |
| 5.3 | perfect points, Z_n; **Lemmas 5.16, 5.18**; **Prop 5.19** (Frostman measure with positive probability, via [MWW16 Prop 4.8], [HMP10 Prop 2.1], [MP10 Thm 4.27]) L2928; **Prop 5.20** (esssup lower bounds) L3076 | Graph nodes. |
| 6.1 | **Lemma 6.1** (short disconnecting path with positive probability) L3132 | Graph node. |
| 6.2 | **Lemmas 6.2, 6.3** (moments of internal diameters of annuli, from [DFG+19] square diameters) L3164–3215 | Graph nodes. |
| 6.3 | **Lemmas 6.4, 6.5** (uniform RN bounds over a family of harmonic functions; zero-boundary GFF) L3249–3260; Lemma 6.6; **Lemma 6.7** (radial part independent of lateral part, [DMS14 Lemma 4.9]) L3387 | Graph nodes. |
| 6.4 | **Lemmas 6.8–6.13** (each condition of E_{z,j} has the required probability) L3431–3668 | Graph nodes. |
| A | **Lemma A.1** (whole-plane Markov property, [GMS19 Lemma 2.2]) L3876; **Lemma A.2** (Cameron–Martin for continuous f with finite Dirichlet energy, [MS17 Prop 2.9]) L3887; circle-average facts | Graph nodes, discharged by the base where possible (M0 survey). |

Counts: about 70 numbered items. 3 theorem-level results plus the generalized Thm 2.9 and the re-export.
Expected surface (§5): about 12 theorem anchors plus 3 source-facing definitions. The lower bound (§§4–6,
≈ 40 pp.) is most of the work; this is roughly 2–3× the KPZ campaign (≈ 20k lines). Estimate: 50–80k lines.

## 3. Dependencies and toolchain

- **Base formalization:** `leobon12/lean-formalizations` (public, no LICENSE file) @ `d9e0f7d` (still the
  head of `main` on 2026-12-09). Its `LQGMetric` library is Gwynne–Miller 1905.00383 with DFGPS, DDDF, DG,
  DZZ, LM, CONF, MQ: `DistC`, `circleAvg`, `IsWholePlaneGFF`, `IsNormalizedWPGFF`, `IsGFFPlusCont`,
  `ContMetric`, `IsStrongLQGMetric`, `xiGamma`, `dGamma`, `Q`, `theorem12_proved`; the unconditional DFGPS
  chain (Prop 3.1 via `LM.lmLem3_1a`, Prop 3.9/3.10 via `DFGPSScaling`, Lemma 3.19/3.21, Prop 3.18 uniform
  Hölder, Lemma 3.8 geodesics); `MarkovFinal.lmLem2_1` (Markov property for V disjoint from ∂𝔻);
  `CircleAvgIndep`; Borell–TIS (`Gaussian/SupTailField`). Also `QuantumZipper` (zero-boundary GFF) and
  the other libraries in the same repository (quantum cones: radial/lateral decomposition, candidates for
  Lemma 6.7).
- **The KPZ formalization (Q1):** our own private `ewaingwynne/lqg-metric-kpz` @ `608463d` (tag
  `verified-full-build`; same base pin and toolchain). It already proves what this paper takes from
  [GP19b] and more: `dimQ` (= dim^γ), `thickPts` and `IsCircleAvgVersion` (T^α from a continuous
  circle-average version), `prop_2_5` ([GP19b Prop 2.5], used for the quantum lower bound), Lemma 2.4
  (diameter moments from DFGPS 3.9), Lemma 3.1, [GHM15 Lemma 3.13/3.15] circle-average moduli
  (≈ [HMP10 Prop 2.1]), Borel Frostman and the energy method (= [MP10 Thm 4.27]), HMP perfect points and
  weak-limit Frostman measures (template for Prop 5.19), Hausdorff-content/dimH agreement, Weyl
  normalization reductions. Default: Lake git dependency, build artifacts hard-linked from
  `~/lqg-metric-kpz/.lake` (no recompilation, ~0 extra disk; precedent: bipolar-universality). Then
  `~/lqg-metric-kpz` must stay at `608463d` and must not be cleaned or rebuilt.
- **Pins:** `leanprover/lean4:v4.34.0-rc2` (installed), Mathlib `a4c8ef0a` (inherited). **Not a module
  project** (the base is not modular; AUTO-1 as in the KPZ campaign). Frozen-anchor checker runs with
  `--allow-non-module`.
- Disk: 24 GB free on 2026-12-09. With hard links the dependency costs almost nothing; only our own
  modules are compiled.
- **To build here (expected, M0 survey confirms):** Cameron–Martin for continuous f of finite Dirichlet
  energy (Lemma A.2) if the base only has smooth compactly supported shifts; Markov property for general V
  (Lemma A.1, base has V disjoint from ∂𝔻); zero-boundary GFF Radon–Nikodym bounds uniform over a compact
  family of harmonic functions (Lemmas 6.4–6.5); radial/lateral independence (Lemma 6.7); harmonic
  function estimates (Lemma 4.4); [DFG+19 Thm 1.7]'s event 𝓗^ε with P → 1 (from base Prop 3.18);
  internal annulus diameters (Lemmas 6.2–6.3); the θ-derivative/geodesic arguments (Lemma 2.5, §5).

## 4. Repository layout

```
LQGBallBdyDim/
  Frozen/          author-approved anchors and definitions, one public declaration per file
    Anchors/       theorem anchors (DRAFT_SORRY until sealed)
    Defs/          source-facing definitions (ball boundary, metric thick points, esssup)
  Internal/        providers, one folder per front (Upper, Short, Long, Lower, OneScale, Final)
  Infrastructure/  source-independent mathematics (GFF Cameron–Martin, Markov, harmonic estimates,
                   RN bounds, radial/lateral decomposition, real-analysis optimisation)
tools/             adapted from ~/lqg-metric-kpz (check.sh, check_frozen_anchors.py --allow-non-module,
                   seal.py, leanprobe.py, freeze_from_probe.py, manifest_*.py, proof_depgraph.py,
                   graph_*.py, name_clash.py, closure/clos.py, check_results.py)
briefs/  review/{approvals,audits,plans,source-audit}/  graph/
frozen-anchor-manifest.json  DEPGRAPH.md  DEPGRAPH_COVERAGE.md  STATUS.md  ERRATA.md  PROVENANCE.md
RESULTS.md (at closure)  README.md
```

Namespace `LQGBallBdyDim` (distinct from the base's `LQGMetric` and KPZ's `LQGMetricKPZ`). No root
aggregator module (it would import DRAFT anchors); `lake build` uses a submodule glob.

## 5. Statement-surface strategy

- **Setting.** As in the paper (L237–240): U = ℂ, `D` with `IsStrongLQGMetric γ D`, γ ∈ (0,2), `h` with
  `IsNormalizedWPGFF h P` (whole-plane GFF, h₁(0) = 0). The paper's "other cases follow by local absolute
  continuity" remark is not a result and is excluded.
- **Ball boundary.** 𝓑_s = {z : D_h(0,z) < s} and ∂𝓑_s = its `frontier` in ℂ (D_h induces the Euclidean
  topology). A reviewed lemma will show ∂𝓑_s = {z : D_h(0,z) = s} a.s. (length space), for later use.
- **Dimensions.** dim⁰ X = Mathlib `dimH X` on ℂ; dim^γ X = KPZ `dimQ (D (h ω)) X` (= `dimH` of X in the
  metric space (ℂ, D_h)); the KPZ project proved agreement with the paper's ball-content definition.
- **Thick points.** T^α_h = KPZ `thickPts` of a continuous circle-average version `H`
  (`IsCircleAvgVersion`), quantifying over every such `H` (follows the KPZ ruling AUTO-3). T̂^α_h = new
  definition: z with log(sup_{u,v ∈ B_ε(z)} D_h(u,v)) / log ε → ξ(Q − α) as ε → 0⁺.
- **Essential supremum (Q2).** (1.4) defines esssup X = sup{x : P[X ≥ x] > 0}. Dimensions of random sets
  need not be measurable. Default: a frozen definition transcribing (1.4) literally, `P` applied as an
  outer measure (Mathlib's `P s` for any set `s`), in ℝ≥0∞; the Thm 1.1/1.2 anchors are equalities of
  this esssup. In addition, **companion anchors** with the stronger content the proofs give: (a)
  ∀ᵐ ω, dim ≤ c; (b) for every Δ < c there is a measurable event of positive probability on which
  dim ≥ Δ. (a)+(b) imply the literal statement in a few lines.
- **γ = √(8/3) values (Q3).** Default: conditional statements under distinct names with the hypothesis
  `dGamma (√(8/3)) = 4` (values 5/4 and 3 in Thm 1.1; α-interval (1/√6 − √(5/2), 1/√6 + √(5/2)) in the
  Fig. 1 caption is not a result and is excluded), as in the KPZ campaign (R3).
- **Thm 2.9 (Q4).** Default: in scope. Events `F : ℝ → ℂ → Set Ω` (measurable), exponents `q : ℝ → ℝ`
  with `0 ≤ q α`; the o_ζ(1)/o_ε(1) clauses become explicit rate functions with the stated dependencies
  (∀ α, ∃ rate in ζ, ∀ ζ V, ∃ rate in ε, ∀ z ε, bound); condition 2 as "∃ U ∋ 0 open, positive distance
  from V, ∃ ε₀, ∀ ε < ε₀, ∀ z ∈ V, F^ε(z) agrees a.s. with an event of σ(h|_{ℂ∖U})"; 𝓨_s with rational r
  and w exactly as written. Two fresh reviews of this transcription before the packet.
- **Re-export.** Thm 1.5 restates the base's `theorem12_proved` (or the KPZ `thm_1_3`); sealed at once.
- **Non-vacuity.** One sealed example: for each γ ∈ (0,2) a strong γ-LQG metric and a normalized
  whole-plane GFF exist (from the KPZ `hypotheses_satisfiable`).
- **Expected anchors (≈ 14):** thm_1_1_euclid, thm_1_1_quantum (literal esssup) + 4 companions
  (upper a.s., lower positive-probability, × Euclid/quantum); thm_1_2_euclid_metric, thm_1_2_euclid_both,
  thm_1_2_quantum_metric, thm_1_2_quantum_both, thm_1_2_empty (+ companions as for Thm 1.1); thm_2_9
  (both displays; split into (2.37)/(2.38) if cleaner); thm_1_5 (re-export); hypotheses_satisfiable;
  √(8/3) corollaries. Definitions: `ballBdy`, `metricThickPts`, `esssupP`. Lemmas of §§2–6 and A are
  graph nodes, not anchors.

## 6. Proof fronts and main risks

| Front | Content | Sources | Risk |
|---|---|---|---|
| F | Foundations: definitions, ∂𝓑_s = sphere a.s., esssup lemmas, worst-case optimisation in α (max at α = ξ resp. α = γ), interval algebra for Thm 1.2, Hölder exponent range of T̂^α | L169–440 | low |
| G | GFF toolkit: Lemma A.1 (general V), Lemma A.2 (Cameron–Martin, continuous f), Lemma 6.7 (radial/lateral), Lemmas 6.4–6.5 (uniform RN bounds), Lemma 4.4 (harmonic functions), circle-average BM facts | L3791–3920, L3244–3420, L1458 | **high** for 6.4–6.5 (Fable candidate) |
| M | Metric toolkit: DFGPS Prop 3.1/3.9/Lemma 3.20 (base), 𝓗^ε with P → 1 (from base Prop 3.18), Lemma 2.5 (θ derivative; geodesics from base Lemma 3.8), Lemmas 6.1–6.3 | L655–714, L3127–3243 | medium |
| U | Upper bounds: Lemmas 2.1–2.6, Props 2.2, 2.7, Lemma 2.8 (KPZ Lemma 2.1 pattern), covering arguments, Thm 2.9 + Prop 2.10 | L477–1099 | medium |
| S | Short-range events: definitions, measurability Lemmas 4.3/4.5/4.6 (σ-algebras of field restrictions to annuli), Prop 4.8 with §6.4 Lemmas 6.8–6.13, one/two-point Lemmas 4.9–4.13, Lemmas 4.14–4.15 | L1238–2192, L3420–3790 | **high** (measurability, multiscale conditioning) |
| L | Long-range events: Props 5.1–5.3, Lemmas 5.5–5.15 (conditional densities via θ, absolute continuity with R-shifted parameters, geodesics avoiding the second bump) | L2193–2826 | **high** (two-point estimate) |
| D | Dimension lower bound: perfect points, Prop 5.19 (Frostman measure from one/two-point estimates: [MWW16 Prop 4.8] with KPZ weak-limit/energy infrastructure), Prop 5.20, quantum lower bound via KPZ `prop_2_5`, final assembly | L2827–3121 | medium (KPZ template) |

Critical path: G + M → S → L → D → Thm 1.1/1.2 lower bounds. U (upper bounds and Thm 2.9) needs only
G (Lemma A.2) and M, so it runs in parallel and seals the a.s. upper-bound companions early.
Natural pairs for the two-agent cap: (S-A ∥ S-B surveys), (G ∥ M), (U ∥ G), (S ∥ U), (S ∥ L), (L ∥ D).

## 7. Milestones

Milestones roll over automatically (no "start M<k>?" questions).

- **M0 — setup.** Lake dependency wiring (per Q1) with hard-linked build artifacts; adapt the tools
  (namespace, paths, dependency closure); `CLAUDE.md`, `briefs/_hard_rules.md`, `PROVENANCE.md`. Two
  read-only Sonnet surveys: **S-A** maps the base and KPZ API for every object and cited input (exact
  names and unconditional proof terms: DFGPS 3.1/3.9/3.18/3.20, geodesics, Markov property, Cameron–Martin,
  zero-boundary GFF and its RN derivatives, radial/lateral decomposition, Borell–TIS, circle-average
  Brownian motion, harmonic-function tools). **S-B** maps the KPZ project's reusable internals (dimQ,
  thickPts, prop_2_5, Lemma 2.1/2.4/3.1, Frostman/energy, perfect points, weak limits, reductions) and the
  other leobon12 libraries (quantum cones, zipper, small-gamma geodesics) for GFF tools. Output
  `review/M0-survey-*.md`.
- **M1 — source audit and design (Sonnet).** Source audits S1 (§1–2 + Thm 2.9), S2 (§4 + §6.4), S3 (§5),
  S4 (§6.1–6.3, Appendix A, and the cited inputs in the versions the paper cites). Each lists false or
  ambiguous statements, missing premises and errata candidates. Design spikes, each reviewed by a fresh
  agent: (a) esssup/measurability formulation; (b) Thm 2.9 transcription; (c) the σ-algebra API for
  "determined by h|_K" (needed for Lemmas 4.3–4.6 and Thm 2.9 condition 2).
- **M2 — statement surface.** Exact definitions and anchors (transient probes), two fresh Sonnet reviews
  against the TeX. **One author packet** (`review/approvals/M1-M2.md`): the complete Lean declarations
  plus any errata needing a ruling. Freeze, tag `surface-v1`, push.
- **M3 — dependency graph** (build-proof-dependency-graph skill). Slices: §2, §4 + §6.4, §5, §6.1–6.3 + A,
  cited inputs. Sonnet extractors (two at a time), me as single writer, fresh slice reviewers, one global
  adversarial reviewer distinct from all of them. Linter gates as in the skill; tag `depgraph-v1`, push.
- **M4–M8 — proofs** by fronts from the dependency-ready frontier (U and G/M first, then S, L, D). Seal
  flow per anchor: provider → `tools/seal.py` → `check.sh` → commit → fresh Sonnet audit
  (lean-statement-audit) **right after each seal** → STATUS `PROVED`. Push after each milestone commit.
- **M9 — closure.** All anchors sealed and audited; RESULTS.md (paper → Lean, deviations), README,
  fresh-clone rebuild, full gate, whole-project axiom probe, tag `verified-full-build`, push.

## 8. Agents and budget

- At most **two subagents at once** (Fable counts toward the cap). Writers, extractors, reviewers and
  auditors are **Sonnet**. **Fable** only for a particularly hard packet, normally after a Sonnet attempt
  stalled, never two at once. Likely candidates: Lemmas 6.4–6.5 (uniform RN bounds), the long-range
  two-point estimate (Lemmas 5.11–5.13), the measurability lemmas 4.3–4.6 if the σ-algebra API is thin.
- Narrow single-theorem briefs, "use the full budget, land pieces as you go, do not stop after one helper".
  Stalled workers are resumed with SendMessage before relaunching. Routes in briefs are suggestions.
- Before hard packets: a probed interface spec; conditional helpers stating exact hypothesis types
  (`_of_X` pattern), closed by one-line providers once the input is proved.

## 9. Gates and hard rules

As in the earlier campaigns (copied into `CLAUDE.md`): no sorry/admit/axiom/native_decide/heartbeat
overrides in tracked files; one public declaration per frozen file; draft quarantine; ≤ 1500 lines per
file; never add hypotheses to source-facing statements; conditional helpers under distinct names; `Prop`
packages need a non-vacuity lemma; audits check elaboration, not text; commits with explicit paths
(`git commit -- <paths>`); `tools/name_clash.py` before landing worker files.

## 10. Approval policy (from earlier campaigns)

- **AUTO** (logged `AUTO-n` in `ERRATA.md`, retroactive veto): literal transcriptions or convention
  choices with two fresh ACCEPT reviews; reuse of base/KPZ definitions; choices that follow earlier rulings
  (KPZ R1–R7, AUTO-3); the re-export anchor; mechanical companions (split parts, characterizations,
  esssup companions); local errata with one unambiguous fix; re-routes that keep the statement;
  infrastructure choices.
- **One packet per phase** for the rest: the statement surface (M1 + M2 together), then at most one packet
  per later milestone, only if something needs a ruling. Work continues on the independent frontier while
  a packet is pending.
- Never AUTO: externals, anything weaker than the literal source, scope changes.
- Push to the private repo after each milestone commit. Never make it public without asking.

## 11. Questions for the author (answered 2026-12-09: all defaults, R1–R4)

- **Q1 — Reuse the KPZ formalization.** Default: Lake git dependency on the private
  `ewaingwynne/lqg-metric-kpz` @ `608463d`, with hard-linked build artifacts (keep `~/lqg-metric-kpz`
  frozen at that commit). Alternatives: copy the needed KPZ files into this repo (logged in PROVENANCE);
  or use only the leobon12 base.
- **Q2 — esssup.** Default: literal (1.4) with outer probability, plus companion anchors "a.s. ≤" and
  "≥ Δ on a measurable event of positive probability". Alternatives: companions only; literal only.
- **Q3 — γ = √(8/3) values.** Default: conditional on `dGamma (√(8/3)) = 4`, under distinct names.
  Alternative: exclude.
- **Q4 — Thm 2.9 (generalized upper bound; not used elsewhere in the paper).** Default: include, with
  the transcription of §5. Alternative: exclude.

Decisions taken by default (veto any): whole-plane setting as in the paper; base pins and non-module
layout (AUTO-1); Mathlib `dimH` and KPZ `dimQ`/`thickPts`; T^α via continuous circle-average versions;
∂𝓑_s as a Euclidean frontier; no externals: every cited input ([DFG+19], [GP19b], [HMP10], [MWW16],
[GMS19], [MS17], [DMS14], [DS11], [MP10], [AT07]) is proved in-project or reused from the dependencies;
numerical bounds from other papers' d_γ estimates and the unproved remark on dim^γ T̂^α are excluded;
typos fixed as AUTO errata; the approval policy of §10.
