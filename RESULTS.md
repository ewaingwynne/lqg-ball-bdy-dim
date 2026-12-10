# RESULTS — paper → Lean

E. Gwynne, *The dimension of the boundary of a Liouville quantum gravity metric ball*, arXiv:1909.08588v3 (source pin:
`source/SHA256SUMS`; result numbers follow the PDF `source/paper.pdf`; locators `paper.txt:Lx-Ly`, `tex:Lx`). Lean 4
`v4.34.0-rc2`, Mathlib `a4c8ef0a`. Dependencies, consumed unmodified by import (`PROVENANCE.md`):

* `leobon12/lean-formalizations` @ `d9e0f7d` (`LQGMetric`, the Lean formalization of Gwynne–Miller arXiv:1905.00383 and
  its supporting papers: `DistC`, `IsStrongLQGMetric`, `IsNormalizedWPGFF`, `xiGamma`, `dGamma`, `Q`, the DFGPS chain, the
  Markov property away from the normalization circle);
* `ewaingwynne/lqg-metric-kpz` @ `608463d` (private; our own formalization of Gwynne–Pfeffer arXiv:1905.11790: `dimQ`,
  `thickPts`, `DFGPS.IsCircleAvgVersion`, `prop_2_5`, Frostman / energy method, weak-limit events) (R1).

**Status: every anchor (26 theorems, 5 definitions) is sealed and proved, with no `sorry` and the standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`).** Every theorem anchor was checked by a fresh statement audit
(`lean-statement-audit`: approved bytes, binder classification, source comparison, provider consumption, axioms,
quarantine); the audit reports are in `review/audits/`.

## 1. The results

Each anchor is one declaration in `LQGBallBdyDim/Frozen/Anchors/<name>.lean` (theorems) or
`LQGBallBdyDim/Frozen/Defs/<Name>.lean` (definitions), frozen after the author's approval of the statement surface (R5,
`review/approvals/M1-M2.md`; tag `surface-v1`). The only change since then is the proof body
`by exact LQGBallBdyDim.Internal.<name> …` (provider in `LQGBallBdyDim/Internal/Anchors/<name>.lean`; the provider's
statement is textually identical to the anchor's). The binding of every anchor to its bytes, elaborated ABI hash, source
range and approval is `frozen-anchor-manifest.json`.

### Frozen definitions

| Paper | Lean | Source | Meaning |
|---|---|---|---|
| ∂𝓑_s = ∂𝓑_s(0; D_h) | `LQGBallBdyDim.ballBdy` | L193-L195 | Euclidean `frontier` of the open ball `{w | D(0,w) < s}` |
| ess sup X = sup{x : P[X ≥ x] > 0}, (1.5) | `LQGBallBdyDim.esssupP` | L199 | literal (1.5), `P` applied as an outer measure, values in `ℝ≥0∞` (R2) |
| sup_{u,v ∈ B_ε(z)} D(u,v), (1.10), (2.1) | `LQGBallBdyDim.supDistBall` | L314-L318 | `⨆` over the open Euclidean ball |
| metric α-thick points T̂^α_h, (1.10) | `LQGBallBdyDim.metricThickPts` | L314-L318 | `log supDistBall / log ε → ξ(Q−α)` as `ε → 0⁺` |
| 𝒴_s of Theorem 2.9 | `LQGBallBdyDim.genBdySet` | L1050-L1060 | points of ∂𝓑_s with `F^r(w)` for all small rational `r` and `w ∈ B_r(z) ∩ ℚ²` |

The Euclidean/quantum dimensions are Mathlib `dimH` (dim⁰) and the dependency's `LQGMetricKPZ.dimQ D X = dimH (D.pt '' X)`
(dim^γ); T^α is the dependency's `LQGMetricKPZ.thickPts` of a continuous circle-average version `H`
(`DFGPS.IsCircleAvgVersion`, AUTO-2). `ξ = xiGamma γ`, `Q = Q γ`, `d_γ = dGamma γ` come from the base.

### Theorem anchors

Setting of every statement (R5): γ ∈ (0,2), `D` with `IsStrongLQGMetric γ D` (whole plane), `h` with `IsNormalizedWPGFF h P`
(whole-plane GFF, `h_1(0) = 0`), `s > 0`. "Lower" companions give, for every Δ below the value, a measurable event of
positive probability on which `dim ≥ Δ`; "ae_le" companions give the almost sure upper bound; the literal (1.5) statement
(`esssupP`) is the consequence of the two (R2).

| Paper | Lean anchor | Source | Status | Audit |
|---|---|---|---|---|
| Thm 1.5 (existence and uniqueness of the LQG metric; whole-plane re-export of the base) | `LQGBallBdyDim.thm_1_5` | L423-L426 | PROVED | AU-1 |
| Non-vacuity: a strong LQG metric, a normalized whole-plane GFF and a continuous circle-average version exist | `LQGBallBdyDim.hypotheses_satisfiable` | L423-L426 | PROVED | AU-1 |
| Non-degeneracy: ξ and γ lie in the open interval of Thm 1.2 (so Thm 1.1 is Thm 1.2 at α = ξ, α = γ) | `LQGBallBdyDim.xi_gamma_mem_interval` | L346-L352 | PROVED | AU-1 |
| Thm 1.1, ess sup dim⁰ ∂𝓑_s = 2 − ξQ + ξ²/2 | `LQGBallBdyDim.thm_1_1_euclid` | L203-L207 | PROVED | AU-6 |
| Thm 1.1, euclid, a.s. upper bound | `LQGBallBdyDim.thm_1_1_euclid_ae_le` | L203-L207 | PROVED | AU-2 |
| Thm 1.1, euclid, lower bound on a positive-probability event | `LQGBallBdyDim.thm_1_1_euclid_lower` | L203-L207 | PROVED | AU-6 |
| Thm 1.1, ess sup dim^γ ∂𝓑_s = d_γ − 1 | `LQGBallBdyDim.thm_1_1_quantum` | L203-L207 | PROVED | AU-6 |
| Thm 1.1, quantum, a.s. upper bound | `LQGBallBdyDim.thm_1_1_quantum_ae_le` | L203-L207 | PROVED | AU-2 |
| Thm 1.1, quantum, lower bound on a positive-probability event | `LQGBallBdyDim.thm_1_1_quantum_lower` | L203-L207 | PROVED | AU-6 |
| Thm 1.1 at γ = √(8/3): values 5/4 and 3 (conditional on d_γ = 4, R3) | `LQGBallBdyDim.thm_1_1_sqrt83_of_dGamma` | L282-L283 | PROVED | AU-6 |
| Thm 1.2, last sentence: a.s. ∂𝓑_s ∩ T̂^α = ∅ for α outside the closed interval | `LQGBallBdyDim.thm_1_2_empty` | L327-L340 | PROVED | AU-3 |
| Thm 1.2, ess sup dim⁰ (∂𝓑_s ∩ T̂^α) = 2 − ξ(Q−α) − α²/2 | `LQGBallBdyDim.thm_1_2_euclid_metric` | L327-L340 | PROVED | AU-5 |
| … a.s. upper bound (closed interval) | `LQGBallBdyDim.thm_1_2_euclid_metric_ae_le` | L327-L340 | PROVED | AU-3 |
| … lower bound on a positive-probability event | `LQGBallBdyDim.thm_1_2_euclid_metric_lower` | L327-L340 | PROVED | AU-5 |
| Thm 1.2, ess sup dim⁰ (∂𝓑_s ∩ T^α ∩ T̂^α) = 2 − ξ(Q−α) − α²/2 | `LQGBallBdyDim.thm_1_2_euclid_both` | L327-L340 | PROVED | AU-5 |
| … a.s. upper bound | `LQGBallBdyDim.thm_1_2_euclid_both_ae_le` | L327-L340 | PROVED | AU-3 |
| … lower bound on a positive-probability event | `LQGBallBdyDim.thm_1_2_euclid_both_lower` | L327-L340 | PROVED | AU-5 |
| Thm 1.2, ess sup dim^γ (∂𝓑_s ∩ T̂^α) = (2 − α²/2)/(ξ(Q−α)) − 1 | `LQGBallBdyDim.thm_1_2_quantum_metric` | L327-L340 | PROVED | AU-5 |
| … a.s. upper bound | `LQGBallBdyDim.thm_1_2_quantum_metric_ae_le` | L327-L340 | PROVED | AU-3 |
| … lower bound on a positive-probability event | `LQGBallBdyDim.thm_1_2_quantum_metric_lower` | L327-L340 | PROVED | AU-5 |
| Thm 1.2, ess sup dim^γ (∂𝓑_s ∩ T^α ∩ T̂^α) = (2 − α²/2)/(ξ(Q−α)) − 1 | `LQGBallBdyDim.thm_1_2_quantum_both` | L327-L340 | PROVED | AU-5 |
| … a.s. upper bound | `LQGBallBdyDim.thm_1_2_quantum_both_ae_le` | L327-L340 | PROVED | AU-3 |
| … lower bound on a positive-probability event | `LQGBallBdyDim.thm_1_2_quantum_both_lower` | L327-L340 | PROVED | AU-5 |
| Thm 2.9, (2.43): for each α, a.s. dim⁰ and dim^γ of 𝒴_s ∩ T̂^α (R6) | `LQGBallBdyDim.thm_2_9_alpha` | L1027-L1070 | PROVED | AU-4 |
| Thm 2.9, (2.44): a.s. dim⁰ and dim^γ of 𝒴_s, rate uniform in α (R7) | `LQGBallBdyDim.thm_2_9_full` | L1027-L1070 | PROVED | AU-4 |
| Non-vacuity of the hypotheses of Thm 2.9 (F ≡ univ, q ≡ 0) | `LQGBallBdyDim.thm_2_9_hyp_satisfiable` | L1027-L1050 | PROVED | AU-4 |

In the Thm 1.2 anchors, "metric" is the set ∂𝓑_s ∩ T̂^α and "both" is ∂𝓑_s ∩ T^α ∩ T̂^α; the α-interval is
`(ξ − √(4 − 2ξQ + ξ²), ξ + √(4 − 2ξQ + ξ²))`, open for the ess sup and lower statements, closed for the a.s. upper bounds.

Audit reports: `review/audits/AU-1-first-seals.md` (re-export, non-vacuity, ξ/γ in the interval),
`AU-2-thm-1.1-upper.md`, `AU-3-thm-1.2-upper.md`, `AU-4-thm-2.9.md`, `AU-5-thm-1.2-lower.md`, `AU-6-thm-1.1.md`.

## 2. Intermediate results of the paper

These are proved as internal declarations (no separate anchors); the dependency graph `DEPGRAPH.md` (tag `depgraph-v1`,
428 nodes, 498 coverage items) records every proof step and its source locator. All declarations below are in the namespace
`LQGBallBdyDim`; files are under `LQGBallBdyDim/`. Results the paper cites from other papers are listed at the end.

### 2.1 Section 2: upper bounds (`Internal/Sec2/`, `Internal/Foundations/`)

| Paper | Lean | File |
|---|---|---|
| ξ, Q, d_γ facts (Q > 2, d_γ > 2, ξ(Q−2) > 0, ξQ < 2) | `LQGBallBdyDim.Params.xi_pos`, `LQGBallBdyDim.Params.Q_gt_two`, `LQGBallBdyDim.Params.two_lt_d`, `LQGBallBdyDim.Params.xi_mul_Q_lt_two` | `Internal/Foundations/Params.lean` |
| ∂𝓑_s = {D(0,·) = s} a.s., compact (S1-01) | `LQGBallBdyDim.Internal.ae_ballBdy_eq_sphere`, `LQGBallBdyDim.Internal.ae_isCompact_ballBdy`, `LQGBallBdyDim.ballBdy_subset_sphere` | `Internal/Foundations/BallBdy.lean`, `Internal/Sec2/OnePointEvent.lean` |
| Lemma 2.1 (deterministic; with ∂𝓑_s in place of 𝓑_s, S1-12) | `LQGBallBdyDim.lemma_2_1` | `Internal/Sec2/OnePointEvent.lean` |
| Lemma 2.3, upper tail (2.3) and lower tail (2.4) (from [DFG+19, Prop 3.9]) | `LQGBallBdyDim.lemma_2_3_upper`, `LQGBallBdyDim.lemma_2_3_lower` | `Internal/Sec2/Lemma23Upper.lean`, `Lemma23Lower.lean` |
| Lemma 2.4 (bounded density of `D_{h+Xφ}(0,z)`), Lebesgue form and conditional-probability form | `LQGBallBdyDim.lemma_2_4_ae`, `LQGBallBdyDim.lemma_2_4_ae_prod` | `Internal/Sec2/Lemma24.lean` |
| Lemma 2.5 (θ increasing, locally Lipschitz, a.e. derivative bound (2.10), (2.12)); deterministic core `weylTheta` / `weylThetaR` | `LQGBallBdyDim.lemma_2_5_ae`, `LQGBallBdyDim.weylThetaR_ae_deriv_ge`, `LQGBallBdyDim.weylThetaR_strictMono` | `Internal/Sec2/Lemma25Prob.lean`, `Lemma25Det.lean` |
| Prop 2.2 (one-point upper bound), η-form | `LQGBallBdyDim.prop_2_2` | `Internal/Sec2/Prop22.lean` |
| Lemma 2.6 ((2.15), event `G` and the shifted event) | `LQGBallBdyDim.lemma_2_6`, `LQGBallBdyDim.lemma_2_6_G`, `LQGBallBdyDim.lemma_2_6_F` | `Internal/Sec2/Lemma26.lean`, `Internal/Sec2/Thm29/Lemma26F.lean` |
| Hölder event (2.23), `P[𝓗^ε] → 1` (sup form, S1-25) | `LQGBallBdyDim.holderEvent`, `LQGBallBdyDim.tendsto_measure_holderEvent`, `LQGBallBdyDim.holder_det` | `Internal/Sec2/OnePointEvent.lean`, `Internal/Sec2/HolderEventProb.lean` |
| Prop 2.7 ((2.24) probability form, (2.25) moment form; deterministic discretization) | `LQGBallBdyDim.prop_2_7_prob`, `LQGBallBdyDim.prop_2_7_moment`, `LQGBallBdyDim.lemma_2_7_det` | `Internal/Sec2/Prop27.lean` |
| Lemma 2.8 (dim^γ(X ∩ T̂^α) ≤ dim⁰(X ∩ T̂^α)/(ξ(Q−α)), deterministic, every X ⊆ ℂ) | `LQGBallBdyDim.dimQ_inter_metricThickPts_le` | `Internal/Sec2/Thm12Upper/Lemma28.lean` |
| Upper bounds of Thm 1.2 (a.s. dim⁰ and dim^γ bounds; emptiness outside the interval) | `LQGBallBdyDim.thm12_empty`, `LQGBallBdyDim.thm12_euclid_metric`, `LQGBallBdyDim.thm12_euclid_both`, `LQGBallBdyDim.thm12_quantum_metric`, `LQGBallBdyDim.thm12_quantum_both` | `Internal/Sec2/Thm12Upper/Main.lean` |
| Interval algebra of Thm 1.2 (radicand, `mem_Icc_iff_expC_nonneg`) and its a.s. emptiness outside | `LQGBallBdyDim.mem_Icc_iff_expC_nonneg`, `LQGBallBdyDim.ae_metricThickPts_inter_annV_empty` | `Internal/Sec2/Thm12Upper/Interval.lean` |
| Prop 2.10 (generalised one-point bound, `F`-restricted events) | `LQGBallBdyDim.prop_2_10` | `Internal/Sec2/Thm29/Prop210.lean` |
| Thm 2.9 (2.43), (2.44), non-vacuity (providers of the anchors) | `LQGBallBdyDim.thm29_alpha`, `LQGBallBdyDim.thm29_full`, `LQGBallBdyDim.thm29_hyp_satisfiable` | `Internal/Sec2/Thm29/Alpha.lean`, `Full.lean`, `NonVacuity.lean` |
| Thm 1.1 upper bound and lower-bound assemblies (value = Thm 1.2 at α = ξ, α = γ; esssup from ae-upper + lower) | `LQGBallBdyDim.thm_1_1_euclid_lower_of`, `LQGBallBdyDim.thm_1_1_quantum_lower_of`, `LQGBallBdyDim.thm_1_1_euclid_of_lower`, `LQGBallBdyDim.thm_1_1_quantum_of_lower`, `LQGBallBdyDim.thm_1_1_sqrt83_of` | `Internal/Assembly/Thm11OfLower.lean` |
| Thm 1.2 ess sup from the lower companion | `LQGBallBdyDim.thm_1_2_euclid_metric_of_lower`, `LQGBallBdyDim.thm_1_2_euclid_both_of_lower`, `LQGBallBdyDim.thm_1_2_quantum_metric_of_lower`, `LQGBallBdyDim.thm_1_2_quantum_both_of_lower` | `Internal/Assembly/Thm12OfLower.lean` |

Notes. Lemma 2.4 is stated with `O = B_ρ(0)` and `φ = 1` on `closedBall 0 ρ` (S1-19). Lemma 2.5 is proved with weighted
lengths and near-minimising paths, not geodesics (AUTO-5). Prop 2.2 and Lemma 2.3/2.6 are stated for `ε ∈ (0, ε₀)` with an
explicit rate `rateZeta` (S1-14). Prop 2.7 is stated in the η-form (`ε^{… − η}`), which is how the `o(1)` clauses are made
precise.

### 2.2 Section 4: short-range events (`Internal/Sec4/`, `Internal/Sec6/Trace/`, `Internal/Sec6/Sec64/`)

| Paper | Lean | File |
|---|---|---|
| Scales ε_j (AUTO-3) | `LQGBallBdyDim.epsJ` | `Internal/Sec4/Scales.lean` |
| Parameters `(γ, D, α, A, K)` | `LQGBallBdyDim.EvPar` | `Internal/Sec4/CircleConds.lean` |
| Events `E_{z,0}`, `E_{z,j}`, `E^n_m(z)`, `E^n(z)` (4.9), condition 10 | `LQGBallBdyDim.Ez0`, `LQGBallBdyDim.Ezj`, `LQGBallBdyDim.Enm`, `LQGBallBdyDim.En`, `LQGBallBdyDim.cond10` | `Internal/Sec4/Events.lean` |
| Lemma 4.3 (locality of `E_{z,j}`), modulo condition 7 / unconditional for the canonical condition 7; per-condition locality | `LQGBallBdyDim.lemma_4_3_of_cond7`, `LQGBallBdyDim.Trace.lemma_4_3`, `LQGBallBdyDim.aeEventIn_cond10` | `Internal/Sec4/Lemma43.lean`, `Internal/Sec6/Trace/Canon7.lean`, `Internal/Sec4/Lemma43Trace.lean` |
| Lemma 4.4 (RN derivative determined by the trace on ∂B), measurable version and density form | `LQGBallBdyDim.Trace.lemma_4_4`, `LQGBallBdyDim.Trace.lemma_4_4_trace` | `Internal/Sec6/Trace/Cond7T.lean`, `Lemma44.lean` |
| Lemma 4.5 (`H^{in}`, `H^{out}` and the Markov property for annulus fields) | `LQGBallBdyDim.Trace.lemma45_in`, `LQGBallBdyDim.Trace.lemma45_out` | `Internal/Sec6/Trace/AnnulusLemma45.lean` |
| Lemma 4.6 (locality of `H^{out}_{z,j-1} ∩ H^{in}_{z,j-1}`) | `LQGBallBdyDim.prop48_hhloc`, `LQGBallBdyDim.Trace.hMin_of`, `LQGBallBdyDim.Trace.hMout_of` | `Internal/Sec6/Sec64/HHLocFinal.lean`, `Internal/Sec6/Trace/AnnulusLemma46.lean` |
| Prop 4.8 (lower bound (4.11) and `P[E_{z,0}] ≳ 1`), unconditional; the `∃ b` form with ζ-loss is `Prop48Lower` | `LQGBallBdyDim.prop_4_8`, `LQGBallBdyDim.Prop48Lower`, `LQGBallBdyDim.prop48_Ez0_bound` | `Internal/Sec6/Sec64/Prop48Final.lean`, `Internal/Sec4/Sec42/Prop48Def.lean`, `Prop48Ez0.lean` |
| Lemmas 4.9 (lower) and 4.10 for the constants `A₀, L₀` of Prop 4.8 (the form consumed in §5) | `LQGBallBdyDim.section4_package` | `Internal/Sec6/Sec64/Prop48Final.lean` |
| Lemma 4.9 (upper bound) | `LQGBallBdyDim.lemma_4_9_upper` | `Internal/Sec4/Sec42/Lemma49Upper.lean` |
| Lemma 4.9 (lower bound), conditional on `Prop48Lower`; with the constants of Prop 4.8 | `LQGBallBdyDim.lemma_4_9_lower_of_prop48`, `LQGBallBdyDim.lemma_4_9_lower_of_dag` | `Internal/Sec4/Sec42/Lemma49Lower.lean`, `Internal/Sec6/Sec64/Prop48ConsumeDag.lean` |
| Lemma 4.10 ((4.13), two-point), including the separated case `|z−w| ≥ ε_1` | `LQGBallBdyDim.lemma_4_10`, `LQGBallBdyDim.lemma_4_10_sep`, `LQGBallBdyDim.lemma_4_10_of_dag` | `Internal/Sec4/Sec42/Lemma410.lean`, `Internal/Sec6/Sec64/Prop48ConsumeDag.lean` |
| Measurability (4.10) and the Markov step (4.18)–(4.22), discharged for every normalized whole-plane GFF | `LQGBallBdyDim.meas410`, `LQGBallBdyDim.houtHinMarkovAll` | `Internal/Sec6/Sec64/Meas410Proof.lean`, `HHMarkovFinal.lean` |
| Lemma 4.11 ((4.14) upper, (4.15) lower; integrated forms) | `LQGBallBdyDim.lemma_4_11_upper`, `LQGBallBdyDim.lemma_4_11_upper_ae`, `LQGBallBdyDim.lemma_4_11_lower_of_markov` | `Internal/Sec4/Sec42/Lemma411.lean`, `Lemma413Loc.lean` |
| Lemma 4.12 ((4.24), (4.25), splitting) | `LQGBallBdyDim.lemma_4_12_upper`, `LQGBallBdyDim.lemma_4_12_lower_of_markov` | `Internal/Sec4/Sec42/Lemma412.lean` |
| Lemma 4.13 (two-point event, joint form) | `LQGBallBdyDim.lemma_4_13` | `Internal/Sec4/Sec42/Lemma413.lean` |
| Lemma 4.14 (circle averages on `E^n(z)`; (4.38), (4.39)), deterministic and a.s. forms | `LQGBallBdyDim.lemma_4_14`, `LQGBallBdyDim.ae_lemma_4_14`, `LQGBallBdyDim.chi414` | `Internal/Sec4/Lemma414.lean`, `AeLemmas.lean` |
| Lemma 4.15 ((4.46) annulus diameters, (4.47) `D_h(0, B_{ε_n}(z))`), deterministic and a.s. forms | `LQGBallBdyDim.lemma_4_15`, `LQGBallBdyDim.lemma_4_15_dist0`, `LQGBallBdyDim.ae_lemma_4_15` | `Internal/Sec4/Lemma415.lean`, `AeLemmas.lean` |

Remarks 4.1, 4.2, 4.7 carry no proof step and have no separate declaration. Lemma 4.11 and 4.12 are proved in an integrated
form (`∫`-form over events measurable with respect to the outside σ-algebra, or only a.s. so) that is what Lemmas 4.10 and
5.x consume. The `_of_dag`, `_of_markov` and `_of_prop48` names are the conditional forms used while the locality inputs
were being proved; those inputs are now theorems (`LQGBallBdyDim.prop48DagLoc`, `LQGBallBdyDim.prop48_hhloc`,
`LQGBallBdyDim.prop48_c10`, `LQGBallBdyDim.meas410`, `LQGBallBdyDim.houtHinMarkovAll`), and `LQGBallBdyDim.prop_4_8` and
`LQGBallBdyDim.section4_package` are unconditional.

### 2.3 Section 5: long-range events and the lower bound (`Internal/Sec5/`)

| Paper | Lean | File |
|---|---|---|
| Props 5.1 and 5.3 (one-point and truncated one-point), unconditional; and in the Frostman-lattice shape | `LQGBallBdyDim.prop_5_1_5_3`, `LQGBallBdyDim.prop_5_1_5_3_frostman` | `Internal/Sec5/Final/Prop5153.lean` |
| Props 5.1 and 5.3, conditional forms | `LQGBallBdyDim.prop_5_1_of_prop48`, `LQGBallBdyDim.prop_5_3_of_prop48` | `Internal/Sec5/Prop51.lean` |
| Prop 5.2 (two-point estimate, `m ≥ 5`), unconditional | `LQGBallBdyDim.prop_5_2` | `Internal/Sec5/TwoPt/Prop52.lean` |
| Lemma 5.5 (`P[𝒢^n(z) ∩ F_C] ≳ ε_n^β P[E^n_2(z)]`) | `LQGBallBdyDim.lemma_5_5_of_prop48` | `Internal/Sec5/Lemma55.lean` |
| Lemma 5.6 (`E^n(z)` persists under `h + xφ_{z,1}`), deterministic and a.s. (uniform in z) | `LQGBallBdyDim.lemma_5_6_det`, `LQGBallBdyDim.ae_lemma_5_6`, `LQGBallBdyDim.ae_lemma_5_6_unif` | `Internal/Sec5/Lemma56.lean`, `Lemma56Unif.lean` |
| Lemma 5.7 (measure of good shifts), a.s. | `LQGBallBdyDim.lemma_5_7`, `LQGBallBdyDim.lemma_5_7_det` | `Internal/Sec5/Lemma57.lean` |
| Lemma 5.8 (θ-derivative bound (5.12)), a.s. | `LQGBallBdyDim.lemma_5_8_ae`, `LQGBallBdyDim.lemma_5_8_det` | `Internal/Sec5/Lemma58.lean` |
| Lemmas 5.9, 5.10 (comparison of `E^n(z) ∩ F_C` with `E^n_2(z)`, uniform in z) | `LQGBallBdyDim.lemma_5_9_of_prop48`, `LQGBallBdyDim.lemma_5_10_of_prop48` | `Internal/Sec5/Lemma59.lean` |
| Lemma 5.11 (two-point core inequality, `m ≥ 5`) | `LQGBallBdyDim.lemma_5_11_core` | `Internal/Sec5/TwoPt/Lemma511.lean` |
| Lemma 5.12 (measurable replacement of `Ē^{n,m}`) | `LQGBallBdyDim.lemma_5_12` | `Internal/Sec5/TwoPt/Slice.lean` |
| Lemma 5.13 (deterministic geometry of the second bump) | `LQGBallBdyDim.lemma_5_13_det` | `Internal/Sec5/TwoPt/Lemma513Det.lean` |
| Lemma 5.14 (conditional probability of `G_{z,n}` after the bump), explicit and `o_m(1)` forms; with offset | `LQGBallBdyDim.lemma_5_14`, `LQGBallBdyDim.lemma_5_14_rate`, `LQGBallBdyDim.lemma_5_14_off_full` | `Internal/Sec5/Lemma514.lean`, `Internal/Sec5/TwoPt/Sublevel.lean` |
| Lemma 5.15 (geodesics / paths avoid the second bump), deterministic form (AUTO-11) | `LQGBallBdyDim.lemma_5_15_det` | `Internal/Sec5/Lemma515.lean` |
| Lemma 5.16 (`P[𝒢^n(z)] ≤ C₁ ε_n^β P[E^n(z)]`) | `LQGBallBdyDim.lemma_5_16`, `LQGBallBdyDim.lemma_5_16_core` | `Internal/Sec5/Final/Lemma516.lean` |
| Lemma 5.18 (perfect points lie in ∂𝓑_s ∩ T^α ∩ T̂^α a.s.), and the version without `thickPts` | `LQGBallBdyDim.lemma_5_18`, `LQGBallBdyDim.lemma_5_18_metric` | `Internal/Sec5/Final/Lemma518.lean` |
| Prop 5.19 (Frostman measure with positive probability), unconditional with witnessing closed set | `LQGBallBdyDim.prop_5_19_witness` | `Internal/Sec5/Close/Prop519Final.lean` |
| Prop 5.19, generic form from the one-point, two-point and first-moment estimates (and its non-vacuity) | `LQGBallBdyDim.prop_5_19_of_estimates`, `LQGBallBdyDim.prop_5_19_hypotheses_satisfiable` | `Internal/Sec5/Frostman/Prop519.lean` |
| Prop 5.20 (lower bounds for every s > 0, on a measurable event of positive probability) | `LQGBallBdyDim.prop_5_20` | `Internal/Sec5/Close/Prop520.lean` |
| Lower bounds of Thm 1.2 (all four, the providers of the `_lower` anchors) | `LQGBallBdyDim.thm_1_2_euclid_metric_lower_proof`, `LQGBallBdyDim.thm_1_2_euclid_both_lower_proof`, `LQGBallBdyDim.thm_1_2_quantum_metric_lower_proof`, `LQGBallBdyDim.thm_1_2_quantum_both_lower_proof` | `Internal/Sec5/Close/Thm12Lower.lean` |

Notes. Remark 5.17 and the outline of §3 carry no separate declaration. Lemma 5.5 and Lemmas 5.9, 5.10 are proved for every
`(A, L)` satisfying `Prop48Lower`, `Meas410` and `HoutHinMarkovAll`; the unconditional versions are obtained when
`LQGBallBdyDim.prop_5_1_5_3` and `LQGBallBdyDim.prop_5_2` instantiate them with `LQGBallBdyDim.section4_package`,
`LQGBallBdyDim.meas410` and `LQGBallBdyDim.houtHinMarkovAll`. The quantum lower bounds consume the dependency's
`LQGMetricKPZ.prop_2_5` (applied pathwise to the random set ∂𝓑_s ∩ T̂^α, for α in the open interval ⊂ (−2,2)).

### 2.4 Section 6 and Appendix A (`Internal/Sec6/`, `Infrastructure/GFF/`)

| Paper | Lean | File |
|---|---|---|
| Lemma 6.1 (AUTO-11 form, circle radius `r ≠ 1`, AUTO-12) | `LQGBallBdyDim.lemma_6_1` | `Internal/Sec6/Lemma61.lean` |
| Lemma 6.2 (moment of internal annulus diameters), general and uniform forms | `LQGBallBdyDim.lemma_6_2`, `LQGBallBdyDim.lemma_6_2_unif` | `Internal/Sec6/Lemma62.lean` |
| Lemma 6.3 (moment of `D_{h−h_{|·−z|}(z)}` on annuli), general centre and radius; unit scale; majorant form | `LQGBallBdyDim.lemma_6_3`, `LQGBallBdyDim.lemma_6_3_unit`, `LQGBallBdyDim.lemma_6_3_major` | `Internal/Sec6/Lemma63.lean`, `Lemma63Unit.lean`, `Internal/Sec6/Sec64/Lemma63Major.lean` |
| Lemmas 6.4, 6.5 (uniform RN bounds over a family of harmonic functions; unit scale `s = 1/3`, `r = 1/2`), unconditional | `LQGBallBdyDim.lemma_6_4`, `LQGBallBdyDim.lemma_6_5`, `LQGBallBdyDim.Trace.lemma_6_4_trace` | `Internal/Sec6/RN/Final.lean`, `Internal/Sec6/Trace/Cond7T.lean` |
| Lemma 6.6 (derivative bounds for harmonic functions) | `LQGBallBdyDim.lemma_6_6`, `LQGBallBdyDim.lemma_6_6_multiIndex` | `Internal/Sec6/Lemma66.lean` |
| Lemma 6.7 (radial part independent of lateral part; open-set form), and σ-algebra form for a continuous version | `LQGBallBdyDim.lemma_6_7`, `LQGBallBdyDim.lemma_6_7_version` | `Internal/Sec6/Lemma67.lean` |
| Lemma 6.8 (`P[E^3_{z,j}] ≥ p₀`) | `LQGBallBdyDim.lemma_6_8` | `Internal/Sec6/Sec64/Lemma68.lean` |
| Lemma 6.9 (`H^{out}`, `H^{in}`) | `LQGBallBdyDim.lemma_6_9` | `Internal/Sec6/Sec64/Lemma69.lean` |
| Lemmas 6.10, 6.11 (`E^{in}`, `E^{out}`) | `LQGBallBdyDim.lemma_6_10`, `LQGBallBdyDim.lemma_6_11` | `Internal/Sec6/Sec64/Lemma610.lean`, `Lemma611.lean` |
| Lemma 6.12 (`E^†`) | `LQGBallBdyDim.lemma_6_12` | `Internal/Sec6/Sec64/Lemma612.lean` |
| Lemma 6.13 (`P[E^∘_{z,j}] ≥ (ε_j/ε_{j−1})^{α²/2+o_j(1)}`) | `LQGBallBdyDim.lemma_6_13` | `Internal/Sec6/Sec64/Lemma613.lean` |
| Proof of Prop 4.8: one-scale bound (6.34)–(6.36), independence (Lemma 6.7), inclusion (6.35), condition 10 | `LQGBallBdyDim.prop48_step`, `LQGBallBdyDim.prop48_indep`, `LQGBallBdyDim.prop48_incl_ae`, `LQGBallBdyDim.prop48_c10` | `Internal/Sec6/Sec64/Prop48Step.lean`, `Prop48Indep.lean`, `Prop48Incl.lean`, `Prop48C10Proof.lean` |
| Lemma A.1 (whole-plane Markov property), for `V` disjoint from the normalization circle; and at an arbitrary circle | `LQGBallBdyDim.exists_markovDecomp`, `LQGBallBdyDim.exists_markovDecomp_circle`, `LQGBallBdyDim.IsMarkovDecomp` | `Infrastructure/GFF/WholePlaneMarkov.lean` |
| Lemma A.2 (Cameron–Martin: law of `h + φ` mutually absolutely continuous with that of `h`; RN derivative) | `LQGBallBdyDim.map_addFun_absolutelyContinuous`, `LQGBallBdyDim.map_absolutelyContinuous_addFun`, `LQGBallBdyDim.rnDeriv_map_addFun` | `Infrastructure/GFF/CameronMartinDistC.lean` |
| Lemma A.2, zero-boundary GFF form | `LQGBallBdyDim.map_add_absolutelyContinuous_zb`, `LQGBallBdyDim.map_restrict_add_absolutelyContinuous_zb` | `Infrastructure/GFF/ZeroBoundaryCM.lean` |
| Lemma A.2, moment bounds and random shift `h + Xφ` (used in Lemmas 2.4, 2.6, 5.5) | `LQGBallBdyDim.measure_addFun_le_rpow`, `LQGBallBdyDim.measure_randomShift_le_rpow` | `Infrastructure/GFF/CameronMartinMoments.lean`, `CameronMartinRandomShift.lean` |

Notes. Lemma A.1 holds only for open `V` disjoint from the normalization circle (the base's `MarkovFinal.lmLem2_1`); no
consumer needs `V ∩ ∂𝔻 ≠ ∅` (`review/plans/M4-frontier-notes.md`). Lemma A.2 is used for `φ` with zero circle average on ∂𝔻
(S4-02). The lateral part `h − h_{|·|}(0)` of Lemma 6.7 is encoded by the σ-algebra `latSigma h` rather than a `DistC`-valued
variable; consumers show their events are `latSigma`-measurable (`LQGBallBdyDim.prop48DagLoc`). The circle-mode
infrastructure behind Lemmas 4.4–4.6 and 6.7 (Fourier modes of the GFF on circles, a.s. limits, continuity in the radius,
identification with the Markov harmonic part) is in `Infrastructure/GFF/CircleModes/` and `Internal/Sec6/Trace/`.

### 2.5 Cited inputs

| Input | Where it comes from |
|---|---|
| [DFG+19] Prop 3.1, Prop 3.9, Lemma 3.20, Prop 3.18 / Thm 1.7 (negative moments of distances, diameter tails, Hölder exponents) | the base `LQGMetric` (`DFGPS` chain); consumed in Lemmas 2.3, 6.2, the Hölder event |
| [GP19b, Prop 2.5] (dim^γ ≥ dim⁰/(ξ(Q−α)) on T^α) | the dependency `LQGMetricKPZ.prop_2_5`, in the quantum lower bounds |
| [HMP10, Prop 2.1] (circle-average continuity), used in Lemma 5.18 | the dependency's circle-average modulus `LQGMetricKPZ` `circleAvg_modulus_ae` for the continuous version `H` |
| [MWW16, Prop 4.8] / [MP10, Thm 4.27] (Frostman measure from one-/two-point estimates; energy method) | proved afresh in the generic glue `Internal/Sec5/Frostman/` (`LQGBallBdyDim.prop_5_19_of_estimates`), on top of the dependency's weak-limit and energy-method layer |
| [GMS19, Lemma 2.2] (= Lemma A.1), [MS17, Prop 2.9] (= Lemma A.2), [DMS14, Lemma 4.9] (radial/lateral) | proved in `Infrastructure/GFF/` and `Internal/Sec6/Lemma67.lean` (the base supplies the Markov property for `V` disjoint from ∂𝔻) |
| d_γ > 2 | the dependency `LQGMetricKPZ.Internal.Cor.two_lt_dGamma` (AUTO-9), re-exported as `LQGBallBdyDim.Params.two_lt_d` |

Code: 347 Lean files, about 49,000 lines (Internal 44,700 in 298 files, Infrastructure 3,000 in 18 files, Frozen 1,300 in 31
files). Nothing is copied from the dependencies (`PROVENANCE.md`).

## 3. Deviations from the literal paper

Author rulings R1–R7 are in `ERRATA.md` (R1–R4 answer `PLAN.md` §11 Q1–Q4; R5–R7 answer the statement packet
`review/approvals/M1-M2.md`); orchestrator decisions are `AUTO-n` (retroactive veto). Source errata are listed in
`review/source-audit/S1.md`–`S4.md` (S1: 42 findings, S2: 39, S3: 26, S4: 32).

### 3.1 Rulings

1. **Dependency on the KPZ formalization (R1).** `ewaingwynne/lqg-metric-kpz` @ `608463d` is a Lake git dependency; its
   build artifacts are hard-linked from `~/lqg-metric-kpz/.lake`, which stays at that commit.
2. **Essential supremum (R2).** The paper's (1.4)/(1.5) statements are anchors in the literal form with `esssupP` (outer
   measure, `ℝ≥0∞`), plus companions: a.s. `dim ≤ c` (`_ae_le`), and for every Δ < c a *measurable* event of positive
   probability on which `dim ≥ Δ` (`_lower`). Dimensions of random sets need not be measurable; the companions give the
   stronger content that the proofs deliver.
3. **γ = √(8/3) is conditional (R3).** `LQGBallBdyDim.thm_1_1_sqrt83_of_dGamma` assumes `dGamma (√(8/3)) = 4` (the
   Miller–Sheffield value, not formalized); the values are `5/4` (Euclidean) and `3` (quantum). The numerical bounds 1.2584,
   1.2343 and the Watabiki / quadratic-fit discussion rest on d_γ bounds from other papers and are not formalized.
4. **Thm 2.9 is in scope, with explicit rate functions (R4).** The `o(1)` clauses become existentially quantified rate
   functions with the stated dependencies. The events `F^ε(z)` are measurable sets of fields (`F : ℝ → ℂ → Set DistC`),
   "a.s. determined by `h|_{ℂ∖U}`" is `Blueprint.AEEventIn` for `fieldSigmaClosed h Uᶜ` (S1-32), and `𝒴_s` uses rational `r`
   and `w` exactly as printed (S1-36).
5. **Statement surface (R5).** 5 definitions and 26 theorems approved as drafted and frozen (tag `surface-v1`). The only
   byte change from the packet is one blank line between `hypotheses_satisfiable` and `thm_1_1_euclid`.
6. **(2.43) is "for each α, almost surely" (R6).** `thm_2_9_alpha` quantifies `∀ α, ∀ᵐ ω`, which is what the proof gives
   (S1-33); the rate `o_ζ(1)` in hypothesis (1) may depend on α.
7. **(2.44) has an α-uniform rate (R7).** `thm_2_9_full` assumes the rate `o_ζ(1)` is uniform in α ∈ [−2,2] (strengthened
   hypothesis, S1-34: the grid points of Prop 2.7 move with ζ); (2.43) keeps the α-dependent rate.

### 3.2 Orchestrator decisions that change the form of a statement or event

* **Whole plane only; Thm 1.5 is a re-export.** The base's `IsStrongLQGMetric` is for U = ℂ with Axiom IV for positive
  dilations and translations (no rotations) and locality in measurability form (S1-13). The paper's Thm 1.5 is for all open
  U and all conformal maps; `LQGBallBdyDim.thm_1_5` is the whole-plane statement that [GM19c] proves and the paper's own
  remark (tex:L402) describes. Nothing in §§1–2 or §§4–6 uses rotations or other U. The remark "other cases follow by local
  absolute continuity" is not a result and is excluded.
* **Constants (S1-13.7).** The metric is unique only up to a constant; the statements are invariant under `D ↦ CD`, and
  constants "depending only on γ" in the paper depend on `D` in Lean (only the exponents are the content).
* **AUTO-2.** T^α is `thickPts` of a continuous circle-average version `H` (`DFGPS.IsCircleAvgVersion`); the "both" anchors
  quantify over every such `H`.
* **AUTO-3 (S2-F1).** The scales of §4 are ε₀ = 1/3, ε_j = 1/(100 (j+18)!) for j ≥ 1 (`LQGBallBdyDim.epsJ`), so that
  ε_{j−1}/ε_j ≥ 19; with ε_j = 1/(100 j!) the annulus of `E_{z,j}` is empty or too thin for j ≤ 18 and Lemma 4.3 fails.
  Internal definition.
* **AUTO-4 (S2-F2).** Condition 6 of `E_{z,j}` is weakened for j ≥ 2 by the factor `exp(ξ A (log(ε_{j−1}/ε_j))^{3/4})`
  (repair R-a): the proof of Prop 4.8 does not give condition 6 as printed. Absorbed in Lemma 4.15 and §5. Internal.
* **AUTO-5 (S1-20).** Lemma 2.5 is proved with weighted lengths and near-minimising paths instead of geodesics; the region
  `A` is a round closed annulus.
* **AUTO-6 (S1-25).** The Hölder event (PDF (2.23)) is read in sup form over `B_ε(z)`, `z ∈ V` (as printed it is empty since
  `D_h(u,u) = 0`).
* **AUTO-7 (S4-01).** The shift in Lemma 6.1 is `ξ⁻¹ log(δ/C²) φ` with the bump φ (as printed a constant, which makes the
  laws mutually singular); φ is supported away from ∂𝔻 (S4-02).
* **AUTO-8 (S3-24, S3-13).** Prop 5.20's reduction to large s uses `h + ξ⁻¹ log(2S/s)` (the printed sign is wrong); the
  two-point estimates are stated for `m ≥ 5` with `𝒵_n ⊂ B_{ε_6}(z₀)`.
* **AUTO-9.** d_γ > 2 stays a dependency input (proved unconditionally in the KPZ dependency); the measurable event of the
  `_lower` companions is the approved surface; the α-uniform rate of R7 is a hypothesis of `thm_2_9_full`; the geodesic route
  of Lemma 2.5 stays as an alternative node in the graph, the Lean proof follows AUTO-5.
* **AUTO-10.** The combined assemblies `thm:1.1#proof-upper` etc. were removed from the graph; the roots consume the Euclidean
  and quantum sub-assemblies (graph structure only, no statement changes).
* **AUTO-11 (condition 3 of `E_{z,j}`, Lemma 6.1).** Condition 3 is re-routed from "a path in `A_{5ε_j,6ε_j}(z)` disconnecting
  its boundaries with `D_h`-length ≤ (1/100)·`D_h(∂B_{4ε_j}, ∂B_{5ε_j})`" to the internal-diameter form
  `internalDiam D_h (∂B_{11ε_j/2}(z)) (A_{5ε_j,6ε_j}(z)) ≤ (1/100) D_h(∂B_{4ε_j}(z), ∂B_{5ε_j}(z))`, because the printed form
  needs planar winding/separation topology absent from Mathlib and has a measurability gap (S2-G1c). Every use survives
  (Lemma 5.15 via an intermediate-value crossing; Lemma 6.1 becomes: for `0 < a < b < r < c`, `δ > 0`, with positive
  probability `internalDiam D_h (∂B_r) (A_{b,c}) ≤ δ D_h(∂B_a, ∂B_b)`). No disconnecting paths appear anywhere in the Lean
  development. Internal definition.
* **AUTO-12.** Lean's Lemma 6.1 carries `r ≠ 1` (circle radius), so that the bump vanishes on ∂𝔻 and the normalized field's
  law stays mutually absolutely continuous (S4-02, as for Lemma A.2). Every application (radii 4, 5, 11/2, 6 in units of
  ε_j) has `r ≠ 1`.
* **AUTO-13 (condition 10 of `E_{z,j}`).** The conditional probability given `(h − h_{ε_{j−1}}(z))|_{A_{ε_j,ε_{j−1}/3}(z)}` is
  realized as the conditional probability given the boundary traces of the centred field on ∂B_{ε_j}(z) and ∂B_{ε_{j−1}/3}(z)
  (`LQGBallBdyDim.cond10`, canonical version factored through the traces). By the Markov property this agrees a.s. with the
  paper's conditional probability (S2-Q1, S2-G12), and the trace form is invariant under adding a function that vanishes near
  the two circles, which §5 needs (`E_{z,1}` is applied to `h + xφ_{z,1}`). Internal definition.
* **Condition 7 is trace-determined** (`review/plans/M4-frontier-notes.md`, S2-G1): condition 7 (a Radon–Nikodym bound over an
  uncountable family) is realized by the canonical version `Trace.c7can` (with `LQGBallBdyDim.Trace.lemma_4_4`), so that it is
  measurable with respect to the field outside `B_{ε_{j−1}/3}` as Lemma 6.7 requires; `E_{z,j}` is defined on distribution
  space so that §5 can evaluate it at the perturbed field `h + xφ`.

### 3.3 Source errors repaired (statement of the result unchanged)

False as printed (class F) and the repair used:

* **S1-12** Lemma 2.1 is stated with 𝓑_s; the proof and Prop 2.7 use ∂𝓑_s. Repaired to ∂𝓑_s (`LQGBallBdyDim.lemma_2_1`).
* **S1-25** the Hölder event (2.23) is empty as printed; sup form (AUTO-6); `P[𝓗^ε] → 1` from the a.s. local Hölder
  statement of [DFG+19, Thm 1.7] (the base Prop 3.18).
* **S2-F1** small scales; ε_j shift, effectively j ≥ 19 (AUTO-3).
* **S2-F2** condition 6 does not follow from `Ẽ_{z,j}` in the proof of Prop 4.8; condition 6 weakened (AUTO-4).
* **S2-F3** Lemma 4.4 needs `Ū ⊂ 𝔻`; all uses have `U = B_{1/3}(0)` (`LQGBallBdyDim.Trace.lemma_4_4`).
* **S3-13** the disjointness claim in Lemma 5.13 / Prop 5.2 / Remark 5.17 fails for `m = 3, 4, 5` (and the version needed fails
  for `m = 3, 4`); statements for `m ≥ 5`, `𝒵_n ⊂ B_{ε_6}(z₀)`, first-moment constant ε_6² (AUTO-8).
* **S3-19** the circle-average estimate (5.48) contradicts its conclusion (`C r^{−1/2+(1−ζ)/200}` is not `o(log 1/r)`); the
  estimate is redone with the Hölder modulus of the continuous version `H` and Lemma 4.14 (`LQGBallBdyDim.thick_of_perfect`).
* **S3-24** Prop 5.20: the sign of the shift in the reduction `s ≤ S` to `s > S` is reversed; `h̃ := h + ξ⁻¹ log(2S/s)`, and the
  measurable route `A_s = {Ψ_{2S}(h + ψ) = 1}` of S3-25 (AUTO-8).
* **S4-01** Lemma 6.1's definition (6.1) omits the bump φ (AUTO-7).

Precision issues, gaps and typos with a unique repair (the main ones):

* §1–2: Lemma 2.4 uses `O = B_ρ(0)` (S1-19) and holds for a.e. x (S1-21); statements for `ε ∈ (0, ε₀)` (S1-14); Lemma 2.8's
  `X^α(δ)` must be a subset of T̂^α, and the statement then holds deterministically for every X (S1-30); Thm 2.9: α ∈ [−2,2]
  for the bounds with q (S1-37), φ supported in `B_ρ(0) ⊂ U` with ρ < 1 (S1-35), `𝒴_s` through rational r (S1-36), non-vacuity
  lemma (S1-38).
* §4: the printed χ(j) of Lemma 4.14 misses `|α| log 3`; `LQGBallBdyDim.chi414` has `(A + |α| log 3 + A Σ T_k^{3/4}) / log ε_j⁻¹` (S2-P2).
  Condition 7 uses the family `𝔉(A')` with `A'` fixed first, cond. 8 and 7 of consecutive scales use the same `A'` (S2-P1).
  S2-T4 (Lemma 4.11 conditions on `h|_{ℂ∖B_{ε_m}}`, not `B_{ε_{m−1}}`), S2-T5 (Lemma 4.10 uses `(n,m) = (m−1, 2)`), S2-T6
  (Lemma 4.11 applied with `m+3`), S2-T8 (sign/offset in Lemma 6.13's target). The two-point estimate printed only for
  `|z − w| ≤ ε_1` also needs the separated case (`LQGBallBdyDim.lemma_4_10_sep`, S2-P4). Standing hypothesis `α < Q` (S2-P5).
* §5: Prop 5.2's `m ≥ 3` becomes `m ≥ 5` (S3-02, S3-13); explicit rates `r : ℕ → ℝ → 0` in Props 5.1–5.3; β is a fixed
  parameter in `(0, ξ(Q−α))` (S3-28); the event `Ē^{n,m}` is replaced by a measurable slice (`LQGBallBdyDim.lemma_5_12`, S3-09);
  lattice cells instead of overlapping balls for ν_n (S3-17); [MWW16, Prop 4.8] is not a black box (sets not nested), so a
  generic Frostman glue with an extra event `F` and mean ≥ c is proved (S3-22); Prop 5.20 is stated for α in the open interval
  (S3-26) and delivers a measurable event (S3-23, R2).
* §6, Appendix A: Lemma 6.2's chaining differs from the printed one and gives the stronger deterministic bound `O(ε^{χ−1})`
  (S4-03); Lemmas 6.4/6.5 are proved in the version with a simultaneous measurable family (S4-04, S4-05) and unit scale
  `s = 1/3`, `r = 1/2` (the only use); Lemma 6.7 in open-set form with `b < 1` (S4-09); Lemma A.1 for `V` disjoint from the
  normalization circle (S4-07); circle averages of the whole-plane field via a continuous version (S4-06).

## 4. Reproducing

Toolchain: `lean-toolchain` = `leanprover/lean4:v4.34.0-rc2`; Mathlib `a4c8ef0a` and the two dependencies are pinned in
`lake-manifest.json` / `lakefile.lean` (the KPZ dependency by git commit `608463d`). The project is not a Lean module project
(AUTO-1: the base is not modular); there is no root aggregator, and `lake build` builds every module under
`LQGBallBdyDim/` through a glob.

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake build
tools/check.sh                       # full gate (build + all checkers); tools/check.sh --quick skips the build
python3 -I tools/check_results.py    # every backticked LQGBallBdyDim.… name below exists and is axiom-clean
```

`tools/check.sh` builds every tracked module, checks joint importability (no duplicate declarations), file sizes
(≤ 1500 lines), the frozen-anchor manifest (bytes, elaborated ABI hashes, states, definition and external-dependency closure)
and forbidden constructs (`sorry`, `admit`, custom axioms, `native_decide`, heartbeat overrides, lines beginning with
`axiom`, `unsafe` or `opaque`). `tools/check_results.py` reads this file, checks that every backticked
`LQGBallBdyDim.…` declaration exists in the sources, imports the defining modules, and runs `#print axioms` on each; it
fails unless the axioms are among `propext`, `Classical.choice`, `Quot.sound`.

Axioms of an individual anchor (module path of the anchor file, then the exported name):

```bash
python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.thm_1_2_quantum_both LQGBallBdyDim.thm_1_2_quantum_both
python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Defs.MetricThickPts LQGBallBdyDim.metricThickPts
```

The 31 anchors and their states are in `STATUS.md`; the proofs of the four Thm 1.2 lower bounds go through
`LQGBallBdyDim.prop_5_20`, which depends on `LQGBallBdyDim.prop_5_19_witness` and `LQGBallBdyDim.prop_4_8` and is
unconditional (no `Prop` package is an assumption of any anchor).
