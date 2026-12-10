# AU-5: fresh seal audit of the 8 Theorem 1.2 anchors (lower and ess-sup)

Auditor: fresh, refute-first (Sonnet 5.5). Date 2026-12-10. Repo HEAD 42a0865, seal commit 83cc710. Read-only audit.
Targets: `thm_1_2_{euclid,quantum}_{metric,both}_lower` and `thm_1_2_{euclid,quantum}_{metric,both}`.

## Check results (identical evidence for all 8 unless noted)

| Check | Result | Evidence |
|---|---|---|
| Manifest pin | PASS | All 8 are `SEALED`, `manifest_state` AUTHOR_APPROVED, export `LQGBallBdyDim.<name>`, provider `LQGBallBdyDim.Internal.<name>`. |
| Bytes (proof-body-only seal) | PASS | `git show 83cc710 -- LQGBallBdyDim/Frozen/Anchors/<name>.lean`: each diff is exactly one line, `by sorry` -> `by exact LQGBallBdyDim.Internal.<name> <args>`. `tools/check.sh --quick` prints "FROZEN-ANCHOR GUARD OK" and "ALL CHECKS PASSED". `git status --short` clean. |
| Statement vs source (binders, order) | PASS | Order: gamma in (0,2), strong LQG metric D, probability space (Omega,P), normalized whole-plane GFF h, s>0, [H circle-avg version for the `both` variants], alpha in open Ioo, then Delta (lower) / nothing (ess sup). Matches Thm 1.2 (paper.txt L327-L340) and the upper companions (`*_ae_le`: same binders, alpha in Icc, `ae` conclusion). |
| Exponent formulas | PASS | Euclid: `2 - xi*(Q-alpha) - alpha^2/2`. Quantum: `(2 - alpha^2/2)/(xi*(Q-alpha)) - 1`. Identical text in the `_ae_le` anchors, the `_lower` anchors and the ess-sup anchors. Interval is the open `Ioo (xi -+ sqrt(4 - 2 xi Q + xi^2))`, matching paper.txt L333-L334 (open) and R2. (Thm 1.1 values and the sqrt(8/3) values are outside these 8 targets.) |
| R2 shape | PASS | Lower: `exists E, MeasurableSet E /\ 0 < P E /\ forall w in E, ofReal Delta <= dim`. Ess sup: `esssupP P X = ofReal c` with `esssupP P X = sSup {x | 0 < P {w | x <= X w}}` (frozen def, outer measure). Both as ruled. |
| Frozen defs | PASS | `ballBdy D s = frontier {w | D.1 (0,w) < s}`; `metricThickPts` = limit of `log(supDistBall D z eps)/log eps` as eps->0+ equal to `xi (Q-alpha)` (paper (1.10)); `thickPts`, `dimQ` from sealed KPZ package (R1). Same defs used verbatim by the sealed upper anchors. |
| Binder five-bin test | PASS | See table below. 0 EXCESS. |
| Provider type identity | PASS | Whitespace-normalised statement text of each anchor equals that of its provider (script: 8/8 True). Provider proof is one `exact` of `thm_1_2_*_lower_proof` (lower) or `thm_1_2_*_of_lower ... (fun hD => ..._lower_proof ...)` (ess sup). No binders beyond the anchor's. |
| No hypothesis smuggling / Prop package | PASS | Chain: `Thm12Lower` -> `prop_5_20` (unconditional) -> `prop_5_19_witness` -> `htwo_of_prop52_pkg` + `section4_package`/`prop_4_8` (unconditional, from `Internal/Sec6/Sec64/Prop48Final.lean`). `prop_5_20_of_prop_5_19` takes `h519` as a hypothesis only as an internal helper; `prop_5_20` discharges it with `prop_5_19_witness`. `Prop48Lower` is a real quantitative statement (lower bounds `ofReal b <= P(...)`, `b (eps_j/eps_{j-1})^(alpha^2/2+zeta)`), not True-like. `section4_package` is proved by `prop_4_8` + Lemma 4.9/4.10. `Thm12OfLower.thm_1_2_X_of_lower` takes `hlower` as a hypothesis, but the provider supplies it from `thm_1_2_X_lower_proof`; the anchor type has no such binder. |
| `calGn` non-trivial | PASS | `calGn = En p mu c7 n z /\ Gzn p s beta z n`, with `Gzn = {f | distOB p f z n in Icc s (s + eps_n^beta)}` (5.1) and `En = Ez0 /\ Enm ...` (4.x events); not univ/empty by definition. The `htwo` hypothesis in `prop_5_19_witness_of_htwo` is a two-point estimate over `calGn`, discharged by `htwo_of_prop52_pkg`. |
| `frostmanPerfectPts` non-trivial | PASS | `perfectSet (frostmanLattice eps z0) G w = inter_N closure (union_{n>=N} goodPts ...)` (5.44), a closed set (`isClosed_perfectSet`), with `perfectSet_eq_seq` characterization. The Frostman theorem concludes `ofReal Delta <= dimH (frostmanPerfectPts ...)`, an energy-method bound, not trivially true; non-triviality of the set is enforced by the inclusion below (a set inside a thin set cannot be large for free). |
| Lemma 5.18 inclusion target | PASS | `lemma_5_18`: a.s. `frostmanPerfectPts epsJ frostmanCentre (fun n z => h^-1' calGn p mu c7 s beta n z) w SUBSET ballBdy (p.D (h w)) s INTER LQGMetricKPZ.thickPts (fun e z => H e z w) p.alpha INTER metricThickPts p.gamma (p.D (h w)) p.alpha`; exactly the target set of the `both` anchors, in the same association. `lemma_5_18_metric` drops thickPts for `_metric`. Also `prop_5_19_witness` and `prop_5_20` conclude `X SUBSET ballBdy .. s INTER thickPts INTER metricThickPts` plus `ofReal s <= setDist(sphere 5/6, sphere 7/8)` (the F_s event, non-trivial). |
| S3-24 sign repair | PASS | `prop_5_20_of_prop_5_19`: `c = xi^-1 log(s'/s) >= 0`, `s' = e^(xi c) s`, `f = h + c phi` (shift by the right-sign constant), reweighting by Cameron-Martin (`exists_reweight`); `ballBdy_eq_of_FC`, `metricThickPts_eq_of_cmp`, `thickPts_shift_iff` transfer the sets back. Matches S3-24 repair (`log(2S/s)`). |
| S3-26 (alpha in I) | PASS | `prop_5_19_witness` / `prop_5_20` assume `alpha in Ioo` (the open interval), as in the anchors. |
| S3-13, S3-19 | PASS (spot) | m >= 5 and (5.48) repairs are internal proof steps (Prop 5.2 pkg, `htwo`); they do not appear in the frozen statements; no statement-level effect. |
| Quantum step | PASS | `thm_1_2_quantum_both_lower_proof`: `prop_5_20` with `Delta := max Delta 0 * a`, `a = xi(Q-alpha) > 0` (`lt_Q_of_mem_Icc`), arithmetic `max Delta 0 * a < 2 - alpha^2/2 - a` checked from `hDelta`; sealed KPZ `prop_2_5` gives `dimQ X >= dimH X / a` a.s. on closed X (`exists_event_inter_ae` intersects the positive event with the a.s. event). Monotonicity of `dimQ`. Quantum metric deduced from both. Euclid metric from both via `exists_isCircleAvgVersion` and `dimH_mono`. |
| Ess sup assembly | PASS | `esssupP_eq_ofReal_of_bounds` (Infrastructure/EssSup.lean) needs only a.e. upper bound (sealed `_ae_le`, via `Ioo_subset_Icc_self`) and lower events for every `Delta < c`; the proof of `esssupP_eq...` is `le_antisymm`. |
| Axioms | PASS | `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<name> LQGBallBdyDim.<name>` for all 8: `["propext","Classical.choice","Quot.sound"]`, `nonstandard: []`. |
| Forbidden constructs | PASS | `tools/check.sh --quick` forbidden-constructs gate passes; extra grep over `Internal/{Sec4,Sec5,Sec6,Assembly}`, `Infrastructure`, providers and anchors finds no `sorry`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `unsafe`, `maxHeartbeats` outside prose (only the phrase "locality axiom" mid-line in three docstrings). |
| Quarantine | PASS | Each `Frozen/Anchors/<name>.lean` imports exactly `Internal.Anchors.<name>`. No module outside `Frozen/Anchors` and `Internal/Anchors` imports an `Internal.Anchors.*` module, except that `Internal/Anchors/thm_1_1_*` import `Internal.Anchors.xi_gamma_mem_interval` (provider of a sealed anchor; outside this audit's group, noted only). Chain modules import only sealed anchors: `Thm12Lower` imports KPZ `prop_2_5`; `Thm12OfLower` imports the four `thm_1_2_*_ae_le`; `Thm11OfLower` imports `thm_1_1_*_ae_le` and `xi_gamma_mem_interval`. No DRAFT_SORRY anchors remain. |

## Five-bin binder table (identical for each of the 8 targets; extra rows per variant)

| Binder | Source / ruling | Bin |
|---|---|---|
| gamma, hgamma0 : 0<gamma, hgamma2 : gamma<2 | Thm 1.2 standing "gamma in (0,2)" | STANDING |
| D : DistC -> ContMetric, hD : IsStrongLQGMetric gamma D | standing: D_h is the (strong) LQG metric (Def 1.4/Thm 1.3 setting) | STANDING |
| Omega, MeasurableSpace, P, IsProbabilityMeasure | probability space | TYPING |
| h : Omega -> DistC, hh : IsNormalizedWPGFF h P | "h is a whole-plane GFF normalized" | STANDING |
| s, hs : 0<s | "for each s>0" | SOURCE |
| H, hH : IsCircleAvgVersion h P H (`both` variants only) | typing of the circle-average process defining T^alpha (1.9); proved to exist for the `metric` variants | TYPING |
| alpha, halpha : alpha in Ioo (xi -+ sqrt(...)) | "for each alpha in (xi - sqrt.., xi + sqrt..)" | SOURCE |
| Delta, hDelta : Delta < c(alpha) (`_lower` only) | R2 companion: "for every Delta < c" | RULED (R2) |

Counts: SOURCE 2 (+0), STANDING 3 groups, TYPING 2 groups, RULED 1 (lower only), EXCESS 0. No project-owned bundle/Prop alias binders.

## Per-target overall verdicts

| Target | Verdict |
|---|---|
| thm_1_2_euclid_metric_lower | ACCEPT |
| thm_1_2_euclid_both_lower | ACCEPT |
| thm_1_2_quantum_metric_lower | ACCEPT |
| thm_1_2_quantum_both_lower | ACCEPT |
| thm_1_2_euclid_metric | ACCEPT |
| thm_1_2_euclid_both | ACCEPT |
| thm_1_2_quantum_metric | ACCEPT |
| thm_1_2_quantum_both | ACCEPT |

## Notes (non-blocking)

- For Delta <= 0, `ofReal Delta = 0`, so the lower statement is trivial there; this is the intended R2 form (the ess sup anchors need only Delta < c, and c > 0 on the open interval).
- I did not re-prove the §4/§6 chain line by line; I confirmed it is unconditional by type (`section4_package`, `prop_4_8`), by `#print axioms`, and that no step takes a defined `Prop` package as an anchor binder.
- I ran no builds beyond what `leanprobe.py axioms` triggers on the 8 frozen anchor modules.
