# AU-3: fresh seal audit of the Thm 1.2 upper bounds

Auditor: fresh, refute-first (lean-statement-audit). Read-only except this report. Seal commit 08f4042.
Targets: `thm_1_2_empty`, `thm_1_2_euclid_metric_ae_le`, `thm_1_2_euclid_both_ae_le`,
`thm_1_2_quantum_metric_ae_le`, `thm_1_2_quantum_both_ae_le` (all manifest state SEALED).

## Checks common to all five

| Check | Verdict | Evidence |
|---|---|---|
| Bytes | PASS | `git show 08f4042 -- LQGBallBdyDim/Frozen`: exactly 5 one-line changes, each `by sorry` -> `by exact LQGBallBdyDim.Internal.<name> ...`; nothing else. `tools/check.sh --quick`: FROZEN-ANCHOR GUARD OK, ALL CHECKS PASSED. |
| Axioms | PASS | `leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<n> LQGBallBdyDim.<n>`: only propext, Classical.choice, Quot.sound for all five; `nonstandard: []`. grep for sorry/admit/axiom/opaque/native_decide/unsafe/implemented_by over Internal/Sec2, Internal/Anchors, Infrastructure (excluding Sec6): none. |
| Quarantine | PASS | Transitive own-project import closure of `Internal.Sec2.Thm12Upper.Main` (33 modules) contains no `Frozen.Anchors.*` and no `Internal.Anchors.*` module. No module except the matching anchor imports its provider (grep of all imports). The names appear in Main.lean only inside a docstring. All five manifest entries are SEALED. |
| Hypothesis smuggling | PASS | Anchor binders are only: gamma in (0,2), `IsStrongLQGMetric`, probability space, `IsNormalizedWPGFF`, s>0, (for `both`) `IsCircleAvgVersion h P H`, alpha and the interval membership. No extra Prop binder. Internal lemmas (`ae_cover_active`, `ae_band_empty`, `ae_dimH_band_le`, `ae_eventually_holderEvent`, `dimQ_inter_metricThickPts_le`) have only arithmetic/topological side conditions (alpha in [-2,2], zeta,eta,delta>0, sign of expC + rateZeta + k eta, compact K avoiding 0, V in ball) all discharged by explicit choices in `Interval/Final/Main` (annV/annK, `min (1/(2(n+1))) 1`). Base/KPZ conditional inputs: `DFGPS.prop3_1 LM.lmLem3_1a` (OriginGapMoment; `lmLem3_1a` is an unconditional theorem, `T`/`L3_4M6.lean:102`), `DFGPS.markov_normAt MarkovFinal.lmLem2_1` (WholePlaneMarkov), `GM.gm_eq1_15 hγ0 hD` (derived from hD), `MQ.mqLem4_1Gen` (unconditional per docstring). `IsMarkovDecomp` package is discharged by `exists_markovDecomp`. KPZ `holder_local_ae_ball`, `lem27`, `lem_3_1`, `dimQ_iUnion_eq` are applied to the real hD/hh. Closed axiom set confirms nothing is left open. Hard rule 13: PASS. |

## Statement vs source and rulings (shared definitions)
- `ballBdy D s = frontier {w | D(0,w) < s}`: matches the paper's boundary of the open D-ball (tex L244). PASS.
- `metricThickPts`: `log(supDistBall D z eps)/log eps -> xi(Q-alpha)` along `nhdsWithin 0 (Ioi 0)`; matches (1.10)/tex L305. `supDistBall` is the real `iSup` over the two balls; boundedness holds (D continuous), and `supDistBall_pos`/`le_supDistBall` are proved, so no junk value 0 enters for small eps. PASS.
- `LQGMetricKPZ.thickPts H alpha = {z | H eps z / log eps^-1 -> alpha}` (circle-average version); `IsCircleAvgVersion` = jointly continuous on (0,inf) x C and a.e. equal to `circleAvg (h w) r z` for each r, z. Correct. PASS.
- `dimQ D X = dimH (D.pt '' X)`, the Hausdorff dimension in (C, D). PASS. `Q gamma = 2/gamma + gamma/2`; `xiGamma gamma = gamma / dGamma gamma` (base definitions, reused, not redefined). PASS.
- Quantifiers: for fixed gamma, D, P, h, s, H, alpha: `forall^m omega` (outer a.s. inside fixed s and alpha), as the paper ("for each s, alpha ... a.s."). PASS. Closed-interval companion is the R2 surface; endpoints give exponent 0 on both sides (see (ii) below).
- Exponents: Euclid `2 - xi(Q-alpha) - alpha^2/2` (paper (1.11)); quantum `(2 - alpha^2/2)/(xi(Q-alpha)) - 1` (paper (1.11)); endpoints `xi +- sqrt(4 - 2 xi Q + xi^2)` (paper L328). PASS.

## Per-target

### 1. `thm_1_2_empty` -- ACCEPT
- Statement: alpha not in closed Icc => a.s. `ballBdy ∩ metricThickPts = empty`. Matches Thm 1.2 last sentence (note the paper's complement of the closed interval). Provider `thm12_empty`: case `-2 <= alpha <= 2` via `ae_ballBdy_inter_metricThick_empty` with `expC < 0` obtained from `mem_Icc_iff_expC_nonneg`; case |alpha| > 2 via `ae_metricThickPts_inter_annV_empty` (Hölder event, ballBdy = union of annuli V_n via `ballBdy_eq_iUnion`, `ae_all_iff` over n).
- Extra check (i): `mem_Icc_iff_expC_nonneg` is a genuine iff proved from `expC = (R - (alpha-xi)^2)/2` (`expC_eq`, `ring`), `R = 4 - 2 xi Q + xi^2 > 0` (`radicand_pos` from `Params.two_sub_xiQ_add_sq_pos`), via `abs_le`/`Real.le_sqrt`/`Real.abs_le_sqrt`; not vacuous since R > 0 means the interval is nondegenerate. `expC_neg_of_gt_two`/`_lt_neg_two` show the interval lies in [-2,2] (so the Icc-complement case splits correctly), proved with `xi_mul_Q_sub_two_pos`, `xi_lt_one`, `xi_pos`, `Q_gt_two`. The |alpha|>2 emptiness uses the Hölder event (S1-07), with explicit zeta = xi(|alpha|-2)/4 and a real contradiction in exponents; not vacuous.

### 2. `thm_1_2_euclid_metric_ae_le` -- ACCEPT
- `thm12_euclid_metric` from `ae_dimH_ballBdy_inter_metricThick_le` (needs only -2 <= alpha <= 2 and 0 <= expC, both derived from hα via `two_mem_of_mem_Icc` and `mem_Icc_iff_expC_nonneg`). Countable union over n (annuli), j (zeta=1/(j+1)), p (delta=1/(p+1)) with `dimH_iUnion`, limit j -> infty by `ge_of_tendsto'`. Matches paper Steps 1-3. The expC = 0 endpoint is handled (hpos from eta > 0, then limit).

### 3. `thm_1_2_euclid_both_ae_le` -- ACCEPT
- Check (iii): H is a genuine binder with `hH : IsCircleAvgVersion h P H` and appears in the statement via `thickPts (fun eps z => H eps z w) alpha`; the provider gets `_hH` unused and derives the result from `dimH_mono` applied to the subset `ballBdy ∩ thickPts ∩ metricThickPts ⊆ ballBdy ∩ metricThickPts`. No substitute version; the unused hH is expected (weakening by monotonicity), and the anchor statement still carries the correct hypothesis.

### 4. `thm_1_2_quantum_metric_ae_le` -- ACCEPT
- Check (ii): `dimQ_inter_metricThickPts_le γ D α X (hb : 0 < xi(Q-alpha))` has no other hypothesis (deterministic, every continuous metric D and every X, S1-30 repair; proof: Hölder part `holderPart`, `dimH_image_le_of_locally_holder_on` with exponent b - zeta, countable union over n, then limit zeta -> 0+ via `ENNReal.Tendsto.const_mul`). `hb` is supplied from `xi_pos` and `Q_gt_two` with alpha <= 2. The ENNReal match: `ofReal(expC)/ofReal(b) = ofReal((2 - alpha^2/2)/b - 1)` uses `ofReal_div_of_pos hb` and the identity `expC = (2 - alpha^2/2) - b`, `sub_div`, `div_self` (valid for all alpha with b>0, no case split). At the endpoints expC = 0 so both sides are `ofReal 0 = 0`: the Euclid bound is 0 and the quantum bound is `0/b = 0`; `dimQ <= dimH/ofReal b <= ofReal(expC)/ofReal b` by `gcongr`. No division by ENNReal zero (b>0 so `ofReal b ≠ 0`, `≠ ⊤`). PASS.

### 5. `thm_1_2_quantum_both_ae_le` -- ACCEPT
- Same as 4 plus monotonicity of `dimH` along `image_mono`; real H in the statement as in 3.

## Notes (non-failing)
- The `both` provider theorems carry an unused `_hH`; this is faithful to the source surface and harmless.
- Every provider declaration lives in `LQGBallBdyDim` / `LQGBallBdyDim.Internal`; names not duplicated.

## Overall verdicts
1. thm_1_2_empty: ACCEPT
2. thm_1_2_euclid_metric_ae_le: ACCEPT
3. thm_1_2_euclid_both_ae_le: ACCEPT
4. thm_1_2_quantum_metric_ae_le: ACCEPT
5. thm_1_2_quantum_both_ae_le: ACCEPT
