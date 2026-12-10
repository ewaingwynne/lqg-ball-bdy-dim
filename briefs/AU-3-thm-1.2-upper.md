# Brief AU-3: fresh seal audit of the Thm 1.2 upper bounds (`thm_1_2_empty`, four `thm_1_2_*_ae_le`)

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md`). Read-only: you edit nothing except your report
`review/audits/AU-3-thm-1.2-upper.md`.

## Targets (SEALED in commit 08f4042; manifest `frozen-anchor-manifest.json`)
`LQGBallBdyDim/Frozen/Anchors/<name>.lean`, provider `LQGBallBdyDim/Internal/Anchors/<name>.lean`, for
1. `thm.thm_1_2_empty.v1` 2. `thm.thm_1_2_euclid_metric_ae_le.v1` 3. `thm.thm_1_2_euclid_both_ae_le.v1`
4. `thm.thm_1_2_quantum_metric_ae_le.v1` 5. `thm.thm_1_2_quantum_both_ae_le.v1`.

Source: paper Theorem 1.2 (paper.txt L327–L340, tex near L300–L330), Lemma 2.8 (L912–L946) and "Proof of Theorem 1.2, upper
bound" (L949–~L1010). These are the a.s. upper-bound companions on the CLOSED interval and the emptiness statement outside it
(ruling R2 and the frozen surface `review/approvals/M1-M2.md`; `ERRATA.md` R1–R7, AUTO-1–AUTO-11). Lemma 2.8 is proved in its
S1-30 repaired (deterministic) form — see `review/source-audit/S1.md` S1-30, S1-07. Provider chain:
`LQGBallBdyDim/Internal/Sec2/Thm12Upper/*.lean` plus the audited U2 chain (`Internal/Sec2/Upper/`, `Prop22.lean`).

## Checks (verdict for each, with evidence)
- **Bytes:** only the proof body changed vs the DRAFT_SORRY version; `git show 08f4042 -- LQGBallBdyDim/Frozen`;
  `tools/check.sh --quick` (frozen-anchor guard + ABI).
- **Statement vs source/rulings:** binders, quantifier order (for each fixed s > 0, almost surely), carriers, exponents
  (Euclid `2 − ξ(Q−α) − α²/2`; quantum `(2 − α²/2)/(ξ(Q−α)) − 1`; the interval endpoints `ξ ± √(4 − 2ξQ + ξ²)`; the `both` sets with KPZ `thickPts` of the circle-average version `H`), meaning-carrying definitions: `ballBdy`
  (`LQGBallBdyDim/Frozen/Defs/BallBdy.lean`), `LQGMetricKPZ.dimQ`, `IsStrongLQGMetric`, `IsNormalizedWPGFF`, `xiGamma`, `Q`,
  `dGamma`, `metricThickPts`, `supDistBall`, `LQGMetricKPZ.thickPts`, `DFGPS.IsCircleAvgVersion` (base `.lake/packages/lean-formalizations/LQGMetric/Statement/`, KPZ `.lake/packages/lqg-metric-kpz/LQGMetricKPZ/Frozen/Defs/`).
- **Provider chain (most important):** trace the providers through `LQGBallBdyDim/Internal/Sec2/Thm12Upper/{Main,Final,Interval,Euclid,Cover,Lemma28}.lean` and the U2 files `Internal/Sec2/Upper/{Final,Euclid,Quantum,
  CoverSum,Scales,CoverLemmas}.lean`, `Internal/Sec2/Prop22.lean`, `Prop27.lean` and what they import. Look for hypothesis
  smuggling: any internal lemma with a `Prop` hypothesis (a structure/package, an "assumption" argument, a uniform-rate
  hypothesis) that is never discharged on the real objects; any conditional base/KPZ theorem used with open `Prop`-node
  hypotheses (hard rule 13). For each such hypothesis, name the declaration that discharges it or FAIL.
- **Axioms:** `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<name> LQGBallBdyDim.<name>`; expect only
  propext, Classical.choice, Quot.sound. Grep the chain for `sorry`/`axiom`/`opaque`/`native_decide`.
- **Quarantine:** no module other than the anchor imports its provider; the chain imports no DRAFT_SORRY anchor or its
  provider (check against the manifest states).

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Another worker builds in the same project: never run
`lake clean`; build only the five frozen modules if needed. Do not commit, do not spawn subagents.

## Report
`review/audits/AU-3-thm-1.2-upper.md`: per target, PASS/FAIL per check with evidence, then overall ACCEPT or REJECT per
target. Final message: the five overall verdicts and any failure.

Extra checks for this packet: (i) the Icc characterization (`mem_Icc_iff_expC_nonneg`) and the α ∉ [−2,2] emptiness argument
are correct and not vacuous; (ii) `dimQ_inter_metricThickPts_le` (Lemma 2.8) has no hidden hypothesis beyond ξ(Q−α) > 0 and its
`ℝ≥0∞` division matches the frozen quantum exponent via `ofReal` (check the case Euclid exponent = 0 at the interval endpoints);
(iii) the `both` statements really use the given `H` (no substitution of a different version).
