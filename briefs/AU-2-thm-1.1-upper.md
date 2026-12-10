# Brief AU-2: fresh seal audit of `thm_1_1_euclid_ae_le`, `thm_1_1_quantum_ae_le`

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md`). Read-only: you edit nothing except your report
`review/audits/AU-2-thm-1.1-upper.md`.

## Targets (SEALED in commit a2634c2; manifest `frozen-anchor-manifest.json`)
1. `thm.thm_1_1_euclid_ae_le.v1` — `LQGBallBdyDim/Frozen/Anchors/thm_1_1_euclid_ae_le.lean`, provider
   `LQGBallBdyDim/Internal/Anchors/thm_1_1_euclid_ae_le.lean`.
2. `thm.thm_1_1_quantum_ae_le.v1` — `LQGBallBdyDim/Frozen/Anchors/thm_1_1_quantum_ae_le.lean`, provider
   `LQGBallBdyDim/Internal/Anchors/thm_1_1_quantum_ae_le.lean`.

Source: paper Theorem 1.1 (paper.txt L203–L207, tex L253–L259); the upper bounds are proved in §2 (Prop 2.2, Prop 2.7,
Lemmas 2.1–2.6; paper.txt §2). These are the almost-sure upper-bound companions of Thm 1.1 (ruling R2 in `ERRATA.md`;
R1–R7, AUTO-1–AUTO-10 apply). Graph nodes: see `DEPGRAPH.md` (search `thm:1.1`). Source audit notes: `review/source-audit/S1.md`.

## Checks (verdict for each, with evidence)
- **Bytes:** only the proof body changed vs the DRAFT_SORRY version; `git show a2634c2 -- LQGBallBdyDim/Frozen`;
  `tools/check.sh --quick` (frozen-anchor guard + ABI).
- **Statement vs source/rulings:** binders, quantifier order (for each fixed s > 0, almost surely), carriers, exponents
  (`2 - ξQ + ξ²/2` Euclidean; `d_γ - 1` quantum), meaning-carrying definitions: `ballBdy`
  (`LQGBallBdyDim/Frozen/Defs/BallBdy.lean`), `LQGMetricKPZ.dimQ`, `IsStrongLQGMetric`, `IsNormalizedWPGFF`, `xiGamma`, `Q`,
  `dGamma` (base `.lake/packages/lean-formalizations/LQGMetric/Statement/`, KPZ `.lake/packages/lqg-metric-kpz/LQGMetricKPZ/Frozen/Defs/`).
- **Provider chain (most important):** trace the provider through `LQGBallBdyDim/Internal/Sec2/Upper/{Final,Euclid,Quantum,
  CoverSum,Scales,CoverLemmas}.lean`, `Internal/Sec2/Prop22.lean`, `Prop27.lean` and what they import. Look for hypothesis
  smuggling: any internal lemma with a `Prop` hypothesis (a structure/package, an "assumption" argument, a uniform-rate
  hypothesis) that is never discharged on the real objects; any conditional base/KPZ theorem used with open `Prop`-node
  hypotheses (hard rule 13). For each such hypothesis, name the declaration that discharges it or FAIL.
- **Axioms:** `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<name> LQGBallBdyDim.<name>`; expect only
  propext, Classical.choice, Quot.sound. Grep the chain for `sorry`/`axiom`/`opaque`/`native_decide`.
- **Quarantine:** no module other than the anchor imports its provider; the chain imports no DRAFT_SORRY anchor or its
  provider (check against the manifest states).

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Another worker builds in the same project: never run
`lake clean`; build only the two frozen modules if needed. Do not commit, do not spawn subagents.

## Report
`review/audits/AU-2-thm-1.1-upper.md`: per target, PASS/FAIL per check with evidence, then overall ACCEPT or REJECT per
target. Final message: the two overall verdicts and any failure.
