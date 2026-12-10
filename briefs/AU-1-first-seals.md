# Brief AU-1: fresh seal audit of `xi_gamma_mem_interval`, `thm_1_5`, `hypotheses_satisfiable`

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md`). Read-only: you edit nothing except your report
`review/audits/AU-1-first-seals.md`.

## Targets (SEALED in commit 5df7bc3; manifest `frozen-anchor-manifest.json`)
1. `thm.xi_gamma_mem_interval.v1` — `LQGBallBdyDim/Frozen/Anchors/xi_gamma_mem_interval.lean`, provider
   `LQGBallBdyDim.Internal.xi_gamma_mem_interval` (`LQGBallBdyDim/Internal/Anchors/xi_gamma_mem_interval.lean`).
   Not a source result: ξ and γ lie in the open interval of Thm 1.2 (paper.txt L342–L352). Graph node `aux:xi-mem-interval`.
2. `thm.thm_1_5.v1` — paper Theorem 1.5 (paper.txt L423–L426, TeX L397–L400), whole-plane re-export of the sealed KPZ
   anchor `LQGMetricKPZ.thm_1_3` (`.lake/packages/lqg-metric-kpz/LQGMetricKPZ/Frozen/Anchors/thm_1_3.lean`). Graph `thm:1.5`.
   Recorded deviation (S1-13b in `review/source-audit/S1.md`): whole plane only.
3. `thm.hypotheses_satisfiable.v1` — non-vacuity: a strong γ-LQG metric, a **normalized** whole-plane GFF and a circle-average
   version exist. Graph `aux:nonvacuity`.

Rulings: `ERRATA.md` (R1–R7, AUTO-1–AUTO-10). Approval of the surface: `review/approvals/M1-M2.md` (R5).

## Checks (verdict for each, with evidence)
- **Bytes:** only the proof body changed (`by exact LQGBallBdyDim.Internal.<name> γ hγ0 hγ2`); run `tools/check.sh --quick`
  (frozen-anchor guard + ABI) and `git show 5df7bc3 -- LQGBallBdyDim/Frozen` to confirm.
- **Statement vs source/rulings:** binders, quantifier order (Thm 1.5: C chosen before Ω, P, h — deterministic constant),
  carriers, meaning-carrying definitions (`IsStrongLQGMetric`, `IsNormalizedWPGFF`, `IsGFFPlusCont`, `DFGPS.IsCircleAvgVersion`,
  `xiGamma`, `Q`, `dGamma`), read in `.lake/packages/lean-formalizations/LQGMetric/Statement/` and the DFGPS module.
- **Provider:** consumes the intended results (KPZ `thm_1_3`, KPZ `hypotheses_satisfiable`, `exists_normalized_version`,
  `two_lt_dGamma`); those are sealed/unconditional (hard rule 13: no open `Prop` hypotheses).
- **Non-vacuity strength:** the witnesses are real objects (genuine strong metric, genuine normalized GFF); the predicates are
  not trivially satisfiable.
- **Axioms:** `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<name> LQGBallBdyDim.<name>`; expect only
  propext, Classical.choice, Quot.sound.
- **Quarantine:** no module other than the anchor imports its provider (grep).

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Another worker is building in the same project; do not
run `lake clean`, build only `LQGBallBdyDim.Frozen.Anchors.<name>` if needed, do not commit, do not spawn subagents.

## Report
`review/audits/AU-1-first-seals.md`: per target a verdict PASS/FAIL per check with evidence, then overall ACCEPT or REJECT per
target. Final message: the three overall verdicts and any failure.
