# Brief AU-5: fresh seal audit of the 8 Theorem 1.2 anchors

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md`.
Project `~/lqg-ball-bdy-dim`; read `CLAUDE.md` first. Everything is read-only for you except your report
`review/audits/AU-5-thm-1.2-lower.md`.

## Targets
The targets were SEALED in commit 83cc710; see the manifest `frozen-anchor-manifest.json`. For each name in
`thm_1_2_euclid_metric_lower thm_1_2_euclid_both_lower thm_1_2_quantum_metric_lower thm_1_2_quantum_both_lower thm_1_2_euclid_metric thm_1_2_euclid_both thm_1_2_quantum_metric thm_1_2_quantum_both`, the anchor is `LQGBallBdyDim/Frozen/Anchors/<name>.lean` and its provider is
`LQGBallBdyDim/Internal/Anchors/<name>.lean`.

**Source:** paper Theorem 1.2 (paper.txt L314–L345; tex L314–L322) and §5 (the lower bound: L2192–L3200).

**Rulings to check against:**
- `ERRATA.md`: R1–R7 and AUTO-1–AUTO-13. In particular R2: the lower bounds are stated as "∃ measurable E with P E > 0
  on which dim ≥ Δ", and the ess-sup is the essential supremum `esssupP`. R1 covers the KPZ dependency.
- Earlier audits `review/audits/AU-2-thm-1.1-upper.md` and `AU-3-thm-1.2-upper.md` already ACCEPTED the companion
  upper-bound anchors (`*_ae_le`) and these statements' surface.
- `review/source-audit/S3.md`: the repairs S3-13 (m ≥ 5), S3-19 ((5.48)), S3-24 (sign in Prop 5.20) and S3-26 (α ∈ I).

**Provider chains:**
- `Internal/Sec5/Close/Thm12Lower.lean` (`thm_1_2_*_lower_proof`), which builds on `Prop520.lean`, the
  `Prop519*.lean` files, `Internal/Sec5/Final`, `Internal/Sec5/TwoPt`, and the §4/§6 chain behind
  `Internal/Sec6/Sec64/Prop48Final.lean`.
- `Internal/Assembly/Thm12OfLower.lean` and `Thm11OfLower.lean`, which combine the lower bounds with the sealed
  upper bounds via `esssupP_eq_ofReal_of_bounds`.

## Checks (give a verdict for each, with evidence)
- **Bytes:** compared with the DRAFT_SORRY version, only the proof body changed, to `by exact <provider> <args>`.
  Check `git show 83cc710 -- LQGBallBdyDim/Frozen` and `tools/check.sh --quick`.
- **Statement vs source and rulings:**
  - the binders and quantifier order;
  - the exponent formulas: Euclidean `2 − ξ(Q−α) − α²/2`; quantum `(2 − α²/2)/(ξ(Q−α)) − 1`; Thm 1.1 values
    `2 − ξQ + ξ²/2` and `d_γ − 1`; at √(8/3), `5/4` and `3` under the hypothesis `d_γ = 4`;
  - the open interval for α;
  - the frozen definitions `ballBdy`, `metricThickPts`, `esssupP`, `LQGMetricKPZ.thickPts` and `dimQ`.

  These were approved before, so re-check them only for consistency with the sealed upper companions.
- **Provider type identity:** each provider's statement is syntactically identical to its anchor, and the provider's proof
  depends on no extra hypothesis. Because the anchor's type has no extra binders and the axioms are standard, no hypothesis
  smuggling is possible at the proof level. Confirm this, then spot-check that the chain does not route through an
  unproved `Prop` package by a trick: for example a `Prop` defined as `True`-like that weakens what is proved, or a
  definition that makes a lower bound trivial. In particular:
  - check that `calGn` and the Frostman `frostmanPerfectPts` set are non-trivial;
  - check that Lemma 5.18's inclusion targets exactly `ballBdy ∩ thickPts ∩ metricThickPts`.
- **Axioms:** run `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<name> LQGBallBdyDim.<name>`. Expect
  only propext, Classical.choice and Quot.sound. Grep the providers for `sorry`, `axiom`, `opaque` and `native_decide`.
- **Quarantine:** only each anchor imports its provider, and no chain module imports a DRAFT_SORRY anchor. There are none
  left now.

**Environment:** run `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"` first. Disk is nearly full: do not build
anything beyond the frozen anchor modules you probe, never `lake clean`, do not commit, and do not spawn subagents. A
second auditor works in parallel on the other anchor group; it is read-only too.

## Report
Write `review/audits/AU-5-thm-1.2-lower.md`: for each target, PASS or FAIL per check with evidence, then an overall ACCEPT or REJECT
per target. Your final message lists the overall verdicts and any failure.
