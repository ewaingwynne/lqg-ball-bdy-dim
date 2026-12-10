# Brief AU-4: fresh seal audit of Thm 2.9 (`thm_2_9_alpha`, `thm_2_9_full`, `thm_2_9_hyp_satisfiable`)

You are a fresh, refute-first auditor. Follow `~/.claude/skills/lean-statement-audit/SKILL.md` exactly.
Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md`). Read-only: you edit nothing except your report
`review/audits/AU-4-thm-2.9.md`.

## Targets (SEALED in commit 3c7c512; manifest `frozen-anchor-manifest.json`)
`LQGBallBdyDim/Frozen/Anchors/<name>.lean`, provider `LQGBallBdyDim/Internal/Anchors/<name>.lean`, for
1. `thm.thm_2_9_alpha.v1` 2. `thm.thm_2_9_full.v1` 3. `thm.thm_2_9_hyp_satisfiable.v1`.

Source: paper Theorem 2.9 (paper.txt L1027–L1072), Prop 2.10 and the adaptation (L1073–L1099). Rulings in `ERRATA.md`:
R6 ((2.43) is "∀ α, ∀ᵐ ω"), R7 ((2.44) under an α-uniform rate `rζ`), and R1–R5, AUTO-1–AUTO-12; surface approval
`review/approvals/M1-M2.md`. Audit findings `review/source-audit/S1.md` S1-31 … S1-39 (Prop 2.10 slack, F-invariance,
rational construction of the generalized boundary set `genBdySet`, q only on [−2,2], non-vacuity). Provider chain:
`LQGBallBdyDim/Internal/Sec2/Thm29/*.lean` (17 files) plus the audited U2/U3 chains (`Internal/Sec2/Upper/`,
`Internal/Sec2/Thm12Upper/`, `Prop22.lean`, `Prop27.lean`, `Lemma26.lean`, `Lemma23*.lean`).

## Checks (verdict for each, with evidence)
- **Bytes:** only the proof body changed vs DRAFT_SORRY; `git show 3c7c512 -- LQGBallBdyDim/Frozen`; `tools/check.sh --quick`.
- **Statement vs source/rulings:** binders and quantifier order (in `thm_2_9_alpha`, α is chosen before ∀ᵐ; in
  `thm_2_9_full` no α), the hypothesis package (h1 per-α rate vs the α-uniform rate of R7; h2 via `Blueprint.AEEventIn`
  and `Blueprint.fieldSigmaClosed` — read their definitions in `.lake/packages/lean-formalizations/LQGMetric/Blueprint/`),
  the conclusions (`max 0`, exponents, the sup over `Icc (-2) 2`), `genBdySet` (`Frozen/Defs/GenBdySet.lean`: does it
  capture the paper's "z ∈ ∂B_s such that F^ε(w) occurs for all small ε and w near z"?), `metricThickPts`, `dimQ`.
- **Non-vacuity strength (target 3):** the package with F = univ, q = 0 is satisfied by the real objects (strong LQG metric,
  normalized GFF), so targets 1–2 are not vacuous. Check that the witness rates are honest (`rζ → 0` as ζ → 0⁺ from the right,
  `rε → 0`), and that `thm_2_9_full` with this package reproduces the Thm 1.1-type bound (sanity).
- **Provider chain (most important):** look for hypothesis smuggling (internal `Prop` packages or conditional helpers never
  discharged; conditional base/KPZ theorems with open `Prop`-node hypotheses, hard rule 13). The worker reports that h2's
  positive-distance clause and `hq` are unused in `thm_2_9_alpha` — confirm that unused hypotheses only make the result
  stronger. Check the F-invariance step (`Invariance.lean`: `shift_inv_ae`) really derives `F(h + xφ) = F(h)` a.s. from the
  `AEEventIn` hypothesis with φ supported in U.
- **Axioms:** `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Frozen.Anchors.<name> LQGBallBdyDim.<name>`; expect only
  propext, Classical.choice, Quot.sound. Grep the chain for `sorry`/`axiom`/`opaque`/`native_decide`.
- **Quarantine:** only the anchor imports its provider; the chain imports no DRAFT_SORRY anchor or provider.

Environment: `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`. Another worker builds in the same project
(`Internal/Sec6/RN/`): never `lake clean`; build only the three frozen modules if needed. Do not commit, no subagents.

## Report
`review/audits/AU-4-thm-2.9.md`: per target PASS/FAIL per check with evidence, then overall ACCEPT or REJECT per target.
Final message: the three overall verdicts and any failure.
