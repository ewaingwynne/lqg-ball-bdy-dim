# Packet F1: foundations — three easy seals and the root-level infrastructure

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588 (`source/paper.txt`, formulas in `source/arxiv-src/lqg-ball-bdy-final.tex`).
Graph nodes (the target statements, read them in `DEPGRAPH.md`): `aux:xi-mem-interval`, `thm:1.5`, `aux:nonvacuity`,
`aux:esssup-of-bounds`, `aux:thick-mono`, `aux:thickpts-version`, `lem:2.1#bdy-point` (∂B_s geometry, S1-01).
Source audit: `review/source-audit/S1.md` (S1-01, S1-05, S1-08, S1-10, S1-13b, S1-41). Surveys:
`review/M0-survey-base-api.md`, `review/M0-survey-kpz-mathlib.md` (exact names in the base and KPZ dependencies).

## Part 1 — three providers to fill (then the orchestrator seals the anchors)

For each, the frozen anchor `LQGBallBdyDim/Frozen/Anchors/<name>.lean` is read-only and DRAFT_SORRY (do not import
it). Fill the provider stub `LQGBallBdyDim/Internal/Anchors/<name>.lean` (keep its header docstring) with
`theorem LQGBallBdyDim.Internal.<name>` having **exactly** the binders and conclusion of the frozen theorem (copy
byte-for-byte except name/namespace). The provider may import anything except DRAFT_SORRY anchors and their providers.

1. `xi_gamma_mem_interval`: ξ, γ ∈ (ξ − √(4 − 2ξQ + ξ²), ξ + √(…)). Arithmetic: 4 − 2ξQ + ξ² > 0 and
   |γ − ξ| < √(…), using d_γ > 2 (KPZ `LQGMetricKPZ.Internal.Cor.two_lt_dGamma`, `Internal/Cor/Params.lean:31`; ξ = γ/d_γ,
   base `xiGamma`, `dGamma`, `Q`). Graph: `aux:xi-mem-interval` (S1-08, S1-10b).
2. `thm_1_5`: re-export of the sealed KPZ anchor `LQGMetricKPZ.thm_1_3` (`LQGMetricKPZ/Frozen/Anchors/thm_1_3.lean`); the
   statements should coincide (check; adapt if binder forms differ).
3. `hypotheses_satisfiable`: from the sealed KPZ `LQGMetricKPZ.hypotheses_satisfiable` (gives `IsGFFPlusCont`) plus
   `LQGMetricKPZ.Internal.exists_normalized_decomp` (`Internal/Reduction/Normalize.lean:47`, GFF + continuous → a
   normalized whole-plane GFF on the same Ω) or `exists_normalized_version` (`Internal/Reduction/Thick.lean:62`), and
   a circle-average version of the normalized field (KPZ `exists_circleAvgVersion`, sealed, or base
   `DFGPS.exists_isCircleAvgVersion`).

## Part 2 — reusable infrastructure (new files; public, documented, sorry-free)

4. `LQGBallBdyDim/Infrastructure/EssSup.lean` — `aux:esssup-of-bounds` for the frozen `esssupP`
   (`LQGBallBdyDim/Frozen/Defs/EssSupP.lean` — a SEALED definition anchor, importable): for any `X : Ω → ℝ≥0∞` (no
   measurability) and `c : ℝ`: if `∀ᵐ ω ∂P, X ω ≤ ENNReal.ofReal c` and for every `Δ < c` there is a measurable `E`
   with `0 < P E` and `∀ ω ∈ E, ENNReal.ofReal Δ ≤ X ω`, then `esssupP P X = ENNReal.ofReal c`. Also the two halves
   separately (`esssupP_le_of_ae_le`, `le_esssupP_of_pos`), since the frozen Thm 1.1/1.2 esssup roots are exactly
   "`ae_le` companion + `lower` companion ⇒ esssup". Check edge cases c ≤ 0 (`ofReal` clamps) and that it works with
   outer measure (non-measurable `{x ≤ X}`).
5. `LQGBallBdyDim/Internal/Foundations/BallBdy.lean` — S1-01: for a continuous length metric on ℂ (find the base
   predicate; the strong LQG metric's length axiom — see how KPZ uses `ContMetric.IsLength` / the `length` field of
   `IsStrongLQGMetric`), `ballBdy D s = {w | D.1 (0, w) = s}` for `s > 0`, and the a.s. version for
   `D (h ω)` with `IsStrongLQGMetric γ D` and `IsNormalizedWPGFF h P` (or `IsGFFPlusCont`). Also: `ballBdy` is closed and
   bounded (compact) a.s. (needed for covering arguments). `ballBdy` is the SEALED definition
   `LQGBallBdyDim/Frozen/Defs/BallBdy.lean`.
6. `LQGBallBdyDim/Internal/Foundations/Thick.lean` —
   - `aux:thick-mono`: `thickPts H α ∩ metricThickPts γ D α ⊆ metricThickPts γ D α` and the induced inequalities for
     `dimH`, `LQGMetricKPZ.dimQ` of `ballBdy D s ∩ …` (trivial, but state the forms the roots consume);
   - `aux:thickpts-version` (S1-05, AUTO-2): if `H`, `H'` are two `DFGPS.IsCircleAvgVersion`s of `h`, then a.s.
     `thickPts H α = thickPts H' α` for all α simultaneously. KPZ likely has a modification-uniqueness lemma (KPZ AUTO-3;
     search `LQGMetricKPZ/Internal` for `IsCircleAvgVersion` uniqueness / `ae_eq` of versions) — reuse it.
7. `LQGBallBdyDim/Internal/Foundations/Params.lean` — the γ-only facts later packets need: `0 < ξ`, `ξ < 1`
   (from d_γ > 2 > γ... check), `ξ(Q − 2) > 0`, `Q > 2`, positivity of 2 − ξQ + ξ²/2 and of d_γ − 1, the identity
   (2 − γ²/2)/(ξ(Q − γ)) − 1 = d_γ − 1, and 2 − ξ(Q − ξ) − ξ²/2 = 2 − ξQ + ξ²/2 (Thm 1.1 from Thm 1.2 at α = ξ, γ).
   Reuse the base/KPZ parameter lemmas (`xiGamma_pos`, `gm_Q_sub_two_pos`, KPZ `Internal/Cor/Params.lean`) instead of
   re-proving; check names (hard rule 12) before defining.

## Process

- Compile each file with `lake env lean <file>`; build with `lake build LQGBallBdyDim.Internal.Anchors.<name>` etc.
  Check `df -h ~` before building. For the three providers also run
  `python3 -I tools/leanprobe.py axioms LQGBallBdyDim.Internal.Anchors.<name> LQGBallBdyDim.Internal.<name>`
  (expect only propext, Classical.choice, Quot.sound).
- Use the full budget; land pieces as you go; do not stop after one helper. If something in part 2 is harder than
  expected (e.g. the ballBdy identity needs a length-space lemma the base lacks), land what you can and report
  precisely what is missing.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for every new public
  theorem, anything unproved or uncertain, and any frozen statement that looks wrong (stop and report rather than
  working around it).
