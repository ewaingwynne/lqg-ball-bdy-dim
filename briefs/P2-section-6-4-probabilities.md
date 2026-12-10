# Packet P2: canonical condition 7, unconditional Lemma 4.3, general-centre Markov identification, Lemmas 6.9–6.11

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: `review/plans/F1-trace-cond7-design.md` (with its final-status section), `review/plans/M4-frontier-notes.md`, and the
landed Lean: `Internal/Sec6/Trace/*` (F1: `traceIn`, `traceHarm`, `ae_harm_eq_harmBall` (centre 0), `lemma_4_4`, `cond7T`,
`lemma_6_4_trace`, `comparison_4_17_trace`, `aeEventIn_cond7Ev_trace`), `Internal/Sec6/RN/*` (G3/GM1), `Internal/Sec4/*`
(S1/S1c: `lemma_4_3_of_cond7`, `aeEventIn_cond8/9`, `ae_mem_goodSet`), `Internal/Sec6/Sec64/*` (P1/B1: `Defs.lean` `Ein`,
`Eout`, `Ecirc`, `EdagΩ`; `lemma_6_8`, `lemma_6_12`, `lemma_6_13`; `CondProb.lean`; the inclusion pieces `incl_noCond6`,
`incl_cond6_ae`, `cond10_ae_of_markov`). Paper §6.4 Lemmas 6.9–6.11 (`source/paper.txt` L3467–L3600) and audit
`review/source-audit/S2.md` S2-G11 (order of constants), S2-G12.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec6/Sec64/` or `Internal/Sec6/Trace/`, ≤ 1500 lines each)
1. **General centre** for the Markov identification: for `IsMarkovDecomp P h (ballO z ρ) hhar hz`, a.s. `hhar` on `B_ρ(z)`
   equals `circleAvg (h ω) ρ z + harmBall (h ω) z ρ` (translation invariance of the law / affine transport tools
   `Internal/Sec6/Lemma63Transport.lean`, `Lemma63Version.lean`; or redo F1's argument with centre z).
2. **Canonical condition 7.** F1's `lo, hi` are existential per (P, h, H). Fix one choice depending only on the law of the
   normalized whole-plane GFF (law uniqueness: base `GFFLaw.map_eq_of_normalized_ae`; existence `GFFExist.exists_wholePlaneGFF`
   — P1 used both), define `c7can A L := cond7T loC hiC L` (or with the class parameter A as needed), and prove for **every**
   normalized field (P, h) and every (z, j) with j ≥ 1: (a) `P[h ∈ cond7Ev c7can z j] ≥ 1 − ε` for L ≥ L₀(A, ε) (rescaled field
   `h(ε_{j−1}· + z) − h_{ε_{j−1}}(z)` is again normalized: `isNormalizedWPGFF_rescaledField`), (b) the comparison (4.17) at
   scale (z, ε_{j−1}) in the form Lemma 4.11 will consume (conditional law of the inner field given the outside, on
   `{𝔥_{z,j−1} ∈ F_A}`), (c) the locality `aeEventIn_cond7Ev_trace` for `c7can`.
3. **Unconditional Lemma 4.3**: `lemma_4_3` := `lemma_4_3_of_cond7` with `h7` from 2(c), for `c7 := c7can`.
4. **Lemmas 6.9, 6.10, 6.11** for the Lean events of P1 with `c7 := c7can` (6.11 condition a = 2(a) with r = 1/2, s = 1/3),
   constants in the order p₀ → A → L(A) of S2-G11, uniform in z and j.
5. If budget remains: discharge the Markov inputs `hMout`, `hMin` of `cond10_ae_of_markov` (P1, `InclusionCond10.lean`) using 1.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker writes `Internal/Sec5/` (new files); do not touch it; new files only elsewhere (if an existing file must
  change, report it); never `lake clean`.
- Use the full budget; land 1 → 5. Report per hard rule 10 (`#print axioms` for every new public theorem; base/KPZ theorems
  used) and exact statements of anything left open.
