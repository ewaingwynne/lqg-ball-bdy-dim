# Packet P3: Lemmas 6.9, 6.10, 6.11 (§6.4 probability lower bounds)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read: `review/plans/M4-frontier-notes.md`, `review/plans/F1-trace-cond7-design.md`, and the landed Lean:
`Internal/Sec6/Sec64/*` (P1/B1: `Defs.lean` `Hout`, `Hin`, `Ein`, `Eout`, `Ecirc`, `EdagΩ`; `lemma_6_8`, `lemma_6_12`,
`lemma_6_13`; `CondProb.lean` `condProb_ge_prob_ge`, `measure_inter_ge`), `Internal/Sec6/Trace/*` (P2, commit 602ffd2:
`Canon7.lean` `c7can`, `prob_cond7Ev_can`, `comparison_4_17_can`, `aeEventIn_cond7Ev_can`, `lemma_4_3`;
`ScaleComparison.lean` `comparison_4_17_can_at`, `cond8At`; `CentreMarkov.lean` `ae_harm_eq_harmBall_at`;
`MarkovAffine.lean` `IsMarkovDecomp.affineComp`), `Internal/Sec4/*`. Paper §6.4 Lemmas 6.9–6.11
(`source/paper.txt` L3467–L3600) and audit `review/source-audit/S2.md` S2-G11 (order of constants p₀ → A → L(A)), S2-G12.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec6/Sec64/`, ≤ 1500 lines each)
P2 found that these three ingredients are missing. Prove them first, as reusable lemmas:
1. **A.s. finiteness/positivity.** The internal diameters of `D_{h^out}` and `D_{h^in}` that appear in the §6.4 events are
   a.s. finite (`internalDiam_addFun_le`, `aemeasurable_internalDiam`, base Weyl scaling/continuity). The random variables
   in conditions 4, 5, 8 and 9 are a.s. finite and positive. Use these to get `P[event] → 1` as the threshold → ∞
   (`tendsto_measure_iInter`/`tendsto_measure_iUnion` style).
2. **Uniformity in (z, j).** The probabilities of `Hout`, `Hin` and `Ein` do not depend on (z, j), or have bounds uniform in
   (z, j). Get this from translation/scaling invariance of the law of the normalized whole-plane GFF
   (`isNormalizedWPGFF_rescaledField`, `GFFLaw.map_eq_of_normalized_ae`), together with a.s. transport of `fieldOut`/`fieldIn`
   and of the circle modes under `u ↦ r u + z`.
   - `circlePair` is a `limUnder` of mollifiers, so prove the transport a.s. through the limit. Do not try to prove it
     termwise.
   - Where an exact equality of probabilities is too costly, a lower bound uniform in (z, j) is enough. Lemmas 6.9–6.11
     only need lower bounds.
3. **Lemmas 6.9, 6.10, 6.11** for the Lean events of P1 with `c7 := c7can`, stated uniformly in z and j.
   - For Lemma 6.11, condition (a) is `prob_cond7Ev_can`.
   - Fix the constants in the order p₀ → A → L(A), so that A depends only on p₀ and L only on (p₀, A), as in S2-G11.
   - Check each statement against the paper text and report any deviation.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker (A1) is editing `Internal/Sec4/Events.lean` (condition 10, AUTO-13), `Internal/Sec6/Sec64/InclusionCond10.lean`
  and new `Internal/Sec5/` files. **Do not edit those files.**
- Create new files only. If an existing file must change, report it instead. Never `lake clean`.
- If a build fails in a file A1 is editing, wait and retry. Do not repair it yourself.
- Use the full budget, landing 1 → 3 in order. Report per hard rule 10: `#print axioms` for every new public theorem, and
  the base/KPZ theorems used. Give exact statements of anything left open.
