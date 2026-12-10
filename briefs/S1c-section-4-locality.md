# Packet S1c: §4 remainder — conditions 8/9 locality, Lemma 4.3 (modulo condition 7), a.s. regularity of the events

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read `review/plans/S1-events-design.md` (both status sections), `review/plans/M4-frontier-notes.md` (last sections), the S1
Lean files `LQGBallBdyDim/Internal/Sec4/*.lean`, and the GT1 circle-mode results now available:
`Infrastructure/GFF/CircleModes/*`, `Internal/Sec4/Modes/*` (`ae_tendsto_circlePairN`, `exists_continuous_circlePair`,
`exists_measurable_circlePair_closed` — a mode at radius r ∈ [a,b] is a.s. equal to a function of the field on the annulus
`annulus z a b`, endpoints included; `ae_mode_growth`; `exists_tendsto_partOut`/`partIn`; `ae_harmOutExt_apply`,
`ae_harmInExt_apply`; `harmonicOnNhd_harmBall/harmOut/harmIn` and `ae_` versions).
Paper: §4.1 (`source/paper.txt` L1238–~L1500), Lemma 4.3 and its proof.

## Deliverables (new files under `LQGBallBdyDim/Internal/Sec4/`; you may edit `Lemma43.lean` and add lemmas to the end of other
Sec4 files if needed — report each edit)
1. **Locality of conditions 8 and 9** in the form of `Lemma43Circle.lean`/`Lemma43Metric.lean`
   (`AEEventIn P (comap h (annSigma z j)) (h ⁻¹' cond)`), from GT1 collar locality + a.s. mode-series convergence.
2. **Lemma 4.3 modulo condition 7**: replace `lemma_4_3_of_rest` by `lemma_4_3_of_cond7` whose only hypothesis is the
   locality of the condition-7 event (`AEEventIn … (h ⁻¹' cond7Ev c7 …)` for the scales used) — a separate worker (packet F1)
   is building a trace-determined condition 7 that will discharge it. Also state the H^{out}/H^{in}/(4.10) locality claims of
   Lemma 4.3 that do not involve condition 7.
3. **A.s. regularity of the events** used as hypotheses downstream (packet S3 listed them for Lemmas 4.14/4.15; `EventsMeas.lean`
   `goodSet`): prove a.s. (i) `D (fieldOut z j (h ω))` and `D (fieldIn z j (h ω))` are length metrics for all j (Weyl scaling
   by a continuous function, `IsStrongLQGMetric.weyl` "a.s. for all continuous f", + the a.s. continuity of the harmonic
   extensions from GT1), hence `h ω ∈ goodSet` a.s. and the events `Hout`, `Hin`, `Ezj`, `Enm`, `En` are null-measurable;
   (ii) `ContinuousOn (fun r => circleAvg (h ω) r z)` on compact radius intervals a.s. (via `DFGPS.IsCircleAvgVersion` /
   KPZ continuity results, or report the exact gap); (iii) the convergence hypotheses of `Lemma415*.lean` (`hconv`) a.s.
   (from `exists_tendsto_partOut/partIn`). Then add a.s. versions `ae_lemma_4_14`, `ae_lemma_4_15` with those hypotheses
   discharged (only `IsNormalizedWPGFF`, `IsStrongLQGMetric` and parameter conditions left).
Lemmas 4.5 and 4.6 wait for the annulus Markov identification (F1); skip them.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- A Fable worker writes new files under `Internal/Sec6/Trace/`; do not touch them; never `lake clean`.
- Use the full budget; land 3 → 1 → 2 (3 unblocks the most). Report per hard rule 10 (`#print axioms` for every new public
  theorem; base/KPZ theorems used, hard rule 13) and exact statements of anything left open.
