# Packet A1: condition 10 via boundary traces (AUTO-13), Lemma 5.6, annulus Markov identification, Lemmas 4.5/4.6

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Read `ERRATA.md` AUTO-11 … **AUTO-13**, `review/plans/S1-events-design.md`, `review/plans/F1-trace-cond7-design.md`, and the
Lean: `Internal/Sec4/Events.lean` (`traceSigma`, `cond10`, `cond10Zero`, `Hout`, `Hin`), `Lemma43Circle.lean` (cond 10
locality), `Lemma43Harm.lean`, `Internal/Sec6/Trace/*` (F1: `traceIn`, `ae_eq_of_indep_decomp`, `ae_harm_eq_harmBall`,
`MarkovModes.lean` — the template for Markov identifications), `Internal/Sec6/Sec64/InclusionCond10.lean`
(`cond10_ae_of_markov` with Markov inputs `hMout`, `hMin`), `Internal/Sec5/*` (L1: `Basic.lean` `shiftBy`, `Lemma57.lean`,
`Lemma514.lean`, `Lemma515.lean`, `WeylCompare.lean` `CircReg`). Paper: condition 10 and (4.6), Lemmas 4.5, 4.6
(`source/paper.txt` L1440–L1500), Lemma 5.6 (L2329–L2359), audits S2-Q1, S2-G2, S2-G12, S3-04.

## Deliverables
1. **Condition 10 redesign (AUTO-13)** in `Internal/Sec4/Events.lean` (you may edit it and repair every downstream proof:
   `Lemma43.lean`, `Lemma43Circle.lean`, `EventsMeas.lean`, `AeGood.lean`, `Internal/Sec6/Sec64/Defs.lean`,
   `InclusionCond10.lean`, `Internal/Sec5/*` — report each edit): condition on `traceSigma` of the centred field at radii
   ε_j and ε_{j−1}/3 (join of the two), fixed version factored through the trace map (Doob–Dynkin:
   `MeasureTheory.StronglyMeasurable` w.r.t. `comap T` ⇒ `= Φ ∘ T`), so membership is a function of the two traces. Re-prove
   measurability and the Lemma 4.3 locality of condition 10 (traces at the annulus boundary circles are a.s. functions of the
   annulus field: GT1 `exists_measurable_circlePair_closed`).
2. **Lemma 5.6**: for K ≥ K₀(R, α, γ), a.s. f ∈ E^n(z) ⇒ f + xφ_{z,1} ∈ E^n(z) for all x ∈ [0, R], for `c7` of trace form
   (`cond7T lo hi L` of F1, or any `c7` satisfying a stated trace-invariance property — prove `cond7T` has it: `traceIn` only
   sees the field near the circle). Per condition (S3-04): circle averages and modes unchanged where φ_{z,1} vanishes;
   condition 5 linear in the shift; conditions 3, 4, 6 via Weyl scaling (`WeylCompare.lean`); condition 10 via 1.
3. **Annulus Markov identification**: for `IsMarkovDecomp P h (annulus z a b) hhar hz`, a.s. `hhar` on the annulus is the
   two-circle mode series (`harmOut + harmIn` plus the log/constant term, as S1 defines them) — adapt F1's argument
   (independence + covariance, `ae_eq_of_indep_decomp`).
4. **Lemmas 4.5 and 4.6** (conditional independence of h^{out}/h^{in}; H^{out/in} determined by the annulus field modulo
   constants), and use them (with 3) to discharge `hMout`, `hMin` of `cond10_ae_of_markov` for the new condition 10.
Land 1 → 2 → 3 → 4. If 3 resists, land 1, 2 and report.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker writes new files under `Internal/Sec6/Trace/` and `Internal/Sec6/Sec64/` (canonical condition 7,
  Lemmas 6.9–6.11, unconditional Lemma 4.3); do not edit its new files; if your edit to `Events.lean` breaks a file of theirs,
  report it rather than editing it. Never `lake clean`.
- Use the full budget. Report per hard rule 10 (`#print axioms` for every new public theorem; base/KPZ theorems used) and the
  exact statements of anything left open.
