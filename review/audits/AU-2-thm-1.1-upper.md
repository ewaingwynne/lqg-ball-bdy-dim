# AU-2: seal audit of `thm_1_1_euclid_ae_le`, `thm_1_1_quantum_ae_le` (commit a2634c2)

Overall: **thm.thm_1_1_euclid_ae_le.v1 ACCEPT; thm.thm_1_1_quantum_ae_le.v1 ACCEPT.** Both targets passed every check below.

## Bytes (PASS, both)
`git show a2634c2 -- LQGBallBdyDim/Frozen` changes exactly one line per anchor, inside the proof block:
`by sorry` -> `by exact LQGBallBdyDim.Internal.thm_1_1_{euclid,quantum}_ae_le hγ0 hγ2 hD P hh hs`.
Prefix, statement and suffix are unchanged. `tools/check.sh --quick`: FROZEN-ANCHOR GUARD OK, ALL CHECKS PASSED.
The manifest says state SEALED; the provider statements are byte-identical to the frozen statements.

## Statement vs source and rulings (PASS, both)
Source: Thm 1.1 (paper.txt L203-L207) with R2. The a.s. companion is "for each s > 0, almost surely".
Binders: γ (0<γ<2), D with IsStrongLQGMetric, Ω, P (probability), h with IsNormalizedWPGFF, s with 0<s.
All are SOURCE or TYPING (counts: SOURCE 6 explicit premises hγ0, hγ2, hD, hh, hs plus the P/D/h/s/Ω typing data; EXCESS 0, STANDING 0, RULED 0 beyond R2/R5 surface). No extra hypotheses.
Quantifier order: ∀ s>0, ∀ᵐ ω. This is correct.
- Euclidean: `dimH (ballBdy (D (h ω)) s) ≤ ofReal (2 - ξQ + ξ²/2)`; this is the paper's exponent.
- Quantum: `dimQ (D (h ω)) (ballBdy ..) ≤ ofReal (dGamma γ - 1)`; this is the paper's exponent.
Definitions:
- `ballBdy D s = frontier {w | D(0,w) < s}`, the boundary of the open D-ball (Euclidean topology = D topology).
- `dimQ D X = dimH (D.pt '' X)` in the metric space (ℂ,D). This is the source definition.
- `IsStrongLQGMetric` has Axioms I-IV. `IsNormalizedWPGFF` is a whole-plane GFF plus circleAvg 1 0 = 0.
- `Q = 2/γ+γ/2`; `dGamma = 2/chiDZZ`; `xiGamma = γ/dGamma`.
- Note (base convention, not a defect): `chiDZZ` takes the junk value 1/2 when no DZZ exponent exists. The proof does not rely on it.

## Provider chain (PASS, both)
The provider chain has 27 project modules (transitive closure from the two providers).
Chain: provider -> `Upper.Final` (`upper_euclid` / `upper_quantum`, countable annulus decomposition,
`dimH_iUnion` / `dimQ_iUnion_eq`) -> `Upper.Euclid` / `Upper.Quantum` (Markov + Borel-Cantelli, `dimH_le_of_covers_tendsto`)
-> `CoverSum`, `Scales`, `CoverLemmas`, `HolderEventProb` -> `Prop27` (`prop_2_7_prob`, `lemma_2_7_det`)
-> `Prop22` (`prop_2_2`, Cameron-Martin random shift) -> `Lemma26`, `Lemma23*`, `Lemma24`, `Lemma25*`, `OnePointEvent`.
Every internal theorem takes only the source-type hypotheses (γ range, `IsStrongLQGMetric`, `IsNormalizedWPGFF`, compactness/geometry
of K, positivity of tolerances). I found no structure, class or Prop-valued assumption package, no "uniform-rate"
or assumption argument, and no `: Prop :=` definitions in the chain.
Intermediate moment/probability bounds (`prop_2_2`, `prop_2_7_prob`) are proved theorems with ∃ ε₀ ∀ P h statements
on the real objects. I spot-read Euclid.lean in full; it discharges them with `hP P h hh ..`.
External dependencies, all unconditional (named, sorry-free theorems):
- KPZ: `LQGMetricKPZ.Internal.dimQ_iUnion_eq`, `ediam_ball_le_two_mul`, `holder_local_ae_ball`, `lem_3_1`, `lem27`.
  These run through `LQGMetricKPZ.Base.{dgThm1_5KU, dgProp3_21, dfgpsProp3_18}`. Those are proved in `Internal/BaseInputs.lean`
  from `dzzInputsDGForm`, `DG.L37Q.dgLem3_7`, `LM.lmLem3_1a`, with no open Prop hypotheses.
- Base: `GM.gm_eq1_15`, `DFGPS.*`, and similar. These are discharged by named theorems, as the axiom check confirms.
Hard rule 13 holds: no open Prop-node hypothesis remains. If one did, the final theorem would show it as a binder or axiom.

## Axioms (PASS, both)
`python3 -I tools/leanprobe.py axioms ...`:
- `LQGBallBdyDim.thm_1_1_euclid_ae_le`: propext, Classical.choice, Quot.sound; nonstandard: [].
- `LQGBallBdyDim.thm_1_1_quantum_ae_le`: propext, Classical.choice, Quot.sound; nonstandard: [].
Grep of the 27 chain files for sorry|admit|axiom|opaque|native_decide|unsafe|implemented_by|extern|maxHeartbeats: no hits.

## Quarantine (PASS, both)
- The only importers of each provider (`Internal.Anchors.thm_1_1_*_ae_le`) are its own frozen anchor file. No other module imports it.
- No chain module imports any `Frozen.Anchors.*` file (only `Frozen.Defs.BallBdy` and `SupDistBall`).
- None of the 27 chain modules is a provider of a DRAFT_SORRY anchor (cross-checked against the 21 DRAFT provider modules in the manifest).

## Verdicts
- thm.thm_1_1_euclid_ae_le.v1: **ACCEPT**
- thm.thm_1_1_quantum_ae_le.v1: **ACCEPT**
No failing check.
