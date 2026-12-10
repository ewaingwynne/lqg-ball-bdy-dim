# Packet S1: §4.1 short-range events in Lean (definitions of `E_{z,j}`, `H^{in/out}_{z,j}`, `E^n_m(z)`) and Lemmas 4.3–4.6

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
This packet fixes the Lean shape every later §4/§5/§6.4 packet consumes, so **write a design note first**
(`review/plans/S1-events-design.md`), then implement.

## Source and audits
Paper §4.1 (`source/paper.txt` L1238–~L1500: notation L1270–L1290, conditions 1–10 of `E_{z,j}` L1290–L1400, Remark 4.2
L1400–L1440, `H^{out/in}_{z,j}` (4.6), the events `E^n_m(z)` (4.9)–(4.10), Lemmas 4.3–4.6 and proofs up to §4.2).
Audit `review/source-audit/S2.md` in full — especially **S2-F1** (scales; ruling AUTO-3: ε₀ = 1/3, ε_j = 1/(100 (j+18)!)),
**S2-F2** (condition 6; AUTO-4: weakened by exp(ξA(log(ε_{j−1}/ε_j))^{3/4})), **S2-F3** (Lemma 4.4 needs Ū ⊂ 𝔻),
**S2-Q1** (conditions 7 and 10 as events), **S2-G1** (events as measurable sets of fields), **S2-G2** (circle-trace σ-algebra),
**S2-G3** (`D_{h^{out}}`, `D_{h^{in}}` via Weyl scaling), **S2-G4** (Lemma 4.4 proof), **S2-G12** (cond. 10 thresholds).
Rulings `ERRATA.md`: AUTO-3, AUTO-4, **AUTO-11** (condition 3 = internal-diameter form, see `review/plans/M4-frontier-notes.md`).
Graph nodes `DEPGRAPH.md`: `def:eps-j`, `def:E-zj` and `def:E-zj#cond1..cond10`, `def:frakh-zj`, `def:h-in-out`, `def:H-zj`,
`def:E-n`, `def:E-z0`, `def:bump-phi`, `def:K-choice`, `lem:4.3` (+`#*`), `lem:4.4` (+`#*`), `lem:4.5` (+`#*`), `lem:4.6` (+`#*`).

## Landed inputs to reuse (read their statements)
- Condition 7: `Internal/Sec6/RN/` (G3): `cond7` (= `RN.goodSet`, a measurable sub-event of the paper's condition 7, unit
  scale B_{1/3} inside 𝔻), `harmClass A`, `comparison_4_17`, `freezing`, `shiftKernel`, `plane_mutually_ac`
  (Lemmas 6.4/6.5 there are still conditional on `GaussMajorant`, which another worker is constructing now — consume only the
  definitions and the unconditional lemmas; do not import a file that would create an import cycle with that work).
- Condition 3: `Internal/Sec6/Lemma61*.lean` (`lem61Event`, `borelOnLen_lem61Event`, base `Blueprint.internalDiam`,
  `GM.borelOnLen_forall_internal`, `GM.measurable_setDist`).
- Transport to (z, ε): `Internal/Sec6/Lemma63Transport.lean` (`weylScale_pullback_eq`, `internal_image_eq`),
  `Lemma63Version.lean` (rescaled field, circle-average version).
- Markov property: `Infrastructure/GFF/WholePlaneMarkov.lean` (`IsMarkovDecomp`, `exists_markovDecomp`; V disjoint from ∂𝔻 —
  all balls B_{ε_j}(z) with z ∈ B_{1/3}(0) qualify); Lemma 6.7 `Internal/Sec6/Lemma67.lean` (lateral part = `latSigma h`).
- Circle averages: base `circleAvg` (`LQGMetric/Statement/Field.lean`), continuous versions `DFGPS.IsCircleAvgVersion`.
- U1's one-point event pattern: `Internal/Sec2/OnePointEvent.lean` (events as measurable `Set DistC`).

## Deliverables (under `LQGBallBdyDim/Internal/Sec4/`, ≤ 1500 lines per file)
1. **Design note** answering: carrier of the events (recommended: measurable `Set DistC` so §5 can apply them to `h + xφ`,
   S2-Q1); how each condition reads a field `f : DistC` (circle averages of `f`; `D f` distances; condition 7 via the
   restriction of the rescaled field to B_{1/3} and `cond7`; condition 8: the harmonic part `𝔥_{z,j}` as a measurable
   function of the field — e.g. via the Markov decomposition's `determined` clause or an explicit Poisson-type formula;
   conditions 9/10 and `H^{in/out}`: explicit kernels, S2-Q1/S2-G12); which conditions are proved measurable and which are
   replaced by measurable sub/supersets (lower bounds tolerate sub-events, upper bounds supersets — say which each consumer
   needs; e.g. `def:E-bar-nm#measurable-superset` exists in the graph).
2. **Definitions**: `epsJ` (AUTO-3), `Ezj A K L z j : Set DistC` (conditions 1–10 with AUTO-4, AUTO-11), `Hout`, `Hin`,
   `En n m z` (the intersections (4.9)), with measurability lemmas.
3. **Lemma 4.3** (locality: each event is determined by the field on the stated annulus, as σ-algebra measurability or as
   invariance under changing the field off the annulus — choose the form the §4.2 and §5 consumers need; the graph node
   `lem:4.3#inspection` lists them), **Lemma 4.4** (with Ū ⊂ 𝔻, S2-F3), **Lemma 4.5**, **Lemma 4.6**.
Land 1 → 3. If conditions 9/10 or Lemma 4.4 cannot be closed, land the rest with exact statements and report what remains.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker builds `Internal/Sec6/RN/Majorant*` and `RN/Final.lean` in the same project: do not touch `Internal/Sec6/`
  (new files elsewhere only); never `lake clean`.
- Use the full budget. Report per hard rule 10, plus the design decisions and every place you replaced a paper event by a
  sub- or superset (with which consumers are still served).
