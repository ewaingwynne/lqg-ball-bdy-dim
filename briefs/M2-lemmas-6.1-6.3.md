# Packet M2: §6.1–6.2 — Lemmas 6.1 (AUTO-7 bump route), 6.2, 6.3

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, Lemmas 6.1–6.3 (`source/paper.txt` L3127–L3243; TeX roughly L2672–L2760). Read
`review/source-audit/S4.md` **S4-01, S4-02, S4-03, S4-G1, S4-G2, S4-G3, S4-G4** and `ERRATA.md` AUTO-7. Graph nodes
(target statements; read them in `DEPGRAPH.md`): `lem:6.1`, `lem:6.1#route-bump` and its steps (`#bump-choice`,
`#bump-distance`, `#bump-abscont`, `#EC-positive`), `lem:6.2`, `lem:6.2#*`, `eq:6.3`–`eq:6.6`, `lem:6.3`, `lem:6.3#*`,
`eq:6.9`. Read `review/plans/M4-frontier-notes.md` (interfaces of the landed toolkit).

Already landed (import; do not duplicate):
- `LQGBallBdyDim/Infrastructure/GFF/CameronMartin*.lean` (Lemma A.2: `map_addFun_absolutelyContinuous`,
  `map_absolutelyContinuous_addFun`, moments, `circleAverage_testCont_eq_zero_of_sphere`) — Lemma 6.1's absolute continuity
  (`#bump-abscont`).
- `LQGBallBdyDim/Infrastructure/WeylAnnulus.lean` (Weyl scaling as an infimum of weighted lengths; annulus crossing,
  `weylScale_add_le_annulus`) — S4-G2 (i)/(ii) (lengths under `h + cφ`, distances across an annulus where φ = 0).
- `LQGBallBdyDim/Internal/Sec6/Lemma67.lean` (radial/lateral independence; two-sided BM `isPreBrownianReal_wPos/wNeg`) —
  Lemma 6.3's Brownian moment step (S4-G4).
- `LQGBallBdyDim/Internal/Foundations/*`.
Survey `review/M0-survey-base-api.md`: DFGPS Lemma 3.20 `DFGPS.dfgpsLem3_20_cited LM.lmLem3_1a dgThm1_5KU dgProp3_21`
(S4-G3a), Weyl/locality API (`weylScaleOn_eq_internal`, `ae_internal_addFun_of_eq_const`, `IsStrongLQGMetric.translation`,
scaling/coordinate change), `GM.gm_eq1_15`.

No frozen anchor is involved. New files under `LQGBallBdyDim/Internal/Sec6/`.

## Targets
1. **Lemma 6.1** via the adopted route `lem:6.1#route-bump` (AUTO-7: shift `ξ⁻¹ log(δ/C²) φ` with a smooth bump φ of zero
   mean on ∂𝔻 supported away from the relevant annuli, S4-01/S4-02): "with positive probability" comparison of distances in
   annuli. Positivity of the base event `E_C` (`#EC-positive`, S4-G1), the distance comparison under the shift
   (`#bump-distance`, S4-G2), and absolute continuity (`#bump-abscont`, Lemma A.2).
2. **Lemma 6.2** (S4-G3): the internal-diameter bound for annuli by chaining dyadic squares from DFGPS Lemma 3.20 (3.67) at
   r = 1, K = cl 𝔻; maximal squares, finitely many levels on a compact radial segment, measurability (S4-G3e); the
   constant η = η(γ). Read S4-G3 for the exact combinatorics and the printed-constant fixes (S4-03).
3. **Lemma 6.3** (S4-G4): the law of `D_{h − h_{|·−z|}(z)}(·,·; A_{ar,r}(z))` is translation and scale invariant (define it on
   the open annulus via Axiom III with the random continuous `f = −h_{|·−z|}(z)` there; scaling `w ↦ (w−z)/r`), plus the
   Brownian moment bound and the Hölder step; η = η(γ).

## Process
- Compile with `lake env lean <file>`; build with `lake build LQGBallBdyDim.Internal.Sec6.<File>`; `df -h ~` first.
- Use the full budget; land 2 → 1 → 3 (each file compiling); do not stop after one helper. If an item stalls, land the
  pieces with exact statements and report precisely what remains.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for each new public
  theorem, the exact Lean statement of anything left unproved, base theorems used (hard rule 13).
