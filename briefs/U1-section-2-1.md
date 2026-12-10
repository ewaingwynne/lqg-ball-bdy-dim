# Packet U1: §2.1 without Cameron–Martin — Lemmas 2.1, 2.3, 2.6 and the Hölder event (2.23)

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).
Paper: Gwynne, arXiv:1909.08588, §2.1 (`source/paper.txt` L482–L795; TeX roughly L470–L790). Read in full
`review/source-audit/S1.md` **S1-01, S1-06, S1-07, S1-12, S1-14, S1-15, S1-16, S1-17, S1-18, S1-25, S1-38, S1-42** and
`ERRATA.md` AUTO-6. Graph nodes (target statements; read them in `DEPGRAPH.md`): `lem:2.1`, `lem:2.1#*`, `eq:2.1`,
`lem:2.3`, `lem:2.3#*`, `lem:2.6`, `lem:2.6#*` (note the global-review fix on `lem:2.6#G-bound`: only the upper tail at
α − ζ/ξ is used), `eq:2.23`, `eq:2.23#prob-one`. Surveys `review/M0-survey-base-api.md` (§G3 circle averages, §G7
DFGPS Props 3.1/3.9/3.18, `GM.gm_eq1_15` for 𝔠_r = r^{ξQ}) and `review/M0-survey-kpz-mathlib.md` (KPZ's DFGPS 3.9
moment lemma `lem_3_1` / K2.2, Hölder `holder_local_ae_ball`, `holder_upper_ae`, `holder_lower_ae`, circle-average
modulus).

Already landed (import, do not duplicate): `LQGBallBdyDim/Internal/Foundations/{BallBdy,Thick,Params}.lean`
(`ballBdy_eq_sphere`, `ae_ballBdy_eq_sphere`, parameter facts), `LQGBallBdyDim/Internal/Sec2/{Lemma25Det,Lemma25Prob,Lemma24}.lean`
(Lemma 2.4: `lemma_2_4_ae`, `lemma_2_4_ae_prod`, `originGap`), `Infrastructure/WeylAnnulus.lean`. Frozen definitions you
may import (SEALED): `LQGBallBdyDim/Frozen/Defs/*` (`ballBdy`, `supDistBall` = S_ε(z), `metricThickPts`).

No frozen anchor is involved. New files under `LQGBallBdyDim/Internal/Sec2/`.

## Definitions to fix first (internal; document them)
- The event `E^α_ε(z)` / `E^α_ε(z; h)` of (2.1) (`eq:2.1`): `D_h(0,z) ∈ [s − ε^{ξ(Q−α)−ζ}, s + ε^{ξ(Q−α)−ζ}]` and
  `S_ε(z) := supDistBall (D h) z ε ∈ [ε^{ξ(Q−α)+ζ}, ε^{ξ(Q−α)−ζ}]` — check the TeX for the exact form, and make it a
  function of the field so that it can be evaluated at `h + xφ` (Prop 2.2 and Lemma 2.6 do that). Parameters s, ζ, α, z, ε.
- The repaired Hölder event `𝓗^ε` (AUTO-6, S1-25): `∀ z ∈ V, S_ε(z) ∈ [ε^{ξ(Q+2)+ζ}, ε^{ξ(Q−2)−ζ}]`.

## Targets
1. **Lemma 2.1** (S1-12: as printed false; the repaired statement uses `B_ε(z) ∩ ∂B_s ≠ ∅`, see `lem:2.1` fields):
   deterministic, from the triangle inequality and `ballBdy_eq_sphere` (`lem:2.1#bdy-point`).
2. **Lemma 2.3** ((2.3) upper and (2.4) lower bound of `P[S_ε(z) ∈ …]` / the one-point estimate; read the node for the
   exact statement after S1-14 (ε-range), S1-18 (normalisation: DFGPS Prop 3.9 at r = 2ε with weight h_{2ε}(z)),
   S1-16 (α < 0 case), S1-15 (δ → 0 slowly), S1-17 (independence of the circle average h_{2ε}(z) and the field
   normalised at scale 2ε: use the base's circle-average independence `CircleAvgIndep.indepFun_circleAvg_restrict`,
   `CircleAvg.map_affine_sub_circleAvg` (survey §G3), and translation invariance `IsStrongLQGMetric.translation`), and
   the uniformity in z ∈ V. Gaussian tail of `h_{2ε}(z)` (variance log(1/(2ε)) + O(1) for the normalised field).
   The (2.4) lower-tail half uses DFGPS Prop 3.1 (`ext:dfg19-prop3.1`; S1-16/S1-42: singleton {0} needs the closed-ball
   repair). KPZ proved closely related one-point estimates (search `LQGMetricKPZ/Internal` for `lem_3_1`, `prop3_9`,
   moment lemmas, `circleAvg` Gaussian tails) — reuse them.
3. **(2.23) with probability → 1** (`eq:2.23#prob-one`): `P[𝓗^ε] → 1` as ε → 0, for bounded V, from the a.s. local
   Hölder bounds (KPZ `holder_local_ae_ball` / `holder_upper_ae` / `holder_lower_ae`; S1-25 gives the few-line proof).
4. **Lemma 2.6** (`lem:2.6`, read its fields and the global-review note): the bound for `P[E^α_ε(z; h + Xφ)]` with X
   uniform on [0,1] independent of h, from Lemma 2.3 at `α − ζ/ξ` (upper tail) and Lemma 2.4 (`lemma_2_4_ae_prod`),
   with the trivial middle case |α| < ζ/ξ. Product space `Ω × ℝ` with `P.prod (volume.restrict (Icc 0 1))` as in
   `lemma_2_4_ae_prod`.

## Process
- Compile with `lake env lean <file>`; build with `lake build LQGBallBdyDim.Internal.Sec2.<File>`; `df -h ~` first.
- Use the full budget; land 1 → 3 → 2 → 4 (each file compiling); do not stop after one helper. If Lemma 2.3 is too large,
  land its pieces with exact statements and report what remains.
- Report per hard rule 10: files changed, approach, exact commands and output, `#print axioms` for each new public
  theorem, the exact Lean statement of anything left unproved, and which base/KPZ theorems you used (hard rule 13).
