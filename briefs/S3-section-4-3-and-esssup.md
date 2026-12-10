# Packet S3: §4.3 deterministic estimates (Lemmas 4.14, 4.15) and the ess-sup assembly helpers

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).

## Part A — Lemmas 4.14 and 4.15 (paper.txt L2035–L2192)
Deterministic consequences of the events `E^n(z)` (on the event, circle averages are α-thick at every scale; internal
diameters of the annuli are `ε_m^{ξ(Q−α)+o_m(1)}`). Use the Lean events of packet S1 (`LQGBallBdyDim/Internal/Sec4/`:
`Scales.lean` `epsJ` (AUTO-3), `Events.lean` `Ezj`, `Ez0`, `Enm`, `En`, `CircleConds`, `MetricConds` (condition 3 is the
AUTO-11 internal-diameter form, condition 6 the AUTO-4 weakened form), and the design note `review/plans/S1-events-design.md`).
Audits: `review/source-audit/S2.md` (search 4.14, 4.15, S2-G9: chains of internal diameters over the annulus pieces, overlap
needs j ≥ 9 which AUTO-3 covers), and S3 (search 4.15: the threshold S of Lemma 4.15 is used in Prop 5.20 / AUTO-8).
Graph nodes `lem:4.14`, `lem:4.15` and their `#` steps in `DEPGRAPH.md`. These lemmas are pointwise statements about a field
`f : DistC` in the event (no probability), with deterministic rate functions χ, χ̃_K; state them that way. Lemma 4.15 also
uses Lemma 6.2/6.3-type bounds only through conditions of the events — check; if it needs a probabilistic input, report it.
New files `LQGBallBdyDim/Internal/Sec4/Lemma414.lean`, `Lemma415.lean` (do not edit existing Sec4 files; another worker adds
new files only).

## Part B — ess-sup assembly and Thm 1.1 lower via Thm 1.2 lower (conditional helpers, distinct names)
Frozen statements (read-only, DRAFT_SORRY — do not import them): `LQGBallBdyDim/Frozen/Anchors/thm_1_2_{euclid,quantum}_
{metric,both}{,_lower}.lean`, `thm_1_1_{euclid,quantum}{,_lower}.lean`, `thm_1_1_sqrt83_of_dGamma.lean`. Sealed inputs you may
import: the PROVED anchors `thm_1_1_*_ae_le`, `thm_1_2_*_ae_le`, `xi_gamma_mem_interval` (Frozen modules), and
`Infrastructure/EssSup.lean` (`esssupP_eq_ofReal_of_bounds`, `esssupP_le_of_ae_le`, `le_esssupP_of_pos`).
Prove, in `LQGBallBdyDim/Internal/Assembly/` (new):
1. `thm_1_2_X_of_lower` for each of the four X: the frozen ess-sup statement from (the sealed ae_le statement) + (the frozen
   `_lower` statement taken as a hypothesis, copied exactly as a `Prop`-valued argument quantified as in the anchor).
2. `thm_1_1_euclid_lower_of`, `thm_1_1_quantum_lower_of`: the Thm 1.1 lower statements from the Thm 1.2 `_lower` statements at
   α = ξ (Euclidean; uses `dimH_mono` and the metric/both sets) and α = γ (quantum; the exponent (2 − γ²/2)/(ξ(Q−γ)) − 1 equals
   d_γ − 1 — check this identity: ξ(Q−γ) = ξ(2/γ − γ/2), (2 − γ²/2)/(ξ(2/γ−γ/2)) = γ/ξ = d_γ; so the exponent is d_γ − 1 ✓),
   using `xi_gamma_mem_interval` for interval membership. Then `thm_1_1_X_of` (ess-sup) similarly.
3. `thm_1_1_sqrt83_of`: from `dGamma √(8/3) = 4` and the Thm 1.1 ess-sup statements: 2 − ξQ + ξ²/2 = 5/4 and d_γ − 1 = 3.
When the `_lower` anchors are sealed later, the orchestrator fills the providers by one-line calls to these helpers.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- Another worker adds files under `Infrastructure/GFF/CircleModes/` or `Internal/Sec4/Modes/`; do not touch those; never
  `lake clean`.
- Use the full budget. Report per hard rule 10 (`#print axioms` for every new public theorem; base/KPZ theorems used).
