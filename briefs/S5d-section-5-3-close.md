# Packet S5d: Prop 5.19 instantiated, Prop 5.20, and providers for the 13 lower/ess-sup anchors

Project `~/lqg-ball-bdy-dim` (read `CLAUDE.md` and `briefs/_hard_rules.md` first; the hard rules there bind you).

Read:
- Paper §5.3 (`source/paper.txt` L2830–L3200: (5.43)–(5.61), Props 5.19 and 5.20) and the end of §5 / §1 for the
  assembly of Theorems 1.1 and 1.2.
- Audit `review/source-audit/S3.md`, items:
  - S3-22, S3-23: Frostman glue.
  - S3-24: **Prop 5.20's shift sign is reversed**. Use `h̃ = h + ξ^{−1} log(2S/s)`, with `s ∈ (0, S]`.
  - S3-25: locality and measurability for s ≤ S.
  - S3-26: Prop 5.20 needs `α ∈ I`.

## Targets
The frozen anchors in `LQGBallBdyDim/Frozen/Anchors/` are read-only, and the orchestrator seals them. Do NOT edit
`Frozen/`.
- `thm_1_2_{euclid,quantum}_{metric,both}_lower`: four statements of the form "∃ measurable E, P E > 0, ∀ ω ∈ E,
  ofReal Δ ≤ dim(…)". Euclidean: `dimH`, Δ < `2 − ξ(Q−α) − α²/2`. Quantum: `LQGMetricKPZ.dimQ (D (h ω))`,
  Δ < `(2−α²/2)/(ξ(Q−α)) − 1`.
- Read each anchor file for the exact binders. Write providers `thm_1_2_*_lower_proof` in
  `LQGBallBdyDim/Internal/Sec5/Close/` whose types are **identical** to the anchors. The orchestrator then seals each
  anchor by `exact` of your provider.
- Thm 1.1 lower and the ess-sup anchors already have helpers in `Internal/Assembly/` (`thm_1_1_*_lower_of`,
  `thm_1_2_*_of_lower`). If convenient, also give providers for `thm_1_1_{euclid,quantum}_lower`.

## Landed Lean to use
- `Internal/Sec5/Final/` (S5c):
  - `prop_5_1_5_3_frostman`: Props 5.1/5.3 in the `hone`/`hfirst` shape on `frostmanLattice epsJ frostmanCentre n`,
    `G n z = h⁻¹' calGn …`.
  - `lemma_5_18`, `lemma_5_18_metric`: perfect points ⊆ `ballBdy ∩ thickPts ∩ metricThickPts`.
- `Internal/Sec5/Frostman/Prop519.lean`: `prop_5_19_of_estimates`.
- `Internal/Sec2/` (U2): Prop 2.7, the deterministic relation between `dimQ` and `dimH` on subsets of `T̂^α`, used for the
  upper bounds. It gives quantum = Euclidean / (ξ(Q−α)); check the sealed upper-bound anchors' proofs for how it was used.
- Cameron–Martin: `Infrastructure/GFF/CameronMartin*.lean`, base `map_addFun_eq_withDensity`, `cmDensityC`.

## Deliverables (new files under `Internal/Sec5/Close/`, ≤ 1500 lines each)
0. **Quantifier order.** In S5c's `prop_5_1_5_3` / `prop_5_1_5_3_frostman` (and S5a's `lemma_5_5_of_prop48`), `S` is
   chosen after `C`. Prop 5.20 needs `C = s > S`, so S must not depend on C. In the paper, S = S_A comes from Lemma 4.15
   alone.
   - Re-state, in new files, with `∃ A₀ L₀ S, … ∀ C, ∀ s > S, ∃ K₀ …`.
   - You may edit `Internal/Sec5/Final/*.lean`, `Lemma55*.lean` and `Prop51.lean` if that is simpler. Nobody else is
     editing them; S5b only reads `calGn`. **Do not change any definition.**
1. **Prop 5.19 instantiated** with `ε := epsJ`, `z₀ := frostmanCentre`, `G` from S5c, `F := h⁻¹' FC p C`.
   - `htwo` comes from S5b, who is writing `Internal/Sec5/TwoPt/`, not yet landed. Take it as an explicit hypothesis in
     the exact `htwo` shape, in a conditional helper with a distinct name (`…_of_htwo`). Make the final step a one-line
     instantiation.
   - If `Internal/Sec5/TwoPt/` provides the `htwo` theorem when you get there, use it and also give the unconditional
     version.
2. **Prop 5.20 with the S3-24 repair.**
   - **Case s > S:** Lemma 5.18 with Prop 5.19 at `C = s`.
   - **Case s ≤ S:** suggested route, avoiding measurability of `{dim ≥ Δ}`:
     - Take φ smooth, `= 1` on `B_{7/8}`, supported in 𝔻, with zero circle average on ∂𝔻 (so normalization is kept), and
       set `f := h + c φ` with `c = ξ^{−1} log(2S/s)`.
     - By Cameron–Martin there is `Q ~ P` (mutually absolutely continuous, `Q = P.withDensity …`) under which `f` is a
       normalized whole-plane GFF.
     - Apply the s' = 2S result on `(Ω, Q, f)` to get a measurable `E` with `Q E > 0`, hence `P E > 0`.
     - On E, `𝓑_{2S}(D_f) ⊂ B_{7/8}`. By locality and Weyl scaling on `B_{7/8}`, `D_f = (2S/s) D_h` there, so
       `𝓑_{2S}(D_f) = 𝓑_s(D_h)` and the boundaries agree.
     - `thickPts` is unchanged, because adding a function that is constant near the point shifts circle averages by a
       constant. `metricThickPts` is unchanged under a constant factor on the metric.
     - Check how `dimQ` behaves under scaling the metric by a constant: it should be invariant, but verify against its
       KPZ definition.
3. **The four providers `thm_1_2_*_lower_proof`.** Euclidean from Prop 5.20 by monotonicity. Quantum via the dimQ/dimH
   relation on subsets of `T̂^α`.
   - Their types must be identical to the anchors.
   - If they still depend on `htwo`, give the `_of_htwo` versions and say so.

## Process
- `df -h ~` first. Compile with `lake env lean <file>`; build with `lake build <Module>`.
- S5b is concurrently writing `Internal/Sec5/TwoPt/`. Do not touch it.
- Never `lake clean`. **Never put `sorry` in any file under `LQGBallBdyDim/`, not even for one step.** Three earlier
  workers broke this rule. Drafts go in `.lake/probes/`.
- Report per hard rule 10: `#print axioms` for every new public theorem via `tools/leanprobe.py axioms`, and the base/KPZ
  theorems used. Give exact statements of anything left open.
